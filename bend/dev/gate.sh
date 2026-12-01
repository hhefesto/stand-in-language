#!/usr/bin/env bash
# gate.sh [build|tests|goldens|lsp|perr|corpus|proofs|all|threads|gpu]...: the
# handoff's verifying checks by hand, as P1-P7 ran them, and the proofs.
# Binaries go to $GATE/bin and logs to $GATE/logs; GATE defaults to
# /tmp/telomare-gate. Run from anywhere in the repo, inside `nix develop`.
# `nix flake check` is the rest of the gate. `threads` (not in `all`) runs
# the IC's goldens and the corpus's meters on many threads (P8 N4).
set -uo pipefail
S=${GATE:-/tmp/telomare-gate}
R=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
B=$S/bin
mkdir -p "$B" "$S/logs"
cd "$R"
steps=("$@"); [ ${#steps[@]} -eq 0 ] && steps=(all)
fail=0

build() {
  echo "== build telomare"
  bend bend/Native.bend -o "$B/telomare" || { echo "BUILD FAILED"; fail=1; return; }
  echo "== build telomare-repl"
  bend bend/Repl.bend -o "$B/telomare-repl" || { echo "BUILD FAILED repl"; fail=1; return; }
  echo "== build telomare-lsp"
  bend bend/Lsp.bend -o "$B/telomare-lsp" || { echo "BUILD FAILED lsp"; fail=1; return; }
}

tests() {
  echo "== generated ic.c"
  bend bend/dev/genic.bend -o "$B/genic" || { echo "BUILD FAILED genic"; fail=1; }
  if "$B/genic" | cmp -s - bend/effs/ic.c; then echo ok
  else echo "GENERATED DIFF"; fail=1; fi
  echo "== generated ic.comp"
  if "$B/genic" bend/effs/ic.comp | cmp -s - bend/effs/ic.comp; then echo ok
  else echo "GENERATED DIFF ic.comp"; fail=1; fi
  for t in lexical front bind size sem eal ealm ic fast telc native rules netsem ${EXTRA_TESTS:-}; do
    echo "== test $t"
    bend bend/tests/$t.bend -o "$B/test-$t" || { echo "BUILD FAILED $t"; fail=1; continue; }
    "$B/test-$t" > "$S/logs/test-$t.out" 2>&1
    # The expected lines, from nix/bend.nix.
    awk -v n="$t" '$0 ~ "^    "n" = \\[" {on=1; next} on && /\];/ {on=0} on {gsub(/[" ]/,""); print "ok " $0}' nix/bend.nix > "$S/logs/test-$t.exp"
    if diff "$S/logs/test-$t.exp" "$S/logs/test-$t.out" > /dev/null; then
      echo "ok: $(wc -l < "$S/logs/test-$t.out") groups"
    else
      echo "MISMATCH $t"; diff "$S/logs/test-$t.exp" "$S/logs/test-$t.out"; fail=1
    fi
  done
  # The native test once more on C's loop (the assembly's ran above).
  echo "== test native, C's loop"
  TELOMARE_IC_LOOP=c "$B/test-native" > "$S/logs/test-native-c.out" 2>&1
  if diff "$S/logs/test-native.exp" "$S/logs/test-native-c.out" > /dev/null; then
    echo "ok: $(wc -l < "$S/logs/test-native-c.out") groups"
  else
    echo "MISMATCH native, C's loop"; fail=1
  fi
}

goldens() {
  echo "== goldens"
  pats=$(awk '/goldenPatterns = \[/ {on=1; next} on && /\];/ {on=0} on {gsub(/[" ]/,""); print}' nix/bend.nix)
  bash test/golden/run.sh "$B" check $pats > "$S/logs/goldens.out" 2>&1
  tail -3 "$S/logs/goldens.out"
  grep -q FAIL "$S/logs/goldens.out" && { grep FAIL "$S/logs/goldens.out"; fail=1; }
}

# The language server's sessions against master's answers (test/lsp).
lsp() {
  echo "== lsp"
  bash test/lsp/run.sh "$B" check > "$S/logs/lsp.out" 2>&1
  tail -1 "$S/logs/lsp.out"
  grep -q FAIL "$S/logs/lsp.out" && { grep FAIL "$S/logs/lsp.out"; fail=1; }
}

# Parse errors against master's recorded ones (bend/dev/perr/cases).
perr() {
  echo "== perr"
  bend bend/dev/perr/megamain.bend -o "$B/megamain" || { echo "BUILD FAILED megamain"; fail=1; return; }
  bend bend/dev/perr/portmain.bend -o "$B/portmain" || { echo "BUILD FAILED portmain"; fail=1; return; }
  python3 -I bend/dev/perr/check.py "$B/megamain" "$B/portmain" > "$S/logs/perr.out" 2>&1 || fail=1
  grep -m 20 FAIL "$S/logs/perr.out"
  tail -1 "$S/logs/perr.out"
}

corpus() {
  echo "== corpus"
  cd "$R/bend/dev/corpus"
  local m=0 c=0
  # The displays must equal the oracle's (master's --ic, P.hs-ic), and the
  # whole output the port's record (P.port-ic-meter; CORPUS_RECORD=1
  # writes them). Interaction counts are the port's own (from P4 on).
  # Where master's IC runs out of memory (P.hs-run alone: arith, ratarith,
  # since the port certifies as master does, 2026-11-03), the plain run
  # must equal master's, P.hs-run; fact has both (master's --ic refuses it).
  for ref in *.hs-run; do
    p=${ref%.hs-*}
    o=$S/logs/corpus-$p.run
    timeout 600 "$B/telomare" $p.tel < /dev/null > $o 2>&1
    if ! diff -q $o $ref > /dev/null; then echo "RUN DIFF $p"; fail=1
    else m=$((m+1)); fi
  done
  for ref in *.hs-ic; do
    p=${ref%.hs-*}
    o=$S/logs/corpus-$p.meter
    timeout 600 "$B/telomare" $p.tel --ic --meter < /dev/null > $o 2>&1
    [ -n "${CORPUS_RECORD:-}" ] && cp $o $p.port-ic-meter
    if ! diff -q <(grep -v '^IC interactions' $o) $ref > /dev/null; then echo "METER DISPLAY DIFF $p"; fail=1
    elif ! diff -q $o $p.port-ic-meter > /dev/null; then echo "METER DIFF $p"; fail=1
    else m=$((m+1)); fi
  done
  # From P7.2 on, the report has a checks section the oracle's lacks:
  # without it, the report must equal the oracle's (master's, since the
  # 2026-10-27 merge), and whole, the port's record (P.port-certificate;
  # CORPUS_RECORD=1 writes them).
  for f in *.hs-certificate; do
    p=${f%.hs-certificate}
    o=$S/logs/corpus-$p.certificate
    { timeout 600 "$B/telomare" $p.tel --certificate < /dev/null 2>&1; echo "status $?"; } > $o
    [ -n "${CORPUS_RECORD:-}" ] && cp $o $p.port-certificate
    want=$f; [ -f $p.port-certificate ] && want=$p.port-certificate
    if ! diff -q <(awk '/^refinement checks/ {skip=1} skip && /^$/ {skip=0; next} !skip' $o) $f > /dev/null; then echo "CERT REPORT DIFF $p"; fail=1
    elif ! diff -q $o $want > /dev/null; then echo "CERT DIFF $p"; fail=1
    else c=$((c+1)); fi
  done
  echo "meters same: $m; certificates same: $c"
  cd "$R"
}

# PROOF.bend proves every law it has a def for: the open ones are its only
# TODOs. With BENDTT (the kernel, bend/SIZING-PROOF.md §7), the proven
# laws are rechecked with --verdict, in a copy whose LAWS.bend lacks the
# open ones.
proofs() {
  echo "== proofs"
  local open=() n
  for n in $(sed -n 's/^law \([a-z_]*\):.*/\1/p' bend/LAWS.bend); do
    grep -q "^def Laws\.$n(" bend/PROOF.bend || open+=("$n")
  done
  bend bend/PROOF.bend > "$S/logs/proofs.out" 2>&1
  if [ ${#open[@]} -eq 0 ]; then grep -qx "ALL PROOFS CHECK" "$S/logs/proofs.out"
  else grep -qx "Error: ${#open[@]} TODOs\? found\." "$S/logs/proofs.out"; fi \
    || { echo "PROOFS FAILED"; cat "$S/logs/proofs.out"; fail=1; return; }
  echo "ok: open ${open[*]:-none}"
  [ -n "${BENDTT:-}" ] || return
  rm -rf "$S/verdict"; mkdir -p "$S/verdict"; cp bend/*.bend "$S/verdict/"
  local re; re=$(IFS='|'; echo "${open[*]:-^$}")
  awk -v re="^law ($re):" 'BEGIN {RS=""; ORS="\n\n"} { for (i = 1; i <= split($0, ls, "\n"); i++) if (ls[i] ~ re) next; print }' \
    bend/LAWS.bend > "$S/verdict/LAWS.bend"
  (cd "$S/verdict" && bend PROOF.bend --verdict) > "$S/logs/verdict.out" 2>&1
  grep -qx "ALL PROOFS CHECK" "$S/logs/verdict.out" && echo "ok: --verdict" \
    || { echo "VERDICT FAILED"; tail -20 "$S/logs/verdict.out"; fail=1; }
  for n in NetProof NetModel; do
    bend bend/$n.bend --verdict > "$S/logs/$n.out" 2>&1
    grep -qx "ALL PROOFS CHECK" "$S/logs/$n.out" && echo "ok: $n --verdict" \
      || { echo "VERDICT FAILED $n"; tail -20 "$S/logs/$n.out"; fail=1; }
  done
}

# The IC's goldens on 4 threads, and the corpus's meters on 2, 4 and 8
# (GOLDEN_THREADS, CORPUS_THREADS; TELOMARE_IC_THREADS, P8 N4): everything
# shown must be the one loop's, the count need not be (it depends on the
# order pairs fire in). The goldens are the cases that run the net, and the
# compiles their .telc cases read: a program's .ic-compile, or its .compile
# where it has none (eal-refused).
threads() {
  local n m ref p o c
  local pats="*.ic *.ic-carry *.ic-abort *.ic-reject *.ic-meter *.test-game-ic *.ic-compile *.telc-ic"
  for c in test/golden/expected/*.telc-ic; do
    c=$(basename "${c%.telc-ic}")
    [ -f "test/golden/expected/$c.ic-compile" ] || pats="$pats $c.compile"
  done
  # --meter keeps a run on the one loop (the user's decision, 2026-12-01), so
  # the meters are checked whole, count and all.
  for n in ${GOLDEN_THREADS:-4}; do
    echo "== goldens, $n threads"
    TELOMARE_IC_THREADS=$n bash test/golden/run.sh "$B" check-shown $pats > "$S/logs/goldens-t$n.out" 2>&1
    tail -1 "$S/logs/goldens-t$n.out"
    grep -q '^FAIL' "$S/logs/goldens-t$n.out" && { grep '^FAIL' "$S/logs/goldens-t$n.out"; fail=1; }
    TELOMARE_IC_THREADS=$n bash test/golden/run.sh "$B" check '*.ic-meter' > "$S/logs/goldens-meter-t$n.out" 2>&1
    tail -1 "$S/logs/goldens-meter-t$n.out"
    grep -q '^FAIL' "$S/logs/goldens-meter-t$n.out" && { grep '^FAIL' "$S/logs/goldens-meter-t$n.out"; fail=1; }
  done
  # The corpus on threads: its displays the oracle's, and its meters the
  # port's records whole.
  cd "$R/bend/dev/corpus"
  for n in ${CORPUS_THREADS:-2 4 8}; do
    echo "== corpus, $n threads"
    m=0
    for ref in *.hs-ic; do
      p=${ref%.hs-*}
      o=$S/logs/corpus-$p.t$n
      TELOMARE_IC_THREADS=$n timeout 600 "$B/telomare" $p.tel --ic < /dev/null > $o 2>&1
      TELOMARE_IC_THREADS=$n timeout 600 "$B/telomare" $p.tel --ic --meter < /dev/null > $o.meter 2>&1
      if ! diff -q $o $ref > /dev/null; then echo "DISPLAY DIFF $p"; fail=1
      elif ! diff -q $o.meter $p.port-ic-meter > /dev/null; then echo "METER DIFF $p"; fail=1
      else m=$((m+1)); fi
    done
    echo "shown and metered the same: $m"
  done
  cd "$R"
}

# The IC on the GPU (P8 N5, TELOMARE_IC_GPU): its loop is the one loop's, so
# everything is checked whole, counts and all: the native test (the net
# word for word against IC.bend's), the goldens that run the net, and the
# corpus's displays and meters. Needs a Vulkan GPU and the build step's
# binaries; the shader is compiled here.
gpu() {
  echo "== gpu"
  glslangValidator -V bend/effs/ic.comp -o "$B/ic.spv" > "$S/logs/glslang.out" 2>&1 \
    || { echo "SHADER FAILED"; cat "$S/logs/glslang.out"; fail=1; return; }
  export TELOMARE_IC_GPU=$B/ic.spv
  if [ ! -x "$B/test-native" ]; then
    bend bend/tests/native.bend -o "$B/test-native" || { echo "BUILD FAILED native"; fail=1; unset TELOMARE_IC_GPU; return; }
  fi
  awk '$0 ~ "^    native = \\[" {on=1; next} on && /\];/ {on=0} on {gsub(/[" ]/,""); print "ok " $0}' nix/bend.nix > "$S/logs/test-native.exp"
  TELOMARE_IC_REPORT=1 "$B/test-native" > "$S/logs/test-native-gpu.out" 2> "$S/logs/test-native-gpu.err"
  if diff "$S/logs/test-native.exp" "$S/logs/test-native-gpu.out" > /dev/null \
     && grep -q '^ic gpu: .* calls' "$S/logs/test-native-gpu.err"; then
    echo "ok: native on the GPU, $(grep -c . "$S/logs/test-native-gpu.out") groups"
  else
    echo "MISMATCH native on the GPU"; fail=1
  fi
  local pats="*.ic *.ic-carry *.ic-abort *.ic-reject *.ic-meter *.test-game-ic *.ic-compile *.telc-ic" c
  for c in test/golden/expected/*.telc-ic; do
    c=$(basename "${c%.telc-ic}")
    [ -f "test/golden/expected/$c.ic-compile" ] || pats="$pats $c.compile"
  done
  bash test/golden/run.sh "$B" check $pats > "$S/logs/goldens-gpu.out" 2>&1
  tail -1 "$S/logs/goldens-gpu.out"
  grep -q '^FAIL' "$S/logs/goldens-gpu.out" && { grep '^FAIL' "$S/logs/goldens-gpu.out"; fail=1; }
  cd "$R/bend/dev/corpus"
  local m=0 ref p o
  for ref in *.hs-ic; do
    p=${ref%.hs-*}
    o=$S/logs/corpus-$p.gpu
    timeout 1800 "$B/telomare" $p.tel --ic --meter < /dev/null > $o 2>&1
    if ! diff -q $o $p.port-ic-meter > /dev/null; then echo "METER DIFF $p (GPU)"; fail=1
    else m=$((m+1)); fi
  done
  echo "corpus meters on the GPU the same: $m"
  cd "$R"
  unset TELOMARE_IC_GPU
}

for s in "${steps[@]}"; do
  case $s in
    build) build ;;
    tests) tests ;;
    goldens) goldens ;;
    lsp) lsp ;;
    perr) perr ;;
    corpus) corpus ;;
    proofs) proofs ;;
    all) build; tests; goldens; lsp; perr; corpus; proofs ;;
    threads) threads ;;
    gpu) gpu ;;
  esac
done
[ $fail -eq 0 ] && echo "GATE OK" || echo "GATE FAILED"
exit $fail
