# HANDOFF — bend-port: the plan after DESIGN alignment

Written 2026-10-01, just before a move to a new computer. It replaces the
2026-09-30 handoff, which mapped DESIGN.md onto the port. That work is done;
its map is kept in full under "Done: DESIGN alignment" below.

**Updated 2026-10-05 on the new computer** (an i7-1160G7 laptop, 4 cores
and 8 threads, 15 GB). The user asked to go through P1–P7 in order, one
local commit per step, stopping only at the decision points named below.
Section 4 opens with where that stands.

**Updated 2026-10-22.** The branch `bend-port` is now `bend` (the user's
rename, 2026-10-21; older text here still says bend-port). The sizing
proof (branch `sizing-proof`) is merged in: its notes are
`bend/SIZING-PROOF.md`, its summary is under P7 ("Since the sizing
proof"), and its open items are in section 8.

**Updated 2026-10-27, later.** The user asked for a lower-level IC runtime
(P8, at the end of section 4): its first step, the IC's loop in C, is in.

**Updated 2026-10-27.** telomare/master (`9e7a58d1`, 27 commits past
`2ae49e0a`) is merged into `bend` (`a68b9850`), at the user's request
("bring master changes into bend first"), and the oracle is now master's
Haskell `telomare`, not haskell-final (section 3, "Merging master").

**Updated 2026-11-05.** telomare/master (`1cfcb3de`) is merged into `bend`
(`e8e03392`) and ported (section 3, "Merging master, 2026-11-05"). Master's input
prologue replaces the port's session guard; older text here that speaks of the
guard, the boundary or `Full` is history.

**Updated 2026-11-12.** telomare/master (`e86fbbfb`, Sam's eight commits after
`1cfcb3de` and his CI fix) is merged into `bend` in one commit (section 3,
"Merging master, 2026-11-12"). The Prelude now checks its byte arithmetic, so
the interaction counts went up; erasing those checks where sizing proves them is
the next step.

**Updated 2026-11-17, on delfos.** telomare/master `281c00cb` (b1affbd1's EAL
variable budget, 8b9fb5ac's Prelude error tests, the one dev shell) is merged
and ported (section 3, "Merging master, 2026-11-17"); its gate is there.

**Updated 2026-11-18, on olimpo.** The user moved the work back to olimpo.
A `.telc` now carries the IC's verdict (section 3, "A `.telc` carries the
IC's verdict"); next, in the user's order, are N3, N4 and N5 (P8).

**Updated 2026-11-19, on delfos.** The user moved the work to delfos again
("do all work on delfos"). telomare/master `98c963c2` (the name binder, state
invariants, the Church arithmetic out of the Prelude) is merged and ported
(section 3, "Merging master, 2026-11-19"); its gate is there. N3's first
round, worked on olimpo, is in and gated here (P8, "N3 on delfos"): the net's
loop in x86-64 assembly. Next, in the user's order, are N4 and N5.

**Updated 2026-11-20, on delfos.** `bend` up to `795a383` (the merge and
N3) is pushed to origin, with the user's OK. N4's first round is in (P8,
"N4, the first round"; on `bend` from branch `bend-n4`, local, not pushed):
the net's loop on many threads, `TELOMARE_IC_THREADS=N`, off unless set. It
shows what the one loop shows and gains only where a run is wide; its count
depends on the order pairs fire in, which leaves the user a decision
(section 8). Next, in the user's order, is N5; whether N4 gets a second
round first is the user's call.

**Updated 2026-12-01, on olimpo** (delfos is off the network; the work is
in `/tmp/telo-n4`, branch `n4-settle`, from delfos's `bend-n4` at
`168955fd`). The user: "Merge upstream 4e970407 into bend, then settle and
push N4", then "N5 GPU (Vulkan on olimpo)". telomare/master `4e970407` (an
inline refinement `(e : T)`) is merged and ported (section 3, "Merging
master, 2026-12-01"). N4's count is decided (section 8): `--meter` keeps a
run on the one loop. Next is N5, on olimpo's RX 580 (P8).

**This file is committed only so it travels.** Master keeps HANDOFF.md out
of the tree (`27bec343`), and so does `bend/dev/` (the dev tools and the
parity corpus, committed for the move too). Drop both commits ("Hand off
bend-port …" and "Carry the dev tools …") before any PR, and go back to
an untracked HANDOFF.md and an excluded `bend/dev/`
(`echo bend/dev/ >> .git/info/exclude`).

Line numbers below are as of `0c062de5` (the README design commit). They
drift as code changes; search for the definition named.

Contents:
1. Working rules
2. Setting up the new computer
3. Where the branch stands
4. The plan: P1–P7, with the user's decisions
5. Reference: what the research found
6. Done: DESIGN alignment (2026-09-30)
7. Differences by design
8. Left open
9. Verifying
10. Dev tools and the parity corpus
11. Layout
12. Bend 2 gotchas
13. Nix gotchas

---

## 1. Working rules

These are the user's standing instructions. Claude's memory directory
(`~/.claude/projects/-home-hhefesto-src-telomare/memory/`) does not travel
with the repo, so they are repeated here.

- **Never** add a Claude co-author or attribution line to commits or PR
  bodies.
- "Success" means local success. Ask before every `git push`; one approval
  covers one push. Open a PR only when asked.
- Keep this HANDOFF.md current as work progresses.
- Bend comes only from upstream (`github:bendlang/bend`, the flake's `bend`
  input), and the only oracle is master's Haskell `telomare` (haskell-final
  until the 2026-10-27 merge; section 3). Use nothing from
  `~/src/formalTransformer` or `~/src/bend2`.
- Code must be elegant and fit the existing design naturally. Backtracking
  is fine.
- Outputs (displays, errors, reports) stay byte-identical to the
  oracle's unless a step lists a difference by design (section 7).
  A difference gets a `test/golden/port/NAME` expectation and a line in
  section 7.
- DESIGN.md is Sam's (sfultong) document. Don't edit it. Record how the
  port resolves an item in the README's "Design" section (under "Status:
  moving to Bend") and here.
- Commit per step, each gated on the checks in section 9.

## 2. Setting up the new computer

```sh
git clone git@github.com:hhefesto/stand-in-language.git telomare
cd telomare
git checkout bend-port
git remote add telomare git@github.com:Stand-In-Language/stand-in-language.git
git fetch telomare            # telomare/master = 2ae49e0a (Sam's DESIGN.md)
git tag haskell-final 1270d8b3  # the tag is local-only; its commit is in bend-port
git config core.hooksPath hooks # pre-commit: bend bend/Everything.bend --check-only
echo 'use flake . -Lv' > .envrc # optional: direnv (it was a local file)
nix develop                     # bend 2.0.34 on PATH (flake input, rev 01875127)
nix flake check                 # telomare, bend-check, bend-tests, goldens: minutes
```

Other remotes on the old machine: `sfultong` (sfultong/stand-in-language),
`junkicide`, `private` (hhefesto/telomare-private), `delfos` (a LAN host).

To build the port: `bend bend/Native.bend -o /tmp/bin/telomare` (the
command with the IC's loop in C, P8; `bend/Main.bend` builds the same
command on IC.bend's loop). It takes about 90 s and peaks at 3–5 GB.

To build the oracle, i.e. haskell-final's `telomare`:
```sh
git worktree add ../telomare-haskell-final haskell-final
cd ../telomare-haskell-final && nix build --accept-flake-config .#telomare
# binary: ../telomare-haskell-final/result/bin/telomare
```
On the old machine it sat at
`/tmp/claude-1000/-home-hhefesto-src-telomare/df6c1806-08ed-4cba-89db-b2556657b09e/scratchpad/oracle/bin/telomare`.
That copy is gone after the move.

**On the new machine (2026-10-02):**
- The local tag `haskell-final` was missing and was recreated.
- The worktree is `../telomare-haskell-final`.
- The oracle was built with `--out-link` into the session scratchpad
  (`roots/oracle`). The cachix substituters were not picked up (the user
  is not a trusted user), so the Haskell dependencies built from source,
  in about 15 minutes.
- A remote `olimpo` (a LAN host) exists here.
- `perf` comes from `nix build nixpkgs#perf --out-link …`. User-space
  profiling works (`perf_event_paranoid` = 2).
- A port build takes about 2 minutes and peaks at 2.2 GB.

**What did not travel.** Copy these by hand if you want them:
- Claude's memory directory (above), and `~/.claude/plans/`.
- `notes.md` at the repo root. It is the private timesheet notes and is
  gitignored on purpose; don't commit it.
- `interview/`: the Bend interview drills, excluded in `.git/info/exclude`.
- `.envrc`.
- Local branches that were never pushed:
  - `backup/bend-port-pre-design-rebase-2026-09-30`: bend-port before the
    DESIGN rebase (old tip `f8aff8e6`).
  - `backup/ic-space-bounds-local-2026-09-29`, `keep/ic-model2`,
    `space-bounds-pre-rewrite`, `space-bounds-pre-squash`,
    `nonmonadic-sizing-prototype`, `telomare3-m2-core`,
    `refactor/handoff-runtime-cleanup`, `hhefesto/simplification-review`,
    `agda`.

  Push them to the `private` remote if any matter, but only when the user
  asks.
- `tictactoe.telc` at the root: an old v2 artifact, worthless.
- `src/` (ignored Haskell leftovers).
- The scratchpads under `/tmp/claude-1000/…`. Their useful parts (the
  parity programs, haskell-final's outputs, `bench.sh`) are now in
  `bend/dev/`.

## 3. Where the branch stands

`bend-port` sits on telomare/master `2ae49e0a` ("adding official design
doc"). It is Telomare rewritten in Bend 2, with only the
interaction-combinator (IC) runtime. The commits since `telomare/master`, 35
before this handoff, are:
- `7f91d419` … `4962f955`: PR #152 (ekapkgs build) and PR #153 (the IC
  work: IC certificate, `.telc` v4, `--draw-net`), still in Haskell.
- `1270d8b3`: records haskell-final's outputs as goldens. This is the tag
  `haskell-final`, the last commit with Haskell.
- `503c306b` … `b0917c2e`: the Bend milestones (scaffold, parse/resolve,
  sizing, IC, the `telomare` app, EAL, `case`/`#`).
- `a1b24e13` … `16596046`: performance rounds.
- `a2ee8246` … `0c062de5`: the DESIGN.md alignment (section 6).

Pushed: `origin/bend-port` (hhefesto/stand-in-language) was force-pushed at
`0c062de5` on 2026-09-30, and this handoff's commits were pushed on top on
2026-10-01. There is no PR; the user decides.

**Checks at `0c062de5`, all green:**
- `nix flake check` passed at every commit.
- `bend bend/Everything.bend` prints `ALL PROOFS CHECK`.
- The test binaries all pass: lexical (8 groups), front (13), size (6),
  eal (14), ic (16, including `ic-usage-agrees`).
- 22 ported golden cases pass.
- The corpus (section 10) matches haskell-final on `--ic --meter` (13
  programs) and `--certificate` (14 programs).

**Interaction counts that tests pin** (guided). Until P4 they were
haskell-final's; from P4 (`2359df8`) they are the port's own:
- tc_ultra_minimal: 524 → 150 (P4) → 146 (P7.4: it is proven)
- simpleplus `3 4`: 1,517,868 → 782,347
- tictactoe `1 4 2 5 3` (the `.ic-meter` golden's game): 15,168,230 →
  5,949,895. The test game (`1 9 2 8 3`) spends 15,208,930 → 5,967,451;
  no test pins it.

**Templates after `7103aa53`** (one per exactly-equal body):
- tc 34 → 17
- simpleplus 664 → 94
- tictactoe 2958 → 194
- casea 883 → 101
- natudt 1484 → 109
- rat 380 → 91

**Speed.** On the old machine, an AMD Ryzen 7 3700X (8 cores, 16 threads), a
whole Bend run against haskell-final `--ic` gave:
- tc 0.03 vs 0.07 s
- simpleplus 1.2 vs 10.9 s
- tictactoe 7.7 vs 81 s
- casea 1.6 vs 38 s
- ctprop 4.9 vs 206 s
- natarith 1.3 vs 13.9 s
- natudt 3.3 vs 61 s
- rat 2.4 vs 30.6 s

The README's "Speed: Haskell to Bend" table held these. After P1 it was
re-measured on the new laptop (`0ccf9c3`, 2026-10-05/06; port first,
haskell-final second, outputs identical): tc 0.02 vs 0.06 s, simpleplus
0.93 vs 9.6 s, tictactoe 6.3 vs 73.7 s, casea 1.4 vs 36.4 s, ctprop 4.9
vs 289.9 s, natarith 1.2 vs 16.3 s, natudt 4.1 vs 61.8 s, rat 2.5 vs
31.3 s. haskell-final's ctprop peaked at 7.7 GB under `GHCRTS=-M8G`; run
uncapped beside the session, it ran the laptop low on memory and was
stopped.

### Merging master (2026-10-27)

`a68b9850` merges telomare/master `9e7a58d1`. The merge keeps the port's
tree (Haskell, cabal and haskell.nix stay deleted; flake and `nix/` are
the port's) and takes master's CI pin, CHANGELOG and test layout
(`test/programs/`, Sam's `3d2853e1`). The commit after it ports master's
language and compiler changes to Bend and re-records the oracle:
- `0058cf46` refined lambda parameters `\(x : T)` are bare refinements,
  checked statically, not UDTs; a pattern annotation in the wrong place is
  an error (`Expand.bend`). The tests and `natudt.tel` that used them as
  UDTs call the validator (`Nat x`), as master's NatUDTTests do.
- `4dc028a7`, `2ae280e5`, `8bb0213f`: case lowering to nested ifs over the
  scrutinee's spine, and builtins declared in one place (`Desugar.bend`).
- `8371e7d8` (main2Term3let): a missing definition is found while lowering
  lets and reported with its location, `missing definition "x" at line L,
  column C` (`Lower.bend` `add.repeaters`, `missing.at`).
- `3d2853e1`: the entry is read from its path; imports are looked up beside
  it, then in the working directory (`Front.bend`, `Main.bend`).
- `d6d5a309`: master's Prelude (`Bool` refinements on `and`/`not`) is
  shared. Sizing gives master's bounds on every program as it is; a draft
  of master's `refinementCheckStep` (`/tmp/bx/Size.bend.attempt1`)
  changed tictactoe's bounds (`79 32 10 127` to `49 32 2 9`), so it was
  dropped (section 8).
- Not ported: master's EAL rework (`71e63053` … `9e7a58d1`, PR #157) and
  `ac703afa` (Haskell IC template lookup). The port keeps its own EAL and
  IC (section 7).

`test/golden/expected/` and the corpus's `NAME.hs-certificate`,
`NAME.hs-ic` and `NAME.hs-run` are master's output (built from
`9e7a58d1`; re-recorded from `98de497c` after the second merge, below).
Pinned counts then: tc_ultra_minimal 146, simpleplus `3 4`
44,175, tictactoe `1 4 2 5 3` 6,166,768, Rational 93,471. `gate.sh all`
passes: tests, 38 goldens, corpus 15/15 meters and certificates, proofs and
`--verdict`. Spot checks against master (`/tmp/bx/ct`, `/tmp/bx/et`): case
near-misses, nested case, partial builtins, edge programs all print the
same, but for the two EAL differences in section 7.

### Merging master again (2026-10-27, `98de497c`)

`3e72bc00` merges Sam's two commits after `9e7a58d1`: `2a43f8a0` (an
abort carries its origin, `abort` a builtin) and `98de497c` (Abort and
Aborted one node). The port follows both: `Loc.AbortKind`/`Origin`;
`SCheck`/`TCheck` carry a kind and `CCheck` an origin; `Syntax.abort.term`
is master's `abortTerm` (the `abort` builtin, the case, lambda-pattern and
validator aborts); `trace` is a builtin (the identity); `Co.VAbort{o, m}`
is the one abort node; `E.check.of` and `E.bottom` build master's
`refinementCheckB` and chain bottom, writing master's `AbortB o m` as the
abort applied to its message (`E.abort.with`), which `E.core` reads back
as the one node, with the origin from the program's checks (`E.origins`,
so `Sz.size` takes the Term3). Sem, the checker and the laws keep reading
an abort as haskell-final's function; on the shapes a program holds the
two readings agree, and PROOF.bend checks unchanged. The IC compiles
`VAbort` to an aborted agent (payload: the origin's number, `Prog.origins`)
over its message; the abort-function agent and its rules are gone, in C
too. `.telc` stores origins: versions 6 and 7. Sizing on master's check
shape gives master's new bounds (natudt 122 to 133) with no change to
Size.bend's evaluator. Pinned counts: tc_ultra_minimal 146, simpleplus `3
4` 44,344, tictactoe `1 4 2 5 3` 6,180,262, Rational 85,217.

### Master's runtimes (2026-10-27, the user's "on par with master")

A plain run and `--meter` are master's reference evaluator
(`bend/Reference.bend`, Eval.Meter's environment machine, its
continuation a list), on master's program: `Sz.Sized.plain`, every check
and chain bottom in it, node for node master's CompiledExpr (simpleplus
`3 4` takes 48,741 steps and builds 14,169 nodes on both, tictactoe
1,416,308 and 386,193, tc_ultra_minimal 409 and 142). `--fast` is master's
Fast (`bend/Fast.bend`, checks kept), its counts master's (simpleplus `3 4`:
2,699 applications, 171 gates, 110 unrolls). `--ic` is the port's net.
`.telc` stores the plain program after the layouts, which a plain run of
it evaluates. `--certificate` is master's report; `--ic --certificate`
adds the checks and erasures. The session guard no longer decides an
outcome: a line it refuses runs master's program (`Ss.Prog.full`), so
`ic-guard`'s empty line gives "got a line", as on master. The goldens
need port records only for `*.ic-meter`, `*.compile` (the artifact's
bytes) and `*.ic-certificate`.

### Merging master, 2026-11-05 (`1cfcb3de`)

`e8e03392` merges Sam's eight commits after `98de497c`, the merge keeping the
port's tree as before. What each became:

- `fc369673` (recursion aborts erased): a chain's base applies the base case
  with no test and no abort (`E.bottom`), a chain has one link per depth whose
  test a run reached (`E.count.of`, no `+ 1`), and the test records its depth
  whatever it decides (`E.step.body`). `KRecursion` and `L.recursion.origin` are
  gone; artifacts number the kinds as master does.
- `60b557a6`, `80fb09a6`, `8664c85c` (the check analysis): `bend/Plan.bend` is
  `analyzeChecks`, `checkVerdicts`, `inputPrologue`, `checkPlan`,
  `exactSuperStepM`, `mergeExact` and `eraseChecks`. Sizing's own fixes are in
  `Size.bend`: `gateSuper` (`gate.side`), `isSelectorTree`, `stuckSizingStepM`
  (`stuck.or`), `mergeShallow`'s stuck paths, and `refinementCheckStep`'s gate
  switches (`switch`, `bar.fill`), which the port had not carried until now.
  Master tells shared values by pointer; Bend cannot, so every analysis value
  carries a 64-bit digest of its structure (`Pl.H`), and equal digests are the
  same value.
- `60b557a6` and `1ac8cc74`'s meter: `Reference.bend` charges each check its
  steps, by origin, and `--meter` prints master's table.
- `aae88cfd` (UDTs out) and `9eb3eeb2` (a predicate on a pattern): `SHash`,
  `THash`, the hash pass, `RfHash`, `KValidator` and the UDT half of `Expand.bend`
  are gone. `E.check.of` and `S.abort.term` are master's new shapes; a check
  passes on anything but 0 and fails with `(1, value)`, reported as `check failed
  on V` (`Ss.abort.text`). Guards lower in `Desugar.bend` (`NGuard`), and
  `Expand.bend` has `DuplicatePatternVariable` and `GuardUsesOwnBinder`.
- `Sem.checked` follows the new polarity; `PROOF.bend` needed its `checked_*`
  lemmas swapped between the `WZero` and `WPair` arms and nothing else. All six
  laws still check. `LAWS.bend`'s header comment follows it too, since `c063208a`:
  a check whose test gives 0 is a mark.

**The guard is gone.** Master's prologue does what the session guard did, found
by analysis where the guard read `main`'s first `let`: `Fr.Program`,
`Fr.guard.of`, `boundary`, `Ss.Full`, and sizing's `validating`, `reaching`,
`opening` and `exact` went with it. `Sz.Sized` holds `plain` (master's main) and
`prologue`; `expr`, what the net runs, is `plain` with every chain's bottom
erased where the erasure checker proves it, the checker running main's witness
over the inputs the prologue passes. Its erasable checks are those the plan
erased. A line the prologue refuses ends as master's does, so `port/*.ic-abort`
is gone. `Sz.Want` says how far a compile goes: a plain `--certificate` reads the
counts alone, as master's laziness has it.

**The IC half of `1ac8cc74`** (closed data as one constant agent, 2026-11-05):
`KConst`/`NT_CONST` (kind 6), `ROpen`/`NT_OPEN`, and the pass `consts` in
`IC.bend`, on the bodies once they are hashed and keyed. Where master holds the
expression in the agent, the port holds its word in the template store: two
words per pair, each part 0 or another pair's word, equal data sharing its words.
A run's input stays pairs, since the store is made once (master's is a constant
too). `describe` prints a constant as its data, so stuck messages read as they did
for pairs (master would show `ICConst ...`). Only the counts change: tictactoe `1 4
2 5 3` 4,895,725 → 2,293,968 interactions (0.42 → 0.33 s from a `.telc`),
simpleplus `3 4` 35,173 → 16,042, `tests/ic.bend`'s `ic-constants` being master's
constant tests, and `tests/native.bend`'s terms run the new rule both ways.

**Cost:** the check analysis is budgeted at 100M steps, and tic-tac-toe spends
all of them on master as well, so main keeps every check. In the port that is
about 80 s (the whole compile about 110 s; master's whole `--meter` run is 57 s).
`bend/dev/plantime.bend` times it. `.telc` avoids it.

**The REPL and the language server** now make master's static check
(`Ss.static.check`, `runStaticChecks`): `abort "boom"` answers `StaticCheckError
"user abort: boom (from abort at 1:1)"`, and `:d` and `:p` say `some sort of
error?`. The port had not carried this; the new refinement tests showed it.

**perr:** `bend/dev/perr/cases/*.master` are re-recorded from `1cfcb3de`'s grammar
(no `#` in what is expected), built as that directory's DESIGN.md says.

**Corpus:** `rat`, `ratarith`, `arith` and `natudt` used the Prelude's `Rational`
and UDTs, so they now use `bend/dev/corpus/Ratio.tel` and a tagged natural behind
a predicate, and their `hs-*` records are new.

**A finding to keep:** `bend/dev/corpus/ratarith.tel` (Rational arithmetic)
dies of fuel under both haskell-final `--ic` and the port:
`IC runtime: ICFuelExhausted 10000000`, at 10,000,000 interactions. P4 is
expected to change that (section 4).

### Merging master, 2026-11-12 (`6e67d618`, then `e86fbbfb`)

One merge commit brings Sam's eight commits after `1cfcb3de`, and `e86fbbfb`
(11-11), into `bend`. The work started on 11-09 as `ef762411` on the branch
`bend-m6e` (worktree `~/src/telomare-m6e`, moved out of `/tmp` on 11-12); the
user asked for as few commits as possible. What each of Sam's commits became:

- `bd05da18` (Prelude improvements, a sizing fix inside refinements) and
  `60b01d9d` (refinement tests in Prelude and tictactoe): the port reads master's
  `Prelude.tel` and `tictactoe.tel` as they are. The byte arithmetic now checks
  its values (`succByte`'s `Num 255`, `numDec`'s `NonZero`), so `minusByte 0 1`
  aborts (`check failed on 0 (from refinement check at Prelude:69:11)`), and
  tictactoe checks its own input (`NumInput`, `QuitInput`). `tests/ic.bend`'s
  `arithmetic` dropped `minusByte 0 1` (the user's call, 11-10; the question is
  Sam's, in PR #161), and the corpus's `arith.tel` and `natarith.tel` use the new
  names (`plusByte`, `minusByte`, `timesByte`, `modByte`, `powByte`).
- `b1975496` (EAL specializes small bodies first): `EALm.bend`, by reach
  (`reachSize`), the limit doubling while nothing is small enough.
- `223110d6` (recursions unfold inside refinement checks during limit
  extraction) and `71e95ffb` (flow-sensitive sizing: a refinement bounds what its
  checked value flows into): `Size.bend`'s run and a check's function are one
  machine with a mode; a check narrows its value (`narrowChecked`, `E.XBounded`,
  `checkRestrictions`, `boundedInput`). `PROOF.bend` gained the `XBounded` cases;
  all laws still check.
- `75e19f61` (non-exhaustive case memory blowup in sizing): an aborted value
  needs no count and selects nothing worth sizing (`mergeShallow`).
- `dc324371` (case without the Prelude, literals matched exactly): `Desugar.bend`
  binds the case helpers itself (`__case_intEqual`, `__case_stringEqual`,
  `walk.literal`); the old aliases are gone.
- `6e67d618` (deep data decisions as unknown choices): `Plan.bend`'s
  `dataDecisionDepth` and `deepDecision`.
- `e86fbbfb`: its Prelude `quicksort` is taken; its CI change is to master's
  workflow, which `bend` doesn't use.

**The counts moved, because of the Prelude.** The checks sizing can't discharge
run on the net, and the Prelude's `Num` check (Prelude:28:16, up to 256 steps)
runs at every `succByte`:
- simpleplus `3 4`: 16,042 → 1,769,485 interactions. On `1cfcb3de`'s Prelude
  and simpleplus the merged port spends 16,019, so the port itself didn't get
  worse. Master's own `--ic` spends 3,371,532.
- tictactoe `1 4 2 5 3`: 2,293,968 → 7,534,180 (master's: 8,972,237). The
  transcript is master's.
- `--fast` simpleplus: site 0 (the Num check) unrolls 14,848 times, where the old
  site 0 had 10, and there is a fifth site (`#4`).
- `tests/ic.bend`'s case programs got cheaper, most likely from `dc324371`'s
  lowering: 1,024 → 381, 78 → 65, 36,271 → 33,860, 552 → 550.
- `telc-nodes` simpleplus 20,884 → 46,961 (`Tc.nodes(plain)`, master's program
  with every check; not traced further).
- simpleplus compiles much more slowly: `--ic --compile` took 187 s at 821 MB
  (the machine was busy), where a whole run on `1cfcb3de`'s Prelude took 9.6 s.
  The run from the `.telc` takes 0.07 s, so the time is all compile (sizing and
  the check analysis), not the net.

So erasing the Prelude's checks where sizing proves them is now the cheapest
place to cut interactions (the user's order, 11-12: the interaction gap next,
then EAL memory, then x86-64, many cores and the GPU).

**Goldens.** `tictactoe.ic-abort` is now `tictactoe.ic-reject` (the user's call,
11-12), with input `10` then `q`. Sam's tictactoe answers `10` with "please
enter a number 1-9" and asks again, so with `10` alone master reached the end of
the input and crashed (`hGetLine: end of file`, status 1); `q` ends the game.
`expected/` is re-recorded from master `e86fbbfb` (nix's `telomare` for that
commit, from telomare.cachix.org), and `port/` from the merged port, where its
counts are its own.

The tree that came out of this, on delfos, is the gate's under "Merging master,
2026-11-17" below.

Unchanged: Bend stays at `0ba4e5e` (2.0.40 breaks the port; wait for 2.0.41).

### Merging master, 2026-11-17 (`281c00cb`)

The merge of `e86fbbfb` above was never concluded: `ef762411` merged
`6e67d618`, and two WIP commits (`6b9c9b8`, `cc54c67`, "fold into the merge
commit") carried the rest from olimpo to delfos. This merge brings
telomare/master `281c00cb` (PRs #162, #163, #164) in, on delfos, in
`~/src/telomare-m6e` (branch `bend-m6e-wip`). What each commit became:

- `e86fbbfb` (Sam's CI fix and Prelude `quicksort`): the Prelude was already
  taken by hand in the WIP; the workflow is master's, which `bend` doesn't use.
- `8b9fb5ac` (Prelude tests fail on evaluation errors they don't expect):
  `tests/ic.bend` gained `ic-prelude-errors`: `minusByte 0 1` and `dDiv 1 0`
  must abort with `check failed on 0 (from refinement check at Prelude:...)`,
  as master's `assertErrorWith` cases do.
- `b1affbd1` (Keep EAL certification of fact `--ic` within memory): the
  variable budget. EALm.bend's state `S` holds `bud` (master's `esBudget`);
  `fresh` and a template's instance (`tm.inst`) fail with `GaveUp` (master's
  `EALSolverGaveUp`, same text) past it; `budget.default()` is 2^23;
  `gu.*` is master's `gaveUpBeneath` (a main refused because a body gave up is
  refused with the give-up); `certify.within`, `faithful.lr.within`,
  `certified.program`, `lr.full`, `lr.of` and Session's `plan.from` take the
  budget. Main.bend parses `--eal-budget N` (positive, else master's
  "the budget must be positive"), shows it in the usage, compiles under it,
  and a `.telc` run with a different `--eal-budget` prints master's note.
  Telc.bend's artifact is version 11 (was 10) with the budget (`vars: U32`)
  in its head, so every `*compile` golden's `.telc` grew 8 bytes. Master's
  `sameClass` is how the port already decides a change (`constrain.k`
  compares only the constructor and the level, never a blame); master's
  `cycleStep` index is not ported (the port's blames are values, `Why`,
  2026-11-03; whether its cycle blames hold equations alive is unmeasured). `tests/ic.bend` gained
  `ic-eal-budget` (tc under 10 and simpleplus under 1000 give up, saying
  `--eal-budget`; simpleplus under the default certifies).
- `24d76371` (one dev shell): `nix/tools.nix`'s array loop is taken;
  `nix/devshell.nix`, the workflow and the README stay the port's.
- The Haskell files master changed and `bend` deleted (`app/Main.hs`,
  `EAL.hs`, `Fast.hs`, `Driver.hs`, `Artifact.hs`, 4 test files) stay deleted.

**Gate, 2026-11-17** (`bend/dev/gate.sh all`, `GATE=~/telc/gate`, inside
`nix develop`, systemd-run MemoryMax 10G on delfos; binaries built from this
tree): the generated `ic.c` is the same; the tests all pass (lexical 8,
front 13, size 11, sem 3, eal 14, ealm 33, ic 20, fast 5, telc 7, native 3,
rules 3, netsem 6 groups); lsp 3/3; perr 960 cases, 0 failures; proofs: open
none, `--verdict`, NetProof and NetModel `--verdict` all print ALL PROOFS
CHECK. It printed GATE FAILED only for records the merge makes stale:
- goldens 57/63: the six `*compile` cases' `port/` records (tc, simpleplus,
  tictactoe; `.compile` and `.ic-compile`), whose `.telc` is 8 bytes longer
  (version 11). Re-recorded with `record-port` in a copy
  (`~/telc/rerecord`), only the sha256 and size lines change.
- corpus: meters 16 and certificates 16 the same; `fact` differs because its
  oracle record `fact.hs-ic` is master's heap exhaustion from before
  `b1affbd1`. Master `281c00cb` now refuses it ("does not certify: code vs
  data", 138 s), and the port prints the same refusal byte for byte
  (`~/telc/corpus-master/fact.hs-ic`, the queue's corpus record from
  `~/telc/master-281c00c`); `fact.port-ic-meter` needs the same re-record. The
  other 32 corpus records are what master `281c00cb` prints.
- `expected/`'s nine `*compile` and `*draw-net` cases were re-recorded from
  master `281c00cb` (the sources hash, master's version-9 `.telc`, and
  `--eal-budget N` in the usage). Before: `~/telc/expected-before`, the same
  as `HEAD`'s.
The user OK'd these records (2026-11-17); they are in the commit after the
merge, "Re-record the goldens and the fact corpus record for 281c00cb".

### The session's inputs: the interaction gap, first step (2026-11-17/18)

The interaction gap (the user's order, step 3) is almost all the Prelude's
checks the net runs: simpleplus's 1,769,485 interactions are its `succByte`
check (`Num 255`, Prelude:51:28), left to run time by the check analysis and
run at every call. Two experiments (2026-11-17, scratch builds): the erasure
checker's budget raised from 2^28 to 2^32 steps still ran out on simpleplus;
and watching the checks left to run time too, it found an input that reaches
one, a character whose number has a pair where a number has 0 (`(0 (_ _))`
inside the digit), which no session gives. **The user's decision
(2026-11-17): let the erasure checker assume inputs are well-formed**, then
re-measure.

What the code does now:
- `Check.bend`: a `Form` says what data a position may hold (`FAny`;
  `FInput`, 0 or a line and any state; `FText`, a list of characters;
  `FNum`, a unary number, 0 or `(n, 0)`), and `form.ok` says whether data
  has it. `split` and `explore` carry the root's form: a number's position
  splits into 0 or `(pL, 0)`, never `(pL, pR)`. `check` is as before (`FAny`,
  every input); `check.session` starts from `FInput`.
- `Size.bend`: the compiler runs `check.session`, first watching every check
  main makes (the ones left to run time too) and every chain's bottom; where
  that is proven, the net's program makes none of main's checks
  (`erasure.left`). Where it is not, it runs again on the sites it watched
  before (the analysis's erasures and the bottoms), on the session's inputs.
  `Erasure`'s `Checked` keeps the first run's verdict (`first`).
- The checker's budget (`check.work`) is 2^30 steps (was 2^28): simpleplus
  needs 481,067,842 to be proven.
- `Certificate.bend`: the erasure lines say "no input a session gives it" and,
  third, that the net's program makes none of main's checks, or why the
  checks left to run time stay (over-budget-recursion's: the checker found
  input `((34 _) _)` reaching its check, so it rightly stays).

**What the proofs now assume** (LAWS.bend, PROOF.bend). The laws before stay
as they were and are still proven: `certificate_opening` and
`certificate_guarded` are about `Ck.check` on every data input. Two new laws,
`certificate_session_opening` and `certificate_session`, are the same
statements for `Ck.check.session`, the second with one more hypothesis,
`Ck.form.ok(Ck.FInput{}, input) == True`: the input is 0, or a pair of a
line and any state, the line a list (0, or a pair of a character and a
line), each character a unary number (0, or `(n, 0)` for n + 1). That is
what `Session.bend` gives main: `Co.DPair{Co.of.string(line), state}`,
`Co.of.string` making each code point `Co.int` (nested `(n, 0)` pairs, no
upper bound: code points, not bytes). The compiler's erasures now rest on
these two laws: nothing is claimed for an input not of that form (one built
by hand and given to main some other way). PROOF.bend proves them with the
same tree as before (`tree`, now over a form: `goodi` holds of `fits(i, d,
f)`, which is `refines` plus every hole's data of its form, `fits_refines`;
`split_cover` keeps every input of the form under one of a split's sides).
The two new laws need the user's approval (SIZING-PROOF.md's D1 rule:
LAWS.bend is the user's).

**Counts** (delfos, 2026-11-18; before: 414daa8's build, after: this change;
`--ic --meter`):
- tc_ultra_minimal: 118 → 118 (proven before too; it has no check left to
  run time).
- simpleplus `3 4`: 1,769,485 → 17,925, "3 plus 4 is 7" both. Its checker
  proves every check (481,067,842 steps), so the net makes none of main's.
- tictactoe `1 4 2 5 3`: 7,534,180 → 7,534,180. Both of its checker runs
  (every check, then the bottoms alone) run out of the 2^30 budget.

**Worse:** compiles where the checker runs out take longer, as it now runs
twice with a budget four times as large: tictactoe `--ic --certificate`
54 s → 101 s, its `--ic --meter` 233 s → 285 s (peak RSS the same, 8.8 GB).
simpleplus's `--ic --certificate` is about the same (178 s → 186 s: the
proof costs about what the old run-out did).

Tests that pinned the old behaviour, updated in this change: `tests/ic.bend`'s
`ic-meter-simpleplus` (1,769,485 → 17,925), `tests/size.bend`'s `size-erased`
(simpleplus's net program now holds no abort: "Abort" → "none"), and
`tests/eal.bend`'s `eal-layouts-simpleplus` (the layouts' digest of the sized
program, which has no checks now: `df61eecc…` → `138b458f…`). Seven `port/`
goldens re-recorded (`record-port`, binaries from this tree): the erasure lines
of `tc_ultra_minimal`, `simpleplus`, `tictactoe` and `over-budget-recursion`
`.ic-certificate`, `simpleplus.ic-meter` (17,925), and `simpleplus`'s
`.compile`/`.ic-compile` (the `.telc` is 252,195 bytes, was 260,738).

**Gate, 2026-11-18** (`bend/dev/gate.sh all`, `GATE=~/telc/gate5` on delfos,
inside `nix develop`, this tree): the generated `ic.c` is the same; the tests
all pass (lexical 8, front 13, size 11, sem 3, eal 14, ealm 33, ic 20, fast 5,
telc 7, native 3, rules 3, netsem 6 groups); goldens 63 passed, 0 failed; lsp
3/3; perr 960 cases, 0 failures; corpus meters 17 and certificates 16 the same
(no corpus program's count moved); proofs: open none, and `bend PROOF.bend
--verdict` (BendTT's kernel, every law in LAWS.bend, the two new ones
included), NetProof and NetModel `--verdict` print ALL PROOFS CHECK. GATE OK.

Memory: the port's `tictactoe --ic` peaked near 7.7 GB resident (master's
`--compile` of it: 4.9 GB). Two such runs at once (a parallel goldens copy
under a 5 GB cap) ran delfos out of memory and timed out, so one heavy run
at a time on this 15 GB machine. That is the EAL memory step.

### A `.telc` carries the IC's verdict (2026-11-18, on olimpo)

The user's order after the gap step (2026-11-18): fix the `.telc` bug, then
N3, N4 and N5 (P8), worked on olimpo again ("work here in olimpo"); delfos's
`~/telc` (scripts, logs, the HVM4 comparison in `~/telc/cmp`) was copied to
olimpo's `~/telc`, and `7eb0a53` fetched from delfos.

**The bug.** A program the IC runtime refuses (no EAL certificate after
sizing) was refused by `--ic` from its source, but `--compile` wrote its
`.telc` with no layouts and no word of the refusal, and `X.telc --ic` ran it.
Master stores the verdict (`artifactVerdict`, `Either String EALResult`) and
`runArtifact` dies with the refusal (`withICPlan`). Found by the HVM4
comparison on natfib10 (`~/telc/cmp/RESULTS.md`).

**The fix.** Telc.bend's artifact is version 12: after the EAL variable
budget, the verdict, with master's tags (0 and the refusal as the IC runtime
words it, or 1; master then writes its EAL result, the port nothing).
`Telc.refusal` and `Head.refusal` are `Maybe<String>`; `Tc.of` takes it, and
Main's `telc.of` takes the compile's plan (`Ss.plan.from`) and keeps both its
layouts (`Ss.layouts.of`) and its refusal (`Ss.refusal.of`, new). A `.telc`
run with `--ic` reads the head and, refused, dies with the stored text,
status 1, before reading the net's programs (`telc.net`, `telc.admitted`); a
plain run and `--certificate` are as before. Every `*compile` golden's
`.telc` grows one byte.

Tests: `tests/telc.bend` gained `telc-refusal` (the refused program's
artifact holds a refusal starting "the IC runtime requires an EAL
certificate", the head a run loads holds the same, it round-trips; simpleplus
holds none); `telc-prologue` checks version 12. The program is
`test/programs/eal-refused.tel`: one recursion whose step calls itself twice
(`(recur (left n), recur (left (left n)))`, no Prelude), which sizes and runs
in milliseconds and which master 281c00c refuses on the net too. Its goldens
`eal-refused.{run,ic,compile,telc-ic,telc-run}`: `expected/` recorded from
master 281c00c (`/nix/store/14am8lp2…-telomare-0.1.0.0`, from
telomare.cachix.org), `port/eal-refused.compile` the port's (its `.telc`
is version 12, master's 9). The six `*compile` `port/` records were
re-recorded (`record-port`): only their `.telc`'s sha256 and size change, one
byte longer each.

**Gate, 2026-11-18** (`bend/dev/gate.sh`, on olimpo inside `nix develop`, this
tree, in two runs side by side: `build tests` with `GATE=~/telc/olimpo/gateA`,
`build goldens lsp perr corpus proofs` with `GATE=~/telc/olimpo/gateB`): the
generated `ic.c` is the same; the tests all pass (lexical 8, front 13, size 11,
sem 3, eal 14, ealm 33, ic 20, fast 5, telc 8, native 3, rules 3, netsem 6
groups); goldens 68 passed, 0 failed; lsp 3/3; perr 960 cases, 0 failures;
corpus meters 17 and certificates 16 the same; proofs: open none, `--verdict`,
NetProof and NetModel `--verdict` all print ALL PROOFS CHECK. GATE OK, both.

### Merging master, 2026-11-19 (`98c963c2`)

The user (2026-11-19): "There are new commits in master, bring them into the
bend branch", all on delfos. The worktree is `~/src/telomare-bend` (branch
`bend`, from olimpo's `bend` at `1624a3c7`); `~/src/telomare` stays on
`sizing-proof`. Master `98c963c2`'s binaries are `~/telc/master-98c963c`
(`/nix/store/a1qpvjbb…-telomare-0.1.0.0`, from telomare.cachix.org). Four
commits came in; what each became:

- `515e0235`, `6ad57ff7` (the Church-numeral arithmetic, `plus`, `times`,
  `pow`, `minus`, `factorial` and `dFactorial`, out of the Prelude into
  `test/programs/ChurchArith.tel`, which simpleplus imports): the Prelude and
  the test programs are master's. Every test that compiles simpleplus loads
  ChurchArith too (`plus.srcs` in
  `tests/{fast,front,ic,native,rules,sem,size,telc}.bend`), and the inline
  programs of `tests/eal.bend` and `tests/ealm.bend` import both on one line,
  as master's `auxImports` does. `test/golden/run.sh` copies the modules
  beside a program into its scratch directory, `test/lsp/run.sh` copies
  ChurchArith.tel, and the corpus's `fact.tel` imports it (through a symlink
  beside it, as `Prelude.tel` is).
- `c2976638` (check state invariants for main functions): `Plan.bend`'s
  `reachable` is master's `reachableFailures` (`step.program`, `hypothesis`,
  `seen`): where main keeps a check, two more runs of the check analysis
  (main on 0, and two iterations over any input and an earlier state) keep in
  the plan only the checks that may fail on a call the loop can make.
  `tests/size.bend`'s `size-state-invariant` holds master's four programs to
  master's SizingTests answers. The step program's two closures are -14 and
  -15, numbers a compiled program gives `--fast` steps; only the analysis
  runs that program. Not ported: master's ConformanceTests entry for
  `state-invariant-halt` (the port has no conformance suite).
- `98c963c2` (the name binder): `bend/Bind.bend` is `Telomare.Bind`, one
  function (`go`) over a task, since Bend has no mutual recursion. It replaces
  `Resolve.bend`'s import flattening and qualifying (Resolve keeps the errors,
  three of them new, and `prune`). `Front.bend` binds with it; `Expand.bend`
  binds an annotated parameter by application (`bind.as`); `Main.bend` prints
  the binder's warnings on stderr before compiling (`warnings`, master's
  `reportWarnings`; none for a `.telc`). An import's location is master's
  span now (`Parse.bend`'s `import.parse`), since a warning can sit on it.
  The language server shows the warnings as warnings (severity 2, source
  "binder", over the name, or the import's span: `warn.range`), places the
  new errors at their locations, drops its own undefined-variable check
  (`refs` lost its `look` flag), and binds `telomare.partialEval`'s
  expression in a module `<repl>` that imports nothing (definitions still
  import the Prelude qualified). The REPL keeps its own bindings, as master's
  `app/Repl.hs` does. `tests/bind.bend` (7 groups) is master's
  NameBinderTests T2-T22, with master's answers (displays, errors, warnings).
  `~/telc/nbcmp.sh` runs 31 programs (`~/telc/nbcases.sh`: T2-T22 and five
  more) through master and the port and compares stdout, stderr and status:
  31 the same. `tests/front.bend`'s `expand-errors` checks the annotated
  parameter's application; its `testchar-error` is now the requirement's
  chain.

**Records from master `98c963c2`**, as the merges before took them:
- `test/golden/expected/`: 18 cases (`record`, `GOLDEN_TIMEOUT=2400`): the
  Prelude's line numbers, simpleplus's one line down (its second import),
  testchar's error (an unsupplied requirement, with its chain), the sources'
  hash and size in every `*compile` (simpleplus 46,961 -> 46,924 nodes), and
  master's simpleplus `--ic --meter`, 3,371,532 -> 3,371,526.
- `test/lsp/`: simpleplus.tel gained a line, so the sessions' requests on it
  before it is changed point one line down (`~/telc/shiftlines.pl`); `basics`
  gained four document changes (a shadowing and unused `let` entry, an
  unsupplied requirement, a later import shadowing an earlier one, and the
  same through one qualifier; `test/lsp/files/Shadow{A,B}.tel`). `expected/`
  re-recorded. Master no longer sends the bare "missing definition"
  diagnostic beside the resolver's.
- corpus (`~/telc/corpus98.sh`, into `~/telc/corpus-master98`): `fact.hs-ic`
  (master's refusal names `Code#211348`, was 211380) and eight
  `hs-certificate`s: the Prelude's line numbers, `fact` through ChurchArith,
  natudt's `__lambda_pattern_1` row gone (an annotated parameter is no let
  binding now), and arith's, rat's and ratarith's sites numbered without gaps
  (Ratio imports the Prelude, which is now bound once, not twice).

**The port's own records**, re-recorded only where the merge moved them,
each change one of master's (`record-port`; the corpus with `CORPUS_RECORD=1`,
whose diff is these ten files and no other):
- `port/` goldens: `simpleplus.ic-meter` (17,925 -> 17,919),
  `simpleplus.ic-certificate` and `tictactoe.ic-certificate` (the line
  numbers master's moved, and simpleplus's erasure checker in 481,060,671
  steps, was 481,067,842), and the four `*compile` (the sources' hash and
  nodes master's report, the `.telc` 251,966 and 566,183 bytes). Their report
  parts are master's new ones line for line, as before.
- corpus: the eight `port-certificate`s master's changed, `fact.port-ic-meter`
  (the port's refusal is master's, `Code#211348` too) and `rat.port-ic-meter`
  (34,904 -> 33,973 interactions).

**Counts, and where they moved** (`~/telc/exp98.sh`, `~/telc/ratexp.sh`,
`--ic --meter`, the port before the merge being `~/telc/gate5`'s):
- simpleplus `3 4`: 17,925 -> 17,919. The merged port spends 17,925 on
  1624a3c's Prelude and simpleplus, and gives the old `port/` record of
  `--ic --certificate` byte for byte there (481,067,842 steps), so both moves
  come from master's sources, as master's six interactions do. (The port
  before the merge spends 18,618 on the new sources, likely binding the
  Prelude twice through ChurchArith; not traced.)
- rat: 34,904 -> 33,973. The port before the merge spends 34,904 on both
  Preludes, the merged port 33,973 on both, so the change is the binder's, not
  the sources'. Most likely the diamond: rat and Ratio both import the
  Prelude, which the flattening bound twice and the binder binds once (master's
  rat certificate lost the same gaps in its site numbers); not traced further.
  rat's display is master's.
- `tests/eal.bend`'s pinned digests: `eal-lift-udt` 2336be04… -> be35796e…,
  `eal-layouts-simpleplus` 138b458f… -> bca5b4e5…; the merged port gives the
  old digests on 1624a3c's sources (`~/telc/digest/eal-dbg`).
- tc_ultra_minimal 118 and tictactoe `1 4 2 5 3` 7,534,180: unchanged.

**Worse: compile time.** simpleplus's `--ic --meter` took 767-781 s with the
merged port against 268-274 s before (`~/telc/exp98.log`, delfos busy with the
gate both times): its main keeps a check, so the plan runs the check analysis
three more times (`reachable`, two runs, one over two iterations of main).
Master pays less for the same step: 56 s (281c00c) -> 89 s (98c963c2) on its
own sources (`~/telc/mtime98.log`). The gate's tests that compile simpleplus
(telc, ic, sem, the goldens) take about three times as long. tictactoe's
analysis runs out of budget, so it never gets there. Making `reachable`
cheaper (or the analysis itself) is open.

`bend/dev/plantime simpleplus` (it takes the module now, and times the
loop's two runs too; delfos, 2026-11-19, beside the gate): main's analysis
1,806,286 steps in 227 s, main on 0 122,074 in 0.4 s, the step program
3,612,571 in 478 s. That is about 130 µs a step, where the budget is 100 M
steps. perf (`cycles:u`, `~/telc/planprof.top`) puts 45% of the run in the
runtime's `span_fade`, 40% in `term_drop` and 12% in `spin_33`, and under 1%
in Plan.bend's own code: the analysis spends its time freeing values it
copied, not stepping. Where (which copies) is not traced yet; that is the
lead for making the plan, and so every compile whose main keeps a check,
cheaper.

**The `.telc` fix, checked again** (`~/telc/telcfix.sh`, `~/telc/telcfix.log`):
natfib10, the HVM4 comparison's program, which `--ic` refuses from its
source: the merged port's `--compile` writes its `.telc`, the `.telc` run with
`--ic` refuses it with master `98c963c2`'s text and status, byte for byte, and
the plain `.telc` run prints master's `1`.

**Gate, 2026-11-19/20** (`bend/dev/gate.sh all` at `113832c`, `GATE=~/telc/gate98c`
on delfos, inside `nix develop`, under systemd's `MemoryMax=11G`; 6 h 31 min):
the generated `ic.c` is the same; the tests all pass (lexical 8, front 13,
bind 7, size 12, sem 3, eal 14, ealm 33, ic 20, fast 5, telc 8, native 3,
rules 3, netsem 6 groups); goldens 68 passed, 0 failed; lsp 3/3; perr 960
cases, 0 failures; corpus meters 17 and certificates 16 the same; proofs: open
none, and `bend PROOF.bend --verdict`, NetProof and NetModel `--verdict` print
ALL PROOFS CHECK. GATE OK. `nix flake check` was not run.

### Merging master, 2026-12-01 (`4e970407`)

The user (2026-12-01, on olimpo; delfos is off the network): "Merge upstream
4e970407 into bend, then settle and push N4". One commit came in, Sam's
"support refinement checking inline in expressions": `parseAnnotatedExpr`,
an alternative of `parseSingleExpr` between the variable and the plain
parentheses, `( e : T )` parsed as `CheckF RefinementAbort T e` over the
parentheses' span, and three RefinementTests. Master `4e970407`'s binaries
are `/tmp/telc/master-4e97040` (`/nix/store/8sbm9ysay84x…-telomare-0.1.0.0`,
from telomare.cachix.org). What it became:

- `Parse.bend`: after a parenthesized expression a `:` starts the type
  expression (`FAnn`), and the `)` closes an `S.SCheck{loc, L.KRefine{}, T,
  e}` whose Loc runs from the `(` to where the space after the `)` stops
  (`ann.close`, as `app.done` spans an application). Expand, Bind and the
  rest already took an `SCheck` in a parsed term.
- `Mega.bend`: the rule `RfAnnot` (36), tried before the plain parentheses,
  so the parse errors expect `':'` after a parenthesized expression, as
  master's do.
- Tests: `tests/front.bend` (three accepted, two rejected, and the check's
  shape in `parse-spans`); three golden cases `repl.inline-refinement*`,
  master's three RefinementTests through `telomare-repl --expr`, recorded from
  master (`2`, the static check's error, `0`); perr: a parse oracle built
  from master `4e970407` (`/tmp/telc/m4e97`, `ParseOracle.hs` as section 10
  of `bend/dev/perr/DESIGN.md` says) re-recorded the seven `.master` files
  whose answers moved (every `expecting ')' or ','` gains `':'`), and
  `ann.{expr,repl,module}` are 70 new cases (accepted, refused, and
  megaparsec's quirks: `x = (f\n  x : 2)` fails in a module as `x = (f\n
  x)` does, the `x` left of lineFold's column, while the expression
  `(f\n  x : 2)` parses). perr: 1030
  cases, 0 failures. Programs that parsed before parse the same, so no other
  record moves.

## 4. The plan: P1–P7

**Asked on 2026-10-01:**
- "Plan and start a new HANDOFF.md for resolving" four DESIGN §11 items:
  - certified ≠ executed term (§3, §11.4);
  - abort as a core form (§10, §11.6, C5);
  - strict vs lazy `if` (§11.3);
  - `trace` (§11.7).
- "and a plan to implement" `--fast`, `.telc`, and the two perf leads
  (EAL's final-state drop, and the IC's stack being a cons list).

**The user's decisions (2026-10-01, by question):**
- `if`: keep one conditional, the strict gate-switch shape the analyses
  already read, and **make the IC run only the chosen branch**.
- `trace`: **remove it.**
- `.telc`: **haskell-final's version 4 format.** The port writes no IC
  space certificate, stores its EAL layouts, and can read haskell-final's
  artifacts by skipping their IC certificate.
- `--fast`: on the IC. This was not asked as a question: C4 ("one
  runtime") and an IC-only port leave no other choice.

**Status (2026-10-06):**
- P1 is done: `74c4cc5` (P1a) and `f0fb389` (P1b). Results are under P1.
- P2 is done: `c28a8c8`.
- P3 is done: `d4e6b47`. `run` certified everywhere, so no stop.
- P4 is done: `2359df8`, with capture trimming (see P4).
- P4b was measured and **skipped** (the user's decision, 2026-10-06):
  it changes certificates (data under P4b). Sizing keeps `Expr.ite`.
- P5 is done: `3fd770f` (`--fast` on the IC; see P5 for the design).
- P6 is done: `db9c827` (`.telc` v4; see P6).
- P7.1 is done: `f44a2bc` (check numbers; aborts keep their site).
- P7.2 is done: `f86ff41` (see P7). It stopped as planned and the user
  decided (2026-10-06): the report lists **every check** with its verdict, and
  P7.3/P7.4 erase **only where sound**: in programs with no
  input-validating check.
- P7.3 and P7.4 are done: `7c49323` (see P7). `nix flake check` passed
  there, as it did on P6.
- P7.1–P7.4 were pushed (`16dbe49`, 2026-10-06).
- P7.5: the user chose (b), and of its forms "the session runs main's
  input refinements" (2026-10-06). Done; see P7. Not pushed.
- The user set the branches' roles (2026-10-08). bend-port is the Bend
  version that keeps up with master's behaviour. The proof that sizing's
  erasures are sound was done on branch `sizing-proof` and is merged here
  (2026-10-22, below).
- Found while planning that proof, and fixed: `822f0c5`. Sizing's
  left-branch superposition filter (`Size.filter.at`) was inverted against
  haskell-final's `filterLeft`.
  - In a left branch it kept only the left side of superpositions at
    unrelated positions, which drops a path some input takes.
  - It also kept both sides of the superpositions that branch decides.

  The `size-filter` test pins the seven cases. No golden or corpus output
  changed, and the full gate and `nix flake check` passed. Not pushed.

The order below runs from output-preserving work to work that changes
outputs. P5 needs P4. The user wants the work to stop only at these
decision points:
- P3 step 3 (run is rejected somewhere);
- P4b (a certificate count changes);
- P7.2 (the report's format);
- P7.5.

Every step:
- is gated on section 9's checks;
- is one commit or a few, without a co-author line;
- updates this file and the README's "Design" section;
- is pushed only when the user asks.

### P1. Performance, output-preserving

**Done (2026-10-05).** Both commits passed the gate (section 9) and
`nix flake check`.

- **`74c4cc5` P1a, option 2:** the stack lives in agent words 6–7, and
  `Ctl.sp` is its depth. `push` grows the agents when `sp` reaches `cap`.
  To make that possible, `grow` and `c.set.cap` moved up beside `copy`.
  - tictactoe test-game session (`phases`, median of 5 with 20 s
    cool-downs): base 2,646 ms; option 1 (a `Stk` type, one cell per pair)
    2,469 ms, −7%; option 2 1,901 ms, −28%. Option 3 was not tried.
  - Whole run: tictactoe test game 7.39 → 6.49 s; simpleplus 1.10 → 1.01 s.
- **`f0fb389` P1b, candidate 1:** the solver keeps blame references, words
  rather than `Blame`s:
  - `ref.own(n) = n*2` names the state's blame n;
  - `ref.eq(e, k) = e*16+k*2+1` names equation e's blame, derived for
    reason k (`why.summand/all/sum/lone`, rendered by `why.text`), with
    k = 0 for the blame as it stands;
  - `qb` is gone;
  - failures are `SvF` (`SfConflict`, `SfGaveUp`, `SfErr`), and
    `solve.done` resolves them through `blame.ref` against `bl` and the
    resolved equations `rs`.

  Results:
  - `ealtime tictactoe` (median of 5): certify main 808 → 673 ms,
    verdicts 1,040 → 874 ms; sized verdicts 813 → 629 ms.
  - Whole run: tictactoe 6.46 → 6.28 s; simpleplus 1.02 → 0.93 s.
- **Candidate 2 was measured and dropped.** It used a nullary `NoBlame`
  and `TpNone` for empty slots, and changed nothing measurable: the
  atomic decrements come from real blames (their shared `loc`/`why`)
  and from values read out of arrays, not from the none slots.
- **Candidate 3 was not tried.** Per the profile after P1b, freeing each
  body's `St` after its standalone verdict (`STANDALONE` → a spin →
  `term_drop`) is 10.7% of `ealtime tictactoe`, and main's `St` 3.1%. What
  is freed is the blames (their strings are built eagerly; `derived` and
  the contraction blames concatenate), the sites (each with a shared
  `Loc`), the tag lists and the equations. Reusing the arrays would not
  avoid freeing their contents, so the next lead is lazy blame text
  (store the parts, render on failure). Measure it first.
- **How the failure texts were checked:** the eal tests compare only
  failure kinds, and no real program fails inside the solver. So
  `bodyerrs` was built over the old and the new EAL, each with the same
  mutation, and the texts were compared over the three golden programs
  and the corpus (54 identical per round). The mutations:
  - `level.cap` = 1;
  - `prop.c1`, `prop.c2`, `prop.c4` forced to fire;
  - the solver's `level` capped at 0;
  - `holds.at` always failing.

  Together they drive every failure path of the solver.
- **The README's speed table** was re-measured after P1 (`0ccf9c3`;
  section 3 has the numbers).

The original analysis follows.

Re-baseline first: build the port and the oracle, then run
`bend/dev/bench.sh` plus `ealtime tictactoe` and `icmeter tictactoe 1 9 2 8 3`.

**P1a. The IC's pending-pair stack is a cons list.**

Now:
- `type Ctl` (IC.bend:49-51) is `Ctl{+stk: List<&2, U32>, +cold, +bump,
  +free, +label, +fuel, +err, +cap}`, inside `Net{mem: Array<U32>, tpl:
  Array<U32>, ctl: Ctl}` (54-55).
- `push` (1011-1016) is `Ctl{a <> b <> stk, …}`: two cons cells per push.
  It is reached through `push.if/kb/ka` and `connect.push` (1018-1036),
  which `connect` (1040-1042) calls.
- `pop` (1790-1795) takes `stk` out and leaves `Ctl{[], …}`, so the record
  stays unshared. `pop.list` (1774-1779) matches
  `Con{+a, Con{+b, rest}}`; `set.stk` (1764-1772) rebuilds the record.
  `pop.ka/kb/pa/pb/done` (821-842) check that the pair still faces each
  other and give `PPair` or `PStale` (`Popped`, 133-136).
- `reduce(fuel, st)` (1799-1816) is `reduce(f, pop(fire(net, a, b)))`. It is
  entered from `finish` (2590) and `run` (2603).
- The stack starts as `[]` in `reset.ctl` (2252-2254), `scratch` (2396) and
  `net.new` (2441).
- The header comment (16-17): LIFO, and "every rule consumes the pair it
  fires, so the count of interactions does not depend on the order".

Try in this order, keeping the fastest that leaves every count identical:
1. **One cell per pair:** `type Stk is Data: SNil{} | SPush{+a: U32,
   +b: U32, +rest: Stk}`. This halves the allocations, and `Ctl` stays 8
   words.
2. **The stack inside `mem`:** words 6 and 7 of every 8-word agent slot are
   unused. `init` writes words 0, 4 and 5, ports use 1–3, and nothing reads
   `*8+6` or `*8+7`. Keep stack entry k at `mem[k*8+6]` and `mem[k*8+7]`,
   and make `stk` a `U32` stack pointer.
   - Push must grow when the pointer reaches `cap`; `grow` (1080-1085)
     already copies `cap*8` words.
   - Index by stack position, never by agent. Stale entries plus agent
     reuse would overwrite links.
3. A separate `Array<U32>` on `Net`. This is least likely: it adds a word to
   every flattened call.

**Don't retry:**
- counters in an array (`33842008`: 20% slower);
- widening `Ctl` past 8 hot words (~20%).

Gate:
- counts identical: `ic-meter-*` groups in `bend/tests/ic.bend`,
  `*.ic-meter` goldens and the corpus meters;
- session time from `icmeter` or `time`. `phases` is stale (section 10):
  fix it first if you want per-phase times.

**P1b. EAL frees its final state slowly (about 13% of tictactoe's certification).**

How it was measured (2026-09-30): `ealtime` was rebuilt from its emitted C
with frame pointers and profiled with perf on tictactoe.
- `term_drop` was 18.36% of the time, 15.06% of it through `term_sink`.
- 6.73% was in `spin_229` inside `WL_FID____EAL_RUN_K790`: 6 sinks, one per
  array of the solver state `Sv{c, cb, q, qb, v, n}`.
- 6.68% was in `spin_378`: 9 sinks, one per field of `St`, dropped at the
  end of every per-body analysis.
- So freeing the analysis state is ~13% of tictactoe's certification. About
  half is at the end of the solver, half at the end of each per-body
  analysis.
- An IC profile shows the same pattern for the whole pipeline:
  `term_drop` 13.20%, `rfc_wrap` 5.17%, `span_fade` 3.11%.

**Why freeing is expensive** (Bend runtime, `bend2/comp.ts` in the flake
input):
- An `Array<U32>` is a BUF block, freed in one step (`term_drop`, ~4135).
- An array of boxed values is an ARR block. `term_drop` visits every one of
  its 2^c slots (4142-4185).
- A slot holding a shared (`+`) value costs an atomic refcount decrement
  (4122-4131).
- Nullary constructors and numbers are cheap (`term_triv`, 4041).

**The state** (types at EAL.bend 171-178 and 293-295):
- Cheap: `m`, `ps`, `X.sv`, `X.ct` are `Array<U32>`. `m` is 8 words per
  variable; tictactoe's certify pass has 889,086 variables.
- Boxed:
  - `tg: Array<List<TE>>`: one slot per variable, grown in `grow.m`
    (812-816). Empty slots are `[]`, which is cheap.
  - `X.sites: Array<Site>`: unused slots hold the shared `site.none()`
    (406), so each costs a refcount decrement.
  - `X.bl: Array<Blame>`: unused slots hold the shared `blame.none()` =
    `Blame{Unknown, ""}` (403).
  - `X.tp: Array<Tp>`: the template lists.
  - `X.eqs: List<SumEq>`: each entry has a `lhs` list and a fresh
    `Blame{loc, what}` from `sum.eq`.
- In the solver: `Sv.c`, `q`, `v`, `n` are cheap `U32` arrays. `Sv.cb` (one
  slot per variable root) and `Sv.qb` (one per equation) are
  `Array<Blame>`, filled by `fill.root`/`fill` through `blame.get`
  (~3950-3970).

**Where the state is dropped:**
- The solver: `run` (3871) returns `sv.err(…)` (3460-3465), which matches
  `Sv{c, cb, q, qb, v, n, ch}` and erases all six arrays. It is called from
  `solve.sv` (3982); the tables are built in `solve.size` (3988-3995).
- Per body:
  - `failure.of` (4395) and `st.err` (4373) keep only the error;
    `standalone` (4400) uses them.
  - `verdicts` (4433) runs one `st.new` + `analyze` per body, as a parallel
    fork-join. tictactoe has 3,054 bodies.
  - `main.done` (4444), `lay.done` (4504) and `lay.sg` (4516) drop the
    whole program's `St`.

tictactoe figures on the old machine (`ealtime`):
- certify pass: 889,086 variables, 10,053 sites, 119,517 pairs, 145,051
  blames; main 848 ms, verdicts 972 ms;
- the sized pass, used for layouts, gives up at the 2,000,000-variable
  budget.

Candidates, in order:
1. Keep blame **numbers** (`U32`) in the solver instead of `Blame` values.
   A variable's class already stores its blame number at word `r*8+19` of
   `m`. `SvErr` would carry numbers and resolve them through `bl` after
   `run`. Then all of `Sv` is `U32` arrays, which are cheap to free.
2. Mark unused slots with a nullary constructor (cheap) instead of the
   shared `site.none()` and `blame.none()`.
3. Reuse one state per verdict lane instead of a fresh `st.new` for each of
   the 3,054 bodies, the way the IC's `reset` keeps `mem`.

**Don't retry:** equations as rows written at creation. It was 7–9% slower;
per-word writes through the state cost more than consing.

Gate:
- verdicts and layouts byte-identical: `bend/tests/eal.bend` (all
  groups), the `*.certificate` goldens, corpus certificates, and IC counts
  unchanged (layouts drive guidance);
- `ealtime tictactoe` before and after.

### P2. Remove `trace` (DESIGN §11.7, the user's decision)

Today `trace` is a builtin (`trace = \x -> STrace x`, Desugar.bend:46-47,
62). In-scope applications are rewritten to `STrace` (201-202, 288-289,
344-345). The form is carried through:
- Syntax.bend:57
- Expand.bend:486-489
- Resolve.bend:117, 316-317
- Levels.bend:269
- Lower.bend:487-490, 902-905, 1225-1228, becoming `TTrace` (Term.bend:28)

`show` prints `TraceUPF` (Lower.bend:702-703), so it enters `#` hashes. At
Split it becomes `FTrace` (Split.bend:162-163) and is then built as
`T.C.retag(a, x)` (353-356), the identity. haskell-final did the same:
`HTraceF x -> one x id -- TODO add trace back in, or rethink`
(`src/Telomare/Resolve.hs:257`).

No `.tel` file uses it, now or at haskell-final.

Remove the builtin and `STrace`/`TTrace`/`FTrace` everywhere; `trace` then
becomes an ordinary (undefined) name. Also:
- `bend/tests/front.bend:53`, `accepts("trace (\\x -> (\\y -> (x,y))) 0 0")`,
  still parses; keep or drop it.
- README.md:116-117 documents the no-op; replace it with a line in "Design"
  ("§11.7: removed; it had no runtime meaning, and restoring it would need a
  side channel through the IC (C1/C4)").

Gate: the full checks; outputs are unchanged.

**Done (2026-10-06), `c28a8c8`.** As planned; the gate and outputs are
unchanged. `front.bend:53` stays, since `accepts` only parses. A program
that uses `trace` now fails as any undefined name does,
`RE (missing definition "trace" at line 1, column 19)`, exit 1, where
haskell-final printed its argument (section 7). The `parsedump` change is
in the dev fixup; that tool was already stale.

### P3. Certify the term that runs (DESIGN §3 [open], §11.4)

**The two builds:**
- `Front.bend:44-47` holds `Terms{cert, run}`. `lowered` (176-180) builds
  `cert` with `Lw.process(t)` first, then `run` with `Lw.process.let(t)`.
  Both go through `Sp.split` (162-167). Since `cert` is built first, its
  errors are the ones reported.
- `cert` (`process`, Lower.bend:753-757):
  - `validate` (400-501) inlines each let value at every use through an env
    map (412-421), in `let.order`'s order (350-355).
  - Every lambda is `Open`, and `close.lams` is never applied.
  - Each `SRec` becomes `TApp(TRec, TRep)` (471-476), with one `TRep` per
    inlined copy.
  - A missing variable gives `MissingDefinitionAt{loc,n}` (367-372).
- `run` (`process.let`, 1284-1289):
  - `annotate` (839-936) numbers the recursion sites per binding as
    `{t,r,b} :n`.
  - `lta` (1147-1246) turns lets into `(\n -> body) value`, with kind
    `LetB{c}`; `let.build` (1073-1077) drops unreachable bindings.
  - `add.repeaters` (1248-1281).
  - `debruijn(app=True)` gives each use of a let-bound name c fresh `TRep`s
    (529-555).
  - `close.lams` (619-655).
  - Missing names give `MissingDefinitions` ("undefined identifier").
- The `#` hashes probably differ between the builds: `kind.show` (660-667)
  is part of the hashed text, and a UDT wrapper is a lambda containing a
  let.

**Certification:**
- `Main.bend:292-299` calls `certified(run, EAL.certify(Lf.defer.lift(cert)))`.
  On success, `Main.bend:285-290` sizes `E.of.term3(run)` with budget
  65536.
- `EAL.certify` (EAL.bend:4485) runs `inferred` (4479-4482), which is:
  - the standalone verdicts of every body, in parallel (4433-4435);
  - `main.shape` with the virtual application to input (4457-4458);
  - a dependency check (4469-4470);
  - the "main is data" check (4146-4159).
- `Lf.defer.lift : T.C -> Lifted` (Lift.bend:211-212) takes any Term3.
  **Certifying `run` is a one-line change at Main.bend:299.**

**Expect:**
- New rejections are possible. In `run`, a let value used k times is a
  contraction of one env path (`contraction`/`dup.of`, EAL.bend:489-493),
  which needs a box; inlining avoided that.
- EAL ignores refinement validators in the main walk (`to.a` 519-520,
  usage 453-454, `gen.intr` 2234-2235; their refs are dependency-checked at
  4121-4122). Unsized holes count as Env (507-508).
- The testchar golden, `RE (missing definition "not" at line 2, column
  52)`, comes only from the `cert` path.
- Tests that read `cert`: `bend/tests/eal.bend` `program`/`sized`/`main.hash`
  (199-288), and the `eal-lift-udt` digest (378-380). `eal-sized`
  (217-226, 369-377) sizes `cert`.

**Steps:**
1. **Measure.** Write a `bend/dev/certrun.bend` that, for a module, certifies
   both `cert` and `run` and prints each verdict, its time and its
   variable count. (Copy `ealtime.bend`'s setup; it already builds both
   terms.) Run it over the three goldens' programs, testchar,
   `test/programs/limits/*` and `bend/dev/corpus/*`.
2. **If `run` certifies wherever `cert` does:**
   - Certify `run` and delete the `cert` build: `Front.Terms` becomes one
     term, and `Lower.process`/`validate` go if nothing else uses them.
   - Make the `run` path's missing-definition error render exactly as the
     testchar golden expects.
   - Move the eal tests to `run`, re-pinning `eal-lift-udt`'s digest with
     the reason.
   - Runtime outputs cannot change: the executed term is untouched.
3. **If some programs are rejected:** read the blame (`EALBoxConflict` names
   both sites). Fix EAL only where the fix fits naturally, such as boxing a
   contracted let-bound closure. Otherwise stop and report the data to the
   user. The fallback, running `cert` itself, needs their OK. It is ~15×
   bigger (tictactoe: 3,054 bodies against 194 templates), so measure its
   sizing and IC cost first.
4. **README "Design":** "§3/§11.4: the port certifies the term it runs".

**Done (2026-10-06), `d4e6b47`.**
- **Step 1, measured** with a throwaway `certrun` (each term certified on
  its own, verdict and time), over the three goldens' programs, testchar
  (bare, and with the Prelude imported), `test/programs/limits/*` and the
  15 corpus programs. `run` certified on every one that `cert` did; bare
  testchar fails to resolve on both. Certify times, cert → run:
  - tictactoe 1,217 → 783 ms (3,054 → 176 bodies);
  - arith 1,366 → 756 ms; ratarith 2,163 → 1,006 ms; rat 477 → 253 ms;
  - casea 127 → 484 ms; cases 342 → 810 ms; ctstr 220 → 567 ms;
    ctall 199 → 411 ms; ctign/ctprop ~50 → ~200 ms.
- **Step 2, done:**
  - `Front.Terms` is gone; `Front.term`/`compile` give the one `T.C`.
  - `Lower.validate` became `defined`: the same walk in the same order,
    over a set of names, building nothing. It runs first in `process`
    (formerly `process.let`), so testchar's golden text is unchanged.
    `VV` and the inlining helpers are gone. `debruijn` lost its `app`
    flag (only debruijinizeApp is left).
  - Main certifies `run`.
  - Gate: every output unchanged (22 goldens, corpus 13 + 14). The eal
    test moved to the one term, with two re-pins:
    - `eal-pinned`'s second program (EALTests' false rejection) was "gave
      up" and is now "dependency". `bodyerrs` shows the same give-up (the
      dispatch depth cap) in one body: on the running term the gate sits
      under the Prelude's let lambdas, so main fails on that dependency.
      The first pin (mismatch) is unchanged.
    - `eal-lift-udt` → `b75730…617f`. The old digest was the lifted main
      of main2Term3's term, which `b0917c2` checked equal to
      haskell-final's (with all 709 bodies, and the 82 of the sized
      term). There is no haskell-final counterpart for the running term's
      unsized lift; the sized term's are unchanged by P3.
- **Whole runs, P2 → P3** (median of 3, 15 s cool-downs): tictactoe test
  game 6.43 → 3.53 s; simpleplus 0.93 → 0.84 s; casea 1.51 → 1.85 s;
  cases 2.17 → 2.57 s; ctstr 1.78 → 2.14 s.
- **README speed table, Bend column after P3** (median of 3): tictactoe
  3.6 s, rat 1.5, natudt 3.0, natarith 1.0, casea 1.9, ctprop 5.0,
  simpleplus 0.9, tc 0.02. It is in the `fixup! Certify the term that
  runs` commit, to fold into `d4e6b47`.
- **A lead for the case programs' 20%:** `ealtime casea` shows main's pass
  faster on `run` (110 → 67 ms) but the standalone verdicts 4× slower
  (94 → 375 ms) over fewer bodies (145 → 84). Find which bodies dominate
  (a timed `bodyerrs`) before changing anything.

### P4. One conditional; the IC runs only the chosen branch (DESIGN §11.3)

**The shapes today:**
- Surface `if` lowers to the **strict** shape
  `SetEnv(Pair(SetEnv(Pair(Gate,i)), Pair(e,t)))`. The path is `SIte`
  (Parse.bend:636; `case` lowering emits it too, Desugar.bend:542-556) →
  `TIte` (Lower.bend:445-450, 1205-1210) → `FIte` → `ite.of`
  (Split.bend:299-301, 339-344). haskell-final did the same (`ITEF → iteB_`,
  rationale at `src/Telomare/IR/Base.hs:126-136`).
- The **lazy** shape is `Expr.ite` (Expr.bend:100-102) and `Co.ite`
  (Core.bend:190-192): the branches are `Defer -4` and `Defer -5`, then
  applied to Env. Production uses it only in sizing's `step.body`
  (Expr.bend:131-138), via `stub.expand`/`step.next` (Size.bend:436-449).
  `Co.ite` appears only in tests.
- The sized chain is strict on purpose: `approx.body` uses `gate.switch`
  (Expr.bend:96-98, 140-151). The rationale is EAL level-flatness
  (`src/Telomare/Machine.hs:399-413` at haskell-final).
- Sizing's input-restriction extraction needs the strict shape. `extract`
  (Size.bend:647-667) matches only `XSetEnv{XPair{XAbort{}, i}}` (660) and
  the strict shape (662-665). Sizing also evaluates both strict branches,
  because `XPair` evaluation (699-700) happens before the gate selects.
- The IC speculates. The branch pair compiles as two live subnets
  (IC.bend `compile`, `CdPair`, 1960-1967). The gate's select instantiates
  selector template 0 or 1 (1264-1282), and the projection sends an eraser
  to the losing branch (1295-1301). An eraser only consumes values
  (`rule.of` 790-797), so a diverging dead branch runs until the fuel is
  gone.
- **The pin:** `bend/tests/ic.bend:364-367`, group `ic-laziness`:
  1. lazy `Co.ite` with omega in the dead branch gives 0;
  2. **the strict shape with `omega.applied` in the dead branch runs dry at
     50,000 fuel** (`runs.dry` 97-98, omega 60-65);
  3. the strict shape with a stuck dead branch gives 0.

  haskell-final's original is `test/ICTests.hs`, "branch laziness (iteB vs
  iteB_)" (543), "strict ite speculates: a diverging dead branch is fuel
  death" (550-560). It also asserted that the **reference evaluator** gives
  `Right z` on the strict term.

**The story to record:**
- The core has one conditional, the gate-switch shape. Sizing and EAL keep
  reading it as they do; nothing changes for them.
- The core is total for certified programs, and an abort is a value: a dead
  branch's aborted value is projected away, and Session looks for aborts
  only in the result. So evaluating the unchosen branch can change only the
  cost, never the result. When a branch is evaluated is the runtime's
  choice.
- The IC chooses selection. This narrows DESIGN §7's "eager speculation is
  accepted" to everything except gate branches. Against its rationale:
  selection removes both the dead-branch cost and the fuel death. The price
  is handing the env to the chosen branch.
- Afterwards the IC agrees with haskell-final's reference evaluator, the
  oracle (§6), on the pinned case.

**How:**
- In `IC.collect` (IC.bend:2125), recognise
  `Co.VSetEnv{Co.VPair{Co.VSetEnv{Co.VPair{Co.VGate{}, s}}, Co.VPair{l, r}}}`
  and collect it as `Co.ite`'s shape:
  `SetEnv(Pair(SetEnv(Pair(SetEnv(Pair(Gate, s')), Pair(Ref l', Ref r'))), Env))`.
  - `l` and `r` become templates through `c.add(fi, code, orig)`, with
    `orig` set to `l` and `r`.
  - The function indices are `Co.step.e.ind()`/`step.t.ind()` (-4/-5),
    as in `Co.ite`.
- Readback should not change: a template keeps its `orig: Co.V`
  (`Src{…, orig, …}`, `c.named` 2055-2062), and an enclosing closure reads
  back through its own `orig`, the strict shape. Check this on a test that
  shows a stuck closure.
- Guidance: the branch templates get code hashes in `c.named`, but EAL's
  layouts (computed over the sized term's DeferMap, where the branches are
  not Defers) have no entry for them. A branch template is applied at
  once and never duplicated as a value, so this should cost nothing.
  Check the guided counts.
- `ic-usage-agrees`: make it cover the branch templates. It compares
  `IC.usage` with `EAL.usage` on the same `Code`, so it should agree.
- Env cost: the chosen branch receives the whole env (`CdEnv`). Where the
  scrutinee uses env paths too, the splitter tree fans them. If some
  program's count gets worse, pass only the paths the branches use
  (capture trimming, like Split's lambda lifting), but measure first.
- Soundness: the abstract algorithm needs EAL, and the certified term is
  the strict one. The lazy net duplicates no more than the strict net does:
  the env goes to one branch instead of being fanned to both. Write that
  argument into the README "Design" line. Back it with all displays
  unchanged across the goldens and the corpus.

**Tests and goldens:**
- Flip pin 2 to expect 0, named "the IC runs only the chosen branch" and
  citing haskell-final's reference evaluator.
- Re-pin `ic-meter-*` (524 / 1,517,868 / 15,168,230 today) and re-record
  `test/golden/port/*.ic-meter` (`run.sh BIN record-port '*.ic-meter'`).
- Displays must stay identical, except possibly ratarith. If it now
  finishes, compare with the oracle's reference evaluator
  (`telomare ratarith.tel` without `--ic`) and record it in section 7.
- Section 7 gets a line: interaction counts differ from haskell-final
  `--ic` by design, from P4 on.

**Done (2026-10-06), `2359df8`.** Two things the plan above did not
foresee, and how they were resolved:
- **Hashes.** Collecting the lazy shape changes the collected code of
  every body that contains an `if`, so its hash (`code.of`) no longer
  matches EAL's and its capture layout is not found. So `IC.Code` got a
  node, `CdIte{s, l, r, el, er, cap}`: the branches as written (`l`, `r`;
  `lifted` and so the hash read the strict if) and how it runs (`el`, `er`
  the branch templates' references, `cap` the captured parts; `compile`,
  `usage` and `key.of` read `ite.run`).
- **The whole env.** Handing the chosen branch the whole env (the plan's
  `CdEnv`) made counts mixed: tc 524 → 221, simpleplus 1,517,868 →
  1,305,239, but tictactoe 15,168,230 → 19,651,473, and `cases`/`ctall`
  ran out of fuel (the env, used whole beside the scrutinee's paths, is
  duplicated whole at every `if`). As the plan said to, the branches now
  capture only what they use: `captured` takes the paths `l` and `r` use
  with no used path above them, `capture` builds them as a list, and
  `trimmed` rewrites each branch to read the list (`moved` maps a path to
  its place). With that, every count fell (below).
- **Counts, haskell-final → port** (all displays identical):
  - goldens: tc 524 → 150; simpleplus 1,517,868 → 782,347; tictactoe
    15,168,230 → 5,949,895;
  - corpus: casea 1,597,098 → 625,575; cases 3,131,170 → 2,449,599; ctall
    2,201,993 → 1,719,551; ctign 247,873 → 2,297; ctprop 247,873 →
    105,363; ctstr 2,641,796 → 2,102,322; natarith 109,150 → 48,979;
    natudt 2,996,437 → 2,596,341; nonex 10,361 → 5,561; patlam 24,276 →
    5,802; qual 1,252 → 552; rat 6,774,269 → 91,147;
  - `ratarith` finishes: `1111` in 291,766, which is what haskell-final's
    reference evaluator prints (`telomare ratarith.tel`, kept as
    `bend/dev/corpus/ratarith.hs-run`); its `--ic` ran out of fuel.
- **Whole runs, P3 → P4** (median of 3): tictactoe test game 3.58 → 2.49 s
  (its session 0.72 s); rat 1.50 → 0.75 s; simpleplus 0.85 → 0.79 s; casea
  1.86 → 1.74 s; cases 2.60 → 2.52 s. The README table was re-measured.
- **Tests:**
  - `ic-laziness` pin 2 gives 0, citing the reference evaluator; a new
    case checks that a closure over an `if` reads back as written
    (templates keep their `orig`).
  - `ic-usage-agrees` now compares each template's wiring with
    `EAL.usage` of the code the IC runs (`ran`: each `CdIte` as
    `ite.run`), through `IC.lifted`. A branch template reads the captured
    list, so its body can no longer be compared with its `orig`. It covers
    the branch templates.
  - `ic-meter-*` and `ic-meter-case-udt` are re-pinned; the three
    `port/*.ic-meter` goldens re-recorded.
- **Corpus:** each program's meter is checked two ways: the displays
  against haskell-final's (`NAME.hs-ic-meter`, or `NAME.hs-run` where its
  IC ran dry), and the whole output against `NAME.port-ic-meter`, the
  port's record (dev fixup `6bc1d54`).

**P4b, measured follow-up: retire sizing's lazy `ite`.**
- Let sizing select on the gate-switch when the scrutinee is known, and
  fork when it is symbolic. Then `step.body` uses `gate.switch`, and
  `Expr.ite`, `Co.ite` and the reserved -4/-5
  (`Core.step.e.ind`/`step.t.ind`) go.
- **Stop if any certificate count changes.** Sizing today evaluates dead
  strict branches of user `if`s and may size recursion sites reachable only
  there. If anything changes, report to the user instead of re-recording.

**Measured (2026-10-06), stopped.** Tried in a scratch copy only:
- Sizing's `eval` read the strict shape as it reads `E.ite`: evaluate
  `fill(Gate, s)`, apply that selector to `(Defer -4 l, Defer -5 r)` by
  `JStep`, then apply the chosen one to the env by `JStep`. (Rewriting the
  shape into `E.ite` and evaluating that loops: `E.ite` contains the
  strict shape over the two Defers.)
- **Everywhere:** simpleplus and tictactoe no longer size (`could not
  size recursion #3 at simpleplus:12:28: its test depends on input that
  nothing bounds`). The validators (`assert`, `and`) are `if`s inside
  refinement checks; read lazily there, the check's value is not the
  strict shape `extract` recognises, so the input restriction is lost.
  ctign and patlam changed too.
- **Except inside checks** (`MCheck` keeps the strict reading): every
  golden certificate and 12 of the 14 corpus certificates are unchanged.
  Two change, both a `case` over a constant whose dead branches sized
  Prelude recursions:
  - ctign: `#0 <= 3, #1 <= 4, #2 <= 2, #3 Prelude:67:42 <= 116` becomes
    `#0 <= 2, #1 <= 1, #2 <= 1` (site #3 gone);
  - patlam: `Prelude:67:42 (#3) <= 1` gone.
- **The user chose to skip P4b** (option 1). The options were:
  1. Skip P4b. Sizing keeps `Expr.ite` for its unrolling step and the
     strict reading of user `if`s; P4 already settles §11.3 at runtime.
     The IC keeps using `Co.step.e.ind`/`step.t.ind` for its branch
     templates. (Recommended: (2) needs a mode-dependent reading, which
     adds about as much as it removes.)
  2. Do P4b with the check exception, and record ctign's and patlam's
     certificates as differences by design (no golden changes; the
     corpus is dev-only). The IC then needs its own indices for branch
     templates.

### P5. `--fast` on the IC (needs P4)

The facts are in section 5.1. The design:

**Pipeline:** certify, as P3 leaves it (the `run` term); skip sizing; run on
the IC with every recursion site an unbounded approximant that unrolls one
layer each time it is applied. Nothing proves termination, so fuel caps
each iteration.

**Types (H1):** give the runnable core a parameter for recursion sites, the
way `Syntax.Surf<P,C,N>` uses `Empty` witnesses.
- `type V<-U: Data>` gets `VLimit{+site: U}`.
- The sized core is `V<Empty>`: a site cannot be written.
- A fast program is `V<U32>`, with the token as the site.
- Build it from Term3 the way `E.of.term3` + `E.remove.checks` do,
  turning `CUnsized{tok}` into the site's closure. haskell-final:
  `FUnbounded site` evaluated in env `VPair trb _` gives `VRec site trb`,
  with `trb = (t, (r, (b, 0)))`.

  If the parameter ripples too far, a separate fast-core type is the
  fallback. But then `IC.collect` would be duplicated, which Appendix A
  warns against.

**The limit as code:**
- `VLimit{tok}` stands for the *code* of site tok's approximant. Its body
  takes env `(i, trb)`, builds its own recursion value
  `Pair(Defer[VLimit tok], trb)`, and runs `approx.body` with env
  `(i, (recur, trb))`. `approx.body`'s env is
  `(i, (recur, (t, (r, (b, 0)))))`: var 2 = t, 3 = r, 4 = b.
- The recursion value is a closure, i.e. data plus a code pointer.
  Building it unfolds nothing; only applying it, in the chosen recursion
  branch (P4), instantiates another layer.
- In `IC.collect`: allocate the template id for `tok` before collecting
  its body, and keep a token → tid map in `Coll`. The body's own
  `VLimit{tok}` then becomes a `CdRef` to the same id.
  - This is a cycle in the template table, but only through a reference
    leaf: code is a pointer (DESIGN §7).
  - Key these templates by token, not by `key.of`.
- Without P4 the IC would speculate the recursion branch forever. That is
  why P4 comes first.
- Watch for eager speculation elsewhere: an unused let value that holds a
  recursion still unrolls (to its test's end, or to fuel death). Haskell's
  Fast was call-by-need and would not. Compare unroll counts with
  haskell-final's and record any difference.

**Fuel and meter:**
- IC fuel already counts interactions per iteration (`run(p, net, input,
  +fuel)`, IC.bend:2603; `default.fuel` = 10,000,000).
- `--fast` defaults to 2^24 = 16,777,216 per iteration, and `--fuel 0`
  means uncapped.
- Out of fuel, keep haskell-final's text, with "interactions" for
  "applications and unrollings" (a difference by design), on stdout with
  exit 0:
  ```
  runtime error: out of fuel after 16,777,216 interactions.
  This run is not sized, so nothing proved it terminates. Raise the cap with --fuel N, or lift it entirely with --fuel 0.
  ```
- `--fast --meter`: on stderr, `IC interactions: N` (the port's meter line),
  then haskell-final's per-site table and footer verbatim (section 5.1).
  There are no "function applications" or "gate selections" lines; those
  were the Fast interpreter's own.
- Count unrolls per site by counting instantiations of the limit templates
  only, in `Ctl`'s cold part. Never widen the hot words.
- Owner names ("Prelude.foldr") come from haskell-final's `ownerMap`. Reuse
  `Levels`' owner logic (`Lv.Site{source, owner, ls}`, `Lv.show.def`).

**CLI** (`bend/Main.bend`):
- Remove `--fast` and `--fuel` from `old.flags` (58-60, 149).
- Usage becomes `telomare FILE.tel [--ic] [--meter | --certificate] [--fast [--fuel N]]`,
  or similar.
- `--fast --ic`: refuse. haskell-final refuses too, though its text is
  optparse's. Use the port's usage-error convention (exit 2, Main.bend:348)
  and record it.
- `--fuel` without `--fast`: refuse.
- `--fast --certificate`: haskell-final's unsized static report, with no EAL
  on that path. Its sizing section becomes
  `iterations: not inferred, because this program was not sized.` /
  `  Nothing here says it terminates. Compile it without --fast for that.`
  and has no correspondence paragraph. Add this as a variant of
  `Certificate.sizing`.
- `--fast` on a `.telc` (after P6): print
  `note: --fast does not apply to an already-compiled program`, then run it
  sized.

**Tests:**
- A new `bend/tests/fast.bend`, with its groups listed in `nix/bend.nix`
  `tests.fast`:
  - `fast-agrees`: `Session.replay` transcripts equal the sized ones
    (simpleplus `3 4`, tc_ultra_minimal, tictactoe `1 9 2 8 3`);
  - `fast-base-case`: the base case doesn't demand the recursive branch
    (fuel 100, one unroll);
  - `fast-sites`: simpleplus counts unrolls per site;
  - `fast-unsized`: `test/programs/limits/unbounded-input-recursion.tel`
    with input `a` reaches `done`, while the sized compile fails;
  - `fast-fuel`: cap 20 runs out, and uncapped finishes.
- Goldens: add cases (`simpleplus.fast`, `simpleplus.fast-meter`,
  `tc_ultra_minimal.fast-meter`, `tictactoe.fast`) to
  `test/golden/cases`:
  - record `expected/` with the oracle (`run.sh ORACLE_BIN_DIR record
    'GLOB'`);
  - record `port/` where the meter or fuel text differs
    (`record-port`);
  - add the patterns to `goldenPatterns`.

**README "Design":** `--fast` is an IC mode (C4); list its differences.

**Done (2026-10-06), `3fd770f`.** The design differs from the plan above
in one place, deliberately:
- **No `VLimit`, no type parameter.** `V<U>` would have reached every
  `Co.V` function and call site (generic Bend functions take their type
  argument at each call). An unbounded recursion needs no new form: it is
  a closure that carries its own code. `Expr.limit(tok)` is
  `(A, (A, trb))`, where `A = Expr.limit.code(tok)`, with env
  `(i, (a, trb))`, rebuilds `recur = (a, (a, trb))` and runs
  `approx.body` on `(i, (recur, trb))`. Building `recur` unrolls nothing;
  applying it unrolls one layer, and P4 keeps the recursion branch from
  running unchosen. `Expr.unbounded` puts a limit at every `XStub`, and
  `Expr.fast(run)` = `core(unbounded(remove.checks(of.term3(run))))`.
  `IC.collect` is unchanged (no token map, no cyclic templates): `A` is an
  ordinary Defer, one template shared by every site.
- **Counting:** `A`'s function index is `Co.limit.ind(tok)` = −12 − tok.
  The `RApplyRef` rule bumps the site's count in `Cold.unrolls` when the
  applied reference's index is a limit's (`Co.is.limit`). `IC.Run` carries
  the run's unrolls; `Session.Cost` adds them up over the session.
- **Session:** `Ss.How` is `Sized{}` or `Fast{fuel}` (0: the most a U32
  counts). `start`/`answer`/`replay` take it. Out of fuel, `--fast` stops
  with haskell-final's text, "interactions" for "applications and
  unrollings", exit 0.
- **Main:** `--fast` and `--fuel N` parse; `--fast --ic`, `--fuel` without
  `--fast`, and `--fuel` without a number are refused with exit 2.
  `--fast --certificate` prints `Ct.report.unsized`, with no EAL on that
  path. `--fast` runs certify, then `E.fast`, then the IC unguided.
  `--fast --meter` prints `IC interactions: N`, then `Mt.unrolls`
  (`bend/Meter.bend`: haskell-final's table and footer, with owners from
  `Lv.owner`, the binding written last before the site in its module).
- **Measured against haskell-final:** every display is identical
  (simpleplus, tc, the tictactoe test game, `unbounded-input-recursion`
  with `a`), and so is `--fast --certificate`. Every site's unroll count
  is exactly half of haskell-final's: its `project` forced the lazy
  `VRec` at each projection, and twice per application (twiddle reads the
  closure's code and its env), so it built and counted two layers per
  application. tictactoe test game: 3,931 unrolls across 14 sites (7,862
  there), 3,494,356 interactions, 1.3 s (17.9 s there).
- **Tests:** `bend/tests/fast.bend` (fast-agrees, fast-base-case,
  fast-sites, fast-unsized, fast-fuel), registered in `nix/bend.nix`.
- **Goldens:** `simpleplus.fast`, `simpleplus.fast-meter`,
  `simpleplus.fast-certificate`, `simpleplus.fast-fuel`,
  `tc_ultra_minimal.fast-meter`, `tictactoe.fast`,
  `unbounded-input-recursion.fast`. `expected/` recorded with the oracle;
  `port/` for the two meters and the fuel text. `goldenPatterns` gained
  `*.fast`, `*.fast-*`.

### P6. `.telc` artifacts in haskell-final's version 4 (user's decision)

The format and messages are in section 5.2.

**Writing** (`--compile [-o|--output FILE]`):
- The output defaults to the source path with `.telc` in place of `.tel`.
- Contents, in order: magic, version 4, entry, source hash, certificate
  text, report, budget, expr, IC certificate = Nothing (byte 0), layouts.
  - The certificate text is `Certificate.report`'s, already byte-identical
    to haskell-final's.
  - The report: counts token → Just n, locs token → LocTag, and the budget.
  - The expr is `Core.V` in tag order 0–9.
  - The layouts are the EAL layouts the IC runs with: digest →
    `Lf.Shape` as CapShape tags.
- Print on stderr `wrote <path> (<N> nodes, sources <first 12 hex>)`,
  exit 0. N is the node count of the expr.
- This is haskell-final's `--ic --compile` minus the IC certificate. Decide
  whether to accept `--ic --compile` as the same thing (haskell-final also
  printed the IC certificate on stderr, which the port can't); record the
  choice.

**Reading** (`X.telc`, recognised by its extension before anything else):
- Decode everything. Skip an IC certificate when present: Data.Binary
  `Integer`/`Natural` (section 5.2).
- Run with the stored layouts. Output and interaction counts must equal a
  run from source, with no EAL and no sizing.
- `X.telc --certificate` prints the stored text.
- `X.telc --meter` meters the run.
- `X.telc --compile` gives `X.telc is already compiled`.
- `X.telc --ic --certificate` stays refused.
- Staleness, magic and version messages are exactly haskell-final's.

**Locations:** map `L.Loc` (bend/Loc.bend) onto haskell-final's `LocTag`
encoding faithfully: Source span, Generated label plus parent, Builtin,
etc. Check against a haskell-final artifact.

**Bytes:**
- Write with `File.open(path, "w")` + `File.write_bytes(List<U32>)`. Values
  must be 0–255; a larger one fails with EINVAL before anything is written.
- Read with `Bytes.read` (bend/Text.bend 61-125: `File.read_bytes` in
  65536-byte chunks).
- int64 little-endian from U32 halves. A negative function index (U32 ≥
  2^31) has the high word 0xFFFFFFFF.
- The source hash goes through `bend/Sha256.bend` (UTF-8, lowercase hex).

**CLI:** remove `--compile`, `--output` and `-o` from `old.flags`.
`Main.with.path` (126-131) refuses `.telc` today.

**Compatibility checks** (with the oracle, by hand):
- haskell-final's `--ic --compile` artifacts for the three golden programs
  load in the port and run with identical output and counts (the layouts
  are equal).
- The port's artifacts load in haskell-final (`telomare X.telc --ic`) and
  run with identical output.
- Byte equality with haskell-final holds field by field, except the IC
  certificate. haskell-final's plain `--compile` writes Nothing and empty
  layouts; the port stores layouts.

**Tests:**
- A `bend/tests/telc.bend` covering:
  - a round trip of simpleplus (expr, entry, hash, certificate, counts,
    locs, budget);
  - a decoded tc_ultra_minimal runs like its source;
  - garbage gives an error containing "magic";
  - the hash changes with content and doesn't depend on module order;
  - simpleplus has more than 1000 nodes.
- Golden cases `P.compile` + `P.telc` (`P.telc` must equal `P.ic`'s
  expectation) through `record-port`. Cases of one program share a directory,
  in file order.
- The nine haskell-final `.telc` goldens stay excluded: they need its IC
  certificate.

**Done (2026-10-06), `db9c827`.**
- **`bend/Telc.bend`:** `Telc{entry, hash, cert, counts, places, budget,
  expr, layouts}`; `encode` (writers put their bytes before a tail, as
  `key.of` does); `decode` through a small reader monad `G` with
  haskell-final's messages (magic, version, `not a readable telomare
  artifact: not enough bytes`, the unknown-tag texts), skipping an IC
  certificate (Data.Binary's big-endian Integer and Natural); `of` builds an
  artifact from a sized program; `shapes` gives the layouts back as a map;
  `sources.hash`; `nodes`. `Text.Bytes.write` writes the bytes.
- **Locations:** a site's location is a variable, and haskell-final stores
  its real span. The parser's `SVar` locations are now `L.word`: the end is
  the start plus the name's length. Nothing printed changes.
- **Main:** `--compile [-o|--output FILE]` (the output defaults to `.tel`
  made `.telc`) prints `wrote P (N nodes, sources H)`. `--ic --compile` is
  accepted as the same (recorded in section 7). `--fast --compile` dies
  with haskell-final's text, exit 1. A `.telc` path: `--fast` prints its
  note first, then the file is read and decoded (`path: msg`, exit 1), the
  staleness note is printed when the entry's sources load and hash
  otherwise, and then: `--compile` → `P.telc is already compiled`, exit 1;
  `--certificate` → the stored text (with `--ic`, refused as before); a run
  or `--meter` → the IC under the stored layouts. `-o` without `--compile`
  is refused (exit 2).
- **Compatibility, checked by hand with the oracle:** for tc_ultra_minimal,
  simpleplus and tictactoe, the port's artifact equals haskell-final's
  `--ic --compile` one byte for byte except the IC certificate (layouts
  included: 989 and 7,184 bytes; tictactoe has none on either side, since
  EAL gives up on its sized term, so its port artifact equals
  haskell-final's plain `--compile` exactly). Each side runs the other's
  artifacts with the same output, and the port with the same counts as
  from source. Bad magic, wrong version, truncation and staleness texts
  match.
- **Tests:** `bend/tests/telc.bend` (telc-round-trip, telc-runs,
  telc-magic, telc-hash, telc-nodes at 881 and 23,866), in `nix/bend.nix`.
- **Goldens:** `P.compile`, `P.telc-run`, `P.telc-certificate` for the
  three programs (not `P.telc`: `.gitignore` drops `*.telc`), `expected/` recorded with the oracle's plain `--compile`;
  `port/` for tc's and simpleplus's `.compile` (their artifacts store
  layouts; tictactoe's matches as is). `goldenPatterns` gained the three.
- **Times:** `tictactoe.tel --compile` 1.7 s; running the `.telc` 0.9 s.

### P7. Erase aborts the sizer proves dead (DESIGN §10 direction, §11.6, C5)

The facts are in section 5.3. The plan follows DESIGN §10's three parts:
1. checks discharged statically;
2. checks left to run time, visible as such;
3. code with no aborts.

**P7.1 Site identity (H1).**
- Number every check (`CCheck`, Split.bend:334-338) and every chain bottom
  (`Expr.chain(0)`, function index -9, message `(0, tok)`).
- Sizing's aborted values carry their site: `XAborted{site, m}`, or a site
  beside it. User-visible messages don't change.

**P7.2 Classify.**
- A check is a **runtime** check (part 2) when an aborted value from its
  site can reach main's symbolic result on some path. Sizing explores
  every input path, and `fold.aborted` (Size.bend:944-957) already
  inspects the result, but it ignores user aborts (tag 1). Make it collect
  them by site.
- Every other check is **discharged** (part 1).
- "Fired somewhere" is not the test, because sizing evaluates both strict
  branches; "reaches the result" is.
- Report both in `--certificate` as a new section, e.g.
  `checks: N discharged statically, M at run time:` with locations. This
  changes the `*.certificate` goldens and the corpus certificates: record
  them under `port/` with the reason, and list the change in section 7.
- **Ask the user before changing the report's format.**

**P7.3 Chain bottoms.**
- After the chains are built, evaluate the sized program symbolically once
  more, and require that no `(0, tok)` aborted value reaches the result.
  If one does, sizing was wrong: fail with `Sz.Internal` naming the site.
- Then replace every bottom by an inert value, Zero. Applying data gives a
  stuck value, which is erased when not demanded.
- Measure the extra pass (sizing all of tictactoe took ~0.2 s).

**P7.4 Erase discharged checks.**
- Have `E.remove.checks` (Expr.bend:158-178) keep only runtime sites. A
  discharged `CCheck` becomes its checked value.
- A program whose checks are all discharged has no `Abort` in its
  runnable core, so C5 holds for it.
- Counts drop: re-record the `port/` meters and the tests.

**Done: P7.1 (2026-10-06), `f44a2bc`.**
- Split numbers each check as it builds it (a third counter, `BS.chk`,
  each check before its parts): `T.CCheck{loc, cloc, site, tc, c}`, and
  `E.XCheck{site, tc, c}`.
- `E.Site` is `AtCheck{n}` | `AtRecursion{tok}` | `AtAbort{}`:
  - `XAbort{at}` and `XAborted{at, m}` carry it;
  - a chain's bottom is `AtRecursion{tok}`, and so are sizing's own aborts
    on a recursion (`step.over`, `test.var`);
  - `abort.on` gives an aborted value its Abort's site, and one already
    aborted keeps its own;
  - `shallow.eq` merges two aborts only from the same site, so a
    superposition keeps every site.
- No output changed.

**Done: P7.2 (2026-10-06), `f86ff41`.** The finding that shaped the user's
decisions:
- **The premise above was wrong.** Sizing's main run does not explore
  every input. The limits pass learns, from each check, which input
  positions must be 0 or pairs, and the main run runs on that restricted
  input (`res`, `initial.input`). It assumes every input-restricting check
  passes.
- So "reaches the result" in the main run never sees input validation
  fail. The first draft called simpleplus's `validInput` and tictactoe's
  three refinements discharged, though `simpleplus.run-abort` shows
  `invalid input` firing.
- **The fix:** a check the limits pass learned a restriction from
  *validates input*, and is left to run time. `R` gained `c`, the checks
  its restrictions came from (`irx.result(site, …)`).
- **Soundness:** where a check validates input, the main run explored only
  input that passes it. So for any other check or bottom there, "never
  fires" is proven only for valid input.
  - The user chose to erase only where that gap is absent (2026-10-06).
  - "Everywhere, documented" and "the session boundary first (P7.5(b))"
    were the other options.
- `Sz.Checks{validating, reaching, proven}` is in `Sized`:
  - `reaching`: the checks whose aborted value is in the main run's
    result, through pairs and superpositions;
  - `proven`: no check validates input, and the result is data on every
    path (no code a session would print).
  - Every check that is neither validating nor reaching is discharged
    exactly when `proven` holds.
- **Granularity:** a site is a check as written. Every `abort` (in `case`,
  UDT validators, pattern lambdas, Prelude) is a call to Prelude's one
  `abort`, whose `x : (\y -> (1, str)) = 1` is one check
  (`Prelude:111:23`). So a program with one reachable `case` abort keeps
  every abort.
  - On the corpus: discharged in 13 programs, left (reaches the result)
    in `nonex`. `qual` has no check.
  - The goldens: simpleplus 1 and tictactoe 3, all validating input;
    `over-budget-recursion` 1, validating; tc none.
- **The report** (the user's choice, "every check"), after the budget
  line:
  ```
  refinement checks: 0 discharged statically, 3 left to run time:
    tictactoe:68:30  at run time (validates input)
  ```
  - The verdicts are `discharged`, `at run time (validates input)`,
    `(reaches the result)` and `(not proven for every input)`. The last
    is a non-validating, non-reaching check in a program that is not
    `proven`; no program in the repo has one.
  - No checks reads `refinement checks: none`.
  - `--fast --certificate`'s report is unchanged: nothing was sized.
  - The `.telc` stores the report, so artifacts changed too.
- **Tests:** a new `size-checks` group covers simpleplus, tictactoe, and a
  `case` on a constant that matches (discharged) and one that doesn't
  (reaches the result).
- **Goldens recorded under `port/`:** `P.certificate` for the three
  programs and `over-budget-recursion`, `P.compile` and
  `P.telc-certificate`.
- **Corpus:** the gate compares a certificate with its checks section
  removed against `NAME.hs-certificate`, and the whole output against
  `NAME.port-certificate` (dev fixup).

**Done: P7.3 and P7.4 (2026-10-06), `7c49323`.** Both apply only when
`Checks.proven` holds (the user's decision); otherwise the program keeps
every check and bottom. In particular, simpleplus and tictactoe are
untouched.
- **Checks (P7.4):** `E.resolve.checks(left, x)` replaces
  `remove.checks`, which is now `resolve.checks(None, x)`, every check.
  - `left` is `Some{reaching}` when proven: a check in the set becomes
    the abort closure, as before, and any other becomes its value `c`.
  - The sized program is now built from the capped term with its checks
    (`Sz.program`), not from the one the main run evaluated.
- **Bottoms (P7.3):** `E.bottom(tok, inert)`: the abort closure, or
  `XZero` when inert. `set.sizes` and `sized.chain` take `inert`.
- **The re-check:** `Sz.discharged` evaluates `set.sizes(counts, False,
  resolve.checks(left, mx))` with the main run's `Cfg`, so bottoms still
  abort and discharged checks are gone.
  - `recheck` folds its result. A bottom's abort (`AtRecursion`) or an
    `XError` in it fails sizing with `Internal` ("recursion #N can run
    past the count sizing gave it (a bug in sizing)"). No program in the
    repo or the corpus hits it. **Superseded in P7.5:** `bottomed` now
    just keeps the bottoms, since tictactoe, once proven, showed the
    re-run follows paths sizing set aside. **Superseded in P7.6:** no
    re-run; proven means inert bottoms.
  - Otherwise the program is built with inert bottoms.
  - The re-check runs the strict chains, and costs about 0.02-0.03 s
    (`--certificate` ctprop 0.23 → 0.24 s, rat 0.18 → 0.20 s, medians of
    3; no memory change).
- **Zero as the bottom** is safe because P4's IC never runs an unchosen
  branch. EAL still certifies, and its layouts change only where they
  described the bottom: tc's slot that held its closure (`CapPair
  (CapPair CapCode CapOther) …`) now holds 0 (`CapOther`), the bodies
  holding the chain hash differently, and the bottom's own entry (13 → 12)
  is gone.
- **Counts** (the displays are unchanged everywhere):
  - tc 150 → 146
  - casea 625,575 → 625,437
  - cases 2,449,599 → 2,449,365
  - ctall 1,719,551 → 1,719,327
  - ctign 2,297 → 2,271
  - ctprop 105,363 → 105,271
  - ctstr 2,102,322 → 2,102,088
  - natarith 48,979 → 48,535
  - natudt 2,596,341 → 2,596,247
  - nonex 5,561 → 5,469 (its abort stays: it reaches the result)
  - patlam 5,802 → 5,776
  - qual 552 → 548
  - ratarith 291,766 → 288,000
  - rat 91,147 → 90,345
- **Tests:**
  - `size-erased`: no Abort in the core of a proven `case` that matches,
    nor in tc; an Abort in the non-matching one, and in simpleplus.
  - Re-pinned: `ic-meter-case-udt`, `ic-meter-tc_ultra_minimal`,
    `eal-layouts-tc_ultra_minimal` (now the port's digest `627da040…`;
    simpleplus's still pins haskell-final's) and `telc-nodes` (tc 881 →
    868).
  - `ic-case` still shows `Non-exhaustive patterns in case`.
- **Goldens:** `port/tc_ultra_minimal.ic-meter` and `.compile`
  re-recorded. The corpus's `NAME.port-ic-meter` re-recorded (dev fixup).

**Done: P7.5 (b), the session boundary (2026-10-06), `8103636`.** DESIGN §11.10's
convention, made a rule.
- **The rule:** main's input refinements are the refined bindings of the
  let that `main = \input -> let ... in body` opens with. The session runs
  them on each line it reads, eagerly, before main; a failing one ends the
  session with its abort, as main would have. The opening call, main on 0,
  is not checked.
  - Why not 0: simpleplus's `validInput (left 0)` fails, but main never
    demands it on 0.
  - Behavior change: a refinement now fires on a line even where main
    would not have used its value (`ic-guard` pins one).
- **The guard** (`Fr.guard.of`): the desugared program (lets around main:
  Resolve's globals, Desugar's builtins and aliases), with main's body
  replaced by the tuple of the refined values. It is lowered, split,
  certified (EAL) and sized like main, keeps its checks (the residual
  run-time checks), and runs on the IC under its own layouts.
  `Fr.Program{run, guard, boundary}` carries it; `boundary` is main's
  checks the guard runs, matched by rendered location.
- **Sizing** (`Sz.size.at(max, cap, boundary, x)`; `size` = no
  boundary):
  - `Checks{validating, boundary, reaching, opening, proven}`.
  - Main is also run on 0 (the opening call) when there is a boundary:
    `opening` is the checks reaching its result.
  - `proven` = validating ⊆ boundary, every validating check's
    restriction exact (`R.e`, from `exact`: every shape understood, and at
    each gate at most one branch that passes under restrictions of its
    own), and both results data with no failure.
  - When proven, main keeps `(reaching \ boundary) ∪ opening`; the rest
    become their values.
- **The extra run (P7.3) changed:** a bottom reaching the result no
  longer fails sizing; the bottoms just stay. (**Superseded in P7.6:** the
  re-run is gone.) tictactoe showed why:
  - The sized program, re-run strictly over the main run's input, reaches
    recursion #0's and #13's bottoms on superposition paths that sizing's
    own run set aside: `test.pick` drops a test outcome on unbounded
    input, and `step.next` and `stub.expand` give up on recursion values
    they cannot follow.
  - Marking the re-run's tests as sizing does (`XTest`) did not help, nor
    did lazy links.
  - Lazy links (`E.ite`) are also slower (1.3–1.6 s against 1.1 s for
    tictactoe's `--certificate`) and lose simpleplus's proof, so the
    re-run stays strict.
  - The re-run costs about 0.3 s on tictactoe, which it cannot prove;
    `--certificate` goes 0.70 → 1.07 s, and a whole run 2.45 → 3.02 s
    (README table).
- **Results** (displays unchanged everywhere):
  - simpleplus is proven, its bottoms dead, with no Abort in main:
    `3 4` 782,347 → 42,943.
    - With the guard but main keeping its check: 788,886. With the check
      erased but the bottoms kept: 43,023.
    - So ~740k was the check running inside main. EAL guidance does not
      explain it (both certify, 86 vs 75 layouts); unexplained.
  - tictactoe is proven but keeps its bottoms: 5,949,895 → 5,938,558.
    The invalid line `10`: 7,642,943 → 1,011,148. (P7.6 erases them.)
  - `simpleplus.fast-meter` 728,870 → 735,924: the guard's interactions.
    `--fast` doesn't size, so main keeps its checks there. The guard's
    unrolls are not counted (its tokens are its own).
- **Artifacts:** with a guard, `.telc` version 5 = version 4's bytes, then
  the guard's program and layouts (`Tc.Guard`). The reader takes 4 and 5;
  haskell-final refuses 5 by its version. Its refusal text, "reads
  versions 4 and 5", is port-only.
- **Report:** a boundary check reads `at the session boundary`.
- **Tests:**
  - `size-boundary` and `size-erased` (guarded simpleplus has no Abort;
    guarded tictactoe keeps them).
  - `ic-guard`.
  - `telc-guard` (version 5 and 4), and `telc-runs` on a guarded
    artifact (`3 4`, `9 a`).
  - Re-pinned: `ic-meter-simpleplus` 42,943, `ic-meter-tictactoe`
    5,938,558, `telc-nodes` simpleplus 23,768.
  - The tests' sessions run the guard, as the command does
    (`Ss.session`, `Ss.Prog{main, guard}`).
- **Goldens recorded under `port/`:** `*.certificate`, simpleplus and
  tictactoe `ic-meter`, `compile`, `telc-certificate`, and
  `simpleplus.fast-meter`. The corpus is unchanged: no corpus program
  refines its input in main.
- **Dev:** `guarded MODULE` gives EAL's verdict and layout counts for main
  guarded, main alone and the guard. `icmeter` runs the guard; `phases`
  times main alone.

**P7.5 Decision point, for the user.** What remains are runtime
checks. In the goldens that is input validation: simpleplus's `invalid
input` and tictactoe's input refinements. The options:
- (a) Keep `Abort` as the residual runtime check (part 2), with its
  footprint reported. This is recommended for now.
- (b) Move input refinements to the session boundary (§11.10: validate
  before calling main). Then `Abort` leaves the core, but this needs a
  language-level boundary discipline.

**After P7.5: §10's three "[open]" conflicts as they stand (2026-10-08).**
- "Abort is one of the core machine forms": unchanged (`VAbort`,
  `VAborted`; the IC's abort, aborted and scrut.abort agents).
- "The sized approximant chain relies on a runtime abort": the bottoms
  became 0 only when the program was `proven` *and* the re-run reached no
  bottom (`Sz.discharged`). tictactoe was proven but kept them; the re-run
  reached #0 and #13 on paths sizing set aside (`test.pick`,
  `step.next`/`stub.expand`). §10 says the bottom "is provably dead if
  the certificate is right". Since P7.6, every proven program's bottoms
  are 0.
- "The IC implements abort and abort-message readback": unchanged; the
  residual checks need it (the guard's refinements, reaching checks such
  as `nonex`'s `case`, unproven bottoms). The guard is the candidate for
  §10's "principled argument for a residual runtime abort", but it keeps
  Abort: its checks are ordinary checks.

**Done: P7.6, trust the certificate (2026-10-08), `e64b80a`.**
- `Sz.discharged`: when `proven`, main keeps `(reaching \ boundary) ∪
  opening` and every bottom is inert, with no re-run. `at.recursion`,
  `bottomed`, `everything`, `as.ran` and `opening.bottomed` are gone;
  `discharged` and `tidy` no longer take the main run's `Cfg` or `mx`.
- The risk accepted: if a real input takes a path sizing set aside and
  runs a recursion past its count, the session now ends with the IC's
  stuck error, `Generic Runtime Error: IC runtime: ICStuck "applied value
  is ICZero, not a function: 0"`, where it ended with `Aborted, recursion
  overflow (should be caught by other means) for rt: Just N`: still an
  error, but one that no longer names the recursion. A probe showed both
  (simpleplus sized to one iteration per site, `3 4`). No program in the
  repo or the corpus shows one: every display is unchanged.
- **Results:**
  - tictactoe loses its bottoms. `ic-meter-tictactoe` (`1 4 2 5 3`)
    5,938,558 → 5,927,480; the test game (`1 9 2 8 3`) 5,956,146 →
    5,945,068; `10` 1,011,148 → 1,009,350.
  - `port/tictactoe.compile`: 98,500 → 98,136 nodes.
  - Every other count is unchanged, the corpus included: the re-run had
    confirmed every other proven program.
  - Time (medians of 7 interleaved runs): tictactoe's whole run 3.10 →
    2.80 s, and `--certificate` about 0.45 s less on a loaded machine.
    README row 3.0 → 2.8 s (26×). Other rows unchanged (the re-run cost
    them 0.02–0.03 s).
- **Tests:** `size-erased` (guarded tictactoe: no Abort),
  `ic-meter-tictactoe` re-pinned; `port/tictactoe.ic-meter` and
  `.compile` re-recorded.

**Since the sizing proof (merged 2026-10-22): erasure is proven, not
trusted.** bend/SIZING-PROOF.md has the whole of it. In short:
- `bend/Sem.bend` is the core's meaning (strict, as the IC runs), and
  `bend/Check.bend` an erasure checker that runs main's watched witness
  symbolically over every input the guard admits.
- `bend/LAWS.bend` states six laws and `bend/PROOF.bend` proves them all:
  more fuel changes no answer; what runs answers as the erased witness;
  erasure and the counts change no answer where both runs give one; and
  if the checker proves main, no admitted input reaches an erased site.
- Sizing now erases bottoms and discharged checks only when the checker
  proves them too, within 2^28 evaluation steps (`Sz.check.work`).
  tc_ultra_minimal, simpleplus and the corpus are proven; tictactoe gives
  up and keeps its aborts (the user accepted that: D3), which undoes
  P7.6's results above for it (`ic-meter-tictactoe` is 6,016,132).
- `--certificate` lists `erasures in main:` and `erasures in the guard:`,
  each proven (with its steps) or kept (and why).
- Its tools are in section 10 (`check`, `fastdiff.sh`, `gate.sh`).

**Soundness:** classification is exactly as sound as sizing's path
exploration. That is the evaluation that already makes the program total,
so say so in the README line.

**Gate:**
- displays identical everywhere; the `simpleplus.*-abort` goldens keep
  their text;
- `tests/ic.bend:375` ("Non-exhaustive patterns in case") still fires;
- counts re-recorded with the reason.

### P8. A lower-level runtime: C, then x86-64 and the GPU (2026-10-27)

The user (2026-10-27), on the suggestion to build "a lower-level IC runtime
for Telomare ... all in x86 assembly": "Lets take into consideration that I
like bend and how bend runs. I want x86 assembly, but I also want it to be
a first term citizen run over GPU. Similar to how bend is able to run in CPU
or GPU." Then "Start this work", and, once master was in, "then we should
start to work on the low level runtime".

The shape chosen (Bend's own): one description of the net and its rules,
with every back end generated from or checked against it, rather than a
hand-written assembly runtime beside a separate GPU one. IC.bend is that
description and stays the meaning; the faster loops must leave its net
word for word.

**N1, done: the IC's loop in C.**
- `bend/effs/ic.c` (with `ic.js`) is `nt.reduce`, a Bend foreign effect
  (`bend guide effects`): IC.bend's `reduce` on the same Array<U32> net,
  eight words per agent, the same free list, the same LIFO pair stack,
  every rule but the stuck-making ones written as IC.bend has them. It
  stops at the first pair it leaves to Bend (a rule that makes a stuck
  value, whose message is a Bend String in Ctl's cold part; an applied
  `--fast` step, whose unroll is counted there; a pair with no rule), and
  `bend/Native.bend`'s loop fires that pair with IC.bend's `fire`, then
  calls the C again. Growing the net is done in C, as IC.bend's `grow`.
  The JS side fires nothing and hands every pair back.
- A def with a foreign body fails the proof gate ("N defs rely on unsafe or
  foreign code"), so Everything.bend must not import it. Main.bend's
  command takes its runner as a template (`~rt: Ss.Runner()`, Session's
  `start.by`/`answer.by`): `Main.main` passes `Ss.run.pure` (IC.run) and
  stays checked; `Native.main` passes `Native.run`. The flake's `telomare`
  and gate.sh's build are `bend bend/Native.bend`.
- `bend/tests/native.bend`: closed terms (abort, stuck, fuel, omega) and
  the tc, simpleplus and tictactoe sessions run both ways leave the same
  nets word for word (agents up to the bump, the control words), with the
  same results and interactions. The goldens (38) and the corpus (15/15)
  pass on the C build.
- Speed (Ryzen 7 3700X), from `--compile`d programs: the tictactoe game
  `1 4 2 5 3` 1.54 → 0.65 s; arith.tel (5.3 M interactions) 1.09 → 0.34 s.
  The C fires about 50 M interactions/s; a profile of the tictactoe run puts
  the C at about a fifth of the time and the rest in Bend's runtime
  (`WL_FID_EXIT` 20%, `term_drop` 14%): reading the .telc, the templates,
  readback, and a new 2^21-word net per guard run (`Ss.answered`).

**What makes the rest possible.** IC.bend's rules each consume the pair they
fire, so the interaction count does not depend on the order pairs fire in
(IC.bend's header) — unlike haskell-final's runtime, whose held calls
could be dropped unfired. That is the property a parallel runtime needs.
Two things are not local and need design first: guided copying
(`region`, dup-closure) walks a whole region of the net in one rule, and
the free list and label counter are global.

**N2, the first round done (2026-11-06).** A tictactoe `--ic` from a `.telc`
spent 60% of its time rebuilding the net's templates (collect, constants,
templates), so `.telc` version 10 stores them prepared, and a run decodes only
what it needs (the file grows, 265 → 458 KB for tictactoe); nets start at 2^15
words and grow, so a prologue's net per line costs almost nothing; `nt_apply`
is inlined, which removes a store-forwarding stall. tictactoe `--ic` 346 → 92 ms,
simpleplus 82 → 13 ms, the counts unchanged. The C loop is now about 70% of a
tictactoe `--ic` run, at about 30 ns per interaction.

**The rule table (2026-11-06): one description, as the shape above asks.**
Until now `ic.c` was a second copy of the rules, written by hand and checked,
and assembly and the GPU would have been two more.
- `bend/Rules.bend`: `act`, a total match on IC.bend's `Rule`, gives each rule
  as data (spend, delete, new agent, new label, wire, in IC.bend's order), and
  `apply`/`run` run it on IC.bend's net. Being total, a new rule in IC.bend fails
  to check until the table has it.
- `bend/dev/genic.bend` prints `ic.c` with its marked parts regenerated: the
  kinds and the dispatch (a literal table, from IC.bend's own `rule.of`) and
  the rules' bodies (from the table). The flake's `ic-generated` check and
  gate.sh's tests step fail when the file differs. To change them:
  `bend bend/dev/genic.bend -o /tmp/genic && /tmp/genic > ic.c.new && mv
  ic.c.new bend/effs/ic.c` (built since N3: interpreted, it runs out of
  stack).
- `bend/tests/rules.bend` holds the table to IC.bend's rules: the runs of
  `tests/native.bend` (its closed terms and its sessions), made both ways, must
  leave the same net word for word. So the chain is table = IC.bend (rules
  test), generated C = IC.bend (native test). This is testing, not proof: nothing
  proves `apply` equal to `apply.rule`, and the C stays outside the proof gate.
- What stays by hand in `ic.c`, because it is a machine and not a rule: the net's
  words (`alloc`, `delete`, `connect`, `grow`), `instantiate`, guided copying
  (`region`, one walk of a whole region), and the loop (which also holds the
  `--fast` step test, `nt_limit`, by hand). The table only names those. A new
  back end writes them once and is printed the rest.
- Cost: the printed C takes about 3% more cycles than the hand-written one
  (339M against 328M on tictactoe, under load) and 1% more instructions; why
  isn't known. `nt_dup_pair` stays out of line because inlining it added 5%
  instructions.
- `low-level-runtime.html` documents all this for a reader.

**N3, the first round (2026-11-18, on olimpo).** `nt_reduce` in x86-64
assembly: `genic.bend`'s part `x64` prints it from the same table, a
top-level `__asm__` block in `ic.c` (AT&T syntax), and `nt_reduce_run` calls it
on x86-64 (`nt_loop`; `TELOMARE_IC_LOOP=c` runs C's loop instead, and the
gate and the flake's tests run tests/native.bend both ways).
- The net's state lives in registers for the whole loop (Nt* %rbx, the
  agents' words %r12, sp %r13d, free %r14d, bump %r15d), which C can't keep:
  every store into the net's u32 words may alias Nt's u32 fields, and a call
  to `nt_grow` sits on every alloc's path. Nt's hot fields come first now, at
  offsets `ic.c` asserts.
- Each rule loads only what its steps read of the two agents (the printer
  reads it off the table), wires with the port arithmetic inline (a port p's
  word is p + (p & ~3) + 1), and allocs, deletes, spends and pushes inline.
  Instantiation (`nt_instantiate`, the machine's, 25% of a run) and guided
  copying (`nt_dup_closure` and `nt_region`, 14%) are printed by hand into
  the apply-ref and planned-dup rules, in registers too. Growing the net
  (`nt_c_grow`) and guided copying's two stacks (`nt_c_jobs`, `nt_c_vals`,
  realloc as before) stay C's, called through stubs that keep every scratch
  register, with the state written back to Nt and read again after.
- The rule table is the asm's own copy (`.Lnt_table`, from IC.bend's
  rule.of), each cell the rule or 128 plus the rule the other way round.
- tests/native.bend passes on both loops (the nets word for word, about
  370 s each); tictactoe's `1 4 2 5 3` gives the same output and 7,534,180
  interactions.
- Measured on olimpo (Ryzen 7 3700X, under the gate's load), tictactoe.telc
  `--ic` (`1 4 2 5 3`), user cycles of the whole run (perf stat, medians of
  7): C's loop 874 M (845 M before Nt's fields moved), C with
  `nt_alloc`/`nt_connect`/`nt_push` forced inline 759 M, the assembly 565 M
  (2.74 G -> 2.00 G instructions); wall 243 -> 167 ms. On the way: the loop
  and rules alone 619 M, with instantiation 583 M. fib21.telc 864 -> 790 ms
  (its run is mostly loading the 12.8 MB file and `term_drop`). The
  assembly is now 80% of tictactoe's run, `term_drop` 7%.
- Tried and dropped: a copy of the dispatch at every rule's end (threaded
  code, each indirect jump predicted from the rule before) ran 3% slower;
  widening Nt's u32 fields to u64 (so C could keep them) saved 1.4% of the
  instructions and no cycles; one table lookup for both orders of a pair
  (the cell's 128) changed nothing measurable, and stays.
- `genic.bend` must now be built to run: interpreted, it runs out of stack
  reading an `ic.c` this size (`bend bend/dev/genic.bend -o /tmp/genic &&
  /tmp/genic > ic.c.new`; the flake check and gate.sh build it).

**N3 on delfos (2026-11-19/20).** The first round was worked on olimpo and
left uncommitted (`~/src/telomare-n3`, and staged in `~/src/telomare` on
`1624a3c7`); it came to delfos as a patch (`~/telo-carry-n3`, with
`bend/dev/loadtime.bend`, an untracked dev tool that no longer checks: it
predates `.telc` version 12, and is not committed) and applied cleanly on the
`98c963c2` merge (branch `bend-n3`, worktree `~/src/telomare-n3try`). Checked
there:
- `genic` prints `ic.c` byte for byte (the x86-64 part included);
- the gate on that tree for what the assembly reaches (`~/telc/n3gate.sh`,
  `GATE=~/telc/gaten3`, inside `nix develop`, under `MemoryMax=11G`; 3 h 23
  min): the build; tests/native.bend 3 groups on the assembly's loop (808 s)
  and on C's (805 s), tests/rules.bend 3 on both (820 s, 825 s); goldens 68
  passed, 0 failed; lsp 3/3; perr 960 cases, 0 failures; corpus meters 17 and
  certificates 16 the same; proofs: open none, `--verdict`, NetProof and
  NetModel `--verdict` all ALL PROOFS CHECK. The other test files don't
  import Native.bend and passed on the tree without N3 (the merge's gate);
  `nix flake check` was not run;
- tictactoe.telc `--ic --meter` (`1 4 2 5 3`): the assembly, C's loop
  (`TELOMARE_IC_LOOP=c`) and the binary before N3 print the same, 7,534,180
  interactions.

Measured on delfos (i7-1160G7), tictactoe.telc `--ic` (`1 4 2 5 3`), on core
3, the three interleaved 5 s apart, medians of 7 (`~/telc/n3perf.sh`; user
cycles and instructions from perf stat, wall ms):

| | cycles | instructions | wall |
|---|---|---|---|
| the assembly | 577 M | 2.00 G | 152 ms |
| N3's C loop | 737 M | 2.74 G | 188 ms |
| C, before N3 | 760 M | 2.71 G | 191 ms |

with delfos otherwise idle (`~/telc/n3perf-idle.tsv`); under the gate's load
(`~/telc/n3perf-load.tsv`): 588 M, 743 M and 756 M cycles, 170, 246 and 246
ms.

So on this laptop the assembly saves about a quarter of the cycles and of the
instructions (olimpo's Ryzen: about a third of the cycles), and a fifth of the
wall time; N3's C loop is about where the C was before (3% fewer cycles, 1%
more instructions).

**N4, the first round (2026-11-20, on delfos).** The user's order: N4, many
cores, after N3. Branch `bend-n4` (worktree `~/src/telomare-n4`), on `bend`
at `795a383`. Three things came of it.

*How parallel a run is.* `TELOMARE_IC_LOOP=prof` (ic.c, "How parallel a run
is") runs C's loop and gives every stacked pair a generation, one past the
pair whose rule made it; the deepest generation is the run's critical path,
which no number of cores beats. Per call to the loop (delfos,
`~/telc/n4/profrun.sh`, `~/telc/n4/prof.log`):

| program | interactions | critical path | most at once | bound P=4 | P=8 |
|---|---|---|---|---|---|
| tictactoe.telc, a turn (`1 4 2 5 3`) | 1.2-1.5 M | 22-23 k | ~1,200 | 3.9 | 7.5 |
| simpleplus.telc `3 4`, main | 14,280 | 186 | 264 | 3.9 | 7.6 |
| fib21.telc (`~/telc/cmp`) | 9.5 M | 542 k | 36 | 3.7 | 6.5 |
| tree14.telc | 7.7 M | 393 k | 39 | 3.7 | 6.8 |
| corpus (casea, cases, ctall) | 0.1-0.5 M | 13% of it | ~30-90 | 3.3 | 5.6 |

So the guess that a run is mostly sequential was wrong: a tictactoe turn is
55-65 interactions wide on average, and 98% of its interactions fire in
rounds of 8 or more.

*The count depends on the order pairs fire in.* The same tool pops in
another order (`TELOMARE_IC_ORDER=bottom` or `random`, `TELOMARE_IC_SEED`):
every display stays the same (tictactoe, simpleplus, fib21, tree14, the
corpus but fact; random seeds 1-3, 51 runs), but the count moves where
guided copying runs: tictactoe's game 7,534,180 (LIFO) against 7,542,258
(bottom first) and 7,541,257-7,541,264 (random); simpleplus 17,919 against
17,973; casea 114,029 against 114,057; fib21, tree14, cases and ctall the
same. A dup-closure copies what is built when it fires; what is still being
built becomes a frontier Dup, copied pair by pair later (DESIGN.md §5:
guidance "costs performance, never meaning"). IC.bend's header said the
count does not depend on the order; that held for the rules, not for guided
copying, and the header now says so. So a run on many threads, whose order
is the scheduler's, cannot keep the one loop's count: **a decision for the
user** (section 8).

*A runtime on N threads* (`TELOMARE_IC_THREADS=N`, ic.c "Many cores";
unset, none of it runs). The same net and the same table: genic.bend prints
the rules a second time (`// <generated rules-par>`, flavor `FlPar`) over
the threads' primitives (`ntp_*`), with each kind's auxiliary ports
(`ntp_aux`, from IC.bend's arity). Each thread has its own bag of pairs,
free list, run of fresh agents (4,096 at a time), labels (65,536 at a time)
and share of the fuel (4,096 at a time). Before a rule, the thread takes
what the rule writes that is not its own: the two agents, what their
auxiliary ports are wired to by an auxiliary port (a neighbor whose
principal port faces the rule's agent is in no pair, and only that rule
writes its word), and for a dup-closure the region and the agents at its
frontier by an auxiliary port. Ownership is word 7 of the agent (a stack
word on one loop; in a threaded call the pairs are in the bags), holding the
owner and its epoch: a thread keeps what it took, so most rules take
nothing, and lets go of everything at once by moving to its next epoch (when
its bag is empty, or when two threads ask it at once). Taking another's
agent asks the owner for it (one word per thread), who lets go of that agent
between rules; a miss lets go of what the pair took, and of everything when
the owner's number is lower, so of two threads that want each other's
agents one gets on. A thread with 16 pairs or more gives the oldest half to
a pool when someone is hungry, letting go of their agents first. Growing the
net parks every other thread (wherever it is, a rule in progress included),
grows as C's grow does, and moves every thread's view. A pair left to Bend is
set aside and handed back stacked when no thread has work. When the fuel
runs out the threads stop and the rest of the call runs on the one loop
with what is left, so a run dies of fuel as it does there (at its own
count: see section 8).
`TELOMARE_IC_REPORT` times every call's loop (the threads' with fired,
missed, gives, stale, Bend's pairs). No stale pair was ever seen.

What it gives, delfos (i7-1160G7, 4 cores, 8 threads), the IC loop's time
summed over a run's calls (`TELOMARE_IC_REPORT`), medians of 5
(`~/telc/n4/n4bench.sh`, the variants interleaved 3 s apart, the gate's
binary, before the gate's other steps; delfos's desktop up, load under 1.2):

| loop, ms | asm | C | 1 thread | 2 | 3 | 4 | 8 |
|---|---|---|---|---|---|---|---|
| tictactoe.telc (`1 4 2 5 3`) | 113.6 | 142.1 | 192.2 | 116.1 | 103.5 | 96.5 | 101.2 |
| fib21.telc | 146.9 | 185.1 | 233.5 | 333.4 | 363.5 | 409.6 | 505.0 |
| tree14.telc | 123.2 | 157.2 | 197.6 | 270.2 | 304.4 | 352.4 | 435.6 |

(`~/telc/gaten4f/logs/bench.out`.) tictactoe's game counts 7,532,353 to
7,533,850 interactions on threads (7,534,180 on one loop), with 9 k (2
threads) to 42 k (8) missed takes; fib21 and tree14 count the one loop's
on every thread count, with 210-450 k missed takes.

On tictactoe 4 threads take 15% less than the assembly and a third less
than C's loop; 8 threads (two to a core) add nothing. On fib21 and tree14,
about 36-39 pairs wide, every thread count loses, and more threads lose
more: the pairs a thread gives away are entangled with what it works on, so
the threads keep asking each other for agents. One thread's loop takes a
quarter to a third longer than C's (`perf stat` on the whole run,
tictactoe: 947 M cycles and 3.6 G instructions against 731 M and 2.6 G):
the ownership checks, the bag and the bookkeeping; and it is C, not the
assembly. Tried and dropped, in order: a lock per agent per rule (a CAS for
each of about four agents a rule: one thread 382 ms, 2.2x C's cycles);
asking an owner to let go of everything (two threads with one pair each
livelocked); always_inline on the primitives (5% more cycles). Giving pairs
away only from 64 or 256 on trades one kind of run for the other: at 256,
fib21 took 217 and 255 ms on 2 and 4 threads (9-16 k misses) but tictactoe
151 and 164 ms; 16 is kept, for the wide runs.

So the first round is a threaded runtime that shows what the one loop shows
(the gate below) and pays only where a run is wide. What would make it pay:
links HVM2's way, where an auxiliary wire between two agents is one cell
that each end fills by an atomic exchange, so a rule never writes a
neighbor and adjacent pairs never conflict (a new representation of the net
for the threaded phase, converted at the call's ends, or for the net itself,
which IC.bend and the native test read); a switch to threads only when the
stack is wide; the threaded loop in assembly; and more cores (olimpo's Ryzen
7 3700X has 8, 16 threads).

Gated on delfos (`~/telc/n4/n4gate.sh`, `GATE=~/telc/gaten4f`, inside
`nix develop`, under systemd's `MemoryMax=11G`; 4 h 52 min), the steps the
change reaches, as for N3: the build; `genic` prints `ic.c` byte for byte;
tests/native.bend 3 groups on the assembly's loop (825 s) and on C's (817
s), tests/rules.bend 3 on both (825 s, 830 s); goldens 68 passed, 0 failed;
lsp 3/3; perr 960 cases, 0 failures; corpus meters 17 and certificates 16
the same; proofs: open none, `bend PROOF.bend --verdict`, NetProof and
NetModel `--verdict` all print ALL PROOFS CHECK. The other test files don't
import Native.bend, and IC.bend's change is a comment. `gate.sh threads`:
the corpus's meters show the oracle's displays on 2, 4 and 8 threads (14
each); of the IC's goldens on 4 threads, 15 passed and
`eal-refused.telc-ic` failed for want of its `.telc`, since the case list
lacked the `.compile` that writes it (eal-refused has no `.ic-compile`).
The list now has it, and the three `.ic-meter` cases it also lacked; those
five then passed on 4 threads, on the same binaries (`~/telc/n4/n4delta.sh`,
15 min; simpleplus's and tictactoe's `.ic-meter` with counts of their own).
So the script's last line, N4 GATE FAILED, is that one case. `nix flake
check` was not run.

**N4's count, settled (2026-12-01, on olimpo).** The user's decision
(section 8): `--meter` keeps a run on the one loop. On olimpo, tictactoe's
`.telc` game (`1 4 2 5 3`) with `--ic --meter` counts 7,534,180 on one
loop, on 4 threads and on 8.

**N5, the first round (2026-12-01, on olimpo).** The user: "N5 GPU (Vulkan
on olimpo)": olimpo's RX 580 (RADV POLARIS10, Mesa 26.3.1, Vulkan 1.4;
`shaderInt64`, `shaderBufferInt64Atomics` and `shaderSharedInt64Atomics`
true, `maxStorageBufferRange` 4 GiB - 1, `maxComputeSharedMemorySize` 64
KiB, subgroups of 64; VRAM 7.75 GiB, of it 256 MiB host-visible). What came
of it:

- `bend/effs/ic.comp`, a GLSL 4.50 compute shader: C's loop, the same
  words (the agents, the templates, the control state and guided copying's
  stacks in four storage buffers), its machine written by hand as ic.c's
  is, its dispatch (`// <generated dispatch-glsl>`, rule.of as a flat
  table) and rules (`rules-glsl`) printed by genic.bend (`genic
  bend/effs/ic.comp`; a flavor `FlGpu` of the printer that prints ic.c's
  rules), so the flake's `ic-generated` and `gate.sh tests` hold it to the
  table as they hold ic.c. One invocation fires one pair at a time in C's
  order: the net it leaves is C's word for word, the count the one loop's.
  It stops where C's loop does, and where the next rule could outgrow the
  buffers (C's grow is a count there: the buffer has the room and is zero
  past `cap`; the rule's worst case is checked first, `nt_fits`: guided
  copying at most two agents, four wires and ten stack words per agent that
  exists) or a dispatch's budget of pairs is spent
  (`TELOMARE_IC_GPU_BUDGET`, 2^18).
- ic.c, "The GPU": `TELOMARE_IC_GPU=FILE` (the shader in SPIR-V; `=1`, the
  package's `share/telomare/ic.spv`; unset, empty or `0`, off) runs every
  call's loop there. Vulkan is
  opened at run time with `dlopen` (`TELOMARE_IC_VULKAN`, else
  `libvulkan.so.1`, else the package's `lib/libvulkan.so.1`), its few
  declarations copied from vulkan_core.h (their layout checked against the
  header: sizes and offsets of every field used, and the constants, the
  same), so nothing new is needed to build or to run without it; anything
  missing says why once on stderr and the CPU runs the net. Buffers are
  host-visible and coherent (cached when the device has it); a call copies
  the net in, dispatches until the shader stops where C would, makes the
  buffers bigger when it asks (`GPU_ROOM`), and copies the words back,
  Bend's block grown as C's grow would have. `--meter` keeps it (its count
  is the one loop's). `nt_reduce`'s body is now `nt_step` (one turn), the
  same code. The buffers hold at most `TELOMARE_IC_GPU_MEMORY` MiB (1024):
  a net that outgrows it goes back to the CPU at the shader's room stop,
  which goes on as C does after growing (tictactoe at 1 and 4 MiB: the
  same output and 7,534,180 interactions). Why: on 2026-12-01 a test of
  512 copies of a net at once ran olimpo's RX 580 out of memory, and the
  display server (Xorg) died with it, ending the user's session.
- The flake: `icSpv` (glslang from `leanPkgs`), installed with a link to
  the Vulkan loader in the package; the dev shell has `glslangValidator` and
  sets `TELOMARE_IC_VULKAN`. `gate.sh gpu`: the native test (the net word
  for word against IC.bend's), the IC's goldens and the corpus's meters,
  all whole, on the GPU.

Measured (olimpo, tictactoe.telc `1 4 2 5 3 --ic --meter`): the same output
and 7,534,180 interactions, every one fired on the GPU (6 calls, 47
dispatches, 16 bigger buffers), in 34 s against the assembly loop's 0.17 s
for the whole run: about 4.5 us a pair, 300 times C's 15 ns. VRAM (the
host-visible 256 MiB) instead of system memory changed nothing (38 s), so
it is not the bus: one GPU lane walking a pointer chain waits on memory at
every step. A first try left guided copying to the host (a dispatch per
copy): 384,084 dispatches, 55 s.

What a second round could give, from N4's measurements: a tictactoe turn is
1.2-1.5 M interactions over a critical path of 22-23 k, 55-65 wide on
average; fib21 and tree14 36-39 wide. A GPU's step costs microseconds where
the assembly's pair costs 15 ns, so even a perfect parallel schedule, one
critical-path step per microsecond, spends about 23 ms on a turn the
assembly fires in about 20 ms, before any cost of claiming agents; and the
narrow runs lose by far more. So for one net at a time the GPU cannot beat
the CPU on today's programs; where it can is many independent nets at once
(a work-group each), which no command runs yet: the corpus, the goldens'
games, or a batch of sessions would have to be handed to it together.

**Next, in order:**
- N3 is a first round: the dispatch's one indirect jump and the net's
  scattered words are most of what is left. A turn is capped at 10M
  interactions (about 0.3 s), so today's programs gain little per turn.
- N4: the first round is in (above): opt-in, and a gain only where a run
  is wide. Its next steps, in the order they look to pay: links HVM2's way
  (an auxiliary wire as one cell each end fills by an atomic exchange, so a
  rule never writes a neighbor), threads only when the stack is wide, the
  threaded loop in assembly. `--meter` keeps a run on the one loop (the
  user's decision, section 8).
- N5: the first round is in (above), exact and 300 times slower than the
  assembly; a second round would batch independent nets (the user's call).
  What follows was the plan. The GPU, from the same C. Bend's own GPU targets are CUDA and Metal
  only. olimpo's GPU is an AMD RX 580 (Polaris, gfx803): no CUDA, and
  ROCm no longer supports it; Vulkan compute (RADV) runs on it, with
  64-bit integers (checked 2026-10-27), and OpenCL through Mesa's rusticl
  should (untried). **The user's decision (2026-11-18):** "Vulkan compute
  first, tested on delfos's Intel GPU; CUDA later from the same rule
  table". So N5's first back end is a printer beside genic.bend that prints
  the compute shader from Rules.bend's table, as ic.c is printed, checked
  against IC.bend by the native test; CUDA comes later from the same table,
  and only a rented NVIDIA GPU runs it (the user's OK each time). N5 stays
  last, after N3 and N4. The net's shape suits a GPU best for many
  independent nets at once (one session per work-group), less for one
  turn's mostly sequential net.
  - delfos's GPU, probed read-only 2026-11-18 (`nix shell
    nixpkgs#vulkan-tools -c vulkaninfo`): GPU0 is the Intel Iris Xe (TGL GT2,
    8086:9a40), Mesa 26.2.6's Intel driver, Vulkan 1.4.354. Its queue
    families have `QUEUE_COMPUTE_BIT` (with graphics, transfer, sparse); `shaderInt64` true,
    `shaderBufferInt64Atomics` true (`VK_KHR_shader_atomic_int64`),
    `shaderSharedInt64Atomics` false; `maxStorageBufferRange` 4 GiB - 1,
    `maxMemoryAllocationSize` 0x2e073dc00 (11.5 GiB, shared with the CPU),
    `maxComputeSharedMemorySize` 48 KiB. GPU1 is llvmpipe (CPU). Nothing ran
    on the GPU.

### P9. Master's EAL (2026-10-30)

The user (2026-10-30, after 25 Oct's "half the cpus on telomare"): get the
Bend version on par with master first, then design the low-level runtime
from Bend's side. What the port still lacks from master is its EAL
(`src/Telomare/EAL.hs`, 1,364 lines at haskell-final, 2,794 at
`98de497c`: `88acbdb4` … `9e7a58d1`, PR #157), the REPL's `:t`, and the
LSP. EAL is the big one, and the one the compile gate runs.

What master's EAL is, against the port's (haskell-final's):
- every DeferRef occurrence instantiates its body once, from a per-body
  template, and the tag carries the instance's interface (env, result,
  doors); dispatch only unifies, so there is no depth cap, polyvariance
  cap or variable budget;
- an interface cycle is rejected as self-application (`selfReferential`);
  an abort's value is bottom (`AbortedT`);
- the box discipline is faithful EAL: cumulative node depths, boxes
  through applications, projections and gate switches, data leaves,
  doors for duplicated captures;
- the constraints are solved exactly: presolve (zeros, lone summands,
  cycles, lower bounds), then sparse elimination and a dual simplex over
  the rationals, minimizing total leaf depth (`EALUnsatisfiable`);
- per-body passes run only when main fails; then let specialization
  (narrow, shallow, deep) retries before refusing;
- post-sizing guidance comes from a size-independent certificate of the
  unsized program (`inferEALFaithful`, `deriveSizedGuidance`), with
  `inferEALCompiled` as the fallback.

Plan, each step checked against an oracle built from `98de497c`
(`/tmp/bx/master98d`, `app/EalOracle.hs`, not in the repo: per program,
master's verdict, levels, bangs and per-body guidance before sizing,
faithful and after sizing):
1. `bend/Rat.bend`: exact rationals over Bend's native Nat (48 bits).
2. `bend/Linear.bend`: `solveLinear` (elimination, components, the dual
   simplex; master's primal two-phase simplex is unreachable there, since
   elimination leaves no equality with a variable).
3. EAL.bend rewritten to master's: the walk, templates, dispatch,
   presolve, the solve, the drivers.
4. Let specialization; the faithful certificate and the derived guidance.
5. tests/eal.bend to master's EALTests; README and section 7 updated.

**Status (2026-10-30, uncommitted):** steps 1 and 2 are written.
`bend/Rat.bend` (signed fractions in lowest terms over Nat) and
`bend/Linear.bend` (`Linear.solve`: rows from the equations, sparse
elimination in master's candidate order, components by first row, the
dual simplex with its lazy rows, deletions, Dantzig/Bland pricing, back
substitution, scaling) check, and give master's answer, values or the
blamed equations, on 600 random systems (`/tmp/bx/lin`: `gen.py`, master's
`solveLinear` through `app/LinOracle.hs` in `/tmp/bx/master98d`, 300
small and 300 with up to 60 variables and 90 equations).

A differential fuzzer runs beside it (`/tmp/bx/fz`: `gen.py` writes random
Prelude expressions as programs, `one.sh` runs master's `telomare` and the
port in five modes and logs where they differ). First findings, 600
programs: master's sizing crashes on `take`/`drop` (`getInputLimits eval,
unexpected` or `sizeTermM unhandled case`, a Haskell exception with a
stack trace) where the port reports cleanly; and `--fast` refusals by the
port's EAL ("applied value is pair, not code") on programs master's EAL
certifies, which step 3 should close.

**Step 3 under way (2026-10-30, uncommitted): `bend/EALm.bend`**, master's
EAL written fresh beside the port's `EAL.bend` (which stays the gate until
EALm passes the oracle). It is generated: the sources are
`bend/dev/ealm/p1.bend` (types, words, rendering) and `p2..p8.bdo`, and
`bend/dev/ealm/gen.sh` writes `bend/EALm.bend` from them (`acc.py`: the
state record's accessors; `bdo.py`: binds, below; `topo.py`: orders defs so
each follows the defs it calls). Done and checking (`--check-only`): the
state (one counter for bangs, type variables and tag classes, as
`esNextVar`; arrays that double), union-find over bangs and tags with path
compression, classes and `mergeClasses`, pairs, the unifier as one work
list (`unifyTauAt`'s cases in its order, `bindTVar` with `occurs`,
`unionTags`, `unifyTagInfo`, `resolveCapT`, `selfReferential`,
`deepShowTau`), `envUsageL`, `contractionSites`, `frameContext`,
`envOccurrence`, `pairOf` with doors, the walk as a machine of tasks and
frames (`viewNode`, `intrinsic`, `pairChild`, `chainLink`,
`instantiateBody`, `captureTemplate`, `instantiateTemplate`), and dispatch
(`resolveApplies`, `codeInfosOfCaptures`, `dispatchTag`), `presolve`
(p9: the four steps; `cycleStep`'s `stronglyConnComp` as two iterative
dfs passes in containers-0.7's exact order, checked equal to Data.Graph
on 400 random graphs, `bend/dev/ealm/test/scc-gen.py`), `solveConstraints`
(live numbers renumbered densely in ascending order into `Linear.solve`,
leaf-path weights, the check of every equation), and (p10) `walkTop`,
`virtualMainApply` and `goMain`'s result (top bang, defers, leaf depths,
body levels, `groundCaptureShapes`, main's shape).

**The main pass matches master on 1456 of 1456 programs** (2026-10-30):
the 1400 fuzz programs plus 56 hand-written ones (`test/corpus.txt`), 35
of which master's main pass refuses; same top bang, max level, main
shape, defer bangs, and every body's env bang, level and capture layout,
and on refusals the same message (type variable numbers included). The
oracle is `test/EalmOracle.hs` (an `ealm-oracle` executable added to a
scratch master 98de497c checkout: master's `runMain` alone, no
fallbacks); the Bend side `test/main-pass.bend` (build it with `-o`; it
reads `p1.rs` and `Prelude.tel` from its cwd); `test/par.py` runs both
over a corpus in parallel. 277 of the 1456 differ only in body hashes:
the port's lifted hash of some Prelude bodies (in `gcd`, `dMod`, `dDiv`
programs: FunctionIndex 119-121, 146-157, 172-183) is not master's,
while every EAL number agrees (`test/nohash.py` compares modulo hashes).
That is a Lift/Resolve parity gap of its own. Traced (2026-10-31, with
a show oracle printing master's `show (forgetL body)` per body,
/tmp/bx/master98d/app/ShowOracle.hs, against Lift.show): only the
locations inside an `AbortOrigin` reach the hashed text, and the port's
parser gives an application a point span (`L.at`, Parse.bend app.start)
where megaparsec's `captureSourceSpan` over `parseApplied` gives the
whole application, up to where the last token's `sc` stops (spaces,
tabs and comments, not a newline). `abort "Undefined"` in Prelude's
dDiv (line 85) is 85:21-85:38 in master, 85:21-85:21 in the port, and
every body reaching dDiv inherits the difference. The fix is a token
end (`sc`'s stop) from the lexer and the span at app.done; case
aborts (`caseLoc`) likely want the same. It shows in a refusal that
names a body by hash (DependencyFailed). Fixed 2026-11-02 (`0cf4a8b0`):
Parse.bend's `app.done` stretches the application's span to the next
token's `ws` (where the same-line space consumer stopped) and
`case.done` the case's to the next token's start; `eal-lift-udt` now
expects master's digest (`c39805f1…`, from `test/HashOracle.hs`).

Then (p11-p13, same day): `summarizeBody` per body behind `withDeps` (a
memoized machine over the reference DAG, short-circuiting as the lazy
Haskell does), `specializeLets` (a CEK-style machine: control stack of
term/body tasks and continuations, value stack; paths as "L"/"R" strings
so string order is the list order), the narrowed/shallow/deep fallbacks
(`errorBodies`, `reach`, `pointedAt`), `inferEALLifted`'s main verdict
(`lifted.main`) and `certifyMain` (`certify.main.full`, with
`allDataShape`). **All 35 programs master's main pass refuses match**:
master's `pre` verdict, its result and `certifyMain` (33 certify through
a fallback, one refuses as a failed dependency, one as data through and
through). The spec oracle `test/SpecOracle.hs` prints master's
specialization (sizes 134/21/20 shallow and 185/72/22 deep on the first
of them, equal to the port's). `test/certify.bend` is the harness.

A performance lesson: presolve's `cycleStep` blame note ("[cycle ms
through touching]") lists every live equation touching the cycle; built
eagerly per equation it is quadratic (a specialized program of 95K
equations took >300s; master builds it lazily and almost never shows
it). Now a placeholder (\1 n \2) stands in the blame, the notes are
kept in the state (`cn`, built in one pass per round), and they are
expanded only when an error is returned (`err.expand` in `rm.err`).
The same program's fallbacks now take ~17s (master ~7s).

EALm is the gate since 2026-10-31 (Main.bend imports it as `EM` at the
`certify` sites: compile, --fast, the guard; Session.bend kept the old
`EAL.layouts` for the IC until 2026-11-03, below, since swapping those in
changes the goldens' IC step counts). Goldens with it: 54/54. The 65 programs the
old gate refused under --fast give master's output.

Its speed on tictactoe (main pass certifies, no fallback): `--compile`
took 65s (old gate 4s, master 25s), of which 61s in `Ln.solve` (perf on
the `bend -o` binary: `perf record -e cpu-clock`; symbols are
`WL_FID_<MODULE>_<DEF>`). The system: 21707 rows over 21324 variables,
15781 eliminated, fill-in 55K -> 214K entries, one 14237-row component
for the dual simplex. Fixed in Linear.bend (each change checked equal to
the old Linear on /tmp/bx/lin's 600 systems, 249 of them failing, blame
lists included), now 11s:
- no blame on the success path: a substituted row kept `fj ++ from`
  (1.2M equation numbers in all); now `solve` runs without blame and
  redoes a failing system with it (`solve.re`);
- no copies: `Array.get` of a row or a list copies it, `Array.swap`
  moves it (`e.row.take`, `t.tr.take`, `t.cols.take`); lengths, equality
  flags and per-variable counts sit in arrays beside the rows;
- the sorted-list merges compared heads by passing the tails to a
  helper (`u.heads(xr, ...)`), a copy of the tail per step: quadratic.
  They carry the heads now (`u.union.on`, `cf.sub.on`, `en.on`, ...);
- a variable's rows and a column's rows are unordered supersets (join at
  the front, leave lazily; the counts are exact, readers skip stale
  rows, the pivot column is sorted and made unique when read): pick takes
  the shortest row, lowest number on a tie, which is the old order's
  choice;
- `cf.sub3` substitutes and reports the cancelled and new variables in
  one pass.

The corpus's `arith.tel` is beyond master's EAL (found 2026-11-02, when
the first full gate with EALm was killed at 12G on it; with the old gate
it took 2s). `dFactorial` makes main's pass refuse (code vs data at
Prelude:112:19), the narrowing finds nothing to substitute, and the
shallow specialization multiplies the system: with one rational check
beside the factorial (`b (dEqual (dFactorial 5) 120), b (rEq (rPlus ...)
1 1)`), 31,620 variables and 9,561 sum equations become 2,209,473 and
738,636 (master's walk: 14s, 2.2G; its whole verdict 35s). With all
eighteen checks master's `certifyMain` is killed at 5G, and master's
plain `telomare arith.tel` at 8G after 41s, so there is no oracle answer
to match. The port's systems are master's to the variable where both
finish (the rPlus check's main walk: 25,097 variables, 7,896 equations;
the factorial's shallow walk: 116,770 and 39,867), but it holds about
2.3KB per variable to master's 1KB and is killed at 6G on the two-check
program. So the corpus
split it: `arith.tel` keeps the other seventeen checks (main's pass
certifies them: master 6s, the port 9.9s and 660M with the IC run) and
`fact.tel` has the factorial alone (shallow, 94 bodies: master 1.6s, the
port 4.1s); their references are master98d's (`telomare P.tel` and
`--certificate`, with the status line). The port's memory per variable
is the thing to work on if a bigger program needs the shallow reading.
`bend/dev/ealm/test/fbtime.bend` times the phases (main, the narrowing's
index, shallow/deep with their passes, and the walk alone with its
counts), one line per phase. Run it under `stdbuf -o0`: a run the OOM
killer stops loses its buffered output, and the phases before the one
that died look as if they had died too.

**Committed 2026-11-02** (local, unpushed), after a full gate on the
tree (`GATE OK`: goldens 54/54, corpus meters and certificates same on
16, proofs open none): `b9589adf` Rat and Linear, `09cc2d14` EALm as
the gate, `0cf4a8b0` the application and case spans, `f0af40ba` the
REPL's `:t` (master's `renderEALVerdict`; equal to master's on 28
expressions), and fixups of the dev commit (the corpus split,
`bend/dev/ealm`) and of this file. `bend/dev/ealm/test/` also keeps
the scratch oracles' sources (`*Oracle.hs`: add them to a checkout of
master `98de497c` under `app/` and apply `master98d-cabal.patch`, which
declares them as executables), `lin/gen*.py` (the Linear systems) and
`fz/` (the differential fuzzer: `one.sh` expects master's binary at
`/tmp/bx/oracle98/telomare`), since `/tmp/bx` does not survive a
reboot.

**Post-sizing (2026-11-03, 075af0ef; gate1103d `GATE OK`: every test group,
goldens 54/54, corpus meters 17 and certificates 16 same): `bend/dev/ealm/p14.bdo`**:
`CodeGuidance` (`G`: index, `envUsageL`, env bang, level, speculatable
via `unsizedIn`, capture layout), `EALLiftedResult` (`LR`: the guidance,
the failing bodies, main's verdict), `inferEALFaithful` (`faithful`:
master's `faithfulProgram`, two-link chains and refinement checks under
their own keys, then the uniform reading, `uni`, through `located`,
`narrowed`, `specialized`), `deriveSizedGuidance` (`derive`: images and
preimages of the bodies under the sizing substitution, main's image
equal to the sized main), `certifiedProgramFrom` (`certified.program`,
`inferEALCompiled`'s fallback `lr.full`), master's `bodyResults` under a
refused main (every body a root of the withDeps verdict machine, p11's
`vq`, which now records each body's failing dependency at n + 3 + r),
`renderRefusal` (`refusal`) and `programPlan` (`lr.plan`). Lift.bend
gained `LAborted` (master's `AbortF`, so a sized abort hashes as master's
does) and `lift.expr` over Co.V; IC.bend's `lifted`/`code.of` take the
origins so the IC keys its bodies by the same hashes.

The session now runs under master's layouts: Session.bend `layouts.from`
and `plan.from` (run, the counts, and master's sized program,
`Sized.plain`), used by Main's `--ic` run (`admitted`: a refusal is
printed and exits 1, as master's `withICPlan` dies), `--compile`'s
artifact, and the tests. The session runs `Sized.expr` (plain with what
sizing discharged erased); bodies plain shares with it run under these
layouts, erased ones under none. Deriving over `expr` itself never
matches once a check is erased, and the fallback inference over a sized
program is what the faithful certificate exists to avoid (natudt's ran
out of 10G). The guard (a port extension) still infers over its sized
program (`Ss.layouts`).

Checked against master's `cert-oracle post` (test/CertOracle.hs: the
faithful verdict, the derivation, certifiedProgramFrom's verdict and every
body's guidance with its hash; the Bend side test/post.bend,
post-all.sh, post-cmp.py): the same on the 18 golden and corpus programs
both finish, hashes included (fact: the refusal and its 82 bodies'
guidance); arith and ratarith run both out of 8G; rat: the port's
faithful reading takes 416s and 9.1G (master 115s, 3.2G: the main pass
fails, the narrowing finds nothing, the shallow specialization certifies
over 1,647,787 variables and 555,472 equations, the walk alone 140s and
8.5G against master's 80s).

IC counts with master's layouts (the port's records re-recorded): casea
817,555 -> 601,564, cases 3,833,408 -> 2,932,561, ctall 2,453,990 ->
1,799,750, ctstr 3,001,547 -> 2,193,112, tictactoe `1 4 2 5 3` 6,180,262
-> 5,454,169, rat 85,217 -> 78,846; up a little: casei 9,704 -> 9,814,
natarith 49,430 -> 52,522, natudt 601,286 -> 603,094, simpleplus `3 4`
44,344 -> 44,390, nonex 13,445 -> 13,458, qual 632 -> 635; tc 146 and
patlam 2,702 unchanged. The artifacts' bytes change with the layouts
(the `*compile` goldens re-recorded into `port/`). `--ic` on `fact.tel`
is refused with master's message byte for byte (`fact.hs-ic`, master
98de497c's `--ic --meter`), and on arith and ratarith runs out of memory
as master's does: the gate's corpus now runs their plain run against
`P.hs-run` (gate.sh), and the IC on those three no longer runs.

Blame reasons are values now (`Why`, p1.bend: a message by number, a
text, a duplicated capture's path, or a presolve derivation of another
blame), rendered only when an error shows them: presolve derived a
string per equation per round. The main pass matches master's on all
1456 programs after it, messages included (par.py). The walk on rat's
shallow system: 140s -> 110s. Its memory did not move (8.5G), and why
the walk holds ~5KB a variable is open: replacing every reason by "" (or
by the constant 0) gives 5.9G, by its message number 8.5G, which
suggests the runtime's sharing rather than the reason's size (to look
into with bend2's comp.ts). `fbtime.bend` has the faithful phases now
(fwalk fmain fnarrow fshallow fdeep fshwalk fdpwalk faithful), and
master's cert-oracle fwalk fmain fshwalk fdpwalk to compare.

**Step 5, the tests (2026-11-03): `bend/tests/ealm.bend`** is master's
EALTests (`98de497c`, test/EALTests.hs: 33 cases) on EALm.bend, a line a
case with master's assertions: deferBang, ealMaxLevel and ealTopLevelBang
(`EM.lifted.main`), ealGuidance's Rights and Lefts (`EM.lr.full`: guide and
fails, the capture layouts, speculation), contractionSites of envUsageL
(`EM.sites`, `EM.usage`), and over the Prelude the verdicts before and after
sizing (compileUnitTest as `Sz.size` with no cap; inferEALCompiled over the
lifted `Sized.plain`). All 33 pass (2 s, 42 MB); nix/bend.nix's `ealm` list
and the gate's tests run it. `tests/eal.bend` stays: it is haskell-final's
EALTests on EAL.bend, which the guard and the counts still use.

Next: the memory and time of the shallow reading (rat), the guard's
layouts by the same derivation, then the README and section 7.

**Bend 0ba4e5e (2026-11-03, the user: "update bend in telomare and
ana").** flake.lock's `bend` moved from 09-29's 2.0.39 (`018751270e80`)
to upstream's head `0ba4e5ec` (11-03, 315+ commits). One change broke
the build: the C runtime's `io_eff` lost its third argument (`need`),
so `bend/effs/ic.c` registers `nt.reduce` with two
(`io_eff(CID(nt.reduce), nt_reduce_run)`; clang: "too many arguments").

**The guard under master's layouts (2026-11-03).** The guard was the
last user of the old inference (`Ss.layouts`, inferEALCompiled over its
sized program). It now gets its layouts as main does: `Ss.guard.from`
(its run, counts, sized and plain programs) through `layouts.from`, the
derivation from its faithful certificate. Main.bend keeps the guard as
`Guard{run, sized}` (`guard.prog`); the tests (telc, fast, ic) build
sessions with `Ss.session`. Goldens' counts did not move (simpleplus
`3 4` 44,390, tictactoe `1 4 2 5 3` 5,454,169, the test game 5,482,566).

**A refused line hung (found and fixed 2026-11-03).** Since the session
ran under master's layouts (075af0ef), a line the guard refuses was
answered by master's program prepared on the spot with `Ss.prepared`:
inferEALCompiled over the sized program, at the session boundary, on
every refused line. On simpleplus that is cheap (its `9 a` golden
passed); on tictactoe's `10` it ran for minutes (killed at 300 s;
gate1102b's binary, before 075af0ef, answered in 8,915,326 interactions).
Now `Ss.session` prepares master's program once, under main's layouts
(the ones compiling gave master's sized program), and `Prog.full` holds
the prepared program: `10` ends with master's reference message,
`invalid input (from refinement check at tictactoe:68:30)`, in 8,790,010
interactions, ~1 s from a `.telc`. Master's own `--ic` on `10` dies with
`ICFuelExhausted 10000000` after about 100 s. The golden
`tictactoe.ic-abort` (`10`, `--ic`) pins it: `expected/` is master's
98de497c, `port/` the port's.

Bend 2 rules learned writing it (each cost a failed check):
- a match or a tuple destructure takes only a def's parameter, or a field
  of an enclosing match; a call's tuple result needs a def of its own (so
  `bdo.py`: `(s: S, +x: U32) <- call(...)` makes the rest of the block a
  continuation def taking the live variables and the result);
- parameters are scrutinized left to right: after one is matched, an
  earlier one (or an earlier match's field) cannot be;
- a let before a match of a parameter is refused;
- a def is used only below it, and recursion is direct only: a loop whose
  body needs a bind is a machine (`loop(fuel, step(...))` with the step a
  non-recursive def returning the next state as data);
- a self-call must shrink its first changing argument (put the list or
  the fuel first);
- `+x: T = Con{...}` needs its annotation (an unannotated constructor let
  cannot be inferred), and `+` lets only for Data;
- `Bool.pick` is strict: never put recursive calls in both branches.

## 5. Reference: what the research found

Gathered 2026-10-01 by reading `haskell-final` and `bend/`, so the next
machine needn't redo it. Read Haskell with `git show haskell-final:PATH`.

### 5.1 haskell-final `--fast` (`src/Telomare/Fast.hs`, 551 lines; CLI in `app/Main.hs`)

**CLI:**
- `data Mode = Sized | IC | Fast (Maybe Int)` (Main.hs:52-62). The parser
  (104-117) makes `--fast` and `--ic` alternatives.
- Both together fail with ``Invalid option `--ic'`` plus usage, exit 1.
  `--fuel` without `--fast` fails with `Missing: --fast`, exit 1.
- Help: `--fuel N  Cap on applications and unrollings per iteration under
  --fast (default 16777216; 0 for no cap)`.
- A `.telc` path is checked first; otherwise `Fast fuel -> runFast`
  (149-154).
- `runFast` (292-304):
  - `--compile` → `die "--compile sizes the program, so it cannot be combined with --fast"`.
  - `--draw-net` → `die "--draw-net draws the IC net; combine it with --ic"`.
  - `--certificate` → `staticReport Nothing Nothing`, which prints
    `iterations: not inferred, because this program was not sized.` /
    `  Nothing here says it terminates. Compile it without --fast for that.`
    (Certificate.hs:54-56). It has no correspondence paragraph and does no
    EAL check on this path.
  - Run or meter → `compileFast`, then `runFastLoop`. With `--meter`, after
    `hFlush stdout`, it writes `renderFastMeter` to stderr.
- `--fast` on a `.telc` prints
  `note: --fast does not apply to an already-compiled program` and runs it
  sized.

**`compileFast`** (479-497):
1. Parse and expand the modules. Errors read `"Error in module X:\n" <> err`.
2. `main2Term3` (the port's `cert` until P3) → `certifyMain`; a failure renders as
   `renderEALError`.
3. It **runs `main2Term3let`** (= `run`) through `term3ToFast (ownerMap
   modules)`, with no sizing, no `inferEALCompiled` and no static checks.

**`term3ToFast`** (502-526) maps 1:1 to `FastExpr`, except:
- `Term3Unsized tok` → `FUnbounded (RecursionSite tok anno owner)`;
- `AbortedF` → `Left "an already-aborted term in the source"`;
- a checking wrapper → `FSetEnv (FPair performTC (FPair tc c))`, where
  `performTC = FDefer (FSetEnv (FPair (FSetEnv (FPair FAbort (app (FLeft
  FEnv) (FRight FEnv)))) (FRight FEnv)))`. That is the port's
  `remove.checks` closure.
- `FDefer` drops the function index.

**`ownerMap`** (533-551) maps the `(file, offset)` of every `SourceLoc` in a
top-level binding's body to `"Module.def"`. The first one wins.
`GeneratedLoc` falls back to its parent, and an unknown owner prints `?`.

**Types** (93-129):
`RecursionSite{rsToken, rsLoc, rsOwner}`, ordered by token;
`FastExpr = FZero | FPair | FEnv | FSetEnv | FDefer | FGate | FLeft | FRight | FAbort | FUnbounded RecursionSite`;
`Value = VZero | VPair | VDefer FastExpr | VGate | VAbort | VAborted BasicExpr | VRec RecursionSite Value`.

**Unrolling:**
- `FUnbounded site` in env `VPair trb _` gives `VRec site trb` (354-357).
- Forcing it (278-283) counts an unroll and returns
  `VPair (VDefer approxBody) (VPair (VRec site trb) trb)`. The ladder is its
  own recursion slot: an infinite limit with no aborting base.
- `approxBody = approximantStep app iteFast slot` (296-300, IR/Recursion.hs:10-14)
  means `if t i then r recur i else b i`, with env
  `(i,(recur,(t,(r,(b,0)))))`.
- `iteFast s t e = FSetEnv (FPair (FSetEnv (FPair FGate s)) (FPair e t))`.
  This is the **strict shape**, but `evalFast` pattern-matches exactly that
  shape and evaluates only the chosen branch (339-346). That laziness is
  load-bearing, and it applies to every user `if` too.

**Fuel** (243-275):
- `defaultFastFuel = 2^24`.
- Fuel is charged per `VDefer` application (`tickApply`, including main's)
  and per unroll. Gates are counted but not charged.
- It is **per iteration**: `runEval` runs afresh for each main call (441).
- On exhaustion it prints on **stdout**, exit 0, and keeps the partial
  meter:
  ```
  runtime error: out of fuel after 16,777,216 applications and unrollings.
  This run is not sized, so nothing proved it terminates. Raise the cap with --fuel N, or lift it entirely with --fuel 0.
  ```
  The number has thousands separators (`commaInt`).
- Stuck: `runtime error (stuck): <why>`.

**Meter** (`renderFastMeter`, 162-196), on stderr. For simpleplus with
`3 4`:
```
function applications (measured): 2,479
gate selections (measured):       83
recursion unrolls (measured):     110 across 4 sites

  site   source            function          unrolls
  #1     Prelude:48:23     Prelude.foldr     48
  #0     Prelude:30:18     Prelude.dMinus    40
  #2     simpleplus:12:42  simpleplus.doAdd  12
  #3     simpleplus:12:28  simpleplus.doAdd  10

Unrolls are totals over the run, not depths, so they are not the same
measurement as --certificate's per-instantiation iteration counts.
```
- Rows are sorted by (−unrolls, `"#tok"`). The site column is `padRight 5`;
  the source and function columns are as wide as their longest entry;
  gutters are 2 spaces.
- Source is `renderLocTagCompact` (`file:line:col`). The count says "1 site"
  or "N sites". The table is omitted when there are no sites.
- tc_ultra_minimal: applications 19, gates 2, `2 across 1 site`, row
  `#0  tc_ultra_minimal:6:25  tc_ultra_minimal.main  2`.
- tictactoe: stdout byte-identical to `expected/tictactoe.run`; 69,252
  applications, 7,782 unrolls across 14 sites.
- The README at haskell-final shows 2,560 applications for simpleplus,
  which is stale.

**Aborts:**
- An aborted value is a value that can be discarded. It propagates through
  projections, `SetEnv` heads and gate scrutinees, and is never thrown.
- `findAbort` finds the leftmost abort anywhere in the result, state
  included, and prints `"runtime error:\n" <> show (AbortRunTime e)`.
- A result of `VZero` prints `aborted`. A display that isn't a string
  prints `error converting display value`.
- EOF ends quietly with exit 0.

**Tests at haskell-final:**
- `ConformanceTests.hs:31-38`: the fast transcript equals the sized one
  (simpleplus `["3 4"]`, tc_ultra_minimal `[]`).
- `ResolverTests.hs:436-438`: tictactoe `1,9,2,8,3`.
- `RunModeTests.hs`:
  - 90-111: the base case doesn't demand the recursive branch (fuel 100,
    result `(0,0)`, 1 unroll);
  - 113-122: unrolls are counted per site;
  - 124-133: it runs a program sizing rejects
    (`unbounded-input-recursion`, `["a"]`);
  - 135-144: the fuel cap (20 runs out; uncapped finishes);
  - 146-160: the unsized static report.

No golden case uses `--fast` or `--fuel`.

### 5.2 haskell-final `.telc` (`src/Telomare/Artifact.hs`, 348 lines)

**Record:** entry, source hash, report (`SizingReport`), certificate (the
rendered static report, with no `source hash:` line), expr
(`CompiledExpr`), `Maybe ICCertificate`, capture layouts
(`Map Digest CapShape`).

**Encoding:**
- Ints are int64 **little-endian**. A string is an int64LE byte length
  followed by UTF-8.
- Maybe is byte 0, or byte 1 then the payload; on read, any nonzero byte
  counts as Just.
- A list or map is an int64LE count, then its elements in ascending key
  order.

**Byte layout:**
```
"TELC" (54 45 4C 43) | int64LE version = 4
string entry | string sourceHash (64 lowercase hex) | string certificate text
report: map<token int64, Maybe int64 count> ; map<token int64, LocTag> ; int64 budget (65536)
expr, preorder, tag per node: 0 Zero | 1 Pair a b | 2 Env | 3 SetEnv x | 4 Defer int64 fnIndex, x
                              | 5 Gate | 6 Left x | 7 Right x | 8 Abort | 9 Aborted basic   (basic: 0 Zero | 1 Pair a b)
Maybe ICCertificate: method byte (0 ICAnalyzer | 1 ICCompositional), then 3 SpaceBounds (agents, ports, work/pending)
   SpaceBound = list<Affine>; Affine = map<Integer,Natural> coeffs + Natural const,
   with Data.Binary's put (BIG-endian): Integer = 0 + int32BE | 1 + sign byte + [Word8] (int64BE length, LE magnitude);
   Natural = 0 + word64BE | 1 + [Word8]
map<digest (string, hex), CapShape>: 0 Data | 1 Code | 2 Other | 3 Pair a b
LocTag (267-284): 0 Source span (Maybe string file; start, end = 3 × int64 line, col, offset)
   | 1 Generated string label, Maybe LocTag parent | 2 Builtin string | 3 Runtime | 4 Decompiled | 5 Unknown
```
`Core.V`'s ten constructors are in this tag order (Core.bend:16-26).

**Source hash** (`sourcesHash`, 102-110):
- SHA-256 of the UTF-8 of
  `concatMap (\(n,c) -> show (length n) <> ":" <> n <> show (length c) <> ":" <> c)`
  over the modules sorted by name. Lengths are in code points; the result
  is lowercase hex.
- The modules are the entry plus everything it imports, read from the cwd
  as `M.tel`.
- Golden prefixes: tc_ultra_minimal `a2a06b3bc4b3`, simpleplus (with
  Prelude) `b5486d3e7461`, tictactoe `1309be3f2e02`.

**Messages** (stderr, exit 1, via `die`, so `path: err`):
- Version: `X.telc: this artifact is version N, but this telomare reads version 4; recompile it from source`.
- Magic: `not a telomare artifact (bad magic number)`.
- Decoding: `not a readable telomare artifact: <err>`.
- Staleness (`warnIfStale`, Main.hs:203-212), only when `entry.tel` exists
  in the cwd:
  `note: the sources have changed since this program was compiled; recompile it to pick the changes up`.
  It then continues.

**CLI:**
- `--compile [-o|--output FILE]` is an alternative to `--certificate`,
  `--meter` and `--draw-net`. The output defaults to
  `replaceExtension file ".telc"`.
- With `--ic`, it first prints the IC certificate on stderr.
- It prints `wrote <path> (<nodeCount> nodes, sources <first 12 hex>)` on
  stderr, exit 0, with `nodeCount = cata (1+sum)`.
- `runArtifact` (167-199):
  - `--compile` → `X.telc is already compiled`;
  - `--certificate` → the stored text;
  - a plain run uses the reference evaluator;
  - `--ic` prepares under the stored layouts;
  - `--ic --certificate` prints the stored IC certificate, or recomputes it.

**Goldens:**
- Nine cases (`test/golden/cases` lines 22-24, 38-40, 53-55), all with
  `--ic`: `P.ic-compile`, `P.telc-ic`, `P.telc-ic-certificate`. All are
  excluded from `goldenPatterns`.
- `ic-compile`'s stderr is the IC certificate, then
  `wrote P.telc (881 / 23866 / 98610 nodes, sources a2a06b3bc4b3 / b5486d3e7461 / 1309be3f2e02)`.
- The written files are recorded as `--- files` lines (`sha256 size path`):
  `11994ea3…f7f2 4102`, `df8baa2a…3640 93765`, `0b753b81…1e 127369`.
- `telc-ic` equals `P.ic`.

**Tests at haskell-final:**
- `RunModeTests.hs:33-85, 177-183`: round trip, decoded run, garbage →
  "magic", hash properties, node count.
- `ICSpaceTests.hs:116-132`.

### 5.3 Aborts in the port

**Producers.** Split never builds `CAbort`; every user abort is a `CCheck`:
- `x : v = e`: Parse `FDefChecked` (Parse.bend:659-664) → `SCheck`
  (Expand.bend:593-598) → `TCheck` (Lower.bend:491-495) → `CCheck`
  (Split.bend:334-338).
- Prelude `abort = \str -> let x : (\y -> (1, str)) = 1 in x`
  (Prelude.tel:111-112): a check that always fails.
- `assert = \t s -> if not t then (1, s) else 0` (114): a validator.
- The UDT validator's `else abort "not T"` (Expand.bend:209-217).
- Pattern lambdas: `abort "buildMultiLambda: pattern not reached"`
  (Expand.bend:350-354).
- `case`: `if 1 then __case_abort "Non-exhaustive patterns in case" else 0`
  (Desugar.bend:542-548; the alias is at 86-90, and the pruner keeps
  `abort` by name, Resolve.bend:90-91).

**In sizing:**
- `E.remove.checks` (Expr.bend:158-178) makes each check the closure
  `refinement.tc` (function index -10), `Abort (tc c)` applied to c. It is
  applied at Size.bend:1038 and 1059-1060.
- The chain's bottom is a closure with index -9 that aborts with
  `(0, tok)` (Expr.bend:145-156). A site sized to n gets n+1 links
  (Size.bend:966-992).
- Sizing's internal aborts:
  - `step.over` → `(0,tok)` (451-460);
  - `test.var` → `(3,tok)` (413-432);
  - `abort.var` → `(2,0)` (514-519);
  - the tag builders are at Expr.bend:121-129.
- `abort.on` (521-534):
  - on 0, the identity closure (index -11);
  - on a pair, `XAborted{trunc}` (462-470);
  - on an input variable, AbortAny;
  - on a superposition, each side (752-758).
- `fail.of.abort` (900-909): `(0,t)` → FuelExhausted, `(2,0)` → AbortAny,
  `(3,t)` → UnboundedInput, and `(1,s)` is ignored.
- `fold.aborted` (944-957) looks only at tags 0, 2 and 3.
- The limits pass assumes every check passes (660-661).
- Nothing re-checks the chain bottoms after sizing.

**Tags** (the message's left component):
- 0: recursion, with the token;
- 1: user, with the string;
- 2: any;
- 3: unsizeable, with the token.

They are unprotected: a validator returning `(0,n)` shows as a recursion
overflow.

**Core:** `VAbort` and `VAborted{D}` print as `!` and `?`. `E.core` turns a
non-data message into `Leftover`.

**IC:**
- `CdAbort`/`CdAborted` (IC.bend:31-32); agent kinds abort=6, aborted=9,
  scrut.abort=15 (226-254).
- Applying Abort waits for its argument (`RAwaitAbort`, 738, 1684):
  - on 0, template 2, the identity (1696, 2162-2166);
  - on a pair, `RAbortPair` (1287-1293);
  - on something that isn't data, it is stuck (1284-1285, 1700).
- Aborted values pass through (711-720, 1249-1252), and are split, erased or
  duplicated (1320-1337, 1360-1365, 1384-1393).
- Readback truncates in data mode (2479-2496, 2520-2536, 2550-2551).

**EAL:** Abort is a builtin tag (EAL.bend:359) with an identity
continuation (3000-3022).

**What the user sees** (Session.bend):
- `aborted` (53-69) finds the leftmost `VAborted` anywhere in the result,
  under Defer too.
- `value` (122-127) prints `runtime error:\nAborted, ` plus
  `abort.message`, on stdout, exit 0 (Main.bend:227-230).
- `abort.message` (34-44) gives one of:
  - `recursion overflow (should be caught by other means) for rt: Just N`
  - `user abort: <text>`
  - `user abort invalid data: <Fix…>`
  - `user abort of all possible abort reasons (non-deterministic input)`
  - `unexpected abort: <Fix…>`
- A result of 0 prints `aborted`.

**Goldens with abort text:** `simpleplus.run-abort` and `simpleplus.ic-abort`
(input `9 a`):
`enter two digits separated by a space` / `runtime error:` /
`Aborted, user abort: invalid input`. Tests: `tests/ic.bend:375`, and
`ic-abort` (353-358).

**Programs with aborts or refinements:**
- simpleplus.tel:5-8, 14
- tictactoe.tel:38-40, 68-71
- testchar.tel:6, 11
- test/programs/limits/over-budget-recursion.tel:20, 29
- unbounded-input-recursion.tel:22
- Prelude.tel:70-71, 111-114, 148-149

### 5.4 EAL budgets (EAL.bend:333-349)

| Budget | Value | Where it's checked |
|---|---|---|
| `level.cap` | 4096 | 1263/1271, 3534-3546, 3718, 3744 |
| `depth.cap` | 1024 | 2965-2968, 3028 |
| `var.budget` | 2,000,000 | `budget.err` 808-809, `fresh` 831, template copy 2904-2913 |
| `poly.cap` | 16384 | 2935-2952 |
| dispatch rounds | > 10000 → "application dispatch did not converge" | 3201-3227 |
| solver rounds | k·4+64 propagation, k·4+16 adjust | 3871-3874 |

**The IC layouts pass** (the analogue of haskell-final's `prepareEntry`):
- `Session.prepared` (137-140) calls
  `IC.prepare(expr, EAL.layouts(Lf.defer.lift(Lf.of.expr(expr))))`.
- Any error in `main.shapes` gives an empty map, and the program then runs
  unguided without a word (EAL.bend:4508-4530; IC.bend `hashes.for`,
  2409-2421).
- tictactoe hits `var.budget` here, in both implementations.

### 5.5 Bend 2 IO (`bend2/base.bend` in the flake input)

`R<A>` below means `Result<&1, &1, U32 & String, A>`.

| Function | Signature | Notes |
|---|---|---|
| `IO.print` / `IO.write` / `IO.print_err` | `(String) -> IO(Unit)` | stdout with a newline / stdout without / stderr with a newline |
| `IO.args` | `() -> IO(List<String>)` | the first item is argv[0] |
| `IO.die` | `(-A, code: U32, msg: String) -> IO(A)` | msg + newline on stderr, then exit |
| `IO.now` | `() -> IO(Nat)` | milliseconds |
| `File.open` | `(path, mode) -> IO(R<File>)` | modes only `"r"`, `"w"` (create/truncate 0644), `"a"` |
| `File.read_bytes` | `(File, max: U32) -> IO(File & R<List<&2, U32>>)` | one `read(2)`; `[]` at end of file |
| `File.read_at` | `(File, offset, max) -> …` | `pread` |
| `File.size` | `(File) -> IO(File & R<U32>)` | fails above 4 GiB |
| `File.write` | `(File, String) -> …` | UTF-8 encodes, so not for binary |
| `File.write_bytes` | `(File, List<&2, U32>) -> IO(File & R<Unit>)` | raw bytes; a value > 255 fails with EINVAL before writing |
| `File.close` | `(File) -> IO(Unit)` | |

There is no stdin primitive (the port opens `/dev/stdin`), no exists check
(open `"r"` and look for code 2), and no rename, delete or mkdir except
through `Process.run`.

## 6. Done: DESIGN alignment (2026-09-30)

Sam committed `DESIGN.md` to telomare/master as `2ae49e0a`. On 2026-09-30:
- `bend-port` was rebased onto it. The old tip is the local branch
  `backup/bend-port-pre-design-rebase-2026-09-30`, and the tag
  `haskell-final` moved to the rebased goldens commit `1270d8b3`.
- The port was aligned with DESIGN.md. DESIGN.md's module names refer to
  the Haskell at `haskell-final`.

How DESIGN.md binds the port, using its own tags:
- **[commitment]** C1–C5: the port meets them.
- **[heuristic]** H1: the port follows it by default.
- **[decision]**: the port follows it, or records here why it differs.
- **[direction]** / **[open]**: the port kept haskell-final's behaviour
  until the user asked on 2026-10-01 for P2–P7.

Key: ✔ follows · ≠ differs, with a reason · — not applicable

**Commitments**

| DESIGN | Port | Where / what |
|---|---|---|
| C1 small core | ✔ | `bend/Core.bend` `V`: Zero, Pair, Env, SetEnv, Defer, Gate, Left, Right + Abort (and Aborted, a result only) |
| C2 total | ✔ | certifyMain gate, then sizing (`Main.bend`: `compile` → resolved → certified → sized) |
| C3 resource use is an output | ✔ `a2ee8246` | `--certificate` (sizing's counts + `Levels`), `--meter` (session interactions) |
| C4 one runtime | ✔ | IC only; the goldens recorded from haskell-final play the second runtime's oracle role |
| C5 abort erased | ≠ until P7 | Abort is a core form and the IC implements it |

**Heuristic**

| DESIGN | Port | Where / what |
|---|---|---|
| H1 eliminated forms unrepresentable | ✔ `37e8d85a` `f2a3247c` `0a171419` `26bf8332` | `Syntax.Surf<P, C, N>` indexed by stage (`Parsed`, `Expanded`, `Desugared`, `Lowering`; an eliminated constructor carries an `Empty` witness); `Term.T<V>` (Term1 = names, Term2 = indices); the sized program is `Core.V`, data is `Core.D`, the IC's collected code is `IC.Code`; errors typed per stage (`Fr.Err`, `Sz.SizeFail` with no catch-all, `IC.Fault`, `Main.Failure`) |

**Decisions**

| § | DESIGN decision | Port | Notes |
|---|---|---|---|
| 1 | small conventional surface; no native numbers | ✔ | |
| 2 | eight forms + abort; no binders; SetEnv the sole eliminator; encodings; `$n` Church literals; negative FunctionIndexes | ✔ | `Co.neg(k)` indices as in haskell-final |
| 3 | stage pipeline, eliminated forms by type | ✔ | see H1 |
| 3 | lambda lifting with capture trimming at splitExpr | ✔ | `Split.bend` |
| 3 | UDT identity = structural hash; UDT surface convention | ✔ | `Lower.bend` `hashed`, `Expand.bend` |
| 4 | `{t, r, b}`; counts inferred; per-use-site oracle; approximant chain, strict shape; default budget 65536 | ✔ | `Size.bend` |
| 4 | exactly two failure kinds, named, with the site | ✔ `f2a3247c` | `Sz.UnboundedInput`, `Sz.FuelExhausted`; sizing's own failures named apart (`AbortAny`, `Internal`, `Leftover`) |
| 4 | `uncurryRecursions` / `uncurryBindings` | — | in neither master nor haskell-final (Sam's uncommitted work); port it when it lands upstream |
| 5 | EAL instead of a type checker; data-only main rejected; caps reject but never mis-certify; tags, not arrows; path-granular contraction; virtual application of main; advisory guidance; blame names both sites | ✔ | `EAL.bend` (verdicts and layouts byte-identical to haskell-final's) |
| 5 | certification gates every compile path, pre-sizing | ✔ | |
| 5 | `admitIC`: the sized program re-certified as the IC's admission | ≠ | not in master or haskell-final; like haskell-final, the port certifies the sized term only for its layouts and refuses nothing. A strict gate would refuse tictactoe today (`var.budget`, both implementations) |
| 6 | all runtimes interpret one core; parity by tests | ✔ | goldens + `bend/tests` |
| 6 | environments shared, not copied | ✔ | the IC's env splitter tree |
| 6 | iterated pure main; one driver loop | ✔ `a2ee8246` | `Session.start`/`answer`; `Main.session` (stdin) and `Session.replay` (tests) drive it |
| 6 | `--fast`, Fast's discardable aborts | ≠ until P5 | |
| 7 | abstract-algorithm IC, EAL as its soundness condition | ✔ | |
| 7 | code is a pointer into a template table | ✔ `7103aa53` | one template per exactly-equal body (`key.of`: the collected code, nested closures as (template, index)), as haskell-final's hash-then-Eq; the guidance hash (Lift's namespace) is computed per template, and only with guidance |
| 7 | env splitter tree; a test pins envWiring = cgUsage | ✔ `ef94f232` | `ic-usage-agrees` in `bend/tests/ic.bend` (every template and the entry of the three golden programs; a mutated `IC.usage` fails it) |
| 7 | stuckness is a value; eager speculation; guided dup | ✔ | guided erasure isn't in haskell-final either; P4 narrows speculation |
| 8 | content-addressed defers (deferLift) | ✔ | `Lift.bend`; EAL consumes it; DeferMap-native compilation stays DESIGN's [open] destination |
| 9 | `.telc`; staleness and versioning | ≠ until P6 | |
| 9 | two reports, `--certificate` (static) and `--meter` (one run) | ✔ `a2ee8246` | `--meter` prints interactions only; `--ic --certificate` is refused |
| 9 | error taxonomy mirrors the pipeline | ✔ `f2a3247c` | `Main.Failure` (Unread, Refused, Uncertified, Unsized) from one pure `compile`, rendered by `failed`; runtime failures are `IC.Fault` |

The alignment steps that were done:
1. **C3** (`a2ee8246`):
   - one session loop;
   - `--meter`: stderr `IC interactions: N`;
   - `--certificate`: `bend/Levels.bend` (the structural pass as a job
     machine; its string keys sort as Haskell's tuples) and
     `bend/Certificate.bend`;
   - goldens `*.certificate` and `*.ic-meter`, with `test/golden/port/`
     (`run.sh BIN record-port GLOB`; check prefers `port/` over
     `expected/`).
2. **H1:**
   - `37e8d85a`: `Core.bend`;
   - `f2a3247c`: the failure union;
   - `0a171419`: the stage-indexed surface (`S.loc(Empty, Unit, Empty, t)`;
     `Desugar.Arm`; `Lower.NB`);
   - `26bf8332`: `Term.T<V>` (`T.T.loc(V, t)`, `T.ints.i2t(V, …)`).
3. **§7, one template per body** (`7103aa53`). Consuming Lift's DeferMap
   directly was set aside: Lift dedups index-blind, so readback could show
   another site's nested indices.
4. **§7, pin envWiring = usage** (`ef94f232`). One function for both was
   set aside: they read different IRs (`IC.Code`, `Lf.L`).
5. **Docs** (`0c062de5`): the README's "Design" section and stage types.

## 7. Differences by design (port vs haskell-final output)

**Since the 2026-10-27 parity work** (section 3, "Master's runtimes"):
a plain run, `--meter` (steps and nodes built), `--fast` (applications,
gates, unrolls, its fuel and errors), `--certificate`, `trace`, abort
origins, and a line the prologue refuses are master's, and the bullets below
on them are history. Since P9, EAL is master's too (`bend/EALm.bend`: the
gate, the IC's layouts and the prologue's, the REPL's `:t`, master's
EALTests). What is still the port's own (2026-11-03): `--ic`'s counts and
meter format (`port/*.ic-meter`), the artifact's bytes (`port/*.compile`;
the stored node count is master's), `--ic --certificate`'s extra section
(`port/*.ic-certificate`), and a literal above 4294967295, which the lexer
refuses (`natural literal exceeds the supported range`) where master parses
it, and runs out of memory if the program uses it (3G, 2026-11-03; a program
that never uses one runs on master).

- A refinement predicate that recurses, such as `let x : (\\v -> dEqual v 3) = 3`,
  stops master's compile at `1cfcb3de` with `refinementCheckStep eval unexpected`
  (its check evaluation meets an unknown value applied as a function, and
  `error`s). The port reads no restriction from that check and goes on, so the
  program runs. Seen 2026-11-05; master's `--certificate` on the same program
  stops too.
- Parse errors are master's word for word, in the command, the REPL and the
  language server (2026-11-03): `bend/Mega.bend` runs master's grammar as
  megaparsec 9.7 does when `Parse.bend` refuses a text, and first in the
  REPL. `bend/dev/perr` and the gate's `perr` step hold the evidence: 24,000
  cases (mutants of the repo's programs, seeds 1-3, and hand-written edges),
  no difference from master's `errorBundlePretty`, and `Parse.bend` accepts
  what master accepts but those literals. Through the binaries, 311 files
  and 220 REPL lines gave master's bytes and exit codes. `Mega.bend` costs
  about 7 ms per KB, so only a text with an error pays it.
- `bend/Unicode.bend` holds `isLetter`, `isAlphaNum`, `isSpace` and
  megaparsec's wide characters as master's parser answers them, on every code
  point above ASCII (`bend/dev/uni/probe.sh` regenerates it, from GHC 9.10's
  tables as master is built). Identifiers are Unicode as on master, and a wide
  character takes two columns.
- `--meter` prints the interaction count, not haskell-final's storage
  figures (`test/golden/port/*.ic-meter`). The interaction line equals
  haskell-final's on all three goldens.
- `--ic --certificate` (haskell-final's IC space certificate) is refused,
  exit 2. `--certificate` alone gives the static report.
- The command line is read as master's optparse-applicative parser reads
  it (`Main.bend`'s `pa.*`, 2026-11-03): its errors (`Invalid option`,
  `Invalid argument`, `Missing: ...`, an option's missing or unparsable
  value) with the usage after them, exit 1, and `-h`/`--help`, are
  master's byte for byte on 34 command lines tried; `--draw-net`, which
  master dropped, is an invalid option as there (the `*.ic-draw-net`
  goldens pass). The flake's `telomare-repl` runs under `rlwrap` at a
  terminal, for haskeline's line editing and in-session history.
- A plain run and its `--meter` (the reference evaluator, on main with
  every check) skip the erasure checker (`Sz.size.at.checked`, 2026-11-03):
  only `--ic`, `--certificate` and `--compile` use what it proves.
  simpleplus `3 4` went from 7.3 s to 1.4 s (master 1.5 s); the checker
  was 6 s of it. Outputs are unchanged in all four modes.
- The REPL (`bend/Repl.bend`, 2026-11-03) is master's `app/Repl.hs`: its
  bindings are expanded terms (the Prelude's, then each assignment's and
  loaded file's; a name keeps its first, as master's let does), an
  expression runs under a let of those it reaches (`Rs.prune`), and `:d`,
  `:p` (`bend/Partial.bend`, master's evalPartial over Machine's steps),
  `:t`, `:l`, `:r` and `:{ ... :}` are master's. Its goldens
  (`replin_` cases, `test/golden/expected/repl.*` from master's
  98de497c) pass. A file `:l` cannot read ends the REPL, as
  master's does, without haskeline's backtrace.
- The language server (`bend/Lsp.bend`, `telomare-lsp`, 2026-11-03) is
  master's `app/LSP.hs`: the same messages for its sessions in
  `test/lsp/sessions`, recorded from master's server (`test/lsp/run.sh`,
  the gate's `lsp` step and the flake's `lsp` check). It writes JSON
  with keys sorted, as aeson does, so its bytes are master's too; it
  reads a `file:` URI's path without decoding `%XX`, where master's
  `uriToFilePath` decodes it; it answers in order, where master's
  answers concurrently (`run.sh` records master step by step). Its JSON
  is mugen's `bend/Json.bend` (`hhefesto/mugen` at `c3275ba`, by the same
  author), with an aeson-ordered writer added.
- Interaction counts are the port's own from P4 on: its IC runs only an
  `if`'s chosen branch, on the parts of the environment the branches use,
  where haskell-final's built both (`test/golden/port/*.ic-meter`). The
  displays are unchanged. From P7.4, a program sizing proved for every
  input also runs without the checks and chain bottoms it discharged
  (`port/tc_ultra_minimal.ic-meter`, `.compile`; the corpus's
  `NAME.port-ic-meter`).
- A program whose unchosen branch never ends now finishes (P4):
  `ratarith` gives haskell-final's reference evaluator's `1111`, where
  haskell-final `--ic` ran out of fuel.
- `--compile` (P6) stores no IC certificate, and stores the capture
  layouts, where haskell-final's plain `--compile` stored none
  (`port/*.compile`); `--ic --compile` writes the same artifact and, unlike
  haskell-final's, prints no IC certificate. A `.telc` runs on the IC with
  or without `--ic` (haskell-final ran it on its reference evaluator
  without), so its `--meter` is the IC's. `X.telc --ic --certificate` is
  refused, as for a `.tel`.
- `--fast` (P5) runs on the IC. Its fuel and meter are interactions; the
  meter has no "function applications" or "gate selections" lines; each
  unroll counts once, where haskell-final counted two per application
  (`port/*.fast-meter`, `port/simpleplus.fast-fuel`). A stuck run reads as
  the IC's runtime error, where haskell-final's Fast printed `runtime
  error (stuck): …`. `--fast --ic` and `--fuel` without `--fast` are
  refused with the port's usage errors (exit 2), where haskell-final's
  optparse printed its own (exit 1).
- `trace` is a builtin again, as on master (98de497c's merge undid P2 for
  parity): it is the identity at desugaring, where master keeps it to
  resolution, so a `#` over a term holding `trace` hashes as if it were
  not there. No program in the repo or the corpus uses it.
- EAL certifies the running term (P3), so a program that fails
  certification can fail differently: a failure inside a let-bound
  function's body reads `a function body this program depends on failed
  certification: HASH`, where haskell-final, on the inlined term, reported
  it in main (EALTests' second PINNED program). No golden or corpus
  program fails certification.
- Main's input refinements run at the session boundary (P7.5): eagerly, on
  every line, before main (not on the opening 0). A refinement fires even
  where main would not have used its value; an invalid line costs only the
  guard. A guarded program's `.telc` is version 5, which haskell-final
  refuses. Counts: `port/simpleplus.ic-meter`, `port/tictactoe.ic-meter`,
  `port/simpleplus.fast-meter`.
- `--certificate` (and the report a `.telc` stores) has a section
  haskell-final's lacks, after the budget line: `refinement checks: N
  discharged statically, M left to run time:` and a row per check (P7.2;
  `port/*.certificate`, `port/*.telc-certificate`, `port/*.compile`, and
  the corpus's `NAME.port-certificate`). The rest of the report is
  unchanged.
- EAL was haskell-final's, not master's rework, from the 2026-10-27 merge
  until EALm (P9: the gate since 2026-10-31, the IC's layouts since
  2026-11-03). The rest of this bullet is about the old one.
  Every golden and corpus program certifies on both. `main = (if 0 then
  (\x -> x) else $1) succ 0` (EALTests' PINNED same-arity gate join)
  certifies on master and is refused here, and a refusal can number its
  tags differently (`#2357` here, `#1093` on master, for the same code vs
  data failure).

## 8. Left open

- These are not in the plan and stay as haskell-final has them:
  - §11.1–2: EAL completeness and gate joins;
  - §11.5: elegance of the recursion form;
  - §11.8: Levels is approximate by design;
  - §11.9: guidance for data;
  - §11.10: the input boundary (but see P7.5);
  - §8: DeferMap-native compilation.
- §11.11, when the multi-runtime arrangement ends: the port has one
  runtime, so for the port it is answered.
- From the sizing proof (bend/SIZING-PROOF.md §1): checker v2, only if
  programs like tictactoe must lose their aborts.
- Since master's Prelude refined `not`'s argument to `Bool`, that check
  validates the input inside tictactoe's guard as sizing reads it, so
  sizing no longer proves tictactoe's guard and main for every input and
  the erasure checker does not run on it (main keeps its aborts; the test
  game costs 6,166,768 interactions, was 6,016,132). Master reads a check
  nested in another in place (`refinementCheckStep`, `d6d5a309`); a port
  must keep master's bounds, which the 2026-10-27 draft did not.
- Master's EAL rework (PR #157 and before) is ported as EALm (P9); left:
  the shallow reading's memory (rat: 78.6 s and 4 GB, master 104 s and
  2.2 GB; fact 3.87 s, master 2.99 s; 2026-11-03, after a9f2cc10's reduced
  costs in an array, from 416 s and 9.1G). (The `bend-proof` check,
  `--verdict` with BendTT's kernel built from the `lean` input, is in
  `nix flake check` since 2026-10-22.)
- simpleplus's compile time (2026-11-19): `--ic --meter` takes 767-781 s
  since the `98c963c2` merge, against 268-274 s before: its main keeps a
  check, so the plan runs the check analysis three more times, and perf
  puts 97% of the analysis in the runtime freeing values it copied
  (`span_fade` 45%, `term_drop` 40%, `spin_33` 12%), under 1% in Plan.bend
  (section 3, "Worse: compile time"). Which copies is not traced. N4 did
  not need it; open.
- N4's count, **decided by the user (2026-12-01)**: "`--meter` keeps a run
  on one loop, so every count printed is the reference's". On many threads
  a run shows what the one loop shows, but where guided copying runs its
  interaction count is the order's (P8, "N4, the first round": tictactoe's
  game 7,532,353 to 7,533,850 on threads, 7,534,180 on one loop). So
  `Native.bend`'s main calls `nt.one_loop` when the command line has
  `--meter` (ic.c's `nt_one`: `TELOMARE_IC_THREADS` is then ignored), and
  `gate.sh threads` checks the `.ic-meter` goldens and the corpus's meters
  whole on threads. Still open, and not seen in the gate's runs: an unmetered
  run on threads spends its fuel at its own count, so a run within about
  0.1% of its limit could stop on threads and not on one loop, or the other
  way round.
- Appendix A analogues, kept for byte-identical output:
  - `__case_*` helper names, with the pruner keeping
    `and`/`listEqual`/`foldl`/`abort` by name (`Desugar.bend`,
    `Resolve.bend:91`);
  - `:N` placeholder names for recursion sites (`Lower.bend` `site.name`);
  - generated locations ("LamBase Cofree instance") on case-lowered nodes.

## 9. Verifying

- `nix flake check` runs:
  - `telomare`;
  - `bend-check`: `bend bend/Everything.bend`, which imports every module
    and prints `ALL PROOFS CHECK`;
  - `bend-tests`: each `bend/tests/X.bend` built with `bend -o` and run.
    The expected `ok NAME` lines per file are listed in `nix/bend.nix`
    `tests`; a test file missing there fails the check.
  - `goldens`: `test/golden/run.sh` over `goldenPatterns` in
    `nix/bend.nix`.
- The pre-commit hook runs `nix run .#bend -- bend/Everything.bend
  --check-only`.
- By hand: `bend bend/Native.bend -o /tmp/bin/telomare` (~90 s), then
  `test/golden/run.sh /tmp/bin check 'GLOB'`. Modes: `record` (writes
  `expected/`, only with the oracle), `record-port` (writes `port/`),
  `check`, and `check-shown` (everything but the `IC interactions` lines,
  for runs on many threads).
- The goldens hold the oracle's (master's since 2026-10-27) exit status,
  stdout, stderr and written files for 41 cases (`test/golden/cases`). Where the port changes a format
  on purpose: list it in section 7 and re-record only that case, into
  `port/`.
- A full golden pass on haskell-final took ~11.5 min; the port's patterns
  take a few minutes.
- Corpus parity: see section 10.
- `bend/dev/gate.sh [build|tests|goldens|lsp|perr|corpus|proofs|all|threads]`
  runs the build, the bend tests (expected lines from `nix/bend.nix`), the
  goldens, the language server's sessions, the parse errors, the corpus and
  the proofs (`bend bend/PROOF.bend`, and `--verdict` too when `BENDTT`
  names the kernel, bend/SIZING-PROOF.md §7), as P1–P7 and the sizing proof
  did. `threads` (not in `all`; P8 N4) runs the IC's goldens (the cases
  that run the net, and the compiles their `.telc` cases read) on
  `GOLDEN_THREADS` threads (default 4) with `check-shown`, and the corpus's
  meters on `CORPUS_THREADS` (default 2, 4 and 8) against the oracle's
  displays. Binaries and logs go to `$GATE` (default
  `/tmp/telomare-gate`); it prints `GATE OK` or `GATE FAILED`. Run it
  inside `nix develop`.
- The IC's switches, all read from the environment: `TELOMARE_IC_LOOP=c`
  (C's loop instead of the assembly), `=prof` (C's loop measuring how
  parallel each call is, printed to stderr; another order with
  `TELOMARE_IC_ORDER=bottom` or `random`, and `TELOMARE_IC_SEED`),
  `TELOMARE_IC_THREADS=N` (N threads, at most 64; 0 or unset, none) and
  `TELOMARE_IC_REPORT` (each call's loop timed on stderr).

## 10. Dev tools and the parity corpus (`bend/dev/`, committed for the move)

**The sizing proof's tools** (built from the repo root like the others):
- `check MODULE [STEPS]`: the erasure checker (`Check.bend`) on MODULE's
  main, guarded as the command guards it. It prints its verdict, what it
  watched, and the evaluation steps it took (at most STEPS, by default
  the compiler's budget, `Sz.check.work`). The corpus runs from
  `bend/dev/corpus`.
- `fastdiff.sh BIN [SESSIONS [SEED]]`: sized vs `--fast` sessions, a
  differential test (bend/SIZING-PROOF.md §3).
- `gate.sh`: the gate (section 9).
- `plantime [MODULE]`: sizing with the check plan, then the check analysis's
  runs alone (main's, and the two that decide the loop's calls), timed, with
  the steps each took (tictactoe by default; run it where `MODULE.tel` is).

Build a tool with `bend bend/dev/X.bend -o /tmp/X` (inside `nix develop`),
and run it from the repo root: modules load as `M.tel` from the cwd.

**Compile (all built on 2026-10-06, at `7c49323`):**
- `icmeter MODULE [LINE…]`: the session's displays, then
  `IC interactions: N`.
- `ealtime MODULE`: for the `term` (certified) and `sized` passes, `bodies N`, then
  `main X ms: vars V sites S pairs P blames B -> ok|<error>` and
  `verdicts Y ms: K certify`.
- `tplcount MODULE`: how many templates the prepared program has.
- `layouts MODULE`: the certification's verdict, then every capture layout
  EAL gives the sized term, one `hash shape` line each. It is a fingerprint
  for comparing builds.
- `bodyerrs MODULE`: every lifted body's standalone verdict on the
  certified term and on the sized one, with the failure text.
- `sites MODULE`: the recursion sites (location and token), and the
  term's node count.
- `size MODULE`: sizing's counts, or its failure.
- `lift MODULE`: the deferLift dump of the term.
- `lexdump`: tokens.
- `ealonly`: certification only.
- `sha`, `shabench`: SHA-256.

- `phases MODULE [LINE…]`: per-phase times (front, certify, size, layouts,
  prepare, session), for main alone (no guard). Fixed in the dev fixup
  after `74c4cc5`.
- `guarded MODULE`: EAL's verdict and the number of capture layouts for
  main sized with its session guard, main alone, and the guard (P7.5).

**Profiling** (how P1 was measured):
1. `bend bend/dev/ealtime.bend -o X.c` emits the C.
2. Compile it with frame pointers. Use the clang from bend's wrapper
   (`head $(which bend)` shows the store path):
   `clang -std=c11 -O3 -g -fno-omit-frame-pointer X.c -lpthread -lm -o X`.
3. `perf record -F 999 -g --call-graph fp -o D X tictactoe`.
4. Report flat: `perf report -i D --no-children -g none --no-inline
   --sort symbol --stdio`. Reports with call graphs are slow, so use
   `-S term_drop -G` to see one symbol's callers.

`perf annotate -s term_drop --no-source` shows where it spends: a
`lock xadd` (a refcount decrement on a shared value) was 31% of it.

**Timing on this laptop:**
- Thermal throttling makes back-to-back runs drift by 30%.
- Interleave the variants and `sleep 15`–`20` before each run.
- Take medians of 5.

**Stale** (they fail to check since the alignment round changed types;
fix them when needed):

| Tool | First error |
|---|---|
| `eal`, `ealphase` | unknown constructor `../Front.Terms` (gone since P3); before that, `eal`'s `main.only` called `EAL.main.of`, which no longer exists |
| `ic1`, `meter` | `../IC.Run` has 4 fields since P5 (`unrolls`) |
| `expr` | "write `../Syntax.Surf<..>`" |
| `parsedump` | `../Syntax.SLamPat`'s fields |
| `paths` | unknown constructor `../Term.TIdx` |

**`bend/dev/upstream/`:** draft issues for bendlang/bend (`NOTES.md`), not
filed:
1. A U32 literal match copies its default once per bit: the
   `nested-u32-match.bend` repro; `0001-merge-u32-literal-match-defaults.patch`
   against the flake input's `bend2/comp.ts`. With the patch, compiling
   `bend/Main.bend` peaks at 2.9 GB instead of 4.9 GB.
2. `Bool.pick` boxes both alternatives.

The patch is not applied to the flake.

**`bend/dev/bench.sh BENDBIN [NAMES…]`:**
- Times the port and, when `ORACLE=…/telomare` is set, haskell-final's
  `--ic`, and compares their outputs. `NOHS=1` times the port only.
- It runs the three golden programs and the corpus. The default set is the
  README table's programs.
- On this 16 GB laptop, cap the oracle's heap: `GHCRTS=-M8G` (ctprop peaks
  at 7.7 GB; the rest stay under 1.2 GB). Run nothing else heavy beside it.

**`bend/dev/corpus/`:** 15 programs beyond the goldens, with
haskell-final's outputs. Run them from that directory: `Prelude.tel` is a
symlink to the repo's, and `qual.tel` imports `Other.tel`. Every input is
empty.
- Programs:
  - `casea`, `casei`, `cases`: case expressions;
  - `ctall`, `ctign`, `ctprop`, `ctstr`: case tests;
  - `nonex`: a non-exhaustive case, which aborts;
  - `patlam`: pattern lambdas;
  - `qual`: a qualified import;
  - `natudt`: a user-defined natural type;
  - `natarith`, `arith`: arithmetic;
  - `rat`, `ratarith`: Rational.
- `NAME.hs-ic-meter`: haskell-final `--ic --meter` output (displays, then
  `IC interactions: N`). There are 13; `arith` and `casei` have none.
  `ratarith`'s is the fuel death at 10,000,000. The port matched all 13
  until P4; from P4 its displays still do (`ratarith`'s match
  `ratarith.hs-run`, the reference evaluator's), and `NAME.port-ic-meter`
  holds the port's whole output.
- `NAME.hs-certificate`: haskell-final `--certificate` output. There are
  14; `ratarith` has none. The port matched all 14 byte for byte until
  P7.2. Since then they still match with the checks section removed, and
  `NAME.port-certificate` holds the port's whole output.
- To compare:
  ```sh
  cd bend/dev/corpus
  /tmp/bin/telomare casea.tel --meter 2>&1 | diff - casea.port-ic-meter
  diff <(/tmp/bin/telomare casea.tel --meter 2>&1 | grep -v '^IC inter') \
       <(grep -v '^IC inter' casea.hs-ic-meter)
  { /tmp/bin/telomare casea.tel --certificate; echo "status $?"; } \
    | diff - casea.hs-certificate
  ```
  The port's `--meter` puts `IC interactions: N` on stderr after the
  displays, which matches haskell-final's first meter line.

## 11. Layout

- `bend/Everything.bend` imports every module.
- Front end: `Unicode`, `Lexical`, `Lex`, `Parse` (→ `Syntax`), `Mega`
  (master's parse errors), `Expand`, `Resolve`, `Desugar`,
  `Lower` (→ `Term`), `Split`, and `Front` (loading, both lowerings).
- `Plan`: where a sized main's checks go (master's check analysis), read by
  `Size`.
- `Expr` (sizing's IR) and `Size`, which hands on `Core`: the runnable core
  `V`, data `D`, the reserved function indices.
- `Sha256`, `Lift` (deferLift, CapShape), `EAL`.
- `IC`, `Session`, `Main`.
- `Rules`: the IC's rules as data, which `dev/genic.bend` prints as `effs/ic.c`'s
  rules (P8).
- `Levels` and `Certificate`: the static report.
- `Text`, `Show`, `Loc`.
- The sizing proof's: `Sem` (the meaning) and `Check` (the erasure checker),
  both in `Everything.bend`; `LAWS` and `PROOF` (the claims and their
  proofs), in it through PROOF.bend's import of LAWS.bend.

**IC:**
- The net is an `Array<U32>`, 8 words per agent. Active pairs are LIFO.
- `Ctl` is kept to 8 hot words; cold fields are boxed in a list of one.
  Widening it costs ~20%.
- The template store is one `Array<U32>`.
- Guided dup-closure copies a region by the plan EAL's layout gives.

**EAL:**
- The program is `P`: bodies by rank, as a complete binary tree.
- State lives in U32 arrays, with job machines for the walks and templates
  for repeated dispatch.
- The solver works over rows of words.

## 12. Bend 2 gotchas

- **Never branch on a U32's literal values in hot code.**
  `match x: case 1: … case _:` compiles to a test per bit, each with a copy
  of the default (`bend/dev/upstream`). That costs ~30 compares at run
  time, and nested literal matches blow up the compile (26 GB once).
  Decode to a small enum or a Bool once and match that.
- **`Bool.pick` evaluates both alternatives** (strict) and boxes them.
  Match the Bool in a helper instead.
- **Binder order:** you may only match binders introduced after the last
  one matched, and a destructuring let counts as a match. Put what is
  decided first in the parameter list.
- **A match on a computed value fails** with "a match on a parameter or
  field… give the value its own def". Pass it to a helper def.
- **No mutual recursion,** and a def can't call one written below it.
  Merge mutually recursive functions into one def with a selector
  argument.
- **No `(a, b) = f(x)` of a call result,** and no recursion through a
  template argument. A loop that needs a step's result takes it as its last
  parameter.
- **Flattened records:** non-recursive records are flattened into words at
  every call. Keep wide, cold state behind a list of one.
- **Parallel lets:** a parallel let deals the lanes out once, with no
  stealing. Run stages that fork internally one after the other.
- **Shared nodes:** matching a shared (`+`) node copies its fields and bumps
  counts; words in U32 arrays don't. Freeing an array of boxed values visits
  every slot (P1b).
- **State monads** cost a closure per bind, ~40% in hot loops. Use direct
  style on arrays.
- **Strict evaluation:** a message argument is built even when it is unused.
- **Types:**
  - Pairs (`A & B`) are Type, not Data.
  - `do M<…>:` needs its type spelled out.
  - Type parameters are explicit at calls (`S.loc(Empty, Unit, Empty, t)`),
    and a family instance is written `Syntax.Surf<..>`.
  - `Empty.absurd(T, w)` eliminates a witness.
  - Bare Nat arithmetic needs an annotation: `(a + b : Nat)`.
  - A record literal may need a type: `{Def{m, "main"} : Def}`.
- **`+case` is a keyword** (use `+cased`). `LT` clashes with Base.
  Constructor names must be unique across the modules imported together.
- **Termination is checked left to right** over the arguments. Non-structural
  loops take `fuel: Nat`.
- **Running:**
  - Interpreted `bend F.bend` is 20–50× slower than `-o`.
  - `IO.args()` keeps argv[0].
  - `--check-only` reports only the first error.
- **Reference:** the flake input's source, `guide/GUIDE.md` and
  `bend2/base.bend`. Find it with `nix flake archive --json` →
  `inputs.bend.path`; it was `/nix/store/mirj9jkif1lnsqj1n7g3645fwscl42hp-source`
  for rev `018751270e80`, release 2.0.34. Nothing from
  `~/src/formalTransformer` or `~/src/bend2`.

**Proofs** (learned proving sizing sound, bend/SIZING-PROOF.md):
- `%e : P; body`, with `e : {a == b : T}`: P is the current goal with `_`
  where b stands, and body proves P with a there. So it rewrites b into
  a. Use `Equal.sym` for the other way.
- A default case (`case _:`) in a proof does not refine the goal:
  enumerate the constructors. Defaults in the definitions a proof
  unfolds are fine once the scrutinee is a constructor.
- Matching a binder consumes the pattern-bound binders introduced after
  it. So match a def's parameters in their order, before the fields of
  anything matched later. Where a case needs a field and an earlier
  parameter both matched, move it to a helper that takes the induction
  hypothesis as an argument.
- A Pi type is `@x: A -> B`, and the domain stops at the first bare
  `->`. A recursive call inside a lambda passed as an argument is
  accepted when its first argument shrinks, by bend and by the kernel.
- A lambda-bound hypothesis cannot be matched. Close an Empty one with
  `Empty.absurd(T, h)`: T is not inferred, so write it out.
- A rewrite cannot precede a match. Match first, or hand the rest to a
  helper whose parameter stands for the computed value, and match there.
- A law's own `for` binders are not shared (`+`). Where a proof uses one
  twice, delegate to a helper law that shares them (`what_runs_at`).
- `-x` marks a parameter used only in types: one passed to another lemma
  must not have it. `+x` marks one used twice, equations included, and a
  `+` parameter can still be matched.
- Hypotheses whose types depend on matched variables come after the
  matches, as arrows (`h => …`).

## 13. Nix gotchas

- corepkgs' `lib.mkFlake`. `bend` brings its own nixpkgs. Upstream Bend
  ships no flake.lock; ours pins its nixpkgs.
- corepkgs uses structured attrs: environment variables go in `env.*`.
- `.gitignore` keeps its Haskell entries on purpose: old checkouts still
  hold `dist-newstyle/`.
- `nix/bend.nix` takes every `*.bend` under `bend/` (`bendSrc`) and every
  `*.tel` in the repo (`telFiles`). While `bend/dev/` is committed, editing
  a dev tool rebuilds the `telomare` derivation, and the corpus's `.tel`
  files ride along in the test and golden sources. That is harmless, and it
  ends once the dev commit is dropped.
