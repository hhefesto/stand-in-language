// nt.one_loop (bend/Native.bend): `--meter` keeps a run on the one loop (the
// user's decision, 2026-12-01), so the count it prints is IC.bend's. Apart
// from ic.c, so a program that never reaches nt.one_loop (tests/native.bend)
// names no CID it lacks; ic.c's nt_one is this one (one translation unit:
// both tentative definitions).
static int nt_one;

Term nt_one_loop_run(Env e, Term* f, IoWork* w) {
  nt_one = 1;
  return term_pak(CID(Unit), 0);
}

static void __attribute__((constructor)) nt_one_loop_use(void) {
  io_eff(CID(nt.one_loop), nt_one_loop_run);
}
