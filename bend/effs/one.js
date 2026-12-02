// nt.one_loop (bend/Native.bend) on the JavaScript target: here there is
// only Bend's loop. Apart from ic.js, as one.c from ic.c.
function nt_one_loop() {
  return { $: CID(Unit) };
}

io_eff(CID(nt.one_loop), nt_one_loop);
