#!/usr/bin/env python3
"""traces.py [WORD]: changes the translated code or the generator of traces, one place at a time, builds traces and simulators again,
and checks that the named module, and no module before it, then fails. Writes results/mutate/traces.tsv. Needs a built tree."""
import re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
G, CT, MARKS, SEEN = "Sylvanite/Gen/", "Proof.Leak.ConstantTime", "Proof.Leak.MarksAll", "Witness.TraceControls"
ERASE = "    let (s, _) ← lift (alloc.vec.Vec.deref_mut r)\n    let _ ← erase.bytes s\n    let (s1, _) ← lift (alloc.vec.Vec.deref_mut other)"
ALL = {  # name: the module that fails, then edits (file, old, new); edits under Proof/ carry the change through a proof
  "a branch on a secret in csub": (CT, (G + "Zq.lean", "  let i ← sylvanite_ct.if_top_bit64 t q\n  ok (core.num.U64.wrapping_add t i)",
    "  if t >= 9223372036854775808#u64\n  then ok (core.num.U64.wrapping_add t q)\n  else ok (core.num.U64.wrapping_add t 0#u64)")),
  "a branch on a secret in pick": (CT, (G + "Client.lean",
    "fp.FpCtx.select cx.fc i3 f r\n    let j1 ← j + 1#usize\n    ok (cont (r1, j1))\n  else ok (done r)\n\n/-- [sylvanite_core::client::pick]: loop 0",
    "if i3 = 1#u64 then ok f else ok r\n    let j1 ← j + 1#usize\n    ok (cont (r1, j1))\n  else ok (done r)\n\n/-- [sylvanite_core::client::pick]: loop 0")),
  "an early exit from gather": (CT, (G + "Api.lean", "    let x1 ← sylvanite_ct.barrier8 i5\n    let i6 ← i + 1#usize\n    ok (cont (x1, i6))",
    "    let x1 ← sylvanite_ct.barrier8 i5\n    let i6 ← i + 1#usize\n    if x1 != 0#u8 then ok (done x1) else ok (cont (x1, i6))")),
  "a division of a secret in base_step": (CT, (G + "Sample.lean", "  let i19 ← mag * i18\n", "  let i19 ← mag / i18\n")),
  "a secret index in swap_secret": (CT, (G + "Sample.lean",
    "  let (diff, v1) ← sample.put_secret v i j top\n  let i1 ← lift (top ^^^ diff)\n  Slice.update v1 i i1",
    "  let j1 ← lift (UScalar.cast .Usize j)\n  let a ← Slice.index_usize v j1\n  let v1 ← Slice.update v j1 top\n  Slice.update v1 i a")),
  "conclude declassifies the response on unequal copies": (MARKS,
    (G + "Api.lean", ERASE, "    let s0 := alloc.vec.Vec.deref r\n    sylvanite_ct.public_slice s0\n" + ERASE),
    ("Sylvanite/Proof/Impl/ApiServer.lean", "[api.Server.conclude, damaged_eq,", "[api.Server.conclude, sylvanite_ct.public_slice, damaged_eq,")),
  "ask declassifies the input in place of the tag": ("Proof.Leak.Passwords",
    (G + "Pw/Session.lean", "sylvanite_ct.public_slice tag\n", "sylvanite_ct.public_slice x\n")),
  "ask declassifies the input beside the tag": ("Proof.Leak.Said.Passwords",
    (G + "Pw/Session.lean", "sylvanite_ct.public_slice tag\n", "sylvanite_ct.public_slice tag\n    sylvanite_ct.public_slice x\n")),
  "fit compares digests with an early exit": ("Proof.Leak.Tokens", (G + "Tokens/Machine.lean",
    "(Array.to_slice p.digest)\n    bytes.ct_eq s2 s3", "(Array.to_slice p.digest)\n    bytes.eq s2 s3")),
  "both arms of if are marked alike": (SEEN, ("Meta/Instrument.lean", "arm 1 (← tr args[4]!)]", "arm 0 (← tr args[4]!)]")),
  "all arms of match are marked alike": (SEEN, ("Meta/Instrument.lean", "then arm i t else t)", "then arm 0 t else t)")),
}
build = lambda m: subprocess.run([ROOT / "tools/lk", "build", "Sylvanite." + m], capture_output=True, text=True)
rows, bad = [], []
for name, (module, *edits) in ALL.items():
    if " ".join(sys.argv[1:]) not in name:
        continue
    build(module).returncode == 0 or sys.exit(f"traces: {module} does not build")
    clean = {f: (ROOT / "lean" / f).read_text() for f, _, _ in edits}
    try:
        for f, old, new in edits:
            assert clean[f].count(old) == 1, (name, f)
            (ROOT / "lean" / f).write_text(clean[f].replace(old, new))
        failed = re.findall(r"✖ \S+ Building Sylvanite\.(\S+)", build(module).stdout)
    finally:
        for f, text in clean.items():
            (ROOT / "lean" / f).write_text(text)
    rows.append(f"{name}\t{' '.join(failed) or 'survives'}\n")
    print(rows[-1], end="", flush=True)
    bad += [name] * (failed != [module])
if len(sys.argv) == 1:
    (ROOT / "results/mutate/traces.tsv").write_text("".join(rows))
sys.exit(f"traces: refused: {bad}" if bad else 0 if rows else "traces: no fault has this name")
