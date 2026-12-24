#!/usr/bin/env python3
"""Writes the constants of the reductions' Gaussian sampler from params/suites.json: code/reduce/src/consts.rs
and lean/Sylvanite/{Spec,Proof}/Math/Cost/SampGaussSuites.lean."""
from put import ROOT, J as d, put
ONE = 1 << 320
lo_mul = lambda a, b: a * b // ONE
hi_mul = lambda a, b: a * b // ONE + 1

def pw(mul, x, n):
    a = ONE
    for _ in range(64):
        if n % 2: a = mul(a, x)
        x, n = mul(x, x), n // 2
    return a

def search(ok):
    """The least x in (0, ONE] with ok(x)."""
    a, b = 0, ONE
    while b - a > 1:
        m = (a + b) // 2
        a, b = (a, m) if ok(m) else (m, b)
    return b

rs = ["//! Constants of the Gaussian sampler. Written by tools/gen/gauss.py.", ""]
ln = []
for s in d["suites"]:
    name, W = s["name"].split("-")[-1], int(s["pk"]["lad_g"]["W"])
    hi = search(lambda x: 2045 * ONE <= 2048 * pw(lo_mul, x, W))
    lo = search(lambda x: 2048 * pw(hi_mul, x, W) > 2045 * ONE) - 1
    b = next(b for b in range(1, 33) if pw(hi_mul, hi, 1 << (2 * b - 2)) <= 1 << (282 - d["level"]))
    c, h = [], hi
    for _ in range(2 * b - 1):
        c.append(-(-h >> 256))
        h = hi_mul(h, h)
    rows = [", ".join(f"0x{x:016x}" for x in c[i:i + 4]) for i in range(0, len(c), 4)]
    rs += [f"pub const GAUSS_B_{name}: u32 = {b};", f"pub const GAUSS_{name}: [u64; {len(c)}] = ["]
    rs += [f"    {r}," for r in rows] + ["];", ""]
    ln += [f"def gaussB_{name} : ℕ := {b}", f"def gaussC_{name} : List ℕ := [", ",\n".join("  " + r for r in rows) + "]",
           f"theorem gaussOk_{name} : GaussOk consts_{name}.ladG.W.toNat gaussB_{name} gaussC_{name}",
           f"    {lo}\n    {hi} = true := by decide +kernel", "",
           f"theorem pkHides_{name} {{cR}} (h : suite_{name}.PkHides (KeyCfg.sim keyCfg_{name}_ok consts_{name}.hashes)",
           f"    (consts_{name}.simZ keyCfg_{name}_ok) (maskLoss cR)) :",
           f"    suite_{name}.PkHides (KeyCfg.sim keyCfg_{name}_ok consts_{name}.hashes)",
           f"      (gaussZ {name}.q keyCfg_{name}.J gaussC_{name} gaussB_{name}).dist (execLoss cR) :=",
           f"  pkHides consts_{name} _ h (by decide +kernel) gaussOk_{name} (by decide +kernel)", ""]
(ROOT / "code/reduce/src/consts.rs").write_text("\n".join(rs))
put("\n".join(ln), ("Spec/Math/Cost/SampGaussSuites", r"gauss[BC]_"), "Proof/Math/Cost/SampGaussSuites")
