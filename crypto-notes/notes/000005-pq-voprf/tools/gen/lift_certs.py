#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Math/Live/LiftCert*.lean: the fourth moments behind the variance of a lift for d = 256.
They depend on p and t_256 only (params/primes.json)."""
import json
from put import ROOT as root, put
r = json.load(open(root / "params/primes.json"))["cat3"]["rings"]["256"]
T = [(int(x), j) for j, x in enumerate(r["t"]) if int(x)]
nm = lambda t, e: (t, e % 512) if e % 512 < 256 else (-t, e % 512 - 256)
def G(dl):
    L, M, s = [nm(*x) for x in T], [nm(t, e + dl) for t, e in T], 0
    for a in L:
        for b in L:
            for c in M:
                for d in M:
                    e = [a[1], b[1], c[1], d[1]]; n = sorted(e.count(x) for x in e)
                    s += a[0] * b[0] * c[0] * d[0] * (9 if n[0] == 4 else 5 if n == [2, 2, 2, 2] else 0)
    return s
put(f"""def y256 : ℕ := {r['y0']}
/-- The nonzero coefficients of `t_256` with their exponents. -/
def T256 : List (ℤ × ℕ) := {T}

theorem mean256 : mean Cat3.p y256 T256 = some {sum(t * t for t, _ in T)} := by decide +kernel
theorem cross256_zero : crossSum Cat3.p y256 T256 0 1 = some {G(0)} := by decide +kernel
theorem cross256_128 : crossSum Cat3.p y256 T256 128 1 = some {G(128)} := by decide +kernel
""", "Proof/Math/Live/LiftCert")
for f in range(4):
    o = ""
    for lo in range(32 * f, 32 * f + 32, 8):
        o += f"theorem cross256_{lo} : crossSum Cat3.p y256 T256 {lo} 8 = some {sum(map(G, range(lo, lo + 8)))} := by\n  decide +kernel\n"
    put(o, f"Proof/Math/Live/LiftCert{f}")
print(G(0), G(128), [sum(map(G, range(lo, lo + 8))) for lo in range(0, 128, 8)])
