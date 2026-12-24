#!/usr/bin/env python3
"""Writes lean/Sylvanite/Proof/Math/Renyi/Suites.lean from params/suites.json."""
from fractions import Fraction as Fr
from math import ceil, log2
from put import J as d, put
S0 = Fr(214308, 100)  # lower bound on the base width squared (Sample.width_sq_bounds)
LEMMA = """theorem width_sq_ge {l : Ladder} (hl : l.ok = true) :
    (((l.W : ℚ) * (214308 / 100) : ℚ) : ℝ) ≤ Sample.width l ^ 2 := by
  have := (Sample.width_sq_bounds hl).1
  push_cast; linarith
"""
PI = Fr(3141593, 10**6)
out = [LEMMA]
for s in d["suites"]:
    p = s["pk"]; k, W, F2, L = p["jg"], int(p["lad_g"]["W"]), int(p["f2_total"]), s["lam"]
    assert F2 == sum(int(g["f2"]) for g in p["groups"])
    x = lambda a: PI * a * (a - 1) / (W * S0) * F2
    bits, a = min(((L - k / 2 * log2(1 - x(a))) / a, a) for a in range(2, 4000) if x(a) < 1)
    c = ceil(2**bits * 1000 + 1e-6)
    out += ["/-- At most %.2f bits at 2^-%d. -/" % (ceil(100 * log2(c / 1000)) / 100, L),
            "theorem lossOk_%s : lossOk %d %d %d" % (s["name"], k, a, L),
            "    (Ladder.W [%s] * (214308 / 100))" % ", ".join("(%s, %s)" % tuple(z) for z in p["lad_g"]["steps"]),
            "    %d (%d / 1000) = true := by" % (F2, c), "  decide +kernel", ""]
    print(s["name"], "order", a, "loss bits %.3f" % log2(c / 1000))
put("\n".join(out), "Proof/Math/Renyi/Suites")
