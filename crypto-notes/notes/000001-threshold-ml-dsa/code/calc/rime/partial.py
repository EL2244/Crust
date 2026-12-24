"""Rejecting part of the shift, for N = T and a key of Q signatures.

The test hides a fraction 1 - x of the shift, and each response shows the rest: Q responses add the precision
x^2 Q tau / V to each coefficient of s2. A piece must keep the variance a2, so it is drawn with precision
1 / a2 - x^2 Q tau / V. With r = V / (a2 Q tau), no test is needed if r > 1, and else the best x is r,
which scales the squared shift by 1 - r.
Run: python3 partial.py
"""
import math
from _table import control, rows

for r in rows("MASKED_65"):
    if r.t == r.n:
        edge = r.t * r.V / (r.var[1] * 49)
        shrink = ", ".join(f"{100 * (1 - math.sqrt(1 - min(1, edge / 2**e))):.0f}% at 2^{e}" for e in (23, 24, 26, 28))
        print(f"{r.cell}: no test up to Q T = 2^{math.log2(edge):.1f}; the shift shrinks by {shrink}")
ratio = lambda x, r: (1 - x)**2 / (1 - x * x / r)
least = lambda r: min(ratio(i / 10000, r) for i in range(int(10000 * math.sqrt(r))))
assert all(abs(least(r) - (1 - r)) < 1e-4 for r in (0.1, 0.3, 0.7))
print("a search over x gives 1 - r")
control("another formula", abs(least(0.3) - (1 - 0.3**2)) > 0.1)
