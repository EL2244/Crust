#!/usr/bin/env python3
"""exceptions.py: the scalars for which a column with a true doubling meets an exceptional case on the four tables of seven teeth.
For the scalar 2k mod n the comb gives 2k - n = 2R + T in its last column, with the bits of k + offset as signs. An addition there fails if k is, modulo n,
the sum of the teeth of the point added and of half the teeth that are still to come. Each sign is tried, from the lowest tooth up."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + "/../../../writeup/programs")
from curves import P384, P521

def search(n, c, halves):
    offset, found = ((1 << 28 * c) - 1 - n) // 2, []
    for ks in [0], [n]:
        for v, h in enumerate(halves):
            if h: ks = [k + e * (h << c * v) // 2 for k in ks for e in (1, -1) if (k + e * (h << c * v) // 2 + offset >> c * v & 1) == (e > 0)]
        found += [k for k in ks if 0 < k < n]
    return found

for curve, columns in (P384, (14, 11, 8)), (P521, (19, 15, 11)):      # four, five and eight tables: the largest column t has 4t < n
    assert all(4 * sum(1 << c * v for v in range(-(-curve.bits // c))) < curve.n for c in columns)
for curve, c in (P384, 14), (P521, 19):
    cases = {"2R = T": [2] * 28}
    for j in range(4):
        cases[f"entry {j} equals the sum so far"] = [0] * 7 * j + [2] * 7 + [1] * 7 * (3 - j)
        if j < 3: cases[f"entry {j} is opposite to it"] = [0] * 7 * (j + 1) + [1] * 7 * (3 - j)
    for name, halves in cases.items():
        found = search(curve.n, c, halves)
        print(f"P-{curve.bits}, {name}:", *(hex(2 * k % curve.n) for k in found))
        assert len(found) == (2 if name in ("2R = T", "entry 3 equals the sum so far") else 0)
