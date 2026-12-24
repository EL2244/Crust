#!/usr/bin/env python3
"""The flat circuit, a variant of Gyre whose signatures lie near the stock distribution.

Run: python3 flat.py
For a uniform residue xi the nonce is y = ((xi + 2^9 j) mod 2^20) - 2^19 - m, by one comparison on 11 bits (10 products,
6 rounds). The offset j is public, uniform on [0, 2^11), and read from an opened product that is not zero. The response
xi + c s1 must lie in [256, q - 257), which holds 16,367 times 2^9 values, so over j it covers the stock range evenly.
Both masks are uniform on [-32, 32). The rounding ignores 8 low bits and runs as a chain (22 products, 15 rounds). The
public test accepts each value that passes under some mask, and the stock tests run after the mask has opened. Each stock
value then has the same chance, unless c s1 or c s2 is large at an end of a range. The script sums the mass that is missed
there, in the mean over keys and challenges. The distance is for a reader of signatures alone: given the offsets it is 0.17.
"""
import sys
from math import log2
import numpy as np

Q, GAMMA1, GAMMA2, BETA, L, K = 8380417, 1 << 19, 261888, 196, 1280, 1536
MASK = range(-32, 32)
shift = {0: 1.0}                      # one coefficient of c s: a sum of 49 values, uniform on [-4, 4]
for _ in range(49):
    step = {}
    for v, p in shift.items():
        for e in range(-4, 5):
            step[v + e] = step.get(v + e, 0) + p / 9
    shift = step
shift = {v: p for v, p in shift.items() if abs(v) >= 100}      # smaller values reach no end


def low_part(ignored):
    cell, top = 1 << ignored, GAMMA2 - BETA - 1
    centre, offsets, total = GAMMA2 - cell // 32, np.arange(1 - cell, 1), 0.0
    for t, p in shift.items():
        missed = 0
        for e in MASK:
            for d in range(-15, 16):                            # the digit less the high bits
                least, most = -((d - offsets) // 16) - centre - t - e, (offsets + Q - 1 - d) // 16 - centre - t - e
                missed += (16 - abs(d)) * int((np.maximum(0, least + top) + np.maximum(0, top - most)).sum())
        total += p * missed / (len(MASK) * 256 * len(offsets))
    return K * total / (2 * top + 1)


top = GAMMA1 - BETA - 1
response = L * sum(p * sum(max(0, top + e - t - (GAMMA1 - 1)) + max(0, top - e + t - GAMMA1) for e in MASK) / len(MASK)
                   for t, p in shift.items()) / (2 * top + 1)
fine, coarse = low_part(8), low_part(9)
print(f"missed mass: low part 2^{log2(fine):.1f}, response 2^{log2(response):.1f}; with 9 bits ignored, low part 2^{log2(coarse):.1f}")
ok, control = fine + response < 2**-88, coarse + response < 2**-88
print("pass" if ok else "FAIL", "in the mean over keys, a signature lies within 2^-88 of the stock distribution | control", "PASSED" if control else "failed, as it must")
products = 26 * (L + K + 14) + 3 + 6 * L + 6 * K + 4 * K + 22 * K + 10 * L
rate = ((Q - 513) / Q) ** L * ((2 * top + 1) / 2**20) ** L * (16 * (2 * (GAMMA2 - BETA) - 1) / Q) ** K * 0.9962
unfiltered = (1 - 16 * BETA / Q) ** L * (1 - 32 * BETA / Q) ** K * 0.992       # 0.8% of its passes have over 55 hints
print(f"{products} products and {3 + 6 + 15} rounds an attempt at a rate of {rate:.3f}. For a signature: {products / rate / (115311 / unfiltered):.2f} times "
      f"the unfiltered circuit's products and {products / rate / (137077 / 0.1853):.2f} times Gyre's, or {(products + 2 * K) / rate / (137077 / 0.1853):.2f} with Gyre's rounding of 24 products")
r_in = (523383 / 523446) ** K                  # the public window on the low part is 63 values wider than the stock one
print(f"one attempt in {1 / (rate / r_in * (1 - r_in)):.0f} shows a valid triple that no stock signer gives")
sys.exit(0 if ok and not control else 1)
