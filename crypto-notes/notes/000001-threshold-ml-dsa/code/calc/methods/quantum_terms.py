#!/usr/bin/env python3
"""Numbers in ideas/methods/quantum.md and proofs/quantum-lift.md.

    python3 quantum_terms.py

Q queries in superposition lie in D layers. Hide costs 4 D Q eps for a secret that a query hits with
probability eps, and Collide costs 8 D Q^2 delta for digests that meet with probability delta (leading terms).
"""
from fractions import Fraction as F
from math import comb, e, isqrt, log2, pi, sqrt

print("Leading terms at Q = 2^128, as log2")
print("log2 D, Hide 32 B, Hide 48 B, Collide 48 B, Collide 64 B")
for d in (40, 64, 96, 128):
    print(d, *(2 + d + 128 - 8 * b for b in (32, 48)), *(3 + d + 256 - 8 * b for b in (48, 64)), sep=", ")

print("Small range on 64 bytes: no depth", round(log2(8 * pi ** 2 / 3) + 384 - 512, 1), "; with depth",
      *(round(log2(12 * pi ** 2) + d + 256 - 512, 1) for d in (40, 64, 96, 128)))
print("roots of the Hide terms at log2 D = 64:", (2 + 64 + 128 - 256) / 2, (2 + 64 + 128 - 384) / 2)

print("\nReprogramming: 2^64 signatures, 2^10 points each, mass 2^-990, Q = 2^128")
print("log2 sqrt(Q W) =", (128 + 64 + 10 - 990) / 2)

print("\nConstants")
print(f"collisions, published 40 e^2 = {40 * e ** 2:.1f}; here 8")
x = ((sqrt(8) - 1) / 2) ** 2
print(f"sqrt(x) + 2 x <= sqrt(8 x) for x <= {x:.3f}; sqrt(8 x) >= 1 from x = {1 / 8}")
print("small range: 12 pi^2 D Q^2 < (8/3) pi^2 Q^3 when D/Q <", F(8, 3) / 12)

print("\nSmall adversaries, exact")
p = F(1, 4)
# One Grover step on four points finds a marked point with chance 1, 1/2, 0, 1 when 1, 2, 3, 4 are marked.
found = {0: F(0), 1: F(1), 2: F(1, 2), 3: F(0), 4: F(1)}
print("search, one Grover step:", sum(comb(4, k) * p ** k * (1 - p) ** (4 - k) * found[k] for k in range(5)))
print("search, one classical query and a guess:", p + (1 - p) * p)
n = 16
print("one Grover step on 16 points:", (3 - F(4, n)) ** 2 / n, "; bound with 2:", F(3, 4) ** 2, "; with 3/2:", F(5, 8) ** 2)
# One phase query on N keys, then a measurement in the rows of a symmetric design (N, h, lam), then h guesses.
N, h, lam = 256, 120, 56
m = h - lam
g = F(h + isqrt(m), N)
print("keys that open, 256 keys:", h * (isqrt(m) + 2 - 2 * g) ** 2 / m / N, "; false bound:", F(16 + h, N))
