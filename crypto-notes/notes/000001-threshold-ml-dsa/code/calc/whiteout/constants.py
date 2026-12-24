"""The short computed numbers of proofs/whiteout.md and specs/whiteout.md: widths, factors, ranges and counts.

Run: python3 constants.py
"""
from fractions import Fraction
from math import comb, exp, log2, pi
import mpmath  # noqa: F401 (rime/sampler.py needs it)
from _classes import SETS, hide


def slack(a):
    r = exp(-2 * pi**2 * a * a / 81)
    return 2 * r + 4 * r**4


for name, (s1, s2, key2, budget, most) in SETS.items():
    a1, a2 = ((1 / p**2 + 49 * budget / s**2)**-0.5 for p, s in ((64, s1), (key2, s2)))
    print(f"{name}: widths left ({a1:.2f}, {a2:.2f})")
print(f"factor to ML-DSA-65's MLWE at Frugal: {exp(1280 * slack(a1) + 1536 * slack(a2)):.3f}")
for n in (3, 157):
    print(f"N = {n}: the collision term reaches 1 at Q = 2^{(384 - log2(2 * n + 3)) / 2:.1f}")


def bits(x):
    return log2(x.numerator) - log2(x.denominator)


# ExpandA: one of 30 entries finds fewer than 256 values below q among its triples.
refused = Fraction(2**23 - 8380417, 2**23)
for size in (894, 1008):
    n = size // 3
    short = sum(comb(n, j) * refused**j * (1 - refused)**(n - j) for j in range(n - 255, n + 1))
    print(f"ExpandA fails at {size} bytes an entry with chance 2^{bits(30 * short):.1f}")

# SampleInBall: 248 bytes after the signs do not place 49 coefficients.
left = [Fraction(1)] + [Fraction(0)] * 49
for _ in range(248):
    for i in range(48, -1, -1):
        move = left[i] * Fraction(256 - 49 + i + 1, 256)
        left[i] -= move
        left[i + 1] += move
print(f"SampleInBall runs out of 256 bytes with chance 2^{bits(1 - left[49]):.1f}")

# Openings at f = T - 1 that leave a ledger no room for any reservation, each the largest that still fits.
for name, t, n in (("Wide", 2, 157), ("Wide", 67, 100), ("Frugal", 67, 100), ("Frugal", 2, 132)):
    s1, s2, _, budget, _ = SETS[name]
    room = (49 * budget - 9 * 392 * n * 3 // 2) // (n - t + 1) << 24
    costs = []
    for k in range(t, n + 1):
        h1, h2 = hide(s1, s2, k)
        dilution = max(-(-1024 * s1 * s1 // (h1 - 9)), -(-1024 * s2 * s2 // (h2 - 9)))
        costs += [-(-64 * 256 * 392 * dilution // (m - t + 1)**2) for m in range(t, k + 1)]
    largest, count = room // max(costs), 0
    for cost in sorted(costs, reverse=True):
        count, room = count + room // cost, room % cost
    print(f"{name}, {t} of {n}: {count} openings fill a ledger, {largest} of them by T signers at class N")
