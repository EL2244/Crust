"""Round errors of the listed formats' levels, by Lemma B3 of notes/recursion/sampling-folding-encoding-lemmas.md.

Reads formats.out. List sizes and query errors are exact rationals. The roots in theta are bounded above by multiples of 2^-400.
"""
import re
from fractions import Fraction as Fr
from math import log2

q = 2**128


def root_up(x, i, bits=400):
    """An upper bound for x^(1/i)."""
    n = -(-(x.numerator << (bits * i)) // x.denominator)
    lo, hi = 0, 1 << (bits + 1)
    while hi - lo > 1:
        m = (lo + hi) // 2
        lo, hi = (lo, m) if m**i >= n else (m, hi)
    return Fr(hi, 1 << bits)


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


least = 999
for line in open("formats.out"):
    if line.startswith("format"):
        name, X, first = line.split()[1].split(":")[0], int(line.split()[1].split(":")[0].split(",")[3]), True
        print(name)
    elif line.startswith("  level"):
        R, _, cols, k, n, a0, d, D, t, pins, gq, gf = map(int, re.findall(r"\b\d+\b", line))
        s, nv, a = R + 3, R - 1 + cols, a0 + R * d
        assert pins == s + 3 * first and a0 * a0 > n * (k - 1) and a0 <= n and a - 2 * R * d >= k and k <= 2**cols
        L = n * (a0 - k + 1) // (a0 * a0 - n * (k - 1))
        p = Fr(q * L, D) ** 3 * Fr(nv, q) ** s
        theta = sum(root_up(p, i) for i in range(1, R + 1))
        fold = ((Fr(n, d) + D + 2) / q + theta) / 2**gf
        query = (((a - 1) * (Fr(1, n) + Fr(1, 2**64))) ** t + Fr(1, q)) / 2**gq
        assert max(fold, query) <= Fr(1, 2 ** (128 + X))
        least, first = min(least, bits(fold), bits(query)), False
        print(f"  R {R} rate 2^{log2(k / n):.2f} list {L} folds {bits(fold):.2f} bits, queries {bits(query):.2f} bits")
print(f"least {least:.3f} bits")
