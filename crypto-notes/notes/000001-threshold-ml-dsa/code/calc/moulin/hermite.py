#!/usr/bin/env python3
"""How far one entry of the nonce is from a Gaussian, before and after the Hadamard mix.

Run: python3 hermite.py
It prints log2 of the normalized Hermite coefficients of degrees 4 to 16, in exact rationals over all 2^21 patterns.
"""
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial, log2

from _moulin import P, VAR, WT, WT2

DEGREE, BLOCK = 16, 11264


def entry(first, second):
    """Twice the entry, with the number of patterns that give each value."""
    counts = Counter()
    for pattern in range(1 << 14):
        signs = [1 if pattern >> i & 1 else -1 for i in range(14)]
        a, b = sum(s * w for s, w in zip(signs, first)), sum(s * w for s, w in zip(signs, second))
        for ones in range(8):
            counts[a + b * ones] += comb(7, ones)
    return counts


def cumulants(counts):
    total = sum(counts.values())
    variance = Fr(sum(n * x * x for x, n in counts.items()), total)
    m = [Fr(sum(n * x**k for x, n in counts.items()), total) / variance ** (k // 2) if k % 2 == 0 else Fr(0) for k in range(DEGREE + 1)]
    k = [Fr(0)] * (DEGREE + 1)
    for n in range(1, DEGREE + 1):
        k[n] = m[n] - sum(comb(n - 1, j - 1) * k[j] * m[n - j] for j in range(1, n))
    return k


def hermite(k):
    k, h = [Fr(0)] * 3 + list(k[3:]), [Fr(1)] + [Fr(0)] * DEGREE
    for n in range(1, DEGREE + 1):
        h[n] = sum(comb(n - 1, j - 1) * k[j] * h[n - j] for j in range(1, n + 1))
    return [round(log2(abs(h[n].numerator)) - log2(h[n].denominator) - log2(factorial(n)) / 2, 1) for n in range(4, DEGREE + 1, 2)]


def mixed(k):
    return [k[n] * Fr(1, BLOCK) ** (n // 2 - 1) if n >= 2 and n % 2 == 0 else Fr(0) for n in range(DEGREE + 1)]


counts = entry(WT, WT2)
variance = Fr(sum(n * x * x for x, n in counts.items()), 4 << 21)
largest = max(counts) // 2
assert BLOCK * variance == VAR and BLOCK * largest < P // 2
print(f"variance of an entry {variance}, of a coordinate {BLOCK * variance}; largest entry {largest}; {len(counts)} values")
ours, plain = cumulants(counts), cumulants(Counter({2 * j - 21: comb(21, j) for j in range(22)}))
print("degrees           ", list(range(4, DEGREE + 1, 2)))
print("entry             ", hermite(ours))
print("entry, mixed      ", hermite(mixed(ours)))
print("sum of 21 signs   ", hermite(plain))
print("sum of 21, mixed  ", hermite(mixed(plain)))
assert max(hermite(ours)[:3]) < -30
changed = hermite(cumulants(entry(WT[:3] + (WT[3] + 2,) + WT[4:], WT2)))
assert changed[0] > -30
print("plant, a weight + 2", changed)
