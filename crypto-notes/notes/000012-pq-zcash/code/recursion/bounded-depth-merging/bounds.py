#!/usr/bin/env python3
"""Values of the bounds in sections 5 to 7: privacy over many releases, query counts, decoding time."""

from math import log2, sqrt

p, eps = 2.0**-256, 2.0**-132
n0 = 802816  # the large shape
d0 = sqrt(2 * n0 * p)
d1 = 8 * (d0 + 2.0**-128)
m = 2**40
print("delta_0 2^%.2f, delta_1 2^%.2f" % (log2(d0), log2(d1)))
print("derivation privacy at pi = 1/2: 2^%.2f" % log2(2 * d1))
print("2^40 releases, one at a time: 2^%.2f" % log2(m * d1))
one = sqrt(16 * (n0 + 1) * p)
print("by relative entropy: 2^%.2f sqrt(m), and 2^%.2f at m = 2^40" % (log2(one), log2(one * sqrt(m))))


def half(a, b):
    """log2 of the Q at which a Q + b Q^2 = 1/2"""
    return log2((sqrt(a * a + 2 * b) - a) / (2 * b))


nu = 2.0**-161
print("Theorem 9 reaches 1/2 at Q = 2^%.1f" % half(eps + nu, p / 2))
print("Lemma 10 reaches 1/2 at Q = 2^%.1f" % half(2.0**-188 + nu, p))
print("Q^2 eps reaches 1 at Q = 2^%.1f" % (-log2(eps) / 2))


def decoding(n):
    """products to decode under one block proof with n groups"""
    large = sum(2 ** (19 - r) for r in range(6, 20))
    return 2**35.7 + large * 2**39.5 + 14 * 9 * n * 2**36.9 + n * 2**42


year = 365.25 * 86400 / 75
for n in (910, 4095):
    print("decoding one block of %d groups: 2^%.1f products" % (n, log2(decoding(n))))
print("a year of blocks of 910 groups: 2^%.1f" % log2(year * decoding(910)))
print("bundles under 8,191 published values, three each:", 8191 // 3)
print("heuristic steps: 22 passes + 20 folds =", 22 + 20)
