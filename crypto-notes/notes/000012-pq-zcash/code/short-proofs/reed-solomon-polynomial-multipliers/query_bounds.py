#!/usr/bin/env python3
"""query_bounds.py: the numbers of oracle queries at which the bounds of Appendix A reach 1/2, for 256-bit labels."""

from math import log2

p = 2.0**-256


def root(f, lo=0.0, hi=200.0):
    "log2 of the Q at which the increasing function f reaches 1/2"
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0**mid) < 0.5 else (lo, mid)
    return lo


print("Theorem 5, classical: Q e + 3 Q^2 / 2^257")
for bits in (128, 132):
    print("  e = 2^-%d: 2^%.2f" % (bits, root(lambda Q: Q / 2.0**bits + 1.5 * Q * Q * p)))
print("  second term alone: 2^%.2f" % root(lambda Q: 1.5 * Q * Q * p))
print("Quantum bound of the same shape: 6 Q^2 e + 6.02 Q^3 / 2^256 + 2 Q / 2^256")
for bits in (128, 132):
    f = lambda Q: 6 * Q * Q / 2.0**bits + 6.02 * Q**3 * p + 2 * Q * p
    print("  e = 2^-%d: 2^%.2f, and reaches 1 at 2^%.2f" % (bits, root(f), root(lambda Q: f(Q) / 2)))
t, g = 13, 20
print("Section 6: nonces to open one root to either array 2^%d, to both 2^%d" % (t + g, log2(2 * 2 ** (t + g))))
