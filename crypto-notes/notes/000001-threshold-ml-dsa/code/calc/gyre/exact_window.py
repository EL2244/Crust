#!/usr/bin/env python3
"""The three statistical terms of the small circuit with secret tests.

Run: python3 exact_window.py
1. The mean over a uniform matrix of the distance between an attempt and its simulation, by the sum over
   slots of proofs/exact-tests.md. Here Hoelder's inequality runs over all 256 cyclic runs of s coefficients, so the power
   is 256/s (whole blocks give only 2^-96). For 1 to 4 slots, 7/8 of the power is read at the large coefficients and 1/8
   goes to the runs. An opened low part cuts its window of W values into at most five intervals. On the response
   one bit shows, so the term for passing values and half the term for all values are added.
2. The distance of the nonce from uniform: more than 41 near coefficients, and thresholds rounded to 164 bits.
3. The chance that uniform values overrun the caps of the pools.
"""
import sys
from fractions import Fraction
from math import comb, inf, lgamma, log, log2
import numpy as np

Q, N = 8380417, 256
theta = np.pi * np.arange(1, (Q + 1) // 2) / Q
sine = np.sin(theta)
SHORT = {1: (128, 2047), 2: (32, 1448), 3: (11, 7508), 4: (8, 1024)}   # slots: so many coefficients of at least this size


def intervals(width, count):
    """Bounds the summed moduli of count intervals of total length width."""
    return np.minimum(width, count * np.sin(np.minimum(width * theta / count, np.pi / 2)) / sine)


class Envelope:
    def __init__(self, values):
        self.values = np.clip(values * (1 + 1e-9), 1e-30, 1)
        steps = np.bincount(np.floor(-np.log(self.values) * 1000).astype(np.int64))      # bins are read at their upper ends
        self.where = np.nonzero(steps)[0]
        self.level, self.count = np.exp(-self.where / 1000), steps[self.where]

    def moment(self, power):
        return 1 + 2 * float(self.count @ self.level**power)

    def ideal(self, s):
        """log2 of a bound on the sum over the nonzero elements with s slots."""
        m = self.moment(N / s)
        best = s * log2(m) + log2(1 - m**-s) if m > 1 + 1e-12 else inf
        if s in SHORT:
            many, size = SHORT[s]
            best = min(best, 7 * many / 8 * log2(self.values[size - 1:].max()) + s * log2(self.moment(32 / s)))
        return best


def add(a, b):
    return max(a, b) + log2(1 + 2 ** (min(a, b) - max(a, b)))


def mean(response, low):
    total = -inf
    for s in range(1, N + 1):
        g, f = add(0, response.ideal(s)), low.ideal(s)
        six = 6 * add(0, f) + log2(1 - 2 ** (-6 * add(0, f))) if f > -20 else f + log2(6.0001)
        total = add(total, (lgamma(N + 1) - lgamma(s + 1) - lgamma(N - s + 1)) / log(2) - 5 * s * log2(Q) + 5 * g + six)
    return total


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


one = lambda width: Envelope(np.abs(np.sin(width * theta)) / (2**20 * sine))
passing, whole = one(1048183), one(2**20)
distance = lambda w, j=5: add(mean(passing, Envelope(intervals(w, j) / w)), mean(whole, Envelope(intervals(w, j) / w)) - 1)
# The envelopes of security/ladder-band-distance.py, whose figure is known.
known = mean(Envelope((intervals(1048183, 1) + intervals(393, 3)) / 2**20), Envelope((intervals(523383, 2) + intervals(394, 4)) / 523776))
print(f"the ideal attempt, for comparison: 2^{known:.1f}")
wide, six, narrow = distance(2**14), distance(2**14, 6), distance(2**13)
print(f"window of 2^14: 2^{wide:.1f}; with six intervals: 2^{six:.1f}; window of 2^13: 2^{narrow:.1f}")
check("the mean distance is under 2^-215", wide < -215, min(six, narrow) < -215)
arcs = Envelope((np.abs(np.sin(1048183 * theta)) / sine + intervals(393, 2)) / 2**20)
print(f"arcs on all of z, window of 2^15: 2^{mean(arcs, Envelope(intervals(2**15, 5) / 2**15)) - 1:.1f}")

tail = lambda n, p, k: sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(k + 1, n + 1))
bits = lambda x: log2(x.numerator) - log2(x.denominator)
placing = lambda cut, length: bits(tail(1280, Fraction(1, 1024), cut) + Fraction(cut, 2 ** (length + 1)))
print(f"placing: cut at 41, 2^{placing(41, 164):.1f}; cut at 50 with thresholds of 210 bits, 2^{placing(50, 210):.1f}")
check("the nonce is within 2^-158 of uniform", placing(41, 164) < -158, placing(40, 164) < -158)

# A coefficient needs a comparison for each of three thresholds in its window, each with chance p. By convexity the count
# has the moments of at most three times a binomial. Products of top bits serve each coefficient with some comparison.
W = 2**14
p, some = Fraction(16 * (W - 1), Q), Fraction(32 * W + 6289, Q)
entropy = lambda a, p: a * log2(a / p) + (1 - a) * log2((1 - a) / (1 - p))
chernoff = lambda cap: -1536 * entropy((cap + 1) / 3 / 1536, float(p))
spare = bits(2 * comb(568, 17) * Fraction(1, Q) ** 17)                 # 17 zeros among the masks of one of two kinds
pools = lambda cap, top: add(add(chernoff(cap), bits(tail(1536, some, top))), spare)
print(f"pools: comparisons 2^{chernoff(552):.1f}, products of top bits 2^{bits(tail(1536, some, 274)):.1f}, spare masks 2^{spare:.0f}")
check("the caps are overrun with chance under 2^-169", pools(552, 274) < -169, pools(540, 274) < -169)
total = lambda cut, length: add(add(wide, placing(cut, length)), add(pools(552, 274), -299)) + 64 - log2(0.194)
print(f"over 2^64 signatures at a rate of 0.194: 2^{total(41, 164):.2f}; with the cut at 50 and 210 bits, 2^{total(50, 210):.2f}")
