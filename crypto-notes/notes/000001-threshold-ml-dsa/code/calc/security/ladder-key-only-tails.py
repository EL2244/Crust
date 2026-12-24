#!/usr/bin/env python3
"""The test |z|_2 <= T sqrt(1280): the chance that a Gaussian response fails it, and that a stock answer passes it.

Use: python3 ladder-key-only-tails.py
"""
import math
import numpy as np
from scipy.optimize import minimize_scalar
from scipy.stats import chi2

def uniform_passes(B, T, n=1280):
    """Chernoff's bound, in bits, for a vector uniform on [-B, B]^n."""
    x = np.arange(-B, B + 1, dtype=float) / B
    f = lambda t: t * (T / B) ** 2 + math.log(np.mean(np.exp(-t * x * x)))
    return n * minimize_scalar(f, bounds=(0, 200), method="bounded").fun / math.log(2)

T = 200000
for s in (124000, 135000, 150000):
    print("Gaussian of deviation", s, "fails: 2^%.1f" % (chi2.logsf(1280 * (T / s) ** 2, 1280) / math.log(2)))
# The nonce lies within 196 of z in each place, and a call makes at most 13,107 passes.
print("stock answer passes: 2^%.1f" % (uniform_passes(524288, T + 196) + math.log2(13107)))
print("control, T at the uniform deviation: 2^%.1f" % abs(uniform_passes(524288, 302698)))
