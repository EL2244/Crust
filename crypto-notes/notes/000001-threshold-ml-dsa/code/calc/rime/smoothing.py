"""Bounds the mean smoothing sum of Lemma 3 at the widths that Rime's rows use.

Run: python3 smoothing.py   (a few seconds)
A matrix is good if the sum is at most 2^-110; Markov's inequality turns a mean of 2^-x into a chance 2^(110 - x)
that a uniform matrix is not good.
"""
from _mldsa import SETS
from _renyi import log2_dual_mean

for name, width, ratio in ((65, 1183, 32), (65, 1390, 16), (87, 941, 32), (44, 930, 4)):
    print(f"ML-DSA-{name}, nonce variances ({ratio} w^2, w^2) at w = {width}: mean sum at most 2^{log2_dual_mean(SETS[name], width, ratio):.2f}")
