#!/usr/bin/env python3
"""The table of losses after Lemma 31, in Appendix B.
The output is in joint_tails.out. The function A_D(w) comes from short-proofs/release-absorb-proofs/parts_d_e.py."""

import contextlib, io, os, sys
from math import sqrt
import numpy as np

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'short-proofs', 'release-absorb-proofs'))
with contextlib.redirect_stdout(io.StringIO()):
    from parts_d_e import largest, log2_A


def joint(D1, D2, ratio, bins=2000):
    """The bound of Lemma 31(c) without wrap terms, at P / E = ratio. Thresholds are in units of E."""
    e = np.geomspace(D1 / 2, 0.01, bins)
    a = [1.0] + [2.0 ** log2_A(D1, x) for x in e]
    return a[-1] + sum((a[k] - a[k + 1]) * 2.0 ** log2_A(D2, ratio / e[k]) for k in range(bins))


def largest_ratio(D1, D2, error):
    lo, hi = 1.0, D1 * D2 / 4
    for _ in range(30):
        mid = sqrt(lo * hi)
        lo, hi = (mid, hi) if joint(D1, D2, mid) <= error else (lo, mid)
    return lo


print('Loss of two layers: joint bound at 2^-133, each layer at 2^-134')
for D1, D2 in (256, 256), (192, 192), (160, 256):
    w1, w2 = (largest(lambda w: log2_A(D, w) <= -134, D / 2) for D in (D1, D2))
    mean = D1 * D2 / 4
    print('  %d, %d: %.1f, %.0f' % (D1, D2, mean / largest_ratio(D1, D2, 2.0**-133), mean / (w1 * w2)))
