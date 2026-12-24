"""Renyi divergence of order 2^14 of one coefficient of the sampler from the exact discrete Gaussian, at the key's variances
and at both variances of every class of each parameter set. A vector must stay under 2^-81 (proofs/whiteout.md, section 3).
The control moves 2^-34 of mass between two sizes at the smallest variance of a class, and must exceed the bound.

Run: python3 sampler_classes.py   (about eight minutes on four cores)
"""
import sys
from math import log2
from multiprocessing import Pool
import mpmath  # noqa: F401 (rime/sampler.py needs it)
from _classes import SETS, divergence, hide, sampler

if __name__ == "__main__":
    variances = {name: {64**2, key2**2} | {v for k in range(2, most + 1) for v in hide(s1, s2, k)}
                 for name, (s1, s2, key2, _, most) in SETS.items()}
    every = sorted(set().union(*variances.values()), reverse=True)
    with Pool() as pool:
        found = dict(zip(every, pool.map(divergence, every, 1)))
    holds = True
    for name, own in variances.items():
        worst, at = max((found[v], v) for v in own)
        vector = worst + log2(2816)
        holds &= vector < -81
        print(f"{name}, {len(own)} variances: worst divergence of a coefficient 2^{worst:.2f}, at variance {at}; "
              f"a vector of 2,816 coefficients 2^{vector:.2f}, under 2^-81: {vector < -81}")
    control = sampler.line(str(min(v for v in every if v > 64**2)), 2**70)[0] + log2(2816)
    print(f"control 2^{control:.2f}: {'seen' if control > -81 else 'not seen'}")
    sys.exit(not holds or control <= -81)
