#!/usr/bin/env python3
"""How often an attempt of majority Moulin needs more than 55 hints, as the low part t0 of the key grows.

Run: python3 majority-hints.py        (a few minutes)
The Lean claim on reaching a signature takes a premise: for all but a share eps of matrices and keys, the chance is at most delta.
This script supports a choice of delta and eps on a model and proves nothing. Matrices, offsets, hashes and the pick are real.
t0 is uniform and then scaled to a set norm. y' + c s_2 is normal, with dithers of 2.5 times the variance of the small row's chain,
the most that the premise allows. Chernoff's bound gives the share of uniform t0 whose squared norm passes each level.
"""
from math import log, log2, sqrt
from multiprocessing import Pool

import numpy as np
from scipy import integrate, optimize

from _mldsa import *
from _pick import *
from _moulin import *
from rates import hint_counts

KEYS, PER_KEY = 96, 300
MEAN = 1536 * 4096**2 / 3
WIDTH = sqrt(VAR / (2 * SETS["small"]["g"][1]) ** 2 + 2.5 * dither_width("small")[1] ** 2 + 49 * 20 / 3 + 128 / 12)


def share(level):
    """log2 of Chernoff's bound on the chance that the squared norm of a uniform t0 passes level times its mean."""
    exponent = lambda s: 1536 * (log(integrate.quad(lambda u: np.exp(s * u * u), 0, 1)[0]) - s * level / 3)
    return optimize.minimize_scalar(exponent, bounds=(0, 5), method="bounded").fun / log(2)


def one_key(job):
    level, seed = job
    rng = np.random.default_rng(seed)
    offsets = Offsets(expand_a(rng.bytes(32)))
    t0 = rng.integers(-4095, 4097, 1536).astype(np.float64)
    if level:
        t0 *= sqrt(level * MEAN / (t0 @ t0))
    turns = np.concatenate([rotations(t0[i:i + 256]) for i in range(0, 1536, 256)])
    misses = []
    for w in rng.integers(0, Q, (PER_KEY, 1536)):
        chosen = pick(rng.bytes(64), rd(w) % 2**14, offsets)
        if chosen is None:
            misses.append(0.0)
            continue
        k, w1, _, c, _ = chosen
        base = w + np.rint(turns @ c).astype(np.int64) + offsets.product(k)
        misses.append(1 - hint_counts(centre(base - w1 * 2 * GAMMA2, Q), WIDTH)[:OMEGA_HINTS + 1].sum())
    return np.mean(misses), np.var(misses, ddof=1) / PER_KEY


if __name__ == "__main__":
    print(f"width of y' + c s_2: {WIDTH:.0f}; {KEYS} keys a line, {PER_KEY} attempts a key")
    with Pool() as pool:
        for level in (0, 1.0, 1.1, 1.2, 1.25, 1.5):
            runs = np.array(pool.map(one_key, [(level, int(1000 * level) * 1000 + i) for i in range(KEYS)]))
            between = sqrt(max(runs[:, 0].var(ddof=1) - runs[:, 1].mean(), 0))
            tail = f"share of t0 above this norm at most 2^{share(level):.1f}" if level > 1 else ""
            print(f"squared norm {'as drawn' if not level else f'{level:.2f} of the mean'}: mean {runs[:, 0].mean():.4f}, largest {runs[:, 0].max():.4f}, "
                  f"deviation between keys {between:.4f}; {tail}".rstrip("; "))
