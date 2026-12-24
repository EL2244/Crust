"""The format share of Frazil on the three parameter sets (proofs/other-sets-frazil.md): the chance that an accepted attempt has at most omega hints.

Run:  python3 sets_frazil_format.py   (about ten minutes)

For each commitment, shift and pick the chance is exact for Gaussian noise of the stated deviation on w beside c t_0 (a sum of independent
bits). Means run over 32 keys and 25 commitments each. _sets_frazil.py holds the printed rows as data, and the last check compares them.
"""
import sys
from math import sqrt

import numpy as np
from scipy.special import erfc

from _sets import Q, Set, centre
from _sets_frazil import FIT, NEAR, FILTER, WIDTHS
from _sets_pick import Pick, auto, rotations

bad, roots = [], np.exp(2j * np.pi * np.arange(256) / 256)[:, None]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def within(S, d, s):
    p = erfc((S.G2 - abs(d)) / s / sqrt(2)) / 2
    p = p[p > 1e-10]
    return (np.fft.fft(np.prod(1 - p + p * roots, axis=1)).real / 256)[:S.OMEGA + 1].sum()


def shares(name, rows, near, keys=32, each=25, plain=False):
    S, rng, W = Set(name), np.random.default_rng(name), WIDTHS[name]
    acc = np.zeros(len(W))
    for _ in range(keys):
        key = S.keygen(rng)
        P, turns = Pick(S, key["A"], near, FILTER[name], rows), np.concatenate([rotations(x) for x in key["t0"]]).astype(float)
        for i in range(each):
            w, plus, mu = rng.integers(0, Q, 256 * S.K), S.times(key["A"], rng.integers(-4, 5, (S.L, 256))).ravel(), rng.bytes(64)
            held = (P.rd(w) + P.rd(plus)) % P.m
            if i == 0:
                assert (P.scores(held) == P.scores(held, native=False)).all()
            k, w1, _, c, _ = (None, *P.challenge(mu, held)) if plain else P.pick(mu, held)
            d = centre(w + plus + (0 if plain else P.product(k)) + (turns @ c).astype(np.int64) - w1 * 2 * S.G2, Q)
            acc += [within(S, d, x) for x in W]
    return acc / (keys * each)


for name in (44, 65, 87):
    S, rng = Set(name), np.random.default_rng(7)
    f = np.array([(auto(S.sample_in_ball(rng.bytes(S.CT)))[1:] ** 2).sum() for _ in range(20000)])
    print(f"ML-DSA-{name}: the filter at {FILTER[name]:,} admits {(f <= FILTER[name]).mean():.3f}; deviations {WIDTHS[name][0]:,} to {WIDTHS[name][-1]:,} in steps of 500")
    for rows in (16, 64):
        got = shares(name, rows, NEAR[name, rows])
        check(f"{512 * rows:,} offsets, score from {NEAR[name, rows]}: " + ", ".join("%.3f" % x for x in got), max(abs(a - b) for a, b in zip(got, FIT[name, rows])) < 0.0006)
    got = shares(name, 16, 0, 8, 10, plain=True)
    mid = len(got) // 2
    check(f"control, no offset: {got[mid]:.2f} at {WIDTHS[name][mid]:,}, against {FIT[name, 16][mid]:.2f}", got[mid] < FIT[name, 16][mid] - 0.2)
main = (.998, .997, .995, .993, .989, .984, .977, .968, .957, .942, .923, .901, .874, .842)
check("control: on ML-DSA-65 the row lies within 0.012 of that of moulin_tables_constants.py", max(abs(a - b) for a, b in zip(main, FIT[65, 16])) < 0.012)
sys.exit(1 if bad else 0)
