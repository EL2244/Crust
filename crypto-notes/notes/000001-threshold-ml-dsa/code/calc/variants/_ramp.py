"""The model of attempts for signers that open all of w and test their pieces by a matched table (ideas/test-split/rime-wider.md, all-live.md)."""
from math import comb, log

import numpy as np
from scipy.stats import norm

import _centred as CE

Q, BOUND, RESERVE = 8380417, 524092, 2 * 1183 ** 2
# The share of sums with at most 55 hints, by the deviation of the second part. These signers filter challenges at the bound 1,250, and ramp_hints.py
# measures NARROW there. PLAIN is a model at Rime's bound 2,048 (steered_hints.py). A centred row has the deviation 50,000 and takes the measured pass of _centred.py.
NARROW = {19000: .9917, 20500: .9715, 22000: .9213, 23500: .8282, 25000: .6860, 26500: .5161, 28000: .3414}
PLAIN = {19000: .9946, 20500: .9791, 22000: .9366, 23500: .8494, 25000: .7110, 26500: .5381, 28000: .3617}
FIT, WIDE = (np.polyfit([s / 1e4 for s in rates], [log(p / (1 - p)) for p in rates.values()], 3) for rates in (NARROW, PLAIN))


def price(N, T, energy, slope, centred=False, share=1, key=(7.04, 1.403), table=None, one_piece=True):
    """Attempts, B, bits, the share of sums that fit and gamma, at the widths that send least. share: honest signers who share the
    reserve. table: the B of a table, which the shifts must not pass and at which the test is priced."""
    z = 2.6 if one_piece else norm.isf(0.01 / (N * comb(N - 1, T - 1)))      # the test of a key holds for one piece, or for all rests
    slack, reserve, best = (1 + .027 * z + .31 * (1 + .115 * z + .005 * z * z) ** .5) / 1.428, RESERVE / share, None
    h, s = np.meshgrid(np.arange(2.0, 3.3, 0.0125) * 1e4, np.arange(11.5, 14.5, 0.05) * 1e4, indexing="ij")
    for bits in (10, 11, 12):
        cells = (Q / 2 ** bits) ** 2 / 12
        V, V1 = h * h / T - cells, s * s / T
        ok = (V > 1.4 * reserve) & (V1 > 34 * reserve)
        second = 1 / np.where(ok, V - reserve, 1)
        wide = 1 / second / (50000 ** 2 / T - cells - reserve) if centred else 1
        first, second = 0.385 * (key[0] / 7.04) ** 2 * 32 / np.where(ok, V1 - 32 * reserve, 1), 0.615 * (key[1] / 1.403) ** 2 * second * (5 + wide) / 6
        B = np.sqrt(346000 / 1.428 * CE.raised(1.428 * slack, first / (first + second), wide) * energy * (first + second))
        if table:
            ok, B = ok & (B <= table), np.full_like(B, table)
        fit = CE.hints(h, 50000) * CE.box(s) if centred else (1 - 2 * norm.sf(BOUND / s)) ** 1280 / (1 + np.exp(-np.polyval(FIT, h / 1e4)))
        attempts = np.where(ok, np.exp(np.minimum(T * (slope * B + B * B / 2), 50)) / fit, np.inf)
        at = np.unravel_index(np.argmin(attempts), attempts.shape)
        if best is None or attempts[at] * bits < best[0] * best[2]:
            best = (float(attempts[at]), float(B[at]), bits, float(fit[at]), float(1 - reserve / V[at]))
    return best


def session(attempts, bits, fit, K, more=0):
    """kB sent and rounds after the message, in sessions of K attempts, as code/calc/all-live/sessions.py counts them.
    Spare commitments wait for the repeats of failed sessions, so the rounds count no Commit."""
    p = 1 / (attempts * fit)
    none, one = (1 - p) ** K, K * p * (1 - p) ** (K - 1)
    two = 1 - none - one
    signs = one * fit + two * (1 - (1 - fit) ** 2)
    return (64 + more + 192 * bits * K + 48 + (K + 7) // 8 + 3680 * (one + 2 * two)) / signs / 1e3, (3 - none) / signs


def within(row, rounds, more=0):
    """The session that sends least within this many rounds: kB, rounds and K."""
    return min(((*session(row[0], row[2], row[3], K, more), K) for K in range(1, 2500) if session(row[0], row[2], row[3], K)[1] <= rounds), default=(0, 0, 0))
