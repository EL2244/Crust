"""The model behind proofs/pingo.md: pad, shells, level, coin and the sizes of the check."""
import sys
from itertools import combinations
from math import ceil, comb, exp, expm1, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln, log_ndtr, ndtr, ndtri
from scipy.stats import chi

import _centred
from _few import CELLS, PS, RESPONSE, ROUNDING, _fit, at_rounds, rime, session, z_rate
from _shared_lack import high, low, totals

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "atlas"))
rest = rime("_rests").rest  # the variance of a rest, from the folder atlas

STEP, WINDOW, NORM, CUT = log(2) / 256, 6.0, 2**13, 2.0**-86
GAUSS, STOCK = (7.2 * 1.0033, 1.475 * 1.0033), (sqrt(20 / 3), sqrt(20 / 3))
# The tail chances at which the shells of the radius begin; the last shell ends at the cut.
TAILS = (1, 3 / 4, 1 / 2, 3 / 8, 1 / 4, 5 / 32, 3 / 32, 3 / 64, 3 / 128, 5 / 512, 2**-8, 2**-10, 2**-13, 2**-17, 2**-23, 2**-32)
LEVELS = tuple(-log2(x) for x in TAILS)
# pingo_cap.py: the cap at the tails 10^-1 to 10^-10, by the load on the first part.
CAPS = {0.03: (1.426, 1.487, 1.534, 1.574, 1.607, 1.637, 1.667, 1.694, 1.719, 1.745),
        0.30: (1.337, 1.383, 1.417, 1.447, 1.473, 1.497, 1.518, 1.538, 1.557, 1.575),
        0.40: (1.323, 1.366, 1.399, 1.425, 1.449, 1.471, 1.491, 1.510, 1.528, 1.545),
        0.50: (1.324, 1.367, 1.399, 1.426, 1.450, 1.471, 1.491, 1.509, 1.526, 1.543)}
HINTS = _fit.hint_curve(65)[0]


def cap(load, tail):
    loads = sorted(CAPS)
    at = [np.interp(-np.log10(tail), range(1, 11), CAPS[x]) for x in loads]
    return float(np.interp(load, loads, at))


def pad(active, parties, variance, key, first, second, least=0.0, fit=None):
    """(B, chance that the format passes) at total deviations first and second, for 98% of keys passing the check."""
    v1, v2 = first**2 / active, second**2 / active - ROUNDING
    one, two = 1280 * key[0]**2 / v1, 1536 * key[1]**2 / v2
    tail = 0.02 / (parties * comb(parties - 1, active - 1))
    top = np.polyval(fit, -ndtri(tail)) if fit else cap(one / (one + two), tail)
    squared = 49 * variance * top * (one + two)
    reserve = max(1200**2 / v2, 32 * 1183**2 / v1)
    return sqrt(max(squared * 1.002 / (1 - reserve), squared + least**2)), HINTS(second) * z_rate(PS, first) - _fit.MARGIN


def shells(levels=LEVELS):
    """(chance, upper end) of each shell of the radius."""
    tails = np.array([2.0**-x for x in levels] + [0.0])
    return -np.diff(tails), chi.isf(CUT + (1 - CUT) * tails[1:], 257)


GRID = np.arange(-26, 26, 0.004)


def cheater(levels=LEVELS, glaze=False):
    """ln of the mass of a cheater's best score over B on GRID. Here it takes the upper end of its shell, or radius 0."""
    if glaze:  # 63 shells with two ends each, as in proofs/glaze.md, Lemma 3
        tails = np.array([1 - k / 32 for k in range(32)] + [(1 - k / 32) / 32 for k in range(1, 32)] + [2.0**-78])
        chance, ends, slack = [1 / 32] * 31 + [1 / 1024] * 32, chi.isf(tails, 257), 5 / 4096
        ends[0] = chi.ppf(2.0**-78, 257)
        low, high = ends[:-1], ends[1:]
    else:
        (chance, high), slack = shells(levels), 8 / NORM
        low = None
    mass = np.full(GRID.shape, -np.inf)
    for j, p in enumerate(chance):
        radius = np.where(GRID > 0, high[j], high[j] if low is None else low[j]) * (1 + slack)
        cos = GRID / radius
        d = gammaln(257 / 2) - gammaln(128) - log(pi) / 2 + 127 * np.log(np.maximum(1 - cos**2, 1e-300)) - np.log(radius)
        mass = np.logaddexp(mass, np.where(abs(cos) < 1, d, -np.inf) + log(p))
    mass += log(0.004)
    if low is None:
        zero = np.searchsorted(GRID, 0)
        mass[:zero], mass[zero] = -np.inf, log(0.5 + exp(mass[zero]))
    return mass


def margin(b):
    """What a cheater's score may exceed its forced value by: one step, and the roundings of direction, radius and rotation."""
    return STEP + 0.0236 * b + 1e-5


def lack(top, active, cheats, b, mass, over, extra):
    """ln E(exp(total - top) - 1)+ for honest scores of variance B^2 + extra and cheaters' best scores plus 'over'."""
    honest = (active - cheats) * (1 + extra / b**2)
    tilt, size = (top + active * b * b / 2) / (active * b), 1 << 16
    w = mass + tilt * GRID
    t = np.exp(w - w.max())
    norm = w.max() + log(t.sum())
    t /= t.sum()
    centre = int(round(((t * GRID).sum() - GRID[0]) / 0.004))
    padded = np.roll(np.concatenate([t, np.zeros(size - len(t))]), -centre)
    freq = np.fft.rfftfreq(size, 0.004) * 2 * pi
    total = np.maximum(np.fft.irfft(np.fft.rfft(padded)**cheats * np.exp(-honest * freq**2 / 2), size), 0)
    index = np.arange(size)
    place = cheats * GRID[centre] + honest * tilt + np.where(index > size // 2, index - size, index) * 0.004
    gap = b * place - active * b * b / 2 + over * cheats - top
    keep = gap > 0
    start = place[keep].min()
    sum_ = (total[keep] * np.exp(-tilt * (place[keep] - start)) * np.expm1(gap[keep])).sum()
    return log(max(sum_, 1e-300)) - tilt * start + cheats * norm + honest * tilt**2 / 2


def level(active, cheats, b, mass, over=None, extra=pi * STEP**2 / 2, budget=0.265):
    """The least level at which 2^72 attempts lack at most 'budget' at large totals."""
    over = margin(b) if over is None else over
    return brentq(lambda top: lack(top, active, cheats, b, mass, over, extra) + 72 * log(2) - log(budget),
                  2.4 * sqrt(active) * b, 30 * sqrt(active) * b, xtol=1e-4)


def exact(active, cheats, b):
    """(level, chain, 2^72 (Z - 1)): the least level in steps of 0.01 and the least chain at which 2^72 attempts lack 0.265 and 0.01."""
    sums = totals(active, cheats, b, margin(b))
    top = next(x / 100 for x in range(20, 800) if max(high(u, x / 100) for u, _ in sums) * 2.0**72 <= 0.265)
    n = next(n for n in range(8, 40) if max(low(d, top, n) for _, d in sums) * 2.0**72 <= 0.01)
    return top, n, (1 + 1e-5) * 2.0**72 * max(high(u, top) + low(d, top, n) for u, d in sums)


# the size m and the count for each class of entries of one proof: 2^m sets the step of the mask, and the function bits allows an entry up to 2^(m + 4) from its centre
ENTRIES = dict(direction=(9, 257), rank=(31, 1), wrap=(0, 1), shell=(0, len(LEVELS) - 1), radius=(15, 1), pad=(19, 1), product=(57, 1),
               gap=(63, 1), parity=(0, 13), carry=(0, 1), norm_squares=(9, 3), rank_root=(31, 1), rank_squares=(16, 3),
               radius_squares=(15, 3), pad_squares=(11, 6), gap_root=(63, 1), gap_second=(32, 1), gap_rest=(33, 1))
KAPPA = (14, 128)


def width(signers, f, active):
    """w0: a mask piece of an entry of size 2^m has the step 2^(m + w0)."""
    return 43


def bits(m, signers, f, w0):
    """Bits of a masked entry: its size plus nine deviations of the sum of all pieces, on both sides."""
    sigma = 2.0**(m + w0) * sqrt(8 + 1 / 6) * sqrt(comb(signers - 1, f))
    return ceil(log2(2 * (9 * sigma + 2.0**(m + 4))))


def proof_bytes(signers, f, active):
    """(masked entries, folding) of one proof."""
    w0 = width(signers, f, active)
    return ceil(sum(n * bits(m, signers, f, w0) for m, n in ENTRIES.values()) / 8), 19 * 32


def adder(active):
    total, carries = 0, 0
    for _ in range(12):
        carries = (active + carries) // 2
        total += carries
    return total


def coin_bits(active, n):
    """Bits sent for one coin (proofs/pingo-coin.md, section 7): two tables, the chain, the adder and 13 open bits."""
    return 2 * (11 + 46 + 4) + (n - 1) + adder(active) + 13


def engine_check(active, n, attempts):
    """(field values sent, levels) of the engine's folded check."""
    count = attempts * (206 + n - 1 + adder(active) + 12)
    levels = next(l for l in range(1, 20) if 8**l > count)
    return 2 * -(-(count + 1) // 8**(levels - 1)) - 2 + 14 * (levels - 1) + 1, levels


POOL = 1000  # attempts of a pool
MASS = cheater()


def kappas(signers, active, load=None, sets=6):
    """Masked kappa that a signer (sends, receives) in a pool: one from each member of each active set. sets counts the sets where load is given."""
    sets = (1 if active == signers else signers) if load is None else sets
    own = sets * (load or active / signers)
    return own, sets * active - own


def pool_bytes(signers, f, active, n, load=None, attempts=POOL):
    """(sent, received, rounds) of the fixed part of a pool: the name, the engine's check and verdict, masked kappa, the toss."""
    (own, others), (values, levels) = kappas(signers, active, load), engine_check(active, n, attempts)
    kappa = KAPPA[1] * bits(KAPPA[0], signers, f, width(signers, f, active)) / 8
    return (32 + 32 * values + 32 * (signers - 1) + own * kappa + 32, 32 * signers + 32 * values + 32 + others * kappa + 32 * (f + 1),
            1 + 25 + levels + 2 + 2)


def prices(signers, f, active, n, K, load=None):
    """kB that a signer sends in the mean over turns, and receives, for each attempt, call and block of K attempts."""
    share, coin, pool = load or active / signers, coin_bits(active, n) / 8, pool_bytes(signers, f, active, n, load)
    proof = sum(proof_bytes(signers, f, active)) + 32 + 64 * ceil(log2(K))
    up = (share * (1000 * CELLS + 2) + coin + pool[0] / POOL, share * (proof + 1000 * RESPONSE) + 32 * (f + 1),
          share * (64 + 64 + 48) + (1 - share) * (f + 1) * 32)
    down = (share * 1000 * CELLS + coin + pool[1] / POOL, (active - share) * proof + 2 * active + 50, active * (128 + share * 48) + 70)
    few = f * share * proof + (active - share - f * share) * (64 + 14 * 32) + 2 * active + 50
    return [x / 1000 for x in up], [x / 1000 for x in down], few / 1000


def schedules(signers, f, active, top, passes, n, load=None):
    """(rounds, sent, (K, blocks, calls), received, received with f readers for each proof, sent after the message, attempts used).

    One to four blocks of K attempts run side by side, and each block allows one call. Rounds and the bytes sent after the message hold with spare commitments ready."""
    p, out = exp(-top) * -expm1(-WINDOW), []
    for K in map(int, np.unique(np.geomspace(1, 5 / p + 4, 40).astype(int))):
        up, down, few = prices(signers, f, active, n, K, load)
        for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (4, 4)):
            run = lambda per, call, fixed: session(blocks, 1 - (1 - p)**K, passes, K * per + fixed, call, 0, 2, 2, want)
            share = load or active / signers
            late = run(share * 0.002, up[1], up[2] - share * 0.128)[1]
            out.append((*run(*up), (K, blocks, want), run(*down)[1], run(down[0], few, down[2])[1], late, run(1, 0, 0)[1]))
    return out


def fit(signers, parties, f, active, variance, key, first, second, load=None, measured=None):
    """The row at these total deviations, which a search over steps of 2,500 and 250 chose for the fewest bytes at five rounds.
    B comes from the model of the key check, or from the pass rates of proofs/pingo-keys.md where these allow less."""
    b, passes = pad(active, parties, variance, key, first, second)
    assert measured is None or 0.97 * b < measured < b
    b = measured or ceil(b * 1e4) / 1e4
    top, n, z = exact(active, min(f, active - 1), b)
    return dict(b=b, top=top, n=n, z=z, passes=passes, first=first, second=second, points=schedules(signers, f, active, top, passes, n, load),
                attempts=exp(top) / -expm1(-WINDOW) / passes)


def fit_centred(signers, parties, f, active, variance, key, plain, load=None):
    """Schedules of the same key with a centred row, at the measured pass and at widths chosen again. B keeps the ratio of the plain row to the model."""
    scale, slope = plain["b"] / pad(active, parties, variance, key, plain["first"], plain["second"])[0], plain["top"] / plain["b"]
    rows = _centred.pads(active, variance, key, lambda x: cap(x, 0.02 / (parties * comb(parties - 1, active - 1))), ROUNDING, 1.002, _fit.MARGIN)
    rows = sorted((x for x in rows if x[1] > 0.3), key=lambda x: (3.2 * exp(slope * scale * x[0]) + 9) / x[1]**1.4)[:30:3]
    b, passes, *_ = min(rows, key=lambda x: at_rounds(schedules(signers, f, active, slope * scale * x[0], x[1], plain["n"], load), 5) or np.inf)
    top, n, _ = exact(active, min(f, active - 1), ceil(min(scale, 1) * b * 1e4) / 1e4)
    return schedules(signers, f, active, top, passes, n, load)


def other(points, rounds, column):
    """The value of another column at the mix of two schedules that at_rounds takes."""
    best = min(((x[1], x[column]) for x in points if x[0] <= rounds), default=None)
    for x in points:
        for y in points:
            if x[0] <= rounds < y[0] and y[1] < x[1]:
                t = (rounds - x[0]) / (y[0] - x[0])
                best = min(best, (x[1] + t * (y[1] - x[1]), x[column] + t * (y[column] - x[column])))
    return best[1]


# Covers: blocks of T' - 1 among N parties, as bit masks, such that each set of f parties lies in a block.
COVERS = {(10, 6, 3): (246, 748, 715, 483, 559, 343, 795, 888, 924, 437),
          (13, 8, 4): (7004, 2919, 957, 6207, 6092, 5939, 6603, 7589, 1271, 3755, 3449, 4602, 7770, 4974, 4038, 6897, 5741, 6038, 3486)}


def on_cover(parties, active, f):
    """The blocks of each coefficient (the cover under a public permutation), and the weights of each share on them."""
    cover, rng = COVERS[parties, active - 1, f], np.random.default_rng(parties)
    assert all(any(all(u >> i & 1 for i in c) for u in cover) for c in combinations(range(parties), f))
    inside = np.array([[u >> i & 1 for i in range(parties)] for u in cover], dtype=bool)
    blocks = np.stack([inside[:, rng.permutation(parties)] for _ in range(2816)])
    for group in combinations(range(parties), active):
        holders = (~blocks[:, :, group]).sum(axis=2)
        for i in group:
            yield ~blocks[:, :, i] / holders
