"""A variant of _pingo.py (312 entries, longer masks), on which the scripts for helpers and larger groups are priced."""
import sys
from itertools import combinations
from math import ceil, comb, exp, expm1, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln, log_ndtr, ndtr, ndtri
from scipy.stats import chi

from _few import CELLS, PS, RESPONSE, ROUNDING, _fit, at_rounds, rime, session, z_rate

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


def pad(active, parties, variance, key, first, second, least=0.0, fit=None, count=None):
    """(B, chance that the format passes) at total deviations first and second, for 98% of keys passing the check.
    count: the checked rests, where they are not those of all active sets among the parties."""
    v1, v2 = first**2 / active, second**2 / active - ROUNDING
    one, two = 1280 * key[0]**2 / v1, 1536 * key[1]**2 / v2
    tail = 0.02 / (count or parties * comb(parties - 1, active - 1))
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


def chain(active, cheats, b, mass, top):
    """The least length of the chain of fair bits at which 2^72 attempts lack at most 0.01 at small totals (Chernoff)."""
    for n in range(8, 40):
        x, best = n * log(2) - top - WINDOW, np.inf
        for s in np.arange(1, 400, 1.0):  # E exp(total) 1[total < -x] <= exp(-s x) E exp(-(s - 1) total)
            t = s - 1
            m = mass + t * b * GRID
            cheat = m.max() + log(np.exp(m - m.max()).sum()) + t * (b * b / 2 + margin(b))
            best = min(best, -s * x + cheats * cheat + (active - cheats) * (t * (b * b / 2 + STEP) + t * t * b * b / 2))
        if x > 0 and best + 72 * log(2) <= log(0.01):
            return n


# the size m and the count for each class of entries of one proof: 2^m sets the step of the mask, and the function bits allows an entry up to 2^(m + 4) from its centre
ENTRIES = dict(direction=(9, 257), rank=(35, 1), norm_squares=(10, 3), wrap=(0, 1), shell=(0, len(LEVELS) - 1), rank_squares=(36, 3),
               radius=(16, 1), radius_squares=(17, 3), pad=(20, 1), pad_squares=(12, 6), product=(57, 1), score_squares=(34, 6),
               parity=(0, 13), carry=(1, 1))
KAPPA = (14, 128)


def width(signers, f, active):
    """w0: a mask piece of an entry of size 2^m has the step 2^(m + w0)."""
    return 42


def bits(m, signers, f, w0):
    """Bits of a masked entry: its size plus 14.6 deviations of the sum of all pieces, on both sides."""
    sigma = 2.0**(m + w0) * sqrt(32 + 1 / 6) * sqrt(comb(signers - 1, f))
    return ceil(log2(2 * (14.6 * sigma + 2.0**(m + 4))))


def proof_bytes(signers, f, active):
    """(masked entries, folding) of one proof."""
    w0 = width(signers, f, active)
    return ceil(sum(n * bits(m, signers, f, w0) for m, n in ENTRIES.values()) / 8), 21 * 32


def coin_bits(active, n):
    """ANDs of one coin, and the 13 opened bits: two alias tables, the chain, and the adders of the masks."""
    return 2 * (11 + 43 + 4) + (n - 1) + 12 * active + 13


POOL = 1000  # attempts of a pool
MASS = cheater()


def kappas(signers, active, load=None, sets=6):
    """Masked kappa that a signer (sends, receives) in a pool: one from each member of each active set. sets counts the sets where load is given."""
    sets = (1 if active == signers else signers) if load is None else sets
    own = sets * (load or active / signers)
    return own, sets * active - own


def pool_bytes(signers, f, active, n, load=None, sets=6):
    """(sent, received, rounds) of the fixed part of a pool: nonces, the engine's check and echoes, masked kappa, the toss."""
    (own, others), levels = kappas(signers, active, load, sets), ceil(log(POOL * coin_bits(active, n), 4))
    kappa = KAPPA[1] * bits(KAPPA[0], signers, f, width(signers, f, active)) / 8
    up = 32 + levels * 6 * 32 + 4 * 32 + (levels + 5) * 32 * (signers - 1) + own * kappa + 32
    down = 32 * signers + levels * 6 * 32 + 4 * 32 * signers + (levels + 5) * 32 * (signers - 1) + others * kappa + 32 * (f + 1)
    return up, down, 1 + 46 + 12 + 1 + 2 * levels + 5 + 2


def prices(signers, f, active, n, K, load=None, sets=6):
    """kB that a signer sends in the mean over turns, and receives, for each attempt, call and block of K attempts."""
    share, coin, pool = load or active / signers, coin_bits(active, n) / 8, pool_bytes(signers, f, active, n, load, sets)
    proof = sum(proof_bytes(signers, f, active)) + 32 + 64 * ceil(log2(K))
    up = (share * (1000 * CELLS + 2) + coin + pool[0] / POOL, share * (proof + 1000 * RESPONSE) + 32 * (f + 1),
          share * (64 + 64 + 48) + (1 - share) * (f + 1) * 32)
    down = (share * 1000 * CELLS + coin + pool[1] / POOL, (active - share) * proof + 2 * active + 50, active * (128 + share * 48) + 70)
    few = f * share * proof + (active - share - f * share) * (64 + 15 * 32) + 2 * active + 50
    return [x / 1000 for x in up], [x / 1000 for x in down], few / 1000


def schedules(signers, f, active, top, passes, n, load=None, sets=6):
    """(rounds, sent, (K, blocks, calls), received, received with f readers for each proof, sent after the message, attempts used).

    One to three blocks of K attempts run side by side, and each block allows one call. Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready."""
    p, out = exp(-top) * -expm1(-WINDOW), []
    for K in map(int, np.unique(np.geomspace(1, 5 / p + 4, 40).astype(int))):
        up, down, few = prices(signers, f, active, n, K, load, sets)
        for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3)):
            run = lambda per, call, fixed: session(blocks, 1 - (1 - p)**K, passes, K * per + fixed, call, 0, 2, 2, want)
            share = load or active / signers
            late = run(share * 0.002, up[1], up[2] - share * 0.128)[1]
            out.append((*run(*up), (K, blocks, want), run(*down)[1], run(down[0], few, down[2])[1], late, run(1, 0, 0)[1]))
    return out


def fit(signers, parties, f, active, variance, key, rounds=5.0, stretch=1.0, load=None):
    """The widths with the fewest bytes sent at this mean number of rounds. B and the level are rounded up."""
    rough, cheats = [], min(f, active - 1)
    for first in range(95000, 140001, 2500):
        for second in range(19000, 27001, 250):
            if second**2 / active - ROUNDING > 2 * 1200**2:
                b, passes = pad(active, parties, variance * stretch**2, key, first, second)
                rough.append(((exp(9.4 * b * sqrt(active)) * 1.6 * 1.95 + 7.2) / passes**1.5, ceil(b * 1e4) / 1e4, passes, first, second))
    best = None
    for _, b, passes, first, second in sorted(rough)[:6]:
        top = ceil(level(active, cheats, b, MASS) * 100) / 100
        n = chain(active, cheats, b, MASS, top)
        points = schedules(signers, f, active, top, passes, n, load)
        sent = at_rounds(points, rounds) or np.inf
        if best is None or sent < best["sent"]:
            best = dict(sent=sent, b=b, top=top, n=n, passes=passes, first=first, second=second, points=points,
                        attempts=exp(top) / -expm1(-WINDOW) / passes)
    return best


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
