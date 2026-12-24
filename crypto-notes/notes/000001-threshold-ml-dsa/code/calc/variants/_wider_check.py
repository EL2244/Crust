"""The model behind proofs/pingo-wider-check.md: helpers, teams, coverings and the dealt check."""
from functools import lru_cache

import _centred
from _few import _fit, points
from _shared_first import *

P_BYTES, EXT, ROWS, LINK = 10, 3, 96, 160  # the prime of 80 bits, the degree of its extension, rows of the shortness test, parity tests
LEAF, LATER, FOLD = 259, 147, 21  # dealt entries before the toss and after it; values in the extension
dealt_margin = lambda b: STEP + 0.015 * b + 6e-5
cell = lambda bits_: (1536 * bits_ / 8, 4.0**(23 - bits_) / 12)  # bytes of a commitment, variance of its rounding


def pad_at(active, rests, variance, key, first, second, rounding, slack):
    """As pad, for this count of checked rests, rounding of cells and slack for rounding kappa."""
    v1, v2 = first**2 / active, second**2 / active - rounding
    if v2 < 2 * 1200**2:
        return None
    one, two = 1280 * key[0]**2 / v1, 1536 * key[1]**2 / v2
    squared = 49 * variance * cap(one / (one + two), 0.02 / rests) * (one + two)
    return sqrt(squared * slack / (1 - max(1200**2 / v2, 32 * 1183**2 / v1))), HINTS(second) * z_rate(PS, first) - _fit.MARGIN


def fast_chain(active, cheats, b, top, over):
    s = np.geomspace(1, 400, 90)
    m = MASS[None, ::4] + log(4) + ((s - 1) * b)[:, None] * GRID[None, ::4]
    m[:, np.searchsorted(GRID[::4], 0)] = log(0.51)
    t, peak = s - 1, m.max(axis=1)
    cheat = peak + np.log(np.exp(m - peak[:, None]).sum(axis=1)) + t * (b * b / 2 + over)
    base = cheats * cheat + (active - cheats) * (t * (b * b / 2 + STEP) + t * t * b * b / 2)
    return next(n for n in range(8, 40) if n * log(2) > top + WINDOW and (base - s * (n * log(2) - top - WINDOW)).min() + 72 * log(2) <= log(0.01))


def far_tail(active, cheats, b, over, x):
    """log2 of e times Chernoff's bound on a total of all scores beyond x nats. The factor covers both sides (2 would do)."""
    s = np.geomspace(1, 3000, 120)
    m = MASS[None, ::4] + log(4) + (s * b)[:, None] * GRID[None, ::4]
    m[:, np.searchsorted(GRID[::4], 0)] = log(0.51)
    cheat = m.max(axis=1) + np.log(np.exp(m - m.max(axis=1)[:, None]).sum(axis=1)) + s * over
    return (1 + (cheats * cheat + (active - cheats) * (s * STEP + s * s * b * b / 2) + s * (active * b * b / 2 - x)).min()) / log(2)


@lru_cache(None)
def listed(count, s, a):
    """Values that a dealer lists for this many sharings, in whole deals on keys of at most a receivers."""
    if count <= 0 or a > s:
        return 0
    if a == 1:
        return count * s
    batch, whole = comb(s, a - 1), comb(s, a)
    return min(n * whole + listed(count - n * batch, s, a - 1) for n in {count // batch, -(-count // batch)})


def deals(count, s, a):
    """The deals behind listed(count, s, a), as pairs (number of deals, receivers on a key)."""
    if count <= 0 or a > s:
        return []
    batch = comb(s, a - 1)
    n = count if a == 1 else min({count // batch, -(-count // batch)}, key=lambda n: n * comb(s, a) + listed(count - n * batch, s, a - 1))
    return [(n, a)] + deals(count - n * batch, s, a - 1)


def plan(count, T, f, a):
    """(listed values, degree, values in a sharing): unpacked at degree T - f - 1, or packed."""
    most = (T - 2 * f + 2) // 3
    return min((listed(-(-count // k), T - 2 - e, a), e, k) for e, k in [(T - f - 1, 1)] + [(f + k - 1, k) for k in range(2, most + 1)])


class Design:
    """T check, 'active' of them draw nonces in a block. load: share of blocks in which the busiest party is active;
    checks: share in which it checks; engine: parties of the coin's engine; sets: distinct active sets in a pool;
    wide_at: the level above which a score takes 14 bits."""

    def __init__(self, T, f, active, load=None, checks=1.0, pieces=None, a=None, pool=1000, gates=True, kappas=None, a_engine=None, sets=None, wide_at=3.2):
        self.T, self.f, self.A, self.checks, self.a, self.pool, self.gates = T, f, active, checks, a, pool, gates
        self.load, self.pieces, self.a_engine = load or active / T, pieces or comb(T - 1, f), a_engine or a
        self.kappas = kappas or (1 if active == T else active)
        self.sets, self.wide_at = sets or (1 if self.kappas == 1 else T), wide_at
        self.margin, self.slack = (dealt_margin, 1.004) if a else (margin, 1.002)

    def entry_bits(self, m):
        return ceil(log2(2 * (14.6 * 2.0**(m + 42) * sqrt(32 + 1 / 6) * sqrt(self.pieces) + 2.0**(m + 4))))

    def parts(self, n, K, width):
        """Bytes: coin (up, down), pool (up, down, down with readers), proof (up, read by all, own part, summary), keys, block extra (up, down)."""
        T, f, A, M = self.T, self.f, self.A, 2 * self.f + 1
        ands, path = 116 + n - 1 + (width - 1) * A, 32 + 64 * ceil(log2(K))
        levels = ceil(log(self.pool * ands, 4))
        check = 32 + levels * 192 + 128 + (levels + 5) * 32 * (M - 1)
        check_down = 32 * T + levels * 192 + 128 * M + (levels + 5) * 32 * (M - 1)
        if not self.a:
            sets = min(self.sets, ceil(self.pool / K))  # a short pool has at most one active set for each block
            kappa, own = 128 * self.entry_bits(14) / 8, sets * self.load / self.checks  # each member of each active set sends one
            proof = ceil(sum(k * self.entry_bits(m) for m, k in ENTRIES.values()) / 8) + 672 + path
            coin = (ands + width) / 8
            down = check_down + kappa * (sets * A - own) + 32 * (f + 1)
            keepers = min(1, (f + 1) / A) * (self.pieces < comb(T - 1, f))  # on a covering a keeper deals its blind and a sharing of zero on pair keys
            blind, read = keepers * (32 * (T - f - 2) + 32 * f + 64), keepers * (32 * (T - 3) / (T - 1) + 96 + 64 * ceil(log2(T - f - 2)) * (T - f - 2) / (T - 1))
            return (coin, coin), (check + kappa * own + 32, down, down), (proof + blind, proof, read, 544), 32 * (f + 1), (0, 0)
        w, s, a, M = ceil(log2(T + 1)), T - 2 - (T - 1) // 2, self.a_engine, T  # the engine: points of w bits, at degree (T - 1)/2
        each = (s - a + 1) / a
        mask, mask_down, own, own_down = (each + 1 - 1 / w) * w / (T - f), w * (s + 2) / T, (each + 1 - 1 / w) * w, a * each / (T - 1) * w + w - 1
        check, check_down = check + (levels + 5) * 32 * (T - 2 * f - 1), check_down + (levels + 9) * 32 * (T - 2 * f - 1)
        coin = ((ands * (1 + mask) + (94 + n) * mask + width * own * self.load / self.checks + width) / 8,
                (ands * (1 + mask_down) + (94 + n) * mask_down + width * own_down * A + width) / 8)
        share = lambda count: plan(count, T, f, self.a)[0] * P_BYTES
        read = self.a / (T - 1)  # share of a dealer's list that one receiver reads, in the mean
        blind = (listed(EXT, T - 2 - f, 1) * P_BYTES if T > 2 * f + 1 else 0) + 32 * each  # a keeper's blinds; at T = 2f + 1 the first lies in the deal of the block
        lists, common = share(LEAF + LATER + EXT * FOLD + EXT) + blind * (f + 1) / A, (LEAF + LATER) * P_BYTES + ROWS * 30 / 8 + FOLD * 30 + path + 2 + 64
        proof = (lists + common, common, read * lists + 64 * ceil(log2(s)) * s / (T - 1), 64 + 128 + 15 * 30)  # one root and one path for all deals of a step
        m = width * self.pool / K * self.load / self.checks
        halves = ceil(log2(m / 2 + 1))
        values, folding = self.kappas * 128 + ROWS + LINK * (1 + halves), 2 * ceil(log2(m + LINK * (1 + halves))) + 1
        lists, common = share(values + EXT * folding) + LINK * own / 8, values * P_BYTES + ROWS * 3 + 30 * folding + LINK / 8 + 128
        active = self.load / self.checks
        up = check * (1 + each / (T - f)) + 32 + 96 + active * (lists + common)
        down = check_down * 1.5 + 128 * T + (A - active) * (read * lists + 128 * ceil(log2(s)) * s / (T - 1))
        big = plan(10**5, T, f, self.a)[0] / 10**5
        block = (width * (P_BYTES * (1 + big) + own / 8), width * (P_BYTES * (1 + big * read) + own_down / 8))
        return coin, (up, down + (A - active) * common, down + f * active * common + (A - active - f * active) * 700), proof, 62 * (f + 1), block

    def schedules(self, top, passes, n, bits_, load=None):
        """(rounds, sent, schedule, received, received with f readers, sent after the message, attempts used), in kB.
        Rounds and the bytes sent after the message hold on a ready pool, with spare commitments ready."""
        p, out, size, A, f, c = exp(-top) * -expm1(-WINDOW), [], cell(bits_)[0], self.A, self.f, self.checks
        load, width = load or self.load, 13 + (top > self.wide_at)
        for K in map(int, np.unique(np.geomspace(1, 5 / p + 4, 30).astype(int))):
            coin, pool, proof, keys, extra = self.parts(n, K, width)
            gate = (c - load) * (f + 1) * 32 * self.gates
            up = (load * (size + 2) + c * (coin[0] + pool[0] / self.pool), load * (proof[0] + 1000 * RESPONSE) + c * keys, load * (176 + extra[0]) + gate)
            fixed = A * (128 * c + load * 48) + 70 * c + (c * A - load) * extra[1]
            down = (load * size + c * (coin[1] + pool[1] / self.pool), (c * A - load) * (proof[1] + proof[2]) + c * (2 * A + 50), fixed)
            few = (down[0] + c * (pool[2] - pool[1]) / self.pool,
                   f * load * proof[1] + (c * A - load - f * load) * proof[3] + (c * A - load) * proof[2] + c * (2 * A + 50), fixed)
            for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3)):
                run = lambda per, call, fix: session(blocks, 1 - (1 - p)**K, passes, (K * per + fix) / 1000, call / 1000, 0, 2, 2, want)
                out.append((*run(*up), K, run(*down)[1], run(*few)[1], run(load * 2, up[1], up[2] - load * (128 + extra[0]))[1], run(1000, 0, 0)[1], K))
        return out


def whole_pool(d, n, K, width=13):
    """kB that an active signer sends and receives for a whole pool: fixed part, coins, twins and roots."""
    coin, pool, _, _, extra = d.parts(n, K, width)
    blocks, active = d.pool / K, d.load / d.checks
    return ((pool[0] + d.pool * coin[0] + blocks * active * (extra[0] + 64)) / 1000, (pool[1] + d.pool * coin[1] + blocks * ((d.A - active) * extra[1] + 64 * d.A)) / 1000)


def first_signature(d, r):
    """kB sent and received for a first signature on a pool of d.pool attempts: the whole pool, and the session without its part of it."""
    pts = hull(d.schedules(r["top"], r["passes"], r["n"], r["bits"]))
    full = [(*x[:2], *(y + w * (1 - x[6] / d.pool) for y, w in zip((x[1], x[3]), whole_pool(d, r["n"], x[7])))) for x in pts]  # each schedule on a pool of its own blocks
    return other(full, 5, 2), other(full, 5, 3)


def hull(points):
    """The schedules that a mix of two can use."""
    out = []
    for x in sorted(points, key=lambda x: x[:2]):
        if not out or x[1] < out[-1][1]:
            out.append(x)
    return out


def grid(active, rests, variance, key, rounding, slack, centred):
    """Rows (B, chance that the format passes, first, second) over the widths that a search tries. A centred row takes the measured pass."""
    if centred:
        return [x[:4] for x in _centred.pads(active, variance, key, lambda load: cap(load, 0.02 / rests), rounding, slack, _fit.MARGIN)]
    return [(*got, first, second) for first in range(95000, 145001, 2500) for second in range(19000, 28001, 250)
            for got in [pad_at(active, rests, variance, key, first, second, rounding, slack)] if got]


def fit_row(design, rests, variance, key=GAUSS, cells=(9, 10, 11, 12), stretch=1.0, centred=False):
    """The widths and cells with the fewest bytes sent at five rounds. B and the level are rounded up."""
    A, ratio, best = design.A, 9.5, None
    cheats = min(design.f, A - 1)
    for _ in range(2):
        rough = []
        for bits_ in cells:
            size, rounding = cell(bits_)
            rough += [((exp(ratio * b * sqrt(A)) * 1.6 * (size + 100) / 1000 + 9) / c**1.4, ceil(b * 1e4) / 1e4, c, first, second, bits_)
                      for b, c, first, second in grid(A, rests, variance * stretch**2, key, rounding, design.slack, centred) if c > 0.3]
        price = lambda x: at_rounds(hull(design.schedules(ratio * x[1] * sqrt(A), x[2], 15, x[5])), 5) or np.inf
        _, b, passes, first, second, bits_ = min(sorted(rough)[:24:3], key=price)
        if best and best[1:] == (b, first, second, bits_):
            break
        top = level(A, cheats, b, MASS, over=design.margin(b))
        best, ratio = (top, b, first, second, bits_), top / (b * sqrt(A))
    top = ceil(best[0] * 100) / 100
    n = fast_chain(A, cheats, b, top, design.margin(b))
    return dict(b=b, top=top, n=n, passes=passes, first=first, second=second, bits=bits_, attempts=exp(top) / -expm1(-WINDOW) / passes,
                points=hull(design.schedules(top, passes, n, bits_)))


def ramp(active, parties, f):
    g = parties - active + 1
    sizes = range(1, g) if active == f + 1 else [s for s in (2, 3) if s < g]
    return 1.01 * rest(active, active, parties, f, sizes)


# The all-live signer: slopes of its tables by the number of honest signers (code/calc/all-live/tables.out; 13 and more: the least printed slope)
SLOPE = ((3, 4, 5, 7, 9, 13), (6.6, 5.875, 5.55, 5.063, 4.812, 4.4))
NARROW = (7.04, 1.403)


def all_live(n, f, load=1.0, stretch=1.0, at=None, variance=None, rests=None, centred=False):
    """Schedules of n local tests with matched tables beside f cheaters, at the best widths and cells."""
    slope, best = 1.04 * np.interp(n - f, *SLOPE) * stretch, None  # its pads lie 4% over this model's
    for bits_ in (10, 11, 12):
        size, rounding = cell(bits_)
        tied = (pad_at(n, rests or n, variance or 1 / (n - f), NARROW, sqrt(32 * max(0, second**2 - n * rounding)), second, rounding, 1.0)
                for second in ([at] if at else range(20000, 27001, 250)))
        for got in (grid(n, rests or n, variance or 1 / (n - f), NARROW, rounding, 1.0, True) if centred else tied):
            if got and got[1] > 0 and (best is None or size * exp(n * slope * got[0]) / got[1] < best[0]):
                best = (size * exp(n * slope * got[0]) / got[1], exp(-n * slope * got[0]), got[1], size / 1000)
    _, p, c, size = best
    fixed = load * 0.12 + (1 - load) * 0.032 * (f + 1)  # kB a session, with the gates of idle turns
    all_live.last = (p, c, size, load, n, fixed)
    return 1 / (p * c), hull(points(p, c, load * size, load * RESPONSE, fixed, most=min(1000, int(4 / (p * c)) + 4))), (p, c, size)



def both_ways(p, c, size, load, n, fixed):
    """kB sent and received at five rounds by local tests with these rates."""
    most = min(1000, int(4 / (p * c)) + 4)
    up, down = points(p, c, load * size, load * RESPONSE, fixed, most=most), points(p, c, load * size, 0.07, 0.13 + load * 0.112 * n, most=most)
    pts = hull([(x[0], x[1], y[1]) for x, y in zip(up, down)])
    return at_rounds(pts, 5), other(pts, 5, 2)
