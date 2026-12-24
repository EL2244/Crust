#!/usr/bin/env python3
"""The factor X that takes the place of the tilt in proofs/glaze-joined-quantum.md, the levels at which it is small, and the prices of level 228.
Run: python3 glaze_wide_cut.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes on three cores)

Densities of honest totals are exact but for the dither, which enters to second order. The cheaters' extremes lie on a grid that spreads each mass
to its two neighbours, which can only raise the mean of a convex function. Each part has a control that must fail.
"""
from multiprocessing import Pool

from scipy.special import ive

import glaze_joined_prices as joined
from _glaze_joined import *

SLACK, REACH, FLOOR = 1 + 1e-5, 42, 1e-290
CAPS_R, ORDERS = np.geomspace(1e-6, 160, 500), np.geomspace(1.2, 2 ** 14, 70)
NODES, WEIGHTS = np.polynomial.legendre.leggauss(8)


def spread(x, w, step):
    """Masses w at the points x, each split between the two nearest multiples of step: the first index and the masses."""
    low = np.floor(x / step)
    i, up_ = (low - low.min()).astype(int), x / step - low
    return int(low.min()), np.bincount(i, w * (1 - up_), i.max() + 2) + np.append(0, np.bincount(i, w * up_, i.max() + 1))


def add(a, b):
    """The sum of two independent values. Far below the mean masses move up to the least point that is kept, and far above it they are under FLOOR."""
    m = np.convolve(a[1], b[1])
    first, last = int(np.argmax(np.cumsum(m) > 1e-40)), len(m) - int(np.argmax(m[::-1] > FLOOR))
    m[first] += m[:first].sum()
    return a[0] + b[0] + first, m[first:last]


def cheater(r, side, step):
    """One copy of the largest score of a cheater (side 1), or of the negative of its least score (side -1), by Lemma A11 (c)."""
    b, t = r.big_b, r.wide
    k, dev = BETA * b, sqrt(math.pi / 2) * BETA * b * 2.0 ** -13
    e = np.linspace(-0.998, 0.998, 1001)
    u = ((e[1:] + e[:-1])[:, None] / 2 + (e[1] - e[0]) / 2 * NODES).ravel()
    wu = np.tile(WEIGHTS, 1000) * (e[1] - e[0]) / 2 * np.exp(LOG_CU + 127 * np.log1p(-u * u))
    g = np.linspace(-38, 38, 1521)
    wg = np.exp(-g * g / 2) * (g[1] - g[0]) / sqrt(2 * math.pi)
    parts, x = [], k * u
    for c, lo, hi in zip(CHANCE, LOW, HIGH):
        rad = np.clip(x / t, lo, hi)
        y = rad * x - t * rad * rad / 2 if side > 0 else -np.minimum(lo * x - t * lo * lo / 2, hi * x - t * hi * hi / 2)
        main = spread(y + side * constant(b, t) + row_margin(r), wu * c, step)
        extra = spread(np.where(g > 0, hi, lo) * g * dev, wg, step)
        parts.append((main[0] + extra[0], np.convolve(main[1], extra[1])))
    first = min(p[0] for p in parts)
    out = np.zeros(max(p[0] + len(p[1]) for p in parts) - first)
    for i, m in parts:
        out[i - first:i - first + len(m)] += m
    return add((first, out), (0, np.ones(1)))


def log_total(x, b, t, h):
    """The logarithm of the density of h uncut scores with their dithers."""
    def plain(x):
        lam, u = h * b * b / t / t, (h * (constant(b, t) + b * b / (2 * t)) - x) * 2 / t
        return -LN2 - (np.sqrt(u) - sqrt(lam)) ** 2 / 2 + (257 * h / 4 - 0.5) * np.log(u / lam) + np.log(ive(257 * h / 2 - 1, np.sqrt(lam * u))) + log(2 / t)
    d = b / 100
    a, m, c = plain(x - d), plain(x), plain(x + d)
    one, two = (c - a) / (2 * d), (c - 2 * m + a) / d / d
    return m + h * R1 * R1 / 2 * (one + one * one + two)


def beyond(x, b, t):
    """The density of one score with a radius beyond the ends."""
    out = np.zeros(len(x))
    for lo, hi in ((ENDS[0] - 7, ENDS[0]), (ENDS[-1], ENDS[-1] + 30)):
        e = np.linspace(lo, hi, 151)
        rad = ((e[1:] + e[:-1])[:, None] / 2 + (e[1] - e[0]) / 2 * NODES).ravel()
        w = stats.chi.logpdf(rad, 257) + np.log(np.tile(WEIGHTS, 150) * (e[1] - e[0]) / 2)
        u = (constant(b, t) - t * rad * rad / 2 - x[:, None]) / (rad * b)
        inside = np.abs(u) < 1
        out += np.where(inside, np.exp(w + LOG_CU + 127 * np.log1p(-np.where(inside, u * u, 0))) / (rad * b), 0).sum(1)
    return out


class Honest:
    """The sums over the points of the comb with K < 0 and with K >= 0, for all scores and for those with a radius beyond the ends."""

    def __init__(self, r, h):
        b, t, s = r.big_b, r.wide, r.big_b * sqrt(h)
        top = min(REACH * s, 0.98 * h * (constant(b, t) + b * b / (2 * t)))
        x = np.arange(-REACH * s, top, b / 160)
        whole = log_total(x, b, t, h)
        one = np.arange(-REACH * b, REACH * b, b / 20)
        cut = beyond(one, b, t)
        if h > 1:
            y = np.arange(-REACH * s, min(top, 0.98 * (h - 1) * (constant(b, t) + b * b / (2 * t))), b / 20)
            cut, one = np.convolve(cut, np.exp(log_total(y, b, t, h - 1))) * b / 20, one[0] + y[0] + b / 20 * np.arange(len(one) + len(y) - 1)
        cut = np.log(np.maximum(h * cut, 1e-320))
        points, turns = np.array(COMBS[r.comb]) * UNIT, ceil(2 * REACH * s / LN2) + 2
        self.x, self.sums = np.arange(-REACH * s, REACH * s, s / 60), []
        for ks in (range(-turns, 0), range(0, turns)):
            a, c = np.zeros(len(self.x)), np.zeros(len(self.x))
            for k in ks:
                z = self.x[:, None] - k * LN2 - points
                if z.max() > x[0] and z.min() < x[-1]:
                    a += np.exp(np.interp(z, x, whole, -1e4, -1e4)).mean(1) * 2.0 ** (-k - 1)
                    c += np.exp(np.interp(z, one, cut, -1e4, -1e4)).mean(1) * 2.0 ** (-k - 1)
            self.sums += [a, c]
        scale = np.exp(self.x[len(self.x) // 2])
        self.c = [(self.sums[j] + self.sums[j + 2])[len(self.x) // 2] * scale for j in (0, 1)]
        self.step = s / 200

    def at(self, j, v):
        """Sum number j (K < 0, all; K < 0, beyond; K >= 0, all; K >= 0, beyond) at the totals v."""
        full = self.c[j % 2] * np.exp(-v)
        inner = np.exp(np.interp(v, self.x, np.log(np.maximum(self.sums[j], 1e-320))))
        return np.where(v < self.x[0], full * (j < 2), np.where(v > self.x[-1], full * (j >= 2), inner))

    def sides(self, level, n):
        """For the totals under and over the middle of the window, counted from the middle outward: the totals, f_c, a bound on f_3, and f_1 + f_2."""
        middle, far, p = level + W / 2, n * LN2, 2.0 ** -n
        low, high = np.arange(middle, self.x[0], -self.step), np.arange(middle, far + self.x[-1], self.step)
        first, second, third = self.at(0, low), p * self.at(2, low - far), self.at(3, low)
        under = low, self.at(2, low) - second, third, first + second
        first, second, third = self.at(0, high), p * self.at(2, high - far), p * self.at(1, high - far)
        return under, (high, p * self.at(0, high - far) - first, third, first + second)


class Cut:
    def __init__(self, r):
        self.r, self.step = r, r.big_b / 60
        self.honest, self.reach = {h: Honest(r, h) for h in r.honest}, {}
        for side in (1, -1):
            one, total = cheater(r, side, self.step), (0, np.ones(1))
            for c in range(r.signers - r.honest[0] + 1):
                self.reach[side, r.signers - c] = total
                total = add(total, one)

    def cases(self, level, n, move=0.0):
        """For each h and side: ln r, f_c, the lack, and for each total the mean length of the part of the window that lies beyond it."""
        out = []
        for h, honest in self.honest.items():
            both = []
            for side, (v, held, third, rest) in zip((1, -1), honest.sides(level, n)):
                first, mass = self.reach[side, h]
                a = (first + np.arange(len(mass))) * self.step + move
                tail = np.cumsum(mass[::-1])[::-1]
                over = np.append(np.cumsum((tail[1:] * self.step)[::-1])[::-1], 0.0)  # the mean of (a - a_i)_+
                need = level - v if side > 0 else v - level - W
                length = np.where(need < a[0], over[0] + a[0] - need, np.exp(np.interp(need, a, np.log(np.maximum(over, 1e-320)), right=-1e4)))
                good, lack = held - third > 1e-280, rest + third
                both.append((np.where(good, np.log1p(lack / np.where(good, held - third, 1)), 700.0), np.maximum(held, 0), lack, length))
            out.append(both)
        return out


def mean(psi, length):
    """The mean of the integral over the window of the least function above psi that never falls on the way out."""
    top = np.maximum.accumulate(psi)
    return float((np.diff(np.append(0.0, top)) * np.append(length[0], length[:-1])).sum())


def edge(ratio, cap):
    """The index of the first far total."""
    return int(np.argmax(np.append(ratio, 1e9) > cap))


def worst(cases, cap, part):
    return QA * SLACK * max(sum(mean(part(x, np.arange(len(x[0])) >= edge(x[0], cap)), x[3]) for x in both) for both in cases)


moment = lambda cases, beta, cap: worst(cases, cap, lambda x, far: np.where(far, 0, x[1] * np.expm1(np.minimum(beta * np.minimum(x[0], cap), 600))))
stop = lambda cases, cap: worst(cases, cap, lambda x, far: np.where(far, x[1], 0))
heavy = lambda cases, cap: worst(cases, cap, lambda x, far: np.where(far, x[2], 0))


def least(test, lo, hi):
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if test(mid) else (mid + 1, hi)
    return lo


def factor(cases, rule, aim, priced=None, bits=94):
    """log2 X and log2 of the cap on r, at the least cap at which the rule meets its aim."""
    cap = CAPS_R[least(lambda i: rule(priced or cases, CAPS_R[i]) <= aim, 0, len(CAPS_R) - 1)]
    if rule(priced or cases, cap) > aim:
        return 999.0, cap / LN2
    return min((bits + moment(cases, beta, cap) / LN2) / beta for beta in ORDERS), cap / LN2


# ---- prices
WIDE_PROOF, WIDE_KEY, AIMS = 34487, 36684, (32, 16, 4, 1)


def price(r, wide=True, listed=False):
    """The count of glaze_joined_prices.py at either level. Listed sums put all commitments and all padded sums in the place of one digest."""
    f, s, a, k = r.fmt, r.signers, joined.mean_block(r.level), r.k
    calls = 1 / (hints(f, RULE, r.dev2, r.dev0, k, 1 / a) * math.prod(boxes(f, r.dev1)))
    blocks = calls / (1 - (1 - 1 / a) ** k)
    attempts, cells, depth, size = k * blocks, 352 * f.k, max(1, ceil(log2(k))), joined.full(r, k)
    digest, seed = (64, 64) if wide else (48, 32)
    coins = [x / size for x in pool(s, 4 * up(size, 4), r.chain, r.comb, "inside")]
    one, key = (WIDE_PROOF if wide else block()[0]) + digest * depth + 2, ((WIDE_KEY if wide else KEY_PROOF) + 22 + digest + seed - 32) / size
    sent = attempts * (cells + 5.5 + coins[0] + key) + blocks * (64 + seed + digest) + calls * (one + 20 + 640 * f.l)
    got = attempts * (HASH[f.name] + coins[1] + key * s) + blocks * (100 + digest * s + (64 * s + k * cells - 64 if listed else 0))
    got += calls * ((r.t - 1) * one + 22 * s + cells + 64 * depth + (seed + 5.5) * s + 26)
    return dict(sent=sent / 1e3, got=got / 1e3, rounds=2 * blocks + 2 * calls, attempts=attempts, size=size)


def raised(cut, aim):
    """The least level in steps of 0.01, up to 3 nats more, and then the least chain up to 23, at which log2 X is at most aim with no heavy draw."""
    r = cut.r
    bare = lambda level, n: factor(cut.cases(level / 1000, n), stop, 2.0 ** -94)[0]
    level = r.level + 10 * least(lambda i: bare(r.level + 10 * i, 23) <= aim, 0, 300)
    if bare(level, 23) > aim:
        return None
    chain = r.chain + least(lambda i: bare(level, r.chain + i) <= aim, 0, 23 - r.chain)
    new = r._replace(level=level, chain=chain, k=r.k if level == r.level else max(2, round(joined.mean_block(level))))
    budget, x = row_budget(new), price(new, listed=True)
    tails = max(budget.tails(level / 1000, chain, h)[0] for h in r.honest)
    holds = tails <= -190 and chain <= 23 and new.k <= 1024 and fits(4 * up(x["size"], 4), chain, r.comb, "inside") and budget.total(level / 1000, chain, r.honest) <= 0.274
    return new, x, tails, holds


def figures(r):
    cut, level, theta = Cut(r), r.level / 1000, r.big_b * sqrt(r.t - 1) / 40
    cases, moved = cut.cases(level, r.chain), cut.cases(level, r.chain, theta)
    parts = max((row_budget(r).parts(level, r.chain, h) for h in r.honest), key=sum)
    return dict(one=moment(cases, 1, 600), lower=moment(cut.cases(level - 0.05, r.chain), 1, 600), all=heavy(cases, 0), parts=parts, moved=heavy(moved, 0),
                rare=[factor(cases, heavy, 2.0 ** -w, moved) for w in (39, 63)], none=factor(cases, stop, 2.0 ** -94), loose=factor(cases, stop, 2.0 ** -65, bits=65),
                short=factor(cut.cases(level, r.chain - 2), stop, 2.0 ** -94)[0], raised=[raised(cut, aim) for aim in AIMS])


if __name__ == "__main__":
    every, bad = ROWS + NARROWER, []
    with Pool(3) as workers:
        found = workers.map(figures, every, 1)
    rise = lambda x, k=100: ceil(k * x - 1e-9) / k

    def check(ok, text):
        print(("ok    " if ok else "FAIL  ") + text)
        bad.extend([] if ok else [text])

    print("0. Controls. row | order 1 with no cap; the lack with all totals far | Q_a (Z - 1) as printed, and less its Chernoff term for f_2 | level less 0.05 | log2 X at a chain less 2")
    for r, x in zip(every, found):
        whole, exact = SLACK * sum(x["parts"]), SLACK * (x["parts"][0] + x["parts"][2])
        check(0.995 * exact <= x["one"] <= 1.02 * whole + 0.16 * x["parts"][2] and abs(x["all"] / x["one"] - 1) < 1e-6 and x["lower"] > 2 * whole and x["short"] > x["none"][0] + 1,
              "%d | %.4f; %.4f | %.4f, %.4f | %.2f | %s" % (r.no, x["one"], x["all"], whole, exact, x["lower"], "over 250" if x["short"] > 250 else "%.1f" % x["short"]))
    same = max(abs(price(r, False)[k] / joined.price(r, k=r.k)[k] - 1) for r in every for k in ("sent", "got", "rounds"))
    check(same < 1e-9 and price(every[2])["got"] > 1.2 * price(every[2], False)["got"], "at level 192 the count returns that of glaze_joined_prices.py on all rows, and at level 228 it does not")
    print("1. Printed level. row | least h | tilt in bits | w with all totals far | log2 of X and of the cap on r at w = 2^-39; 2^-63 | with no heavy draw, eps_X = eps_far = 2^-94 | log2 X at errors of 2^-65")
    for r, x in zip(every, found):
        print("%d %s | %d | %.2f | %.3f | %.2f, %.2f; %.2f, %.2f | %.2f, %.2f | %.2f" % (r.no, r.name, r.honest[0], SLACK * sum(x["parts"]) / LN2, rise(x["moved"], 1000),
              *map(rise, x["rare"][0] + x["rare"][1] + x["none"]), rise(x["loose"][0])))
    print("2. Prices at the printed level. row | kB sent; received at 192 | at 228 | at 228 with listed sums | rounds | attempts")
    for r in every:
        a, b, c = price(r, False), price(r), price(r, listed=True)
        print("%d | %.2f; %.2f | %.2f; %.2f | %.2f; %.2f | %.2f | %.1f" % (r.no, a["sent"], a["got"], b["sent"], b["got"], c["sent"], c["got"], c["rounds"], c["attempts"]))
    for j, aim in enumerate(AIMS):
        print("%d. No heavy draw, log2 X at most %d, level 228 with listed sums. row | level; chain; block | attempts | kB sent; received | rounds | log2 tails (the line fails unless tails, caps and Z hold)" % (3 + j, aim))
        for r, x in zip(every, found):
            if x["raised"][j] is None:
                print("none  %d" % r.no)
                continue
            new, p, tails, holds = x["raised"][j]
            print("%s%d | %.3f; %d; %d | %.1f | %.2f; %.2f | %.2f | %.0f" % ("ok    " if holds else "fails ", r.no, new.level / 1000, new.chain, new.k, p["attempts"], p["sent"], p["got"], p["rounds"], tails))
    print("all controls hold" if not bad else "A CONTROL FAILS")
