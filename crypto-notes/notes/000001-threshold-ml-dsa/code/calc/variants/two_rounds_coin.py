"""Two-round Moulin with many sessions open: the coin's term, and what a known or short coin would cost.

Run: python3 two_rounds_coin.py              prints each figure and asserts it
     python3 two_rounds_coin.py --controls   also changes one constant at a time and shows that an assertion then fails

Part 1 counts the bad event of step (3) over all coins and listings. The other parts price the sum of k sessions if coins
were known. For k = 3 the search is counted here exactly, for one tree on four lists. For other k its work is Table 1 of
the bound on open sessions (bounds/open-sessions.py). This script adds the chance that the sum passes the verifier at the
widths of the parameter set small. Low parts of the commitment at different offsets are taken as independent and uniform,
and sums of nonces as Gaussian.
"""
import sys
from functools import cache
from itertools import combinations, product
from math import comb, erfc, factorial, lgamma, log, log2, pi, sqrt

import numpy as np

BASE = dict(coin=15, batch=32, digest=512, lock=256, g2=20, offsets=13, omega=55, widen=1.0, all_four=6)
P, Q = 16476570255361, 8380417
G1, G2, BETA, TAU = 2 ** 19, (Q - 1) // 32, 196, 49
SX2, SE1, SE2, T0 = 472433829120, 11432, 1810, (2 ** 26 - 1) / 12
WORK = {1: 114, 3: 97, 7: 86, 15: 78}
ACCEPT, F = 0.554, 8
N = 1536
LOW = (np.arange(1024) - 511.5) / 512 * G2


def add(*x):
    return max(x) + log2(sum(2 ** (v - max(x)) for v in x))


def coin_term(c, qs, qh):
    """log2 of the bad event over Q_s Q_h: a query at a coin, or at one of 16 ranked points among 2^13 offsets."""
    listings = log2(c["batch"])
    earlier = add(qh, qs + listings + 4) - qh
    return add(earlier - c["coin"] * log2(P), listings + 4 + 13 + earlier - 880)


def relations(n, tau, all_four):
    """The number of (c1, c2, c3, c*) of weight tau with c1 + c2 - c3 = c*. A coordinate is empty, holds one of six pairs
    that cancel (2 patterns of signs), or holds all four. The weights force opposite pairs to be equally many."""
    total = 0
    for d in range(tau + 1):
        m, rest = tau - d, n - 2 * tau + d
        if rest >= 0:
            splits = sum(factorial(2 * m) // (factorial(a) * factorial(b) * factorial(m - a - b)) ** 2
                         for a in range(m + 1) for b in range(m - a + 1))
            total += comb(n, d) * comb(n - d, 2 * m) * splits * all_four ** d * 4 ** m
    return total


def relations_by_listing(n, tau):
    ball = [tuple(dict(zip(s, g)).get(i, 0) for i in range(n)) for s in combinations(range(n), tau) for g in product((-1, 1), repeat=tau)]
    held, c = set(ball), np.array(ball)
    return sum(tuple(v) in held for a in c for b in c for v in a + b - c)


@cache
def four_lists(t, all_four, n=256, tau=TAU):
    """Four lists of one size. Both pairs cancel on t coordinates, and the two joined lists meet on the rest. Returns log2
    of the size for one expected solution and of all entries that are made."""
    lf = np.array([lgamma(i + 1) / log(2) for i in range(n + 1)])
    i = np.arange(tau + 1)
    u, v, d, m = np.meshgrid(i, i, i, i, indexing="ij", sparse=True)

    def ways(size, *parts):
        rest = size - sum(parts)
        ok = rest >= 0
        for x in parts:
            ok = ok & (x >= 0)
        out = lf[size] - lf[np.where(ok, rest, 0)] - sum(lf[np.where(ok, x, 0)] for x in parts)
        return np.where(ok, out, -np.inf)
    inside = np.logaddexp2.reduce(ways(t, d, u - d, v - d) + u + v, axis=(2, 3))
    cross4 = np.array([log2(comb(2 * x, x)) * 2 for x in range(tau + 1)])[m]
    outside = np.logaddexp2.reduce(ways(n - t, d, u - d - m, v - d - m, 2 * m) + cross4 + d * log2(all_four) + u + v - 2 * d, axis=(2, 3))
    ball = log2(comb(n, tau)) + tau
    s = (4 * ball - np.logaddexp2.reduce((inside + outside[::-1, ::-1]).ravel())) / 4
    pair = log2(sum(comb(t, j) * 2 ** j * (comb(n - t, tau - j) * 2 ** (tau - j)) ** 2 for j in range(tau + 1))) - 2 * ball
    return s, add(s + 2, 2 * s + pair + 1)


def filter_rate(rng, runs=4000):
    good = 0
    for _ in range(runs):
        c = np.zeros(256, dtype=np.int64)
        c[rng.choice(256, TAU, replace=False)] = rng.choice([-1, 1], TAU)
        full = np.correlate(np.concatenate([c, -c]), c, "valid")
        good += int((full[1:128] ** 2).sum() <= 1250)
    return good / runs


def cross(s):
    """For each low part, the chance that a Gaussian gap of deviation s carries it over an edge."""
    return np.array([0.5 * erfc((G2 - u) / s / sqrt(2)) + 0.5 * erfc((G2 + u) / s / sqrt(2)) for u in LOW])


def at_most(x, omega):
    """The chance that independent coins with chances x show at most omega ones."""
    d = np.zeros(omega + 1)
    d[0] = 1
    for p in x:
        d[1:] = d[1:] * (1 - p) + d[:-1] * p
        d[0] *= 1 - p
    return d.sum()


def steered(x, bits, omega):
    """The same at the best of 2^bits offsets, by the tilted distribution at which such a low mean count first occurs."""
    low, high = 1e-6, 200.0
    for _ in range(60):
        t = (low + high) / 2
        w = np.exp(-t * x)
        m = (w * x).sum() / w.sum()
        var = (w * x * x).sum() / w.sum() - m * m
        rate = N * (-t * m - log(w.mean())) + max(0.0, log(t * sqrt(2 * pi * N * var)))
        low, high = (t, high) if rate < bits * log(2) else (low, t)
    order = np.argsort(x)
    cdf = np.cumsum(w[order]) / w.sum()
    return at_most(x[order][np.searchsorted(cdf, (np.arange(N) + 0.5) / N)], omega)


def sampled(rng, x, score, bits, omega, rank, runs):
    """The same by drawing the offsets: rank them by score, and take the one at a rank drawn by rank()."""
    out = []
    for _ in range(runs):
        a = rng.integers(0, 1024, (2 ** bits, N), dtype=np.int16)
        s = np.concatenate([score[a[i:i + 512]].sum(1) for i in range(0, len(a), 512)])
        order = np.argsort(s)
        out += [at_most(x[a[order[min(rank(), len(a) - 1)]]], omega) for _ in range(4)]
    return float(np.mean(out))


def widths(c, k, dither):
    z = sqrt(k * (SX2 / 100 + dither * SE1 ** 2)) * c["widen"]
    gap = sqrt(k * (SX2 / (2 * c["g2"]) ** 2 + dither * SE2 ** 2) + TAU * T0)
    return z, gap


def z_passes(s):
    return 1280 * log2(1 - erfc((G1 - BETA) / s / sqrt(2)))


def run(c, say):
    rng = np.random.default_rng(1)
    say("1. The coin over all open sessions")
    say(f"   coin: {c['coin'] * log2(P):.1f} bits")
    for qh in (69, 128, 192):
        t = coin_term(c, 60, qh)
        say(f"   Q_s = 2^60, Q_h = 2^{qh}: bad event over Q_s Q_h is 2^{t:.1f}")
        assert t <= -650
    t = add(60 + (192 - c["coin"] * log2(P)) / 2, 60 + log2(c["batch"]) + 4 + (192 + 13 - 880) / 2) + log2(1.5)
    say(f"   quantum reprogramming at Q_s = 2^60, Q_h = 2^192: 2^{t:.1f}")
    assert t <= 60 + (192 - 657) / 2
    say(f"   collisions of digests over Q_h, at Q_h = 2^199: 2^{199 - c['digest'] - 1}")
    assert 199 - c["digest"] - 1 <= -199
    dead = (c["batch"] - 1) * ACCEPT
    t = 60 - log2(c["batch"]) + log2(dead) - c["lock"]
    say(f"   a lock stream that names only the attempt: {dead:.0f} dead bodies per batch, 2^{t:.1f} per query; named, 2^-{c['lock']}")
    assert -197.5 < t < -196.5 and -c["lock"] <= -199

    say("2. The model against the printed misses of honest attempts (1.8%)")
    phi = filter_rate(rng)
    say(f"   the filter passes {phi:.2f} of challenges")
    z, gap = widths(c, 1, (2 * F + 1) / (F + 1))
    digit = np.abs(np.arange(1024) - 512)
    score = (np.maximum(0, digit - 390) ** 2).astype(np.float32)
    miss = 1 - 2 ** z_passes(z) * sampled(rng, cross(gap), score, c["offsets"], c["omega"], lambda: rng.geometric(phi) - 1, 12)
    say(f"   deviations {z:.0f} and {gap:.0f}; an accepted attempt misses with {100 * miss:.1f}%")
    assert 0.008 < miss < 0.035

    say("3. The search for c1 + c2 - c3 = c*")
    a, b = relations(6, 2, c["all_four"]), relations_by_listing(6, 2)
    say(f"   check at degree 6 and weight 2: {a} by the formula, {b} by listing")
    assert a == b
    rel = log2(relations(256, TAU, c["all_four"])) - 4 * (log2(comb(256, TAU)) + TAU)
    say(f"   four uniform challenges meet it with chance 2^{rel:.1f}, so four lists of 2^{-rel / 4:.1f} entries hold one solution")
    assert -315.7 < rel < -315.5 and abs(four_lists(0, c["all_four"])[0] + rel / 4) < 1e-6
    t, (s, w) = min(((t, four_lists(t, c["all_four"])) for t in range(121, 142, 5)), key=lambda x: x[1][1])
    say(f"   pairs that cancel on {t} coordinates: lists of 2^{s:.1f} entries, 2^{w:.1f} entries made in all")
    assert 96.5 < w < 97.5

    say("4. Known coins: the sum of k sessions, with the target at the best of 2^80 offsets")
    x3 = cross(widths(c, 3, 1)[1])
    a, b = steered(x3, 13, c["omega"]), sampled(rng, x3, x3.astype(np.float32), 13, c["omega"], lambda: 0, 12)
    say(f"   check at k = 3 and 2^13 offsets: hints fit with {a:.2f} by the tilt and {b:.2f} by drawing")
    assert abs(log2(a / b)) < 0.5
    cost = {}
    for k in WORK:
        z, gap = widths(c, k, 1)
        lz, lh = (log2(1 - miss), 0.0) if k == 1 else (z_passes(z), log2(steered(cross(gap), 80, c["omega"])))
        cost[k] = WORK[k] - log2(phi) - k * log2(ACCEPT) - lz - lh
        say(f"   k = {k}: search 2^{WORK[k]}, tests 2^{k * log2(ACCEPT):.1f}, bound on z 2^{lz:.1f}, hints 2^{lh:.1f}; in all 2^{cost[k]:.1f}")
    assert 114.5 < cost[1] < 116.5 and 99.5 < cost[3] < 100.5 and min(cost, key=cost.get) == 3

    say("5. Coins of n bits that must be guessed, one for each session: bits that lift the cost to 2^192")
    need = {k: (192 - cost[k]) / k for k in cost}
    say("   " + ", ".join(f"k = {k}: {max(0, need[k]):.1f}" for k in need))
    assert max(need, key=need.get) == 1 and 75.5 < need[1] < 77.5


def main():
    run(BASE, print)
    print("all assertions hold")
    if "--controls" in sys.argv:
        for key, value in (("coin", 14), ("digest", 256), ("lock", 192), ("offsets", 0), ("g2", 16), ("omega", 45), ("widen", 1.5), ("all_four", 4)):
            try:
                run(dict(BASE, **{key: value}), lambda s: None)
                sys.exit(f"control {key} = {value}: NOT caught")
            except AssertionError:
                print(f"control {key} = {value}: caught")


if __name__ == "__main__":
    main()
