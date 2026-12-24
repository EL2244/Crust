#!/usr/bin/env python3
"""Terms and coins of finished coins on the lasting key (proofs/glaze-finished-points.md).
Run: python3 menu_rounds_finished_prices.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about two minutes)

Controls: each check of the algebra and of the coins has a case that fails.
"""
import random

from _menu_rounds import TWINS
from _menu_rounds_finished import *

ALL = {**ROWS, **{r.no: r for r in TWINS.values()}}


def weight(xs, at, x):
    return math.prod((at - y) * pow(x - y, -1, P) for y in xs if y != x) % P


def rank(rows):
    rows, out = [list(x) for x in rows], 0
    while rows:
        v = rows.pop()
        at = next((i for i, x in enumerate(v) if x % P), None)
        if at is not None:
            u, out = pow(v[at], -1, P), out + 1
            rows = [[(a - w[at] * u * b) % P for a, b in zip(w, v)] for w in rows]
    return out


def tape(rng, makers, last=True):
    """The rank of the map from the honest values of a coin to its entries of the tape, and their number."""
    L, bad = sorted(rng.sample(range(1, 26), makers)), rng.sample(range(1, 26), T - 1)
    good = [x for x in L if x not in bad]
    g = lambda at: [weight(L[:T], at, x) if x in L[:T] else 0 for x in good]
    rows = [[a - (x == j) for a, x in zip(g(j), good)] for j in L[T:]] + [g(u) for u in bad if u not in L] + [g(0)] * last
    return rank(rows), len(good), len(rows)


def tests(rng, lie):
    """K10 and the sum, in the clear on one coordinate, for three coins among 25 makers."""
    L, r = list(range(1, 26)), lambda: rng.randrange(P)
    w, E, a, psi = {i: [r() for _ in range(4)] for i in L}, [r() for _ in range(3)], r(), [r() for _ in range(3)] + [1]
    f = lambda v, at: sum(weight(L[:T], at, i) * v[i] for i in L[:T]) % P
    col = lambda k: {i: w[i][k] for i in L}
    d, ehat, t = {j: [(f(col(k), j) - w[j][k] + (lie == "d" and (j, k) == (20, 1))) % P for k in range(4)] for j in L[T:]}, [(E[k] - f(col(k), 0) + (lie == "e" and k == 2)) % P for k in range(3)], a - f(col(3), 0)
    rho = {i: sum(x * y for x, y in zip(psi, w[i])) % P for i in L}
    S = rng.sample(L, rng.choice((17, 21, 25)))
    whole = all((ehat[k] + sum(weight(S, 0, i) * (w[i][k] + d.get(i, [0] * 4)[k]) for i in S) - E[k]) % P == 0 for k in range(3))
    return all((f(rho, j) - rho[j] - sum(x * y for x, y in zip(psi, d[j]))) % P == 0 for j in d), (sum(x * (y - z) for x, y, z in zip(psi, E, ehat)) + a - f(rho, 0) - t) % P == 0, whole or bool(lie)


def moved(b, r, n, far):
    level, move, hs, out = r.level / 1000, (r.level - far) / 1000, list(r.honest), []
    with constants.within(r):
        for h in range(max(hs[0] - hosted(r), 1), min(hs[-1], b.s) + 1):
            up_, down = lambda x: (b.above(h) - b.g * x).min(), lambda x: (b.below(h) + b.gd * x).min()
            out.append(logsumexp([up_(level + P * UNIT - n * LN2), down(level + W - P * UNIT), up_(11.4 + move) - n * LN2, down(-12.1 + move) - n * LN2]) / LN2)
    return max(out)


if __name__ == "__main__":
    ok = []
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    rng = random.Random(3)
    full, short = [tape(rng, s) for s in (17, 19, 21, 25) for _ in range(25)], [tape(rng, s, False) for s in (17, 21, 25) for _ in range(10)]
    check(all(a == b == c for a, b, c in full) and all(a == b - 1 for a, b, _ in short), "1. the entries of a coin are one to one with the honest values on 100 draws of makers and cheaters; without the last opening one value stays free, on 30")
    check(all(all(tests(rng, None)) for _ in range(20)) and all(tests(rng, "d")[:2] == (False, True) and tests(rng, "e")[:2] == (True, False) for _ in range(20)),
          "   K10, the sum and the weighted points of 17, 21 or 25 hold on true values; a false difference fails K10 and a false last opening fails the sum")
    draws, c, m = lambda v, n: n * (20 * v + 1) * 2.0 ** -99.7, 2560, 9
    terms = dict(call=log2(max(31 / (P ** 5 - P), comb(m + 1, 2) / P ** 5)), iota=2.0 ** 64 * (draws(24, c + 5) + draws(1, 120)), mark=-64.7 + log2(20 * (c + 10 + 111) * 25 * 24),
                 seeds=14009 + 4 * up(c + 125, 256) * (1 + 20 * 24), proof=log2(2.0 ** 44 * m * (draws(16, 567) + draws(1, 320))), call_mark=-64.7 + log2(20 * 587 * 25 * 16), strings=72 + 10 - 384, key=log2(draws(16, 128) + draws(1, 80)))
    check(terms["call"] < -214.0 and terms["iota"] < 1e-4 and terms["mark"] < -39.7 and terms["seeds"] < 2 ** 16 and terms["proof"] < -35 and terms["call_mark"] < -42 and terms["key"] < min(-84.3, log2(terms["iota"]) - 64),
          "2. at 2,560 coins and 25 makers: a hash call errs with 2^%.2f; points add %.1e nat at 2^64 runs; a false mark in a pool 2^%.2f; %d seeds; proofs with the key in the leaf 2^%.3f nat at 2^44 attempts, a false mark in a call 2^%.1f; late preimages 2^%d; Key in a call of List 2^%.2f nat" % tuple(terms.values()))
    pairs, worst, cut = set(), 0.0, -1e9
    for nos in JOINED.values():
        rows = [ALL[n + e] for n in nos for e in (0, 1000) if n + e in ALL]
        for r in rows:
            b = sized.Level(r)
            for q in (q for q in rows if q.comb == r.comb and q.chain >= r.chain):
                pairs, worst, cut = pairs | {(r.no, q.no)}, max(worst, b.total(r.level / 1000, q.chain, list(r.honest)) / r.opt.mu), max(cut, moved(b, r, q.chain, q.level))
    r = ROWS[455]
    bad = sized.Level(r).total(r.level / 1000, r.chain - 1, list(r.honest)) / r.opt.mu, moved(sized.Level(r), r, r.chain, r.level + 10500)
    check(worst <= 1 and cut <= -191 and bad[0] > 1 and bad[1] > -191, "3. coins: on %d pairs of a row and a coin of its menu, with one comb and a chain no shorter, mu keeps its cap (%.4f of it at most) and the tails are 2^%.0f at most; controls on row 455: one bit less %.2f, a far 10.5 nats off 2^%.0f" % (len(pairs), worst, cut, *bad))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
