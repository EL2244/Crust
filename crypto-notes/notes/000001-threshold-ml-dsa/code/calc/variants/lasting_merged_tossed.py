#!/usr/bin/env python3
"""The merged block under the tossed proof (proofs/glaze-lasting-pool.md, Corollary Q7): layout, errors, budget, and a play against the range of kappa.
Run: python3 lasting_merged_tossed.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

Controls: the count returns the printed tossed layout, and three changed layouts miss a condition.
"""
import random

import _glaze_groups as groups
import glaze_tossed_sizes as tossed
from _glaze_joined import *
from _glaze_narrower import ADDED

ENTRIES, PAIRS, LOG_N, LP = 817 - 4 + 1286, 131, 13, 5
total = lambda x: log2(sum(2.0 ** (min(y, 0) + 200) for y in x)) - 200


def shape(entries, s, beta, q, eta):
    size, e, _, x = argument(entries, 470, tossed.EXTRA, s, beta, q, eta, LOG_N, (8, 0), SHORT)
    d = 3 * s + 2 * LP - 3
    return dict(x, size=size - 4, test=e[0], points=e[2], call=e[3], hashed=total([e[1], e[2], SHORT, -255, -s * log2(P)]), degree=d, masks=up(d + 1 - LP, s),
                last=d + 1 - (up(d + 1 - LP, s) - 1) * s, tree=beta * (s + LP), coefficients=eta * beta * (s + LP), spare=x["rows"] * s - entries, pairs=up(PAIRS, s),
                words=lb(2 ** LOG_N, q - 1) + 64 * log2((q - 1) / 2 ** LOG_N), full=x["nu"] == beta * x["nc"])


def holds(x, old):
    return x["test"] <= old["test"] and x["call"] <= old["call"] and x["hashed"] < -192.6 and x["masks"] >= 2 and x["last"] >= LP and 2 * x["pairs"] <= x["rows"] and x["words"] + 5 < -400


def flipped(runs=600, big_b=0.05981):
    """With no bits, a cheater flips the signs of a true kappa^ at some roots before the toss (row 142). It gives the counts of true norms and of n_1 in range, the largest term, and the shares of gains over 0.3 nat."""
    z = pow(7, (P - 1) // 512, P)
    ahead, back = ([[pow(z, e * (2 * j + 1) * i, P) for i in range(256)] for j in range(128)] for e in (1, -1))
    at = lambda table, v: [sum(a * b for a, b in zip(t, v) if b) % P for t in table]
    scale = 6 * 2 ** 21 / (ceil(401.7 * big_b) * LN2)
    b = int(scale * big_b)
    top, rng, g, centre = ceil(25998000 * b / 2 ** 20), random.Random(1), np.random.default_rng(1), lambda v: (v + P // 2) % P - P // 2
    k = [4000] + [rng.randint(-120, 120) for _ in range(127)]
    hat = at(ahead, k + [0] + [-x for x in k[:0:-1]])
    flip, nat, out = [rng.choice((1, -1)) * h % P for h in hat], lambda v: 16.0 * v / scale / 2 ** 25, [0, 0, 0, 0]
    for _ in range(runs):
        c = [0] * 256
        for x in rng.sample(range(256), 60):
            c[x] = rng.choice((1, -1))
        u = g.standard_normal(257)
        f = [int(round(x)) for x in u / np.linalg.norm(u) * 4096 * 8192]
        cz, ci, fz, fi = at(ahead, c), at(back, c), at(ahead, f[:256]), at(back, f[:256])
        phi = [(x * d + e * h) * pow(256, -1, P) % P for x, e, h, d in zip(cz, ci, fz, fi)]
        norm = lambda y: sum(x * e * h * h for x, e, h in zip(cz, ci, y)) * pow(128, -1, P) % P
        rest = math.isqrt(b * b - norm(hat)) * f[256]
        false, true = (centre(sum(h * x for h, x in zip(y, phi)) + rest) for y in (flip, hat))
        inside = abs((false + 2 ** 19) >> 20) <= top
        out = [x + y for x, y in zip(out, (norm(flip) == norm(hat), inside, inside and -nat(false) > 0.3, -nat(true) > 0.3))]
    return out[0], out[1], nat(top * 2 ** 20), out[2] / runs, out[3] / runs


if __name__ == "__main__":
    old, new = shape(817, 15, 4, 10, 9), shape(ENTRIES, 26, 3, 11, 12)
    ok = round(old["size"]) == 16398 and old["coefficients"] == 720 and all(abs(old[k] - v) < 0.06 for k, v in zip(("test", "call", "points", "hashed"), (-112.9, -84.5, -199.3, -196.2)))
    changed = [shape(ENTRIES, *x) for x in ((26, 3, 10, 12), (26, 3, 11, 11), (15, 4, 10, 9))]
    ok = ok and holds(old, old) and holds(new, old) and new["full"] and not any(holds(x, old) for x in changed)
    print("control: the tossed layout has %.0f B, %d coefficients, errors %.2f, %.2f, %.2f, %.2f (printed 16,398; 720; -112.9, -84.5, -199.3, -196.2); changed layouts that miss: %d of 3"
          % (old["size"], old["coefficients"], old["test"], old["call"], old["points"], old["hashed"], sum(not holds(x, old) for x in changed)))
    print("merged: %d entries, %d rows of 26, %d spare, %d pairs of rows; row degree %d, Q degree %d, %d columns a mask, the last with %d coefficients; %d columns, layers of %d, d0 %d, %d tree rows, %d coefficients"
          % (ENTRIES, new["rows"], new["spare"], new["pairs"], 26 + LP - 1, new["degree"], new["masks"], new["last"], new["nu"], new["nc"], new["d0"], new["tree"], new["coefficients"]))
    print("log2: test %.2f, positions %.2f, points %.2f, hashed in all %.2f, a closed leaf %.0f, 64 words fail %.0f; %.0f B; %.2f times the values hashed by the tossed block, %.2f by the joined one"
          % (new["test"], new["call"], new["points"], new["hashed"], -26 * log2(P), new["words"], new["size"], new["wide"] / old["wide"], new["wide"] / 2 / block()[3]["wide"]))
    added = lambda r, x: QA * max(tossed.mass(r, h) * ((r.signers - h) * 2.0 ** x["test"] + 2.0 ** x["call"]) for h in r.honest)
    for name, rows in (("joined", tossed.ROWS), ("narrower", list(NARROWER) + list(ADDED)), ("groups", groups.ROWS)):
        a, b = max(added(r, new) for r in rows), max(added(r, old) for r in rows)
        ok = ok and a <= b <= tossed.BUDGET
        print("Q_a (Z' - Z) at the worst row, %s: %.4f, against %.4f" % (name, a, b))
    norms, inside, most, gain, honest = flipped()
    ok = ok and norms == 600 and 50 < inside < 120 and gain > 0.01 and honest == 0
    print("with no bits of kappa and signs flipped before the toss, 600 attempts: norm true in %d, n_1 in range in %d, its term up to %.2f nat, a gain over 0.3 nat in %.3f (control, the true kappa: %.3f)" % (norms, inside, most, gain, honest))
    print("all checks hold" if ok else "MISSED")
    sys.exit(0 if ok else 1)
