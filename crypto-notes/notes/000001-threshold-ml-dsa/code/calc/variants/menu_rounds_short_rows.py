#!/usr/bin/env python3
"""Figures for new sets in proofs/glaze-menu-rounds.md: the count of lanes, the other counts of the test in one round, wires on the coins of the menus, and shorter windows.
Run: python3 menu_rounds_short_rows.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about three minutes)
"""
import itertools
import random
import sys

import _corner_short as short
import _glaze_menu_join as J
import corner_short_session_prices as before
import lasting_anchor_rows as anchor
from _menu_rounds_lanes import *

LANES, P, UNIT = (43, 53, 62), short.P, J.UNIT
ok = True


def check(text, good):
    global ok
    ok &= bool(good)
    print("ok  " if good else "FAIL", text, flush=True)


def counted(m, r2): return sum(1 for v in itertools.product(range(-int(sqrt(r2)), int(sqrt(r2)) + 1), repeat=m) if sum(x * x for x in v) <= r2)


def small_field(q=101, m=4, r2=6, runs=4000):
    """The share of matrices chi under which some short vector meets a fixed long one, for each number of lanes, beside the union bound."""
    rng, ball, out = random.Random(3), [v for v in itertools.product(range(-2, 3), repeat=m) if sum(x * x for x in v) <= r2], []
    for k in (1, 2, 3):
        hits = 0
        for _ in range(runs):
            chi = [[rng.randrange(q) for _ in range(m)] for _ in range(k)]
            hits += any(all(sum(c * (x - y) for c, x, y in zip(row, v, (40, 33, 17, 50))) % q == 7 for row in chi) for v in ball)
        out.append((hits / runs, min(1, len(ball) / q ** k)))
    return out


if __name__ == "__main__":
    print("1. class, anchor | rows; log2 of the points that pass at 17, 25 and 32 signers; least lanes for 2^-215 at 32; error at the printed count; with one and two lanes fewer")
    worst = -999
    for y, k in zip(DASH, LANES):
        for a in (0, 1):
            print("%d slots, %d | %d; %s; %d; %.1f; %.1f, %.1f" % (y["slots"], a, bound(y, 32, a)[0], ", ".join("%.0f" % points(*bound(y, s, a)) for s in (17, 25, 32)), lanes(y, a), *[error(y, 32, a, k - e) for e in range(3)]))
            worst = max(worst, error(y, 32, a, k))
    check("43, 53 and 62 lanes err with 2^%.1f at most; on an anchor one lane fewer passes 2^-194 in each class, and with none two fewer do" % worst,
          worst < -266 and all(error(y, 32, 1, k - 1) > -194 and error(y, 32, 0, k - 2) > -194 for y, k in zip(DASH, LANES)))
    check("the volume bounds the points in small dimensions: " + ", ".join("%d for %.0f" % (counted(m, r), 2 ** points(m, sqrt(r))) for m, r in ((2, 50), (4, 30), (6, 12))), all(counted(m, r) <= 2 ** points(m, sqrt(r)) for m, r in ((2, 50), (4, 30), (6, 12), (7, 3))))
    got = small_field()
    check("on a small field a short vector meets the lanes with chance " + ", ".join("%.4f for %.4f" % x for x in got), all(x <= y + 3 * sqrt(y / 4000) for x, y in got) and got[0][0] > 0.5)
    gap = min(y["m"] - k for y, k in zip(DASH, LANES))
    check("two digests give lanes whose difference lacks rank with 2^%.0f; twice the lanes pass the rows, so the second mask is needed" % (-gap * log2(Q)), gap == 27 and all(2 * k > y["m"] + 2 for y, k in zip(DASH, LANES)))
    late = [float(levers.fitter.early(dict(y, X0=y["X0"] * (1 - 2.0 ** -25), b1=y["b1"] * (1 + 2.0 ** -24)))) for y in DASH]
    move = [log2(sqrt(y["gram"][0] / 20 * y["slots"]) * 128 * sqrt(y["slots"]) * 32 * 10239 / sqrt(y["b1"])) for y in DASH]
    check("a late quotient moves the projection by 2^%.1f of the bound of one partner at most, and Lemma J1 then errs with 2^%.2f" % (max(move), max(late)), max(move) < -25 and max(late) < -194.1)
    tied = [float(next(v for w, v, _, _ in anchor.figures("", dict(y, m=y["m"] + 2, b1=ceil(Fraction(y["b1"] * (y["m"] + 2), y["m"])) * (1 + 2.0 ** -24), X0=y["X0"] * (1 - 2.0 ** -25)), anchor.ANCHOR["late 256"]) if w == "log2 error of the anchored test")) for y in DASH]
    check("on an anchor it errs with 2^%.2f" % max(tied), max(tied) < -197.3)
    values = 101 + 62 + 640 + 2
    check("values on samples in a session: %d at most, a false mark among 25 and 32 at 2^%.1f and 2^%.1f; 62 more listed samples cost 2^%.1f nat in 2^64 runs; both hashes err with 2^%.1f" % (
        values, *[-64.7 + log2(20 * values * s * (s - 1)) for s in (25, 32)], 64 + log2(62 * 621) - 99.7, log2(2 ** 19.7 / Q ** 2 + 1 / Q ** 2)), values < 840 and 64 + log2(62 * 621) - 99.7 < log2(1e-5))
    smp, o = levers.sampled, 16
    two = lambda m, g: (lambda p, sd: (2 * p + sd + o * (smp.counters("Q", p) + 128) + 82.5, o * (2 * p + smp.counters("Q", p) + 210.5) + sd))(m + 2 + 10 * g, 16.5 * (m + 10 * g))
    one = lambda m, k, g: (lambda f: (18.5 * f + o * (smp.counters("Q", f + 2) + 165) + 16.5 * k, o * (2 * f + smp.counters("Q", f + 2) + 165 + 16.5 * k) + 16.5 * f))(m + k + 10 * g)
    print("bytes of the tests at 17 signers and one group, on an anchor, in two rounds and in one: " + " | ".join("%.0f; %.0f and %.0f; %.0f" % (*two(y["m"] + 2, 1), *one(y["m"] + 2, k, 1)) for y, k in zip(DASH, LANES)))
    print("2. row | chain, comb | sources, masks at Multiply, later masks, rounds | true coins; false openings")
    rng, seen, old, far = random.Random(1), set(), dict(short.program.COMB), short.program.FAR
    for x in J.LISTED:
        r = J.made(*x)
        for n in {r.chain, min(r.chain, 16)} - {c for c, p in seen if p == r.comb}:
            seen.add((n, r.comb))
            c = len(J.COMBS[r.comb])
            short.program.COMB[c] = list(J.COMBS[r.comb])
            runs = [short.played(n, c, (k, j), rng) for k in range(n + 1) for j in range(k % 16, c, 16)] + [short.played(n, c, (2, j), rng) for j in range(c)]
            _, _, src, masks = short.plan(n, c)
            lies = [short.played(n, c, (3, 5), rng, y) for y in src + [m for v in masks.values() for m in v] + [("u",)]]
            a, b, d, _, rounds = short.shape(n, c)
            check("%d | %d, %d | %d, %d, %d, %d | %d; %d" % (x[0], n, r.comb, a, b, d, rounds, len(runs), len(lies)),
                  all(y[0] and y[1:4] == (rounds, a + b + d, 0) and y[5] for y in runs) and all(y[3] == y[4] != 0 for y in lies) and before.triangular(n, c, rng))
    short.program.COMB.update(old)
    check("the comb of Lemma C2 differs from that of J, so the runs above read its table", list(J.COMBS[60]) != old[64])
    cut = lambda w, c: (w / 2 - P * UNIT / 2 - min(c) * UNIT, P * UNIT / 2 - w / 2 - max(c) * UNIT)
    check("cuts for all ones at W = 3.5, 3.1 and 2.5: " + "; ".join("%.2f, %.2f" % cut(w, J.COMBS[60]) for w in (3.5, 3.1, 2.5)),
          all(cut(w, c)[0] <= -12.1 and cut(w, c)[1] >= 11.4 for w in (3.5, 3.1, 2.5, 1) for c in (J.COMBS[60], J.COMBS[64], J.COMBS[128])) and cut(3.7, J.COMBS[128])[1] < 11.4)
    print("all checks and controls hold" if ok else "FAILED")
    sys.exit(0 if ok else 1)
