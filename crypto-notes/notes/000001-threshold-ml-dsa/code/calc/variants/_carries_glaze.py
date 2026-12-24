"""Glaze's pools on the ring engine, without carries and with carries (proofs/engine-carries.md). Layouts, pool sizes and rows stay as printed."""
import sys
from contextlib import contextmanager
from math import erfc, log2, sqrt

import _carries_count as C
import _glaze_joined as J
import _lasting_late as LL
import _lasting_setup as LS
import _lasting_samples as SM
import lasting_late_prices as LA
import lasting_samples_prices as SA
from lasting_pool_rows import width

costs, ENGINE, SEEN = J.costs, J.costs.engine, []


def carried(t, layout, opened, cell=114):
    out, (c, p) = list(ENGINE(t, layout, opened, cell)), costs.EXPECTED[layout][:2]
    less = C.saved(t, p, opened)
    out[2] = out[2][0] - less[0], out[2][1] - less[1]
    SEEN.append((sys._getframe(1).f_code.co_name != "session", len(SEEN), (c, p, opened)))
    return tuple(out)


@contextmanager
def carries():
    costs.engine = carried
    J.pool.cache_clear()
    SEEN.clear()
    try:
        yield
    finally:
        costs.engine = ENGINE
        J.pool.cache_clear()


def both(f):
    """The figure f without carries and with carries, and the slots of its own session."""
    old = tuple(f())
    with carries():
        new = tuple(f())
        return old, new, min(SEEN)[2]


LATER, FIRST = "later signature", "first signature"
k = lambda a, b=None: (1e3 * a, b and 1e3 * b)
LATE = LS.Form(degree=256, rank=32, bits=132, **LS.LATE)
TABLE = [
    ("lasting key, late form", "25 parties", "set-up", k(37400, 24300), lambda: LS.total(LATE)),
    ("lasting key, main form", "25 parties", "set-up", k(106100, 96900), lambda: LS.total(LS.Form(rank=10, bits=160, **LS.MAIN))),
    ("lasting key, samples", "25 parties", "set-up", k(46000, 36000), lambda: SM.total(LATE)),
]

# Forms that are priced by lines through the measured pool. A pool holds 16,384 attempts and fills its ciphertexts.
FULL = 16384
mac = lambda n: J.layout(FULL, n, 128, "mac")[:3]
each = lambda t, x: [y / FULL for y in C.saved(t, x[1], x[2])]
less = lambda old, attempts, t, x: (tuple(old), tuple(a - attempts * b for a, b in zip(old, each(t, x))), x)
slope = lambda t, n, m: [(b - a) / m for a, b in zip(J.pool(t, m, n, 128, "mac"), J.pool(t, 2 * m, n, 128, "mac"))]


RUNS = {(65, 17, 25): (160.5, 19, (713, 2185), (304, 277))}      # benchmarks/rows/glaze.jsonl, coins from the engine: prepared attempts, chain, kB, the pool's part with its links
WHOLE = {5: (16386, 1801, 11, (96, 268)), 17: (16375, 403, 15, (250, 1153))}      # benchmarks/rows/glaze-keygen.jsonl, all sets: attempts of the blocks used (at 5 of 7 the pool and one block of a spare pool), signatures; the chain of the row; kB
whole = lambda t: less(k(*WHOLE[t][3]), WHOLE[t][0] / WHOLE[t][1], t, mac(WHOLE[t][2]))
run = lambda key: less(k(*RUNS[key][2]), RUNS[key][0], key[2], mac(RUNS[key][1]))


def lasting(x, form, bits=None):
    """Sessions on the lasting key, row 142, with digits in base 17 on the padded term. At five bits a slot it returns the sketch that lasting_late_prices.py prices."""
    bits = bits or (C.word(17) + C.PLANT["digit"]) / 11
    r, row = LA.by[142], LA.engine.ROWS["late 256" if form == "late" else "final"]
    slots, opened, _ = LL.shape(form, r.chain, r.comb, r.k, x[1], x[2] if form == "late" else 0, x[-1])
    n = J.up(slots, row["deg"]) * row["deg"]
    gain = n * (LA.engine.bt(17) - bits) / 8 - 5.5 * opened * C.PLANT["share"], (5.5 * (n - opened) - n * bits / 8) / 17
    return tuple(x[0]), tuple(a - b for a, b in zip(x[0], gain)), (n / FULL, n / FULL, opened)


MORE = [
    ("Glaze, pool", "8 of 8", "B per attempt", (1461, None), lambda: both(lambda: slope(8, 13, 16380))),      # benchmarks/rows/glaze-engine.jsonl, 1,437 and 1,729 B, with 24 B of links added
    ("Glaze, pool", "16 of 16", "B per attempt", (1753, None), lambda: both(lambda: slope(16, 19, 16300))),
    ("Glaze, measured", "65, 17 of 25, 25 sign", LATER, k(713, 2185), lambda: run((65, 17, 25))),
    ("centred row, whole run", "65, 5 of 7", LATER, k(96, 268), lambda: whole(5)),
    ("centred row, whole run", "87, 17 of 25", LATER, k(250, 1153), lambda: whole(17)),
    ("lasting key, late form", "87, 17 of 25", FIRST, k(236, 687), lambda: lasting(LA.best(142, "late", merged=True), "late")),
    ("lasting key, late form, tossed proof", "87, 17 of 25", FIRST, k(217, 503), lambda: lasting(LA.best(142, "late", merged=True, toss=True), "late")),
    ("lasting key, main form", "87, 17 of 25", FIRST, k(232, 693), lambda: lasting(LA.best(142, "early", merged=True, trees=(False,)), "early")),
    ("lasting key, samples", "87, 17 of 25", FIRST, k(149, 185), lambda: lasting(SA.least(142), "late")),
]


def rows():
    return counted_rows(tuple(C.PLANT.values()))


@J.functools.cache
def counted_rows(plant):
    return [(design, setting, figure, printed, *both(f)) for design, setting, figure, printed, f in TABLE] + [(*x[:4], *x[4]()) for x in MORE]


def meets(x, printed):
    """x rounds to the printed digits."""
    unit = next(u for u in (1e6, 1e5, 1e4, 1e3, 1e2, 1) if printed % u == 0 and (u <= 1e3 or printed >= 10 * u))
    return abs(x - printed) <= 0.51 * unit


def checks():
    out = [("%s, %s, %s: the count without carries returns the printed figure" % r[:3], all(p is None or meets(x, p) for x, p in zip(r[4], r[3]))) for r in rows()]
    for key, (attempts, chain, _, part) in RUNS.items():
        x = [attempts * a / FULL / 1e3 for a in J.pool(key[2], FULL, chain, 128, "mac")]
        out.append(("the pool's part of the run at %d, %d signers: %.0f; %.0f kB, by the rows %d; %d" % (key[0], key[2], *x, *part), all(abs(a / b - 1) < 0.02 for a, b in zip(x, part))))
    x = J.pool(5, 16380, 11, 128, "mac")[1] / 16380 * WHOLE[5][0] / WHOLE[5][1]
    out.append(("the whole run at 5 of 7 received 11,893 B a signature ahead of the message, and the pool's count gives %.0f" % x, abs(x / 11893 - 1) < 0.03))
    five = lasting(LA.best(142, "late", merged=True), "late", 5)[1]
    out.append(("control: at five bits a slot the late form gives %.0f; %.0f kB, as its file prints" % (five[0] / 1e3, five[1] / 1e3), (round(five[0] / 1e3), round(five[1] / 1e3)) == (221, 686)))
    base = [r[5][0] for r in rows() if r[0] == "lasting key, late form"]
    for plant, value in (("digit", 11), ("share", 0)):
        keep, C.PLANT[plant] = C.PLANT[plant], value
        moved = [r[5][0] for r in rows() if r[0] == "lasting key, late form"]
        C.PLANT[plant] = keep
        out.append(("plant on the %s: both rows of the late form move" % plant, all(a != b for a, b in zip(base, moved))))
    fall = lambda f: (lambda a, b, _: 100 * (1 - b[0] / a[0]))(*both(f))
    full = [fall(lambda: J.pool(t, FULL, n, 128, "mac")) for t, n in ((5, 12), (7, 14), (14, 22), (17, 16), (25, 19))]
    out.append(("full pools send %.0f to %.0f%% less" % (min(full), max(full)), 15.5 <= min(full) and max(full) < 18.5))
    out.append(("all layouts keep the caps of 176 ciphertexts and 192 pairs", all(r[6][0] <= 176 and r[6][1] <= 192 for r in rows() if r[6][0])))
    for name, holds in (("final", True), ("late 256", False)):
        row = LA.engine.ROWS[name]
        dev = 17 * sqrt(17) * float(width(row["pm"])) / row["Q"]
        rounded = sqrt((dev / 17) ** 2 + 17 / 12 / 32 ** 2)
        out.append(("lasting key, %s: T sp / Q has the deviation %.3g at 17 signers, so Lemma 1 %s; rounding on 32 cells errs with 2^%.0f a slot" % (name, dev, "has room" if holds else "has none", log2(erfc(0.5 / rounded / sqrt(2)))),
                    (dev < 0.01) == holds and erfc(0.5 / rounded / sqrt(2)) < 2.0 ** -50))
    return out


if __name__ == "__main__":
    for name, ok in checks():
        print("ok  " if ok else "FAIL", name)
    for r in rows():
        print(r[0], "|", r[1], "|", r[2], "|", r[3], "| %.1f; %.1f | %.1f; %.1f | %.1f%%; %.1f%% |" % (*[x / 1e3 for x in r[4] + r[5]], 100 * (1 - r[5][0] / r[4][0]), 100 * (1 - r[5][1] / r[4][1])), r[6])
