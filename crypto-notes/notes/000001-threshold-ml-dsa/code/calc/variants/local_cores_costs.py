"""Bytes and rounds of local tests on cores (ideas/test-split/local-cores.md), on the counts of _cores.py.

Run:  python3 local_cores_costs.py

Each entry is kB sent by the busiest party / kB received for a later signature, with core-seconds, rounds after the message,
attempts and cores. Step 8 counts as many bytes received as sent; seed_engine_costs.py counts them in full, 1 to 4 kB more. The search runs over places, cells, digits and schedules (K tops at once, J low parts at once, stages).
Sections 2 and 3 price the tests at the tables of local_cores_tables.py, and later sections take slopes fitted to them.
"""
import sys
from math import comb, exp, log, log2, sqrt

import numpy as np

from _cores import Q, Engine, cut
from _local_cores import CAP, chances, hints, session

PLANS = [(1, 1, 3), (1, 1, 6), (2, 1, 3), (4, 1, 3), (6, 1, 3), (8, 1, 3), (12, 1, 3), (6, 1, 2), (8, 1, 2), (12, 2, 2), (4, 1, 1), (6, 1, 1), (8, 1, 1), (12, 1, 1), (16, 1, 1),
         (24, 1, 1), (8, 2, 1), (12, 2, 1), (16, 2, 1), (24, 2, 1), (32, 2, 1), (16, 3, 1), (24, 3, 1)]
ALL = dict(h=13, energy=1 / 13, slope=lambda B: 4.3125, cap=CAP["signs 90/128", 1700], limit=1700, table=0.0110, rho1=sqrt(13 * 90 / 128))
RAMP = dict(h=9, energy=0.1394, slope=lambda B: 4.625, cap=CAP["rests", 1700], limit=1700, table=0.0135)
fitted = lambda h: lambda B: 4.3125 + 0.22 * log2(B / 0.011) - 0.55 * log(h / 13)
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def price(e, core, att, top, n, zbits, size):
    (check_bytes, _), per = e.check(top), n["attempts"] / size
    online = n["attempts"] * (192 * e.opening(4) + 1) + n["cores"] * 192 * e.opening(23) + (n["last"] if e.tags() else n["releases"]) * check_bytes + n["releases"] * 160 * zbits
    fx = e.batch(1536 * (core["rows"] * n["made"] + att["rows"] * n["attempts"]) / per, 1536 * core["leaves"] * n["made"] / per, (top == "ring") * 1536 * (3 * n["made"] + n["attempts"]) / per)
    fx["sent"] += size * e.tags_ahead(top)
    return (*e.total([(core, n["made"], 1536), (att, n["attempts"], 1536)], online, fx, per), online / 1e3)


def table(e, key, top, size=128, etas=(3.5,), sigmas=(124000,), zbits=20, plans=PLANS, first=False):
    out, more = [], sqrt(comb(e.M, e.f) * 255 / 12) / 16 if top == "ring" and e.g is None else 0
    for b in (18, 19):
        m = min(e.matrices(), key=lambda m: e.total([(e.core(b, m, top), 1, 1536)])[0] * (1 + cut(m["weight"], b) * 1536 / Q))
        for r, r2 in ((11, 9), (11, 10), (12, 9), (10, 10)):
            for pre, low, masks in e.digits(r2):
                core, att = e.core(b, m, top, pre), e.attempt(r, r2, top, low, masks)
                for eta in etas:
                    for sigma in sigmas:
                        c = chances(e.T, eta=eta, sigma=sigma, r=r, r2=r2, lost=core["cut"] + 16, more=more, **key)
                        for K, J, stages in plans:
                            n = dict(session(c["bits"], c["low"], c["fit"], K, J, stages))
                            n["rounds"] += (e.check(top)[1] - 1) * n["checks"]
                            n["attempts"] /= 1 - c["void"]
                            n["made"] = n["cores"] + n["attempts"] * c["void"]      # a void attempt drops its blocks
                            if first:      # each attempt of the first batch has a new core, and later batches replace what was spent
                                size, signs = K, K / n["attempts"]
                                n["made"] = K + (1 - signs) * n["made"]
                            out.append((price(e, core, att, top, n, zbits, size), n, c, (b, r, r2, pre, m["k"], eta, sigma, K, J, stages)))
    return out


pick = lambda rows, rounds: min((x for x in rows if x[1]["rounds"] <= rounds), key=lambda x: x[0][0])
show = lambda x: "%.0f/%.0f, %.2g s, %.1f rounds, %.1f attempts, %.2f cores (K %d, J %d, stages %d)" % (*x[0][:3], x[1]["rounds"], x[1]["attempts"], x[1]["made"], *x[3][-3:])
line = lambda name, rows, limits=(9.7, 16, 99): print("  ", name, "|", " | ".join(show(pick(rows, r)) for r in limits), flush=True)

print("1. Controls")
c = chances(25, eta=3.5, sigma=124000, r=11, r2=9, lost=385 + 29, **ALL)
n = dict(session(c["bits"], c["low"], c["fit"], 1, 1, 3))
n["attempts"] /= 1 - c["void"]
n["cores"] += n["attempts"] * c["void"]
print("   at the cut of the toy: bits %.3f, window %.3f, fit %.3f; %.1f attempts, %.2f cores; hints of a stock signer %.3f, mean %.1f" % (c["bits"], c["low"], c["fit"], n["attempts"], n["cores"], *hints(0, 200)))
check("the model returns the toy's 10.8 attempts and 2.36 cores within 5%, and a stock signer's 38 hints", abs(n["attempts"] / 10.8 - 1) < 0.05 and abs(n["cores"] / 2.36 - 1) < 0.05 and abs(hints(0, 200)[1] - 38) < 1)
one = session(.3, .35, .96, 1, 1, 1)
check("one attempt at a time gives the product of the chances", abs(one["attempts"] * .3 * .35 * .96 - 1) < 1e-9 and abs(one["cores"] * .35 * .96 - 1) < 1e-9)
FULL = [("all seeds", Engine(25, 12, 25))] + [(f"keys of {g}", Engine(25, 12, 25, g)) for g in (7, 5, 3, 2)]
SOME = [("25 prepare, all seeds, packed", Engine(25, 8, 17, k=5))] + [(f"keys of {g}, packed", Engine(25, 8, 17, g, 5)) for g in (5, 3, 2)] + [("17 prepare, seeds", Engine(17, 8, 17))]
for size in (128, 32):
    for top in ("ring", "binary"):
        print(f"\n2. All 25 sign, 12 corrupt; {top} top, batches of {size}. Within 9.7 rounds, 16 rounds, and with no limit")
        for name, e in FULL:
            line(name, table(e, ALL, top, size))
        print(f"3. A ramp, 17 of 25, 8 corrupt; {top} top, batches of {size}")
        for name, e in SOME:
            line(name, table(e, RAMP, top, size, zbits=23))
x = pick(table(FULL[2][1], ALL, "ring"), 16)
print("\n   keys of 5, 16 rounds: %.0f kB after the message; places, cells, digits and outputs" % x[0][3], x[3][:5], "; bits %.3f, window %.3f, fit %.3f, void %.4f" % tuple(x[2][k] for k in ("bits", "low", "fit", "void")))
print("4. First signature of a new set, ring top: all attempts of a batch at once")
for name, e, key in [(*r, ALL) for r in FULL] + [(*r, RAMP) for r in SOME]:
    line(name, table(e, key, "ring", zbits=20 if key is ALL else 23, plans=[(K, 1, 3) for K in (4, 6, 8, 12, 16)], first=True), (99,))
print("5. Other keys, ring top, batches of 128")
wide = (116000, 120000, 124000, 128000, 132000)
free = lambda key, **k: {**key, "table": None, "rho1": None, "slope": fitted(13) if key is ALL else lambda B: 4.625 + 0.23 * log2(B / 0.0135), **k}
line("25 sign, keys of 5, s1 of width 3.39 (the price of the ramp's key)", table(FULL[2][1], free(ALL, rho1=3.39), "ring", sigmas=wide))
line("ramp, keys of 5, the same", table(SOME[1][1], free(RAMP, rho1=3.39), "ring", sigmas=wide, zbits=23))
line("25 sign, keys of 5, s2 on [-3, 3]", table(FULL[2][1], free(ALL), "ring", etas=(3,), sigmas=wide))
LONG = [(1, 1, 6), (16, 1, 3), (24, 1, 3), (32, 1, 3), (16, 1, 2), (24, 1, 2), (32, 1, 2), (48, 1, 2), (32, 1, 1), (48, 1, 1), (64, 1, 1), (48, 2, 1), (64, 2, 1), (96, 2, 1)]
for name, e in (FULL[0], FULL[2]):
    line("rung 2, lifted pieces, " + name, table(e, free(ALL, rho1=6.0, cap=CAP["normal", 1700]), "ring", etas=(4,), sigmas=wide[2:], plans=LONG), (9.7, 16, 999))
alone = dict(h=2, energy=2.27, slope=lambda B: 9.7 / sqrt(CAP["normal", 2048]), cap=CAP["normal", 2048], limit=2048, second=1673 ** 2)
for g in (None, 5, 2):
    for top in ("ring", "binary") if g is None else ("binary",):
        line(f"13 sign alone, Rime's test, {'keys of %d' % g if g else 'all seeds'}, {top} top", table(Engine(25, 12, 13, g), alone, top, etas=(5, 6), sigmas=(132000,), zbits=23, plans=LONG), (9.7, 16, 999))
ends = [table(Engine(N, N // 2, N, 5, w=w), dict(ALL, h=N // 2 + 1, energy=1 / (N // 2 + 1), slope=fitted(N // 2 + 1), cap=CAP["signs 66/128", 1700], table=None, rho1=None), "ring", etas=etas, sigmas=wide[2:], plans=PLANS + LONG)
        for N, w, etas in ((25, 5, (3.5,)), (49, 6, (3.5, 4, 5)))]
line("all 49 sign, 24 corrupt, keys of 5", ends[1])
for rounds in (9.7, 16):
    a, b = (pick(t, rounds)[0][0] for t in ends)
    print(f"   read between 25 and 49 parties, within {rounds} rounds:", [(N, round(a * (b / a) ** ((N - 25) / 24))) for N in (29, 33, 37, 41, 45)])
print("6. The margin of a test in secret: least m with |c s2| >= m anywhere at chance under 2^-x, and the pass of the low bits at m")
for name, values in (("8 values", np.arange(8) - 3.5), ("9 values", np.arange(9) - 4.0)):
    p = np.array([1.0])
    for _ in range(49):
        p = np.convolve(p, np.ones(len(values)) / len(values))
    tail, at = np.cumsum(p[::-1])[::-1] * 3072, np.arange(len(p)) + 49 * values[0]
    print("  ", name, [(x, float(m), round(float((1 - (32 * m + 305) / Q) ** 1536), 3)) for x in (46, 53, 64, 100) for m in [at[np.argmax(tail < 2.0 ** -x)]]], "full margin", round((1 - (32 * at[-1] + 305) / Q) ** 1536, 3))
print("7. One row open and centred, five in secret: factors on attempts and cores")
for T, B, k, low in ((25, 0.0110, 4.3125, 0.347), (17, 0.0135, 4.625, 0.351)):
    B2 = B * sqrt(1 + 256 * 2.29 ** 2 / 50000 ** 2 / (1280 * 3.03 ** 2 / 124000 ** 2)) * 1.013
    print("   T %d: %.2f (each at 0.88 of the bytes), %.2f" % (T, exp(T * (k + 0.2 * log2(B2 / B)) * B2 - T * k * B) * low ** (1 / 6), low ** (1 / 6) * 5 / 6))
sys.exit(1 if bad else 0)
