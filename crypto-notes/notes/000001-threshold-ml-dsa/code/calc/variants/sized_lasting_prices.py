#!/usr/bin/env python3
"""The merged and tossed proof, and other constants of a late session, on the rows for 2^44 attempts of each party (proofs/glaze-sized-forms.md).
Run: python3 sized_lasting_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

Controls: one position or one test less misses its bound, and each changed constant fails a condition.
"""
import _glaze_sized as sized
import lasting_pool_rows as conditions
from _sized_lasting import *

by = {r.no: r for r in sized.ROWS + FINISHED}
SHOWN = [n for n in (41, 42, 47, 44, 49, 45, 51, 52, 54, 61, 62, 66, 64, 68) if n in by]
LATE = engine.ROWS["late 256"]
FRAME = dict(LATE, slots=49152, t=56, y=(24, 251 * 2 ** 56), Y=(39, 379 * 2 ** 99), b1=145 * 2 ** 138, X0=118 * 2 ** 62, pm=(44, 204 * 2 ** 114))
FEWER = dict(LATE, m=42, b1=129 * 2 ** 138)
CUT = dict(LATE, parties=25, t=58, zbits=74, b1=515 * 2 ** 138, X0=146 * 2 ** 62, pm=(44, 249 * 2 ** 114))
engine.ROWS.update({"frame": FRAME, "fewer": FEWER, "cut": CUT})
missed = lambda row: [(w, float(v)) for w, v, _, ok in conditions.figures("", row) if not ok]
OWN, LOW = sized.layout_of(*sized.TOSSED), sized.CUT_X
LAYOUT = min((x for x in layouts() if x["test"] <= OWN["test"] and x["call"] <= OWN["call"]), key=lambda x: x["size"])


if __name__ == "__main__":
    x = LAYOUT
    s, beta, q, eta = x["set"]
    print("1. Merged and tossed: %.0f B (%d on the layout of specs/glaze-lasting.md); s, layers, positions, tests = %s; rows %d, columns %d, layers of %d, d0 %d, tree rows %d, coefficients %d, row degree %d, Q degree %d, pairs of rows %d"
          % (x["size"], OLD_TOSSED, x["set"], x["rows"], x["nu"], x["nc"], x["d0"], beta * (s + 5), eta * beta * (s + 5), s + 4, 3 * s + 7, up(131, s)))
    print("   log2: test %.1f, positions %.1f, points %.1f, hashed %.1f, a closed leaf %.0f, 64 words fail %.0f; %.2f times the values of a joined block; with a key block %.0f B on %s, test %.1f, positions %.1f"
          % (x["test"], x["call"], x["points"], x["hashed"], -s * log2(P), x["words"], x["hashes"], OWN["size"], OWN["set"], OWN["test"], OWN["call"]))
    free = {n: sized.freed(by[n], x, LOW) for n in SHOWN}
    less = [argument(ENTRIES, 470, EXTRA, s, beta, a, b, 13, (8, 0), SHORT)[1] for a, b in ((q - 1, eta), (q, eta - 1))]
    ok = max(v[0] for v in free.values()) <= 0.03 and max(v[1] for v in free.values()) < -102 and x["words"] + 5 < -400 and less[0][3] > OWN["call"] and less[1][0] > OWN["test"]
    print("   nats; log2 of the added term at the cut 2^%d: %s; controls, one position or one test less: 2^%.1f, 2^%.1f" % (LOW, ", ".join("%d: %.4f; %.0f" % (n, *v) for n, v in free.items()), less[0][3], less[1][0]))
    ok = ok and all(late.served(n, c, t) for n in range(6, 24) for c in (64, 128) for t in (False, True)) and all(6 <= r.chain <= 23 for r in by.values())
    print("2. Other constants of a late session, on the same instance: conditions that miss their printed bound")
    for name, row, plants in (("a frame of 49,152 slots", FRAME, (("X0", 113 * 2 ** 62), ("t", 57), ("pm", (44, 170 * 2 ** 114)), ("y", (23, 185 * 2 ** 56)))), ("42 projections", FEWER, ()), ("cut 58, 25 signers", CUT, ())):
        miss = missed(row)
        ok = ok and (not miss if row is FRAME else len(miss) == 1 and -116 < miss[0][1] < -114.4) and all(missed(dict(row, **{a: b})) for a, b in plants)
        print("%s: %s%s" % (name, miss or "none", "; %d changed constants each miss one" % len(plants) if plants else ""))
    runs, both, plain_z = log2(9) + 44, missed(dict(CUT, m=42, b1=455 * 2 ** 138)), missed(dict(FEWER, b1=LATE["b1"]))
    ok = ok and len(both) == 1 and len(missed(dict(CUT, m=42, b1=440 * 2 ** 138))) > 1 and runs + log2(7.2) + min(both[0][1], plain_z[0][1]) > -64.3
    print("   both levers together: a run errs with 2^%.1f, a term of 2^%.1f; control, 42 projections at the printed bound on z: a term of 2^%.1f" % (both[0][1], runs + log2(7.2) + both[0][1], runs + log2(7.2) + plain_z[0][1]))
    print("   log2 of the terms per run at 17 of 25, phi 7.2: printed constants at 2^64 runs %.1f, at 9 2^44 runs %.1f; 42 projections %.1f; cut 58 %.1f; three tossed lanes on calls %.1f, two %.1f; three spare lanes tossed for a pool %.1f"
          % (64 + log2(7.2) - 131.2, runs + log2(7.2) - 131.2, runs + log2(7.2) + missed(FEWER)[0][1], runs + log2(7.2) + missed(CUT)[0][1], *[runs + log2(7.2 / 2) - e * log2(P) for e in (3, 2)], runs + 3 * log2(2 / (P - 1))))
    print("all controls and conditions hold" if ok else "A CONTROL OR A CONDITION FAILS")
    sys.exit(0 if ok else 1)
