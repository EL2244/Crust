#!/usr/bin/env python3
"""Numbers in proofs/glaze-keygen-quantum.md: the terms of key generation in quantum queries, and the joined bound.
Run: python3 glaze_keygen_quantum.py   (from code/calc/variants; needs mpmath; a few seconds)
"""
from math import comb, log2

import mpmath as mp

from glaze_quantum_terms import D0, check, failed, lg, rt, search, show, show_void, terms, two, void

CLASSES = [(5, 7, 7), (6, 9, 6), (7, 10, 7), (8, 12, 8), (9, 13, 9), (11, 15, 11), (13, 19, 19), (14, 20, 14), (17, 25, 25)]   # T, N, largest set


def joined(q, d, row, runs, inner, kem=0, n=two(96)):
    """Lemma 1 with inner for the chance in game (r), R = R_0 = runs, no advantage but kem for ML-KEM."""
    t, parties = row[:2]
    s, u, m, f = q + n, d * q * two(-256), parties - t + 1, t - 1
    ne, out = runs * m * (m - 1), {}
    out["seed"] = 2 * (2 * rt(d * q * m * runs * D0) + rt((n + m * runs) * m * runs * D0)) ** 2 + 3 * m * runs * D0
    out["col"] = 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * s * D0
    out["cap"] = search(q, d, n, two(-306))
    out["zero"] = out["cap"] + out["seed"] + ne * (kem + two(-174)) + ne ** 2 * two(-256) + out["col"]
    out["x"] = 2 * rt(runs * u) + 2 * rt(d * q * m * runs * D0) + 2 * mp.pi * rt(6 * f * s * D0) * (2 * f * rt(d * q) + f * n)
    out["e"] = (n + 2 * m * parties + runs) * runs * two(-256) + runs * (rt(n) + 2 * rt(d * q)) ** 2 * D0 + n * n * two(-510) + two(-1000)
    out["rho"] = rt(s * two(-256))
    out["com"] = 8 * s * rt(f * D0)
    out["bind"] = (mp.pi * rt(2 * d * q) + 2 * rt(2) * n) ** 2 * (s + f) * D0
    y = (rt(inner + out["bind"] + out["rho"] ** 2) + out["com"] + out["rho"]) ** 2
    out["all"] = out["zero"] + (rt(out["e"] + runs * y) + out["x"]) ** 2
    return out


def whole(q, d, row, runs, level=228, kem=False, n=two(96)):
    return joined(q, d, row, runs, terms(q, d, row=row, level=level, handed=2, n=n)["all"], 4 * d * q * two(-256) if kem else 0, n)["all"]


if __name__ == "__main__":
    print("1. Small constants")
    check(log2(25) + 1023 - 2048 < -1000, "second values at 25 places meet with 2^%.0f" % (log2(25) + 1023 - 2048))
    # at n = N^2 R_0: equal values cm (coins, outputs), coins, keys under centre, roots; the classical part of level 2; the last stop of step 4
    share = max((2 * m + (2 ** m - 1) * m * m / 2) / parties ** 4 + 2 * m / parties ** 2 for m, parties in ((n - t + 1, n) for t, n, _ in CLASSES))
    check(share < 4, "terms in n^2 2^-512 at n >= N^2 R_0: %.2f of 4" % share)

    print("2. log2 of the terms of Lemma 1 at 17 of 25, Q = 2^128, n = 2^96 (squares of the terms beside a root), with no chance in game (r)")
    for runs in (1, 2 ** 20):
        for d in (32, 64, 96):
            out = joined(two(128), two(d), (17, 25), runs, 0)
            print("   R_0 = 2^%d, D = 2^%d: " % (log2(runs), d) + ", ".join("%s %.1f" % (k, lg(v ** 2 if k in ("x", "rho", "com") else v)) for k, v in out.items()))
    units = [float(joined(two(128), two(64), r, runs, 0)["all"] / two(-64) / runs) for r in CLASSES for runs in (1, 2 ** 10, 2 ** 20)]
    check(max(units) < 4.01, "in units of R_0 u at D = 2^64, over the classes and R_0 = 1, 2^10, 2^20: %.3f to %.3f" % (min(units), max(units)))
    check(lg(joined(two(128), two(64), (17, 25), 2 ** 62, 0)["all"]) >= 0, "control: 2^62 runs void the bound at D = 2^64")

    print("3. The joined bound: set, Q, class | D | R_0 = 1: all; void from; with ML-KEM at 4u | R_0 = 2^20: all; void from; with ML-KEM at 4u")
    for level, q in ((228, 128), (192, 96)):
        for row in ((7, 10, 7), (17, 25, 25)):
            for d in (32, 64, 96) if level == 228 else (32, 64):
                cells = []
                for runs in (1, 2 ** 20):
                    f = lambda qq, dd: whole(qq, dd, row, runs, level)
                    cells.append("%s; %s; %s" % (show(f(two(q), two(d))), show_void(void(d, f)), show(whole(two(q), two(d), row, runs, level, True))))
                print("   %d, 2^%d, %d of %d | 2^%d | %s | %s" % (level, q, row[0], row[1], d, *cells))
    for level, q in ((228, 128), (192, 96)):
        for d in (32, 64, 96) if level == 228 else (32, 64):
            print("   at n = 2^114, %d bits, D = 2^%d, 7 of 10 and 17 of 25, R_0 = 1 and 2^20:" % (level, d),
                  ", ".join("%.2f" % lg(whole(two(q), two(d), r, runs, level, n=two(114))) for r in ((7, 10, 7), (17, 25, 25)) for runs in (1, 2 ** 20)))
    for level, q in ((228, 128), (192, 96)):
        print("   at n = 2^114, %d bits, R_0 = 2^20, 7 of 10, void from, by D:" % level,
              ", ".join(show_void(void(d, lambda qq, dd: whole(qq, dd, (7, 10, 7), 2 ** 20, level, n=two(114)))) for d in ((32, 64, 96) if level == 228 else (32, 64))))
    lift = [lg(whole(two(128), two(64), r, 1, 228, True) / terms(two(128), two(64), row=r, handed=2)["all"]) for r in CLASSES]
    check(max(lift) < 0.01, "one run, ML-KEM at 4u, 228 bits, D = 2^64: the bound lies %.4f to %.4f bit over that for a handed key" % (min(lift), max(lift)))
    print("   ML-KEM at 4u, R_0 = 1, D = 2^64: 2^%.1f at 7 of 10, 2^%.1f at 17 of 25" % (lg(12 * 4 * two(-64)), lg(72 * 4 * two(-64))))
    print("   with the guess, 228 bits, Q = 2^128, R_0 = 1, D = 2^32 and 2^64:",
          ", ".join("%d of %d %s, %s" % (r[0], r[1], *(show(comb(r[1], r[0] - 1) * whole(two(128), two(d), r, 1)) for d in (32, 64))) for r in ((7, 10, 7), (17, 25, 25))))
    print("all checks hold" if not failed else "a check failed")
