#!/usr/bin/env python3
"""The terms of Theorem TR2 in proofs/glaze-menu-quantum-transfers.md.
Run: python3 glaze_menu_quantum_transfers.py   (from code/calc/variants; needs mpmath; seconds)

Part 1 counts the calls of the game. Part 2 bounds the load of a pad. Part 3 prints the terms. Part 4 compares them with the terms
x_st, e_2 and n_c 2^-158, which the text names after the theorem and lemma4() writes out, on all sizes, with a control at the narrow constants.
"""
import sys
from math import ceil, floor

import mpmath as mp

mp.mp.prec = 200
two, rt = (lambda e: mp.mpf(2) ** e), mp.sqrt
lg = lambda x: float(mp.log(x, 2))
above, below = (lambda x: ceil(10 * x - 1e-6) / 10), (lambda x: floor(10 * x + 1e-6) / 10)
P, D0 = mp.mpf(240 * 8380417 * 8192 + 1), two(-512)
collide = lambda q, d, n: 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * (q + n) * D0
FORMS = {"wide": (256, P**6), "narrow": (216, P**5)}


def tree_calls(depth, streams):
    """All values of a digit: for each level and prefix one subtree (nodes and marks), two pads a level, a hash and the streams of each leaf."""
    return sum(2**l * (2 * 2 ** (depth - l) - 1) for l in range(1, depth + 1)) + 2 * depth + 2**depth * (1 + streams)


def terms(q, d, kb, omega, base, t=17, parties=25, starts=two(10), n=two(104)):
    s, u, nc, nr = q + n, d * q * two(-256), starts * (parties - t + 1) * parties, 2 * starts * (parties - t + 1)
    roots, count = (23 + rt(starts), 23 + starts) if base == "rows" else (22, 22)
    x = {"seeds": rt(s * nr * two(-256)), "points, new": rt(s * nr / omega), "points, hidden": 2 * rt(2 * d * q / omega),
         "keys, new": rt(s * nr * two(-kb)), "keys, hidden": 2 * rt(d * q * nr * two(-kb)), "levels": 2 * roots * rt(u)}
    stat = nc * (two(-160) + 2 * two(-kb) + two(-307))
    e = collide(q, d, n) + n * (2 / omega + nr * two(-kb) + count * two(-256)) + nc * (64 / omega + two(-248) + starts * two(-241)) + two(-800)
    return x, e, stat


def lemma4(q, d, t, parties, starts, n):
    """The terms x_st, e_2 and n_c 2^-158 of Lemma 4 in proofs/glaze-lasting-quantum.md."""
    s, u, nc = q + n, d * q * two(-256), starts * (parties - t + 1) * parties
    k1, k2, k3 = 3 * P**-6, 5 * nc * two(-256), starts * parties**2 * two(-255)
    x = 2 * rt(d * q * k1) + 2 * rt(d * q * k2) + 170 * rt(u) + rt(s * k3) + rt(s * nc * k1) + rt(s * k2)
    return x, n * (k1 + k2 + two(-244)) + s * (nc * k1 + k3) + collide(q, d, n), nc * two(-158)


def total(q, d, form, base, **k):
    x, e, _ = terms(q, d, *FORMS[form], base, **k)
    return (rt(e) + sum(x.values())) ** 2


def void(d, form, base, **k):
    lo, hi = d, 300.0 - d
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if total(two(mid), two(d), form, base, **k) < 1 else (lo, mid)
    return lo


if __name__ == "__main__":
    rows = 31 * tree_calls(11, 2) + 32 * (tree_calls(8, 2) + 3 * 256) + 2 * (256 + 341 + 256 + 341) + 3
    samples = 20 * (tree_calls(6, 2) + tree_calls(5, 2)) + 32 * (tree_calls(8, 2) + 3 * 256) + 2 * (256 + 220 + 256 + 220) + 3
    most = 2**10 * 31 * 32
    print("1. Calls of the game for one honest end of a pair: rows %d, samples %d; over 2^10 starts at N = 32: 2^%.1f and 2^%.1f" % (rows, samples, above(lg(rows * most)), above(lg(samples * most))))
    load = 256 + 8 * (64 + 3 + 8) - lg(mp.factorial(257))
    print("2. Some value of a pad has over 256 preimages of 32 bytes under one name with chance under 2^%.0f" % ceil(load))
    ok = lg(rows * most) < 41 and load < -800
    print("3. log2 at Q = 2^128, n = 2^104, 17 of 25: the square of x_tr; e_tr less the errors of runs; both together; void from Q")
    for starts in (1, 10):
        for form in FORMS:
            for base in ("rows", "samples"):
                line = []
                for d in (32, 64, 96):
                    k = dict(starts=two(starts if starts > 1 else 0))
                    x, e, stat = terms(two(128), two(d), *FORMS[form], base, **k)
                    line.append("D = 2^%d: %.1f; %.1f; %.1f; 2^%.1f" % (d, above(lg(sum(x.values()) ** 2)), above(lg(e)), above(lg(total(two(128), two(d), form, base, **k))), below(void(d, form, base, **k))))
                print("   %s, %s, %s: %s; errors of runs %.1f" % ("one start" if starts == 1 else "2^10 starts", form, base, " | ".join(line), above(lg(stat))))
    x, _, _ = terms(two(128), two(64), *FORMS["wide"], "samples")
    print("   the squares of the single roots, wide, samples, 2^10 starts, D = 2^64: " + ", ".join("%s %.1f" % (k, above(lg(v**2))) for k, v in x.items()))
    print("   the square of x_st at these counts: %s" % [above(lg(lemma4(two(128), two(d), 17, 25, two(10), two(104))[0] ** 2)) for d in (32, 64, 96)])
    under, cases = True, 0
    for parties in range(2, 33):
        for t in range(2, parties + 1):
            for starts in (two(0), two(5), two(10)):
                for q, d, n in ((two(0), two(0), two(41)), (two(64), two(32), two(41)), (two(128), two(64), two(104)), (two(180), two(32), two(112))):
                    xs, es, ss = lemma4(q, d, t, parties, starts, n)
                    for base in ("rows", "samples"):
                        x, e, stat = terms(q, d, 256, P**6, base, t, parties, starts, n)
                        x["levels"] += 2 * rt(d * q * two(-256))
                        under, cases = under and sum(x.values()) <= xs and e + n * two(-256) <= es and stat <= ss, cases + 1
    print("4. With one level more, the wide terms lie under x_st, e_2 and n_c 2^-158 in all %d cases: %s" % (cases, "yes" if under else "FAIL"))
    narrow = sum(terms(two(128), two(64), 216, P**5, "samples")[0].values()) > lemma4(two(128), two(64), 17, 25, two(10), two(104))[0]
    print("   control: at the narrow constants the root lies over x_st: %s" % ("yes" if narrow else "FAIL"))
    ok = ok and under and narrow
    sys.exit(0 if ok else 1)
