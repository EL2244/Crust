#!/usr/bin/env python3
"""Constants and figures of proofs/quantum-three-tables.md.
Run: python3 three_tables.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Part 1 tests the constants of Lemma 1, part 2 the brackets of Lemma 3 on the classes and forms of the lasting engine key and on own
secrets, part 3 sizes the tables, part 4 prices the narrower instances by core-SVP, part 5 reads one hop by the linear rule of
security/margins.md, with the load charged, and part 6 does so with the look-ups as a plain circuit (Lemma 2 of proofs/aggregate-quantum.md).
Controls: a smaller table, a wider error and fewer tables each miss their bound, the instances at their own errors return the stored
prices, and part 6 returns part 5 when the circuit is free.
"""
import importlib
import os
import sys
from itertools import product
from math import ceil, floor

import mpmath as mp

import lasting_pool_rows as lpr
import lasting_samples_levers as levers

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
spec = importlib.import_module("_price_spec")
mp.mp.prec = 300
two, lg, rt = (lambda x: mp.mpf(2) ** x), (lambda x: float(mp.log(x, 2))), mp.sqrt
above, below = (lambda x: ceil(x * 10 - 1e-9) / 10), (lambda x: floor(x * 10 + 1e-9) / 10)
sm = lambda var: 2 * mp.fsum(mp.e ** (-2 * mp.pi**2 * var * j * j) for j in range(1, 6))


def share(s, ratio, top=2**10):
    """The bound of the text on M^3 A at M = ratio * s."""
    k = mp.e**5 / 8 / mp.mpf(ratio) ** 3
    most = rt(k * (s + 2) / s)
    head = mp.fsum(mp.e**5 / 8 * c**3 * (k * c / s) ** (mp.mpf(c - 2) / 2) for c in range(4, top + 1))
    tail = mp.fsum(mp.e**5 / 8 * c**3 * most ** (c - 2) for c in range(top + 1, 8 * top)) if most < 1 else mp.inf
    return 1 + 1 / (mp.mpf(ratio) ** 3 * s * s) + head + tail, k, most


def three(sigma, total):
    """log of the bracket of Lemma 3 (a)."""
    t, v = mp.mpf(sigma) ** 2, mp.mpf(total) ** 2
    dual = mp.fsum(mp.e ** (-2 * mp.pi**2 * (t * sum(x * x for x in k) - t * t * sum(k) ** 2 / v)) for k in product(range(-6, 7), repeat=3) if any(k))
    dual += mp.fsum((2 * j + 1) ** 3 * mp.e ** (-2 * mp.pi**2 * t * (v - 3 * t) / v * j * j) for j in range(7, 60))
    return 3 * mp.log(1 + sm(t)) + mp.log(1 + sm(v - 3 * t)) - mp.log(1 - sm(v)) - mp.log(1 - dual)


real = lambda sigma, total: mp.log(1 + sm(mp.mpf(total) ** 2 - 4 * mp.mpf(sigma) ** 2)) - mp.log(1 - sm(mp.mpf(total) ** 2))


def printed(hard, total):
    """log of the bracket of Lemma 9 of the engine."""
    t, v = mp.mpf(hard) ** 2, mp.mpf(total) ** 2
    return mp.log(1 + sm(t)) + mp.log(1 + sm(v - t)) - mp.log(1 - sm(v)) - mp.log(1 - sm(t * (v - t) / v))


tab = lambda q, d, n, size, w=3: rt((q + n) / size**w) * (mp.mpf("6.2") * rt(d * q) + mp.mpf("3.5") * n)
miss = lambda form, cells, size: 3 * cells**2 / (2 * size) if form == "a" else 9 * cells**3 / (2 * size**2)
bits = lambda degree, rank, lq, more=0: lg(3 * degree * ((rank + 1) * mp.mpf(lq) + more))  # of 3 M samples over M; form (b) has 640 more bits in a second part
BITS = {"a": (bits(256, 32, 132), bits(256, 39, 176), bits(1024, 10, 160)), "b": (bits(256, 32, 132, 640), bits(256, 39, 176, 640), bits(1024, 10, 160, 640))}


def hop(q, d, form, cells, price, b):
    """One hop by the linear rule at the best M on a grid of quarter bits: both moves, the factor on shared addresses and the load."""
    low = max(3 * (q + cells), next(two(e) for e in range(20, 300) if miss(form, cells, two(e)) <= 0.5))
    return min((rt((q * two(21) + x * two(b)) / two(price)) + 2 * tab(q, min(q, d), cells, x)) ** 2 / (1 - miss(form, cells, x)) for x in (low * two(j / 4) for j in range(140)))


def table(keys, v):
    """Gates of Lemma 2 on reading a table with values of v bits: for each entry and layer, and for each slot."""
    p = int(mp.ceil(mp.log(keys, 2)))
    t0 = 102 * (p + 2) + 19 * (p + v + 2)
    t1 = (p + 2) * t0 + 130 * (v + 2) + 2 * p
    return t1, 2 * t1 + mp.mpf(p * (p + 3)) * t0 / 2 + 212 * p + 8 * v


def circuit(q, d, form, cells, price, b, v, on=1):
    """The hop of part 5 where each of the d layers makes two passes over the three tables, one that reads and one that clears:
    the bound at the best M, and the gates there."""
    low = max(3 * (q + cells), next(two(e) for e in range(20, 300) if miss(form, cells, two(e)) <= 0.5))
    work = lambda x: q * two(21) + x * two(b) + on * 6 * (table(x, v)[0] * x * d + table(x, v)[1] * q)
    return min(((rt(work(x) / two(price)) + 2 * tab(q, min(q, d), cells, x)) ** 2 / (1 - miss(form, cells, x)), work(x)) for x in (low * two(j / 4) for j in range(140)))


if __name__ == "__main__":
    ok = []
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    (a, k, most), roots = share(2**20, 3), (mp.pi * rt(3) + rt(mp.mpf(1) / 2), mp.pi * rt(3) / 2 + rt(mp.mpf(1) / 2))
    check(a < 1.004 and k < 0.688 and most < 0.83 and mp.e**5 / 8 < 18.6 and rt(1.01) * roots[0] < 6.2 and rt(1.01) * roots[1] < 3.5 and share(2**20, 2.5)[0] > 2,
          "1. M^3 A at s = 2^20 and M = 3 s: %.4f, theta^2 %.4f c / s, theta at most %.4f; the factors on both roots %.3f and %.3f; control, at M = 2.5 s the bound fails" % (a, k, most, rt(1.01) * roots[0], rt(1.01) * roots[1]))
    need = [next(e for e in range(130, 500) if 2 * lg(tab(two(128), two(64), two(64), two(e), w)) < -41) for w in (1, 2)]
    check(need[1] > 180, "   control: the same form asks for M = 2^%d with one table and 2^%d with two, for 2^-41 at Q = 2^128, D = 2^64" % tuple(need))
    width = lambda r, lanes: next(float(v) for w, v, _, _ in lpr.figures("", dict(r, lanes=lanes)) if "sigma_0" in w) - 1e-4
    forms = levers.CLASSES + [levers.WIDE] + list(levers.engine.ROWS.values())
    cases = [(r["slots"], width(r, lanes)) for r in forms for lanes in (5, 6)]
    run = lambda sigma: max(lg(slots * three(sigma, w)) for slots, w in cases)
    check(len(forms) == 10 and min(w for _, w in cases) > 3.87 and max(x for x, _ in cases) <= 2**16, "2. sigma_0 over the seven classes and three forms, at five and six lanes: %.4f to %.4f" % (min(w for _, w in cases), max(w for _, w in cases)))
    check(run(2) < -54 and run(1.95) < -62 and run(2.1) > -35, "   form (a), log2 of the exponent for a run, at the worst class: width 2 %.2f, 1.95 %.2f; control, 2.1 %.2f" % (run(2), run(1.95), run(2.1)))
    check(all(real(1.7, w) < printed(3.2, w) for _, w in cases) and not all(real(1.75, w) < printed(3.2, w) for _, w in cases), "   form (b): at the width 1.7 each bracket lies under that of Lemma 9; control, not at 1.75")
    t, v = mp.mpf(106800) ** 2, mp.mpf(185000) ** 2
    check(v - 3 * t > 6e6 and t * (v - 3 * t) / v > 2e6 and 3 * mp.mpf(106810) ** 2 > v and 2 * 92500 == 185000 and real(92500, rt(v + mp.mpf('9.01'))) < mp.log(1 + sm(9)), "   own secrets: in form (a) the soft part keeps a variance over %.2e and each dual form is over %.2e; control, 106,810 leaves none; form (b) takes 92,500" % (v - 3 * t, t * (v - 3 * t) / v))
    print("3. log2 Q, D | log2 M | x_tab^2 at n = 2^64; 2^80; 2^104 | bits that loading adds at 2^21 gates a call, engine key and own secret: form (a); form (b)")
    for lq, d, e in ((128, 32, 130), (128, 64, 130), (128, 96, 130), (128, 128, 130), (128, 128, 144)):
        check(two(e) >= 3 * (two(lq) + two(104)), "%d, %d | %d | %.1f; %.1f; %.1f | %.1f, %.1f; %.1f, %.1f" % (lq, d, e, *[above(2 * lg(tab(two(lq), two(d), two(n), two(e)))) for n in (64, 80, 104)], *[above(lg(1 + two(e + b - lq - 21))) for f in "ab" for b in BITS[f][:2]]))
    print("   at D = 2^64 the figure moves by under 0.1 up to n = 2^%d" % max(n for n in range(64, 120) if 2 * lg(tab(two(128), two(64), two(n), two(130)) / tab(two(128), two(64), two(64), two(130))) < 0.1))
    least = lambda form, cells: next(e for e in range(20, 300) if miss(form, two(cells), two(e)) <= 0.04)
    for cells in (8, 16):
        print("   least log2 M for eps_M <= 0.04 with 2^%d cells a run, at 2^32, 2^46 and 2^64 runs: form (a) %s, form (b) %s" % (cells, *[[least(f, cells + r) for r in (32, 46, 64)] for f in "ab"]))
    print("   bits of the factor on noise in form (a): width 2 at 2^46 and 2^50 runs %.3f and %.2f; width 1.95 at 2^58 and 2^64 runs %.2f and %.1f" % tuple(x / mp.log(2) for x in (two(-8), two(-4), two(-4), two(2))))
    print("   bits of 3 M samples over M, late form, own secret, main form: form (a) 2^%.1f, 2^%.1f, 2^%.1f; form (b) 2^%.1f, 2^%.1f, 2^%.1f" % (*BITS["a"], *BITS["b"]))
    print("4. core-SVP, least of primal and dual, classical; quantum, at 2^180 samples")
    cbd, gauss = {"type": "cbd", "eta": 1}, {"type": "gaussian", "sigma": 3.2}
    def price(degree, rank, lq, secret, sigma):
        r = spec.price(dict(kind="MLWE", n=degree, log2_k=180, l=rank, q={"log2": lq}, secret=secret, error={"type": "gaussian", "sigma": sigma}, problem="decision"))
        return [min(v["bits"] for a, v in r[m].items() if a != "arora-ge") for m in ("classical", "quantum")] + [r["classical"]["arora-ge"]["bits"]]
    rows = (("engine key, late form", 256, 32, 132, cbd, (3.2, 2.0, 1.7)), ("engine key, main form", 1024, 10, 160, cbd, (3.2, 2.0, 1.7)), ("own secret", 256, 39, 175.906, gauss, (185000, 106800, 92500)))
    seen = {name: [price(degree, rank, lq, secret, x) for x in widths] for name, degree, rank, lq, secret, widths in rows}
    for name, *_, widths in rows:
        print("   %s: %s" % (name, "; ".join("width %g: %.1f, %.1f" % (x, p[0], p[1]) for x, p in zip(widths, seen[name]))))
    print("   the formula for the method of Arora and Ge, classical: %s" % "; ".join("%s %s" % (name, ", ".join("%.0f" % p[2] if p[2] < 9999 else "no degree in range" for p in v)) for name, v in seen.items()))
    check(all(abs(seen[x][0][0] - y) < 0.1 for x, y in (("engine key, late form", 191.6), ("engine key, main form", 199.7), ("own secret", 196.5))) and all(p[2] > 204 for v in seen.values() for p in v),
          "control: the instances' own widths give 191.6, 199.7 and 196.5, and no algebraic figure lies under 204")
    print("5. one hop by the linear rule, on the stored price with a quantum sieve less the shift in quantum core-SVP | margin beside a stock key at Q = 2^128, depth 2^40 (191.8) | log2 Q under which the hop lies over the stock line, depth 2^40; 2^64 | plateau")
    for j, (name, stored, each) in enumerate((("engine key, late form", 204.8, 8), ("own secret", 209.6, 16))):
        print("   %s, own errors and no table | %+.1f" % (name, stored - 191.8))
        for form, col, runs in (("a", 1, 32), ("a", 1, 46), ("b", 2, 46), ("b", 2, 64)):
            pr, cells, b = stored - (seen[name][0][1] - seen[name][col][1]), two(each + runs), BITS[form][j]
            cross = [max(x / 2 for x in range(80, 257) if lg(hop(two(x / 2), two(d), form, cells, pr, b)) > x / 2 + 21 - level) + 0.5 for d, level in ((30, 191.8), (54, 189.9))]
            print("   %s, form (%s), 2^%d runs | %+.1f | %.1f; %.1f | %.1f" % (name, form, runs, below(149 - 191.8 - lg(hop(two(128), two(30), form, cells, pr, b))), *cross, above(lg(hop(two(30), two(30), form, cells, pr, b)))))
    rate = [lg(6 * table(two(e), v)[0] / two(b)) for e in (64, 130) for v, f in ((256 * 32 * 132, 0), (256 * 39 * 176, 1)) for b in (BITS["a"][f], BITS["b"][f])]
    check(min(rate) > 11, "6. two passes as a plain circuit take 2^%.1f to 2^%.1f gates for each loaded bit at M = 2^64, and 2^%.1f to 2^%.1f at 2^130" % (min(rate[:4]), max(rate[:4]), min(rate[4:]), max(rate[4:])))
    print("   at Q = 2^128 | log2 of the gates and margin at 2^30 layers (191.8) | log2 of the gates and of the bound at 2^54 layers")
    for j, (name, stored, each, v) in enumerate((("engine key, late form", 204.8, 8, 256 * 32 * 132), ("own secret", 209.6, 16, 256 * 39 * 176))):
        for form, col, runs in (("a", 1, 32), ("b", 2, 64)):
            pr, cells, b = stored - (seen[name][0][1] - seen[name][col][1]), two(each + runs), BITS[form][j]
            (x, w), (y, z) = (circuit(two(128), two(d), form, cells, pr, b, v) for d in (30, 54))
            free = circuit(two(128), two(30), form, cells, pr, b, v, 0)[0] == hop(two(128), two(30), form, cells, pr, b)
            check(y > 1 and free, "   %s, form (%s), 2^%d runs | %.1f, %+.1f | %.1f, %+.1f" % (name, form, runs, above(lg(w)), below(149 - 191.8 - lg(x)), below(lg(z)), below(lg(y))))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
