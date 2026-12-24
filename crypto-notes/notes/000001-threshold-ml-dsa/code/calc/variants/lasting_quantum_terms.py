#!/usr/bin/env python3
"""The terms in quantum queries of proofs/glaze-lasting-quantum.md.
Run: python3 lasting_quantum_terms.py   (from code/calc/variants; needs mpmath; seconds)

All advantages and all terms that read no query are set to zero. The errors per hash call are those that lasting_quantum_prices.py computes.
The rows for hashed projections in part 7 are rough: they scale the rows of the classes by 230 / 193.5, and fit no constant.
Controls: the count returns the sums of proofs/glaze-joined-quantum.md, and each narrow constant takes the sum over the search among challenges.
"""
import sys
from math import ceil, comb, floor

import mpmath as mp

mp.mp.prec = 200
two, rt = (lambda e: mp.mpf(2) ** e), mp.sqrt
lg = lambda x: float(mp.log(x, 2))
above, below = (lambda x: ceil(10 * x - 1e-6) / 10), (lambda x: floor(10 * x + 1e-6) / 10)
P, QM, D0 = mp.mpf(240 * 8380417 * 8192 + 1), mp.mpf(2**132 - 10239), two(-512)
search = lambda q, d, n, e: (rt(n * e) + 2 * rt(d * q * e)) ** 2
collide = lambda q, d, n, e: 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * (q + n) * e


def chain(q, d, n, e):
    a = 2 * (rt(e) + rt(4 * (q + n) * D0)) * rt(d * q) + n * rt(2 * (q + n) * D0)
    return (a + rt(n * e + 2 * a * rt(n * e))) ** 2


def beside(q, d, n, e, w):
    a = mp.pi * (rt(e) + rt((2 * w + 2) * (q + n) * D0)) * rt(d * q) + 2 * rt(2) * n * rt(3 * (q + n) * D0)
    return (a + rt(3 * n * e + 2 * a * rt(2 * n * e))) ** 2


# log2 of the errors of an argument: degree test, shortness, combinations, points, positions
JOINED, MERGED = (-234.4, -230.1, -263.4, -236.4, -232.0), (-234.4, -230.1, -263.4, -233.3, -232.0)
families = lambda t, parties, starts: (parties - t + 1) * (1 + starts * ((1 + two(-11)) ** (31 * (t - 1)) - 1))


def terms(q, d, form, t=17, parties=25, n=two(104), runs=two(64), ell=two(90), starts=two(10), lanes=6, base=256, wide_d=6, short=-232.4, field=6, column=6, deals=mp.mpf("1.03")):
    """form: joined (the control), rows (LP, plain proof, late form), main, samples, levers."""
    s, u, m, o = q + n, d * q * two(-256), parties - t + 1, {}
    old, pairs, k = form == "joined", max(1, comb(m, 2)), t - 1 if form == "joined" else 31
    o["col"] = collide(q, d, n, D0) + (collide(q, d, n, QM**-3) if form == "levers" else 0)
    o["x32"] = 2 * rt(u) * (27 + rt(pairs) + (0 if old else 97))
    o["x64"] = (8 if old else 12) * rt(d * q * n * D0) + rt(s * n * D0) + rt(s * n * P**-17) + 2 * rt(d * q * P**-17) + 3 * rt(d * s * n * two(-1600 if old else -1000))
    o["sr"] = 2 * mp.pi * rt(6 * k * s * D0) * (2 * k * rt(d * q) + k * n)
    o["new"] = rt(s * two(-256)) + rt((20 if old else 40) * s * runs * D0)
    o["ext"] = 8 * s * rt(ell * D0)
    o["bind"] = (mp.pi * rt(2 * d * q) + 2 * rt(2) * n) ** 2 * (s + ell) * D0
    e = [two(x) for x in (JOINED if old else MERGED)]
    hashed = form in ("joined", "rows", "main")
    o["deg"] = beside(q, d, n, e[0], 961) if hashed else mp.mpf(0)
    o["luck"] = search(q, d, n, e[1]) + search(q, d, n, e[2]) + chain(q, d, n, e[3]) + chain(q, d, n, e[4]) if hashed else mp.mpf(0)
    small = n * two(-256) * (200 + pairs + (0 if old else 2**12)) + n * n * two(-506) + search(q, d, n, n * D0) + o["new"] ** 2 + 2 * s * n * D0
    last = o["bind"] + o["deg"] + o["luck"] + two(0.49) * o["ext"] ** (2 - 2 / mp.mpf(5975))
    if old:
        inner = (rt(last) + o["ext"]) ** 2
    else:
        key, point, seeds = 5 * starts * m * parties * two(-base), 3 * P**-wide_d, starts * parties**2 * two(-255)
        o["store"] = 2 * rt(d * q * point) + 2 * rt(d * q * key) + 170 * rt(u) + rt(s * seeds) + rt(s * key) + rt(s * starts * m * parties * point)
        if form == "main":
            o["weights"] = mp.mpf(0)
        elif form == "rows":
            o["weights"] = families(t, parties, starts) * (search(q, d, n, P**-lanes) + search(q, d, n, QM**-2))
        else:
            o["weights"] = (search(q, d, n, m * P**-lanes) + search(q, d, n, two(short)) + search(q, d, n, P**-field) + search(q, d, n, two(19.4) * P**-column)
                            + (search(q, d, n, m * QM**-3) if form == "levers" else 0))
        o["digits"] = (rt(o["bind"] + o["weights"]) + o["ext"]) ** 2
        o["coin"] = search(q, d, n, (2 / (P - 1)) ** lanes) * (form != "main")
        eta = two(1.55 if form == "main" else 0.25)
        inner = mp.mpf("1.001") * (rt(n * (key + point) + n * two(-244) + s * (seeds + starts * m * parties * point) + collide(q, d, n, D0) + o["digits"] + eta * (rt(last + o["coin"]) + o["ext"]) ** 2) + o["store"]) ** 2
    o["all"] = o["col"] + (rt(small + deals * inner) + o["x32"] + o["x64"] + o["sr"] + o["new"]) ** 2
    return o


def void(d, form, **k):
    lo, hi = d, 256.0 - d
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if terms(two(mid), two(d), form, **k)["all"] < 1 else (lo, mid)
    return lo


if __name__ == "__main__":
    at = lambda form, d=64, **k: above(lg(terms(two(128), two(d), form, **k)["all"]))
    ok = [at("joined", d) for d in (32, 64, 96)] == [-67.5, -35.5, -3.5] and below(void(64, "joined")) == 163.5
    print("control: the joined form at level 228 gives %s and is void from 2^%.1f (printed -67.5, -35.5, -3.5 and 163.5)" % ([at("joined", d) for d in (32, 64, 96)], below(void(64, "joined"))))
    print("1. The weight of the families of columns: 17 of 25 after one set-up 2^%.1f, at the cap 2^%.1f; the worst T at N = 32 2^%.1f"
          % (above(lg(families(17, 25, 1))), above(lg(families(17, 25, 1024))), above(max(lg(families(t, 32, 1024)) for t in range(2, 33)))))
    print("2. log2 of each term at Q = 2^128, n = 2^104, 17 of 25 and the cap on set-ups (squares of the terms beside a root)")
    roots = ("x32", "x64", "sr", "new", "ext", "store")
    for form in ("rows", "main", "samples", "levers"):
        for d in (32, 64, 96):
            o = terms(two(128), two(d), form)
            print("   %s, D = 2^%d: " % (form, d) + ", ".join("%s %.1f" % (k, lg(v**2 if k in roots else v)) for k, v in o.items() if v) + "; all %.1f, void from 2^%.1f" % (at(form, d), below(void(d, form))))
    print("3. All terms at D = 2^64 after one set-up: %s; at n = 2^112: %s" % ([at(f, starts=1) for f in ("rows", "samples", "levers")], [at(f, n=two(112)) for f in ("rows", "samples", "levers")]))
    print("   by size: %s" % {"%d of %d" % x: [at(f, t=x[0], parties=x[1]) for f in ("rows", "samples")] for x in ((7, 10), (13, 19), (17, 25), (17, 32), (2, 32), (32, 32))})
    span = {f: [lg(terms(two(128), two(64), f, t=t, parties=p)["all"]) for p in range(2, 33) for t in range(2, p + 1)] for f in ("rows", "samples")}
    print("   over all 2 <= T <= N <= 32: %s" % {f: "%.2f to %.2f, at 17 of 25 %.2f" % (min(v), max(v), lg(terms(two(128), two(64), f)["all"])) for f, v in span.items()})
    print("   the early test at 2^64 runs, which reads no query: rows 2^%.1f, samples 2^%.1f, classes A to C 2^%.1f" % (above(64 - 131.2 + lg(7.2)), 64 - 131.2, 64 - 128.4))
    narrow = [("rows", "five lanes", dict(lanes=5)), ("rows", "D in five residues", dict(wide_d=5)), ("rows", "216 base transfers", dict(base=216)), ("rows", "240 base transfers", dict(base=240)),
              ("samples", "five lanes", dict(lanes=5)), ("samples", "59 rows", dict(short=-195.9)), ("samples", "a field of degree 5", dict(field=5)), ("samples", "five lanes in the column test", dict(column=5))]
    print("4. Controls at D = 2^64, each over the -33 of a search among challenges: " + "; ".join("%s, %s: %s" % (f, w, "void" if at(f, **k) >= 0 else at(f, **k)) for f, w, k in narrow))
    ok = ok and all(at(f, **k) > -33 for f, _, k in narrow) and all(at(f) < -33 for f in ("rows", "main", "samples", "levers"))
    print("   248 base transfers: %s and %s; 69 rows on samples: %s" % (at("rows", base=248), at("samples", base=248), at("samples", short=-229.1)))
    print("5. Samples that a hop reads, as ring elements: 2^%d on the engine key (2^%d with the larger cap on slots), against 2^180" % (64 + 6, 64 + 8))
    amp = 64 * (1500**0.5) * 256 * 3.2**2
    print("6. Vectors as short sums of 1,500 fixed ones, at width 8 and 2^78 coefficients: a noise of width 2^%.0f in place of 11" % (0.5 * (39 + lg(amp))))
    hashed = (70, 85, 99)  # the rows of classes A' to C' at 2^-193.5 a call (proofs/glaze-lasting-levers.md, Table 2)
    print("7. A hash on sums with no collision among all digit vectors but for 2^-240: %d bytes on rows, %d on samples; hashed projections at 2^-230, scaled from the rows of classes A' to C', with no constant fitted: %s rows in place of %s"
          % (ceil((2 * 341 + 240) / 8), ceil((2 * 220 + 240) / 8), ", ".join("%d" % ceil(230 * m / 193.5) for m in hashed), ", ".join(map(str, hashed))))
    sys.exit(0 if ok else 1)
