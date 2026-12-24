#!/usr/bin/env python3
"""Layouts, terms and prices of proofs/glaze-tossed-quantum.md: the tossed proof against quantum queries.
Run: python3 glaze_tossed_quantum.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes)

All advantages and all terms that read no query are set to zero in the sums of terms.
Controls: the count returns both specified tossed layouts, the sums of proofs/glaze-joined-quantum.md at both levels and those of
proofs/glaze-lasting-quantum.md on rows, and the narrow prices; a wide layout misses a condition with one position, test, point or combination less.
"""
import importlib
import os
import sys

import mpmath as mp

import _glaze_groups as groups
import _glaze_joined as joined
import glaze_joined_prices as later
import lasting_quantum_prices as wide
import lasting_quantum_terms as lq
from _glaze_narrower import ADDED
from lasting_late_prices import *

sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "methods"))
database = importlib.import_module("_database_costs")
failed = []
N13, PAIRS = 2 ** 13, 131
two, rt, lg, above, below, search, D0, QM = lq.two, lq.rt, lq.lg, lq.above, lq.below, lq.search, lq.D0, lq.QM
total = lambda e: log2(sum(2.0 ** (min(x, 0) + 230) for x in e)) - 230


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def shape(fixed, s, beta, q, eta, m=70, short=-196.4, rho=5, lp=5, digest=48):
    """A tossed block with fixed + m entries. Its size holds a root, which is not sent."""
    size, e, _, x = argument(fixed + m, 400 + m, 27 + m * 26 / 8 + 32, s, beta, q, eta, 13, (8, 0), short, rho, lp)
    d = 3 * s + 2 * lp - 3
    masks = up(d + 1 - lp, s)
    return dict(x, size=size - 4 + (digest - 48) * (nodes(q, N13) + 1), test=e[0], comb=e[1], points=e[2], call=e[3], short=short, s=s, beta=beta, q=q, eta=eta, degree=d, masks=masks,
                last=d + 1 - (masks - 1) * s, tree=beta * (s + lp), entries=fixed + m, lp=lp, hashed=total([e[1], e[2], short, -255, -s * log2(P)]),
                words=lb(N13, q - 1) + 64 * log2((q - 1) / N13), most=sum(2 * min(q, 2 ** (j - 1)) - min(q, 2 ** j) for j in range(1, 14)))


JOINED, MERGE = 747, 743 + 1286
W = dict(m=82, short=-230.1, rho=6, lp=6, digest=64)
old = shape(JOINED, 15, 4, 10, 9), shape(MERGE, 26, 3, 11, 12)
holds = lambda x, level: (x["test"] <= old[0]["test"] and x["call"] <= old[0]["call"] and x["hashed"] <= level and x["masks"] == 4 and x["last"] >= x["lp"]
                          and 2 * up(PAIRS, x["s"]) <= x["rows"] and x["words"] + 5 < -400 and x["s"] >= 15)
pick = lambda fixed: min((x for s in range(15, 40) for b in range(2, 7) for q in range(9, 14) for t in range(8, 16) for x in [shape(fixed, s, b, q, t, **W)] if holds(x, -229.5)), key=lambda x: x["size"])
new = pick(JOINED), pick(MERGE)

print("1. Layouts")
check([round(x["size"]) for x in old] == [16398, 21131] and all(holds(x, -192.6) for x in old), "controls: the specified layouts have %.0f and %.0f B and meet the conditions at level 192" % tuple(x["size"] for x in old))
for name, x in zip(("192, a block", "192, merged", "228, a block", "228, merged"), old + new):
    print("      %s: %d entries in %d rows of %d, row degree %d, Q degree %d, last column of a mask %d; %d columns in %d layers of %d, d_0 %d, %d tree rows; %d tests on %d coefficients, %d positions; "
          "log2: tests %.1f, positions %.1f, shortness %.1f, combinations %.1f, points %.1f, hashed %.2f, closed leaf %.0f, 64 words %.0f; %.0f B in the mean, at most %d nodes"
          % (name, x["entries"], x["rows"], x["s"], x["s"] + x["lp"] - 1, x["degree"], x["last"], x["nu"], x["beta"], x["nc"], x["d0"], x["tree"], x["eta"], x["eta"] * x["tree"], x["q"],
             x["test"], x["call"], x["short"], x["comb"], x["points"], x["hashed"], -x["s"] * log2(P), x["words"], x["size"], x["most"]))
for fixed, x in zip((JOINED, MERGE), new):
    less = [shape(fixed, x["s"], x["beta"], x["q"] - a, x["eta"] - b, **dict(W, rho=6 - c, lp=6 - d)) for a, b, c, d in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))]
    check(holds(x, -229.5) and not any(holds(y, -228) for y in less), "one position, test, combination or point less misses: positions %.1f, tests %.1f, hashed %.1f and %.1f"
          % (less[0]["call"], less[1]["test"], less[2]["hashed"], less[3]["hashed"]))
added = lambda r, x: QA * max(tossed.mass(r, h) * ((r.signers - h) * 2.0 ** x["test"] + 2.0 ** x["call"]) for h in r.honest)
sets = (("joined", joined.ROWS), ("narrower", list(joined.NARROWER) + list(ADDED)), ("groups", groups.ROWS))
worst = {n: [max(added(r, x) for r in rows) for x in old + new] for n, rows in sets}
check(all(max(v[1:]) <= v[0] <= 0.03 for v in worst.values()), "Q_a (Z' - Z) at the worst row, on the four layouts: %s" % "; ".join("%s %s" % (n, " ".join("%.4f" % y for y in v)) for n, v in worst.items()))

print("2. Small constants")
top = 7.07 * 129 ** 0.5
a_low = 63 - 28 - log2(top) - 0.001
side = (8 * (2 ** 28 + 1) * 2 ** 20 / 2 ** a_low + 16) * 2.0 ** -28 + 2 * 2.0 ** -16
mass = 33 + 1 + 127 * log2(side ** 2 / (2 * math.pi) * (1 + 2.0 ** -35))
check(a_low > 28.6 and side < 2 ** -5.5 and 34 - 127 * 13.6 < -1690 and 2.0 ** -11 / (2 * math.pi) * 1.001 < 2 ** -13.6, "the rotation at 13 bits: side 2^%.2f, mass 2^%.0f" % (log2(side), mass))
check((5 ** 0.5 + 2.01 ** 0.5 + 1.01 ** 0.5) ** 2 < 22 and (11 ** 0.5 + 2.01 ** 0.5 + 1.01 ** 0.5) ** 2 < 40, "masses of new names: %.2f and %.2f" % tuple((v ** 0.5 + 2.01 ** 0.5 + 1.01 ** 0.5) ** 2 for v in (5, 11)))
every = list(joined.ROWS) + list(joined.NARROWER) + list(ADDED) + list(groups.ROWS)
marks = max((r.t - 1) * (QA / r.k * (2 ** 14 + 4 * r.k + 6) + 2.0 ** 79) + (4 * r.k + 2) * min(r.signers, r.m) * QA / r.k for r in every) + 2.0 ** 77
rare = 33 * log2(0.03) - math.lgamma(34) / LN2
read = max(64 * (r.t - 1) * (2 ** 14 + 2 ** 15 + 4 * r.k + 6) for r in every)
check(marks <= 2 ** 90 and rare < -289 and read < 2 ** 26, "marks 2^%.1f; over 32 blocks in the rare modes 2^%.1f; 64 rare blocks read 2^%.1f marks" % (log2(marks), rare, log2(read)))

# ---- terms: degree test, shortness, combinations, points, positions
PLAIN = {192: (-203.0, -196.4, -219.5, -198.5, -192.9), 228: lq.JOINED}
KEY = {192: (-219.4, None, -219.5, -198.5, -194.3), 228: (-258.4, None, -263.4, -236.4, -234.5)}
up1 = lambda x: ceil(10 * x - 1e-9) / 10


def errors(form, level):
    x = {("tossed", 192): old[0], ("tossed", 228): new[0], ("merged", 192): old[1], ("merged", 228): new[1]}.get((form, level))
    if form == "plain":
        return PLAIN[level]
    if form == "rows":
        return lq.MERGED
    if form == "merged":
        return None, x["short"], up1(x["comb"]), up1(x["points"]), None
    k = KEY[level]
    return k[0], x["short"], max(k[2], up1(x["comb"])), max(k[3], up1(x["points"])), k[4]


def beside(q, d, n, e, w, delta):
    a = mp.pi * (rt(e) + rt((2 * w + 2) * (q + n) * delta)) * rt(d * q) + 2 * rt(2) * n * rt(3 * (q + n) * delta)
    return (a + rt(3 * n * e + 2 * a * rt(2 * n * e))) ** 2


def terms(q, d, form, level=228, store=False, small_groups=False, t=17, parties=25, n=two(104), runs=two(64), ell=two(90), starts=two(10), err=None, lanes=6, main=False, deals=mp.mpf("1.03")):
    """form: plain or rows (controls), tossed (with a key block), merged. With store, the sessions run on the long-term key at the wide level, late or main."""
    s, u, m, o = q + n, d * q * two(-256), parties - t + 1, {}
    toss, low, more = form in ("tossed", "merged"), level == 192, store or small_groups
    delta, pairs, k, leaf = two(-384) if low else D0, max(1, comb(m, 2)), 31 if store else t - 1, lq.P ** (-15 if toss else -17)
    e = [None if x is None else two(x) for x in (err or errors(form, level))]
    o["col"] = lq.collide(q, d, n, delta)
    o["x32"] = 2 * rt(u) * (27 + 97 * more + rt(pairs) + 2 * low + toss * rt(32 * m))
    o["x64"] = (12 if store else 8) * rt(d * q * n * D0) + rt(s * n * D0) + rt(s * n * leaf) + 2 * rt(d * q * leaf) + 3 * rt(d * s * n * two(-1000 if store else -1600))
    o["sr"] = 2 * mp.pi * rt(6 * k * s * D0) * (2 * k * rt(d * q) + k * n)
    o["new"] = rt(s * two(-256)) + rt((40 if store else 22 if toss else 20) * s * runs * D0) + low * rt((1 + toss) * s * runs * two(-256))
    o["ext"] = 8 * s * rt(ell * delta)
    o["bind"] = (mp.pi * rt(2 * d * q) + 2 * rt(2) * n) ** 2 * (s + ell) * delta
    o["deg"] = beside(q, d, n, e[0], 961, delta) if e[0] else mp.mpf(0)
    o["luck"] = search(q, d, n, e[1]) + search(q, d, n, e[2]) + lq.chain(q, d, n, e[3]) + (lq.chain(q, d, n, e[4]) if e[4] else 0)
    small = n * two(-256) * (200 + pairs + 2 ** 12 * more + 33 * m * toss + 2 * low) + toss * (n * n * delta + search(q, d, n, delta)) + n * n * two(-506) + search(q, d, n, n * D0) + low * search(q, d, n, delta) + o["new"] ** 2 + 2 * s * n * D0
    last = o["bind"] + o["deg"] + o["luck"] + two(0.54 if toss else 0.49) * o["ext"] ** (2 - 2 / mp.mpf(5975))
    if store:
        key, point, seeds = 5 * starts * m * parties * two(-256), 3 * lq.P ** -6, starts * parties ** 2 * two(-255)
        o["store"] = 2 * rt(d * q * point) + 2 * rt(d * q * key) + 170 * rt(u) + rt(s * seeds) + rt(s * key) + rt(s * starts * m * parties * point)
        o["weights"] = lq.families(t, parties, starts) * (search(q, d, n, QM ** -2) + (0 if toss else search(q, d, n, lq.P ** -6))) * (not main)
        lane = toss * (not main) * 2 * rt(s * n * D0)
        o["digits"] = (rt(o["bind"] + o["weights"] + toss * (not main) * (2 * s * n * D0 + n * n * two(-511))) + o["ext"] + lane) ** 2
        o["coin"] = search(q, d, n, (2 / (lq.P - 1)) ** lanes) * (not main)
        inner = mp.mpf("1.001") * (rt(n * (key + point) + n * two(-244) + s * (seeds + starts * m * parties * point) + lq.collide(q, d, n, D0) + o["digits"] + two(1.55 if main else 0.25) * (rt(last + o["coin"]) + o["ext"]) ** 2) + o["store"]) ** 2
    else:
        inner = (rt(last) + o["ext"]) ** 2
    o["all"] = o["col"] + (rt(small + deals * inner) + o["x32"] + o["x64"] + o["sr"] + o["new"]) ** 2
    return o


def void(d, *a, **k):
    lo, hi = d, 256.0 - d
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if terms(two(mid), two(d), *a, **k)["all"] < 1 else (lo, mid)
    return lo


at = lambda q, d, *a, **k: above(lg(terms(two(q), two(d), *a, **k)["all"]))
print("3. Terms at 17 of 25, n = 2^104 (squares of the terms beside a root)")
c = [at(128, d, "plain") for d in (32, 64, 96)], [at(96, d, "plain", 192) for d in (32, 64)], [below(void(d, "plain", 192)) for d in (32, 64)], [at(128, d, "rows", store=True) for d in (32, 64, 96)], at(128, 64, "rows", store=True, main=True)
check(c == ([-67.5, -35.5, -3.5], [-62.5, -30.7], [142.8, 126.7], [-66.8, -34.8, -2.8], -33.7), "controls: the joined form at 228 %s, at 192 %s and void from %s; rows on the long-term key %s, in the main form %s" % c)
ROOTS = ("x32", "x64", "sr", "new", "ext", "store")
for name, q, depths, a, k in (("session keys, 228", 128, (32, 64, 96), ("tossed",), {}), ("session keys, groups, 228", 128, (64,), ("tossed",), dict(small_groups=True)), ("session keys, 192", 96, (32, 64), ("tossed", 192), {}),
                              ("long-term key, merged, wide", 128, (32, 64, 96), ("merged",), dict(store=True)), ("long-term key, key blocks, wide", 128, (64,), ("tossed",), dict(store=True))):
    for d in depths:
        o = terms(two(q), two(d), *a, **k)
        print("      %s, Q = 2^%d, D = 2^%d: " % (name, q, d) + ", ".join("%s %.1f" % (w, lg(v ** 2 if w in ROOTS else v)) for w, v in o.items() if v) + "; all %.1f, void from 2^%.1f" % (at(q, d, *a, **k), below(void(d, *a, **k))))
for d in (32, 64):
    o = terms(two(96), two(d), "merged", 192)
    print("      the merged block at level 192 alone, Q = 2^96, D = 2^%d: luck %.1f, binding %.1f, extraction %.1f" % (d, lg(o["luck"]), lg(o["bind"]), lg(o["ext"] ** 2)))
span = [lg(terms(two(128), two(64), "merged", store=True, t=t, parties=p)["all"]) for p in range(2, 33) for t in range(2, p + 1)]
print("      the long-term key over all 2 <= T <= N <= 32 at D = 2^64: %.2f to %.2f; after one set-up %.1f; at n = 2^112 %.1f" % (min(span), max(span), at(128, 64, "merged", store=True, starts=1), at(128, 64, "merged", store=True, n=two(112))))
both = [max(lg(terms(two(128), two(64), f, store=True, main=True, t=t, parties=p)["all"]) for p in range(2, 33) for t in range(2, p + 1)) for f in ("merged", "tossed")]
check(max(both) < -33, "the main form at D = 2^64: merged %.1f, key blocks %.1f; over all sizes at most %.2f and %.2f" % (at(128, 64, "merged", store=True, main=True), at(128, 64, "tossed", store=True, main=True), *both))
part = lambda x, merged: ceil(x["parts"]["sent"] - 16.5 * merged + x["parts"]["polynomial"] + x["parts"]["points"] + 4)
firsts = [part(x, j % 2) for j, x in enumerate(old + new)]
entry = [8 * (f + 72 + 2 * g + 64) for f, g in zip(firsts, (48, 48, 64, 64))]
check(firsts[:2] == [7358, 8772], "first parts %s B (controls: the two specified ones); entries under the label first %s bits; C at 2^30 layers %s"
      % (firsts, entry, " ".join("%.2f" % (ceil(100 * (database.rate(30, b - 512, 512) + 1.7)) / 100) for b in entry)))
e = errors("merged", 228)
narrow = [("70 rows", dict(err=(None, -196.4, e[2], e[3], None))), ("five combinations", dict(err=(None, e[1], -219.5, e[3], None))), ("five points", dict(err=(None, e[1], e[2], -195.6, None))), ("five lanes of a coin", dict(lanes=5))]
check(max(span) < -33 and all(at(128, 64, "merged", store=True, **k) > -33 for _, k in narrow), "each narrow constant alone passes 2^-33 at D = 2^64: " + "; ".join("%s %.1f" % (w, at(128, 64, "merged", store=True, **k)) for w, k in narrow))
print("      terms with no query: three tossed lanes at phi = 7.2 over 2^64 runs of 2 and of 64 groups 2^%.1f, 2^%.1f; equal beta 2^%.0f; a freed release with a low total 2^%.1f"
      % (*[above(64 + log2(7.2 * g) - 3 * log2(P)) for g in (2, 64)], above(70 + 5 - 3 * 132 + 0.01), above(log2(QA * (24 * 2.0 ** old[0]["test"] + 2.0 ** old[0]["call"])) - 90)))

print("4. A first signature on the long-term key, kB sent; received (rounds): row | tossed at 192 | tossed at 228 | plain at 228")
size = new[1]["size"]


def first(no):
    x, (_, p, f, blocks, calls) = wide.by_base(no, True, "late", True, size), signing(no, True, True)
    return (x[0][0] - 32 * calls, x[0][1] - 32 * calls * by[no].signers), *x[1:]


check(wide.cell(wide.by_base(142, False, "late", True)).startswith("217; 503") and wide.cell(wide.priced(142, True, samples=False)).startswith("248; 868"), "controls: 217; 503 and 248; 868 on row 142")
for no in (141, 142, 143, 145, 147, 221, 203, 211):
    x = first(no)
    print("      %d | %s | %s | %s | %d blocks, %d groups, %d slots" % (no, wide.cell(wide.by_base(no, False, "late", True)), wide.cell(x), wide.cell(wide.priced(no, True, samples=False)), *x[1:4]))

print("5. A later signature on session keys, kB sent; received: row | tossed at 192 | tossed at 228 | plain at 228")


def at228(r, x, toss):
    """The count of glaze_joined_prices.py with digests of 64 bytes, seeds of pads of 64 bytes and the key block at level 228."""
    y = tossed.tossed_price(r, dict(TOSSED, size=x)) if toss else later.price(r, k=r.k, proof=x)
    s, blocks, calls, depth = r.signers, y["attempts"] / r.k, 1 / y["passes"], max(1, ceil(log2(r.k)))
    key, node = y["attempts"] * (36684 - KEY_PROOF + 16 + 32 * (1 + toss)) / y["size"], 16 * (1 + toss)
    return (y["sent"] + (key + blocks * (32 + node) + calls * (16 * depth + 32 * toss)) / 1e3,
            y["got"] + (key * s + blocks * node * s + calls * ((r.t - 1) * 16 * depth + 32 * s + 32 * toss * s)) / 1e3)


check(["%.0f; %.0f" % at228(by[no], 34487, False) for no in (203, 221, 211)] == ["160; 618", "94; 583", "91; 234"], "controls: the plain form at 228 gives 160; 618, 94; 583 and 91; 234 on rows 203, 221 and 211")
for no in (141, 142, 147, 221, 203, 211):
    print("      %d | %s | %.0f; %.0f | %.0f; %.0f" % (no, later.show(tossed.tossed_price(by[no], TOSSED)), *at228(by[no], new[0]["size"], True), *at228(by[no], 34487, False)))
sys.exit(1 if failed else 0)
