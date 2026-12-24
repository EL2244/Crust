#!/usr/bin/env python3
"""Figures for proofs/glaze-guess.md: the price of adaptive corruption for Glaze, from above and from below.

Run: python3 glaze_guess.py              (about a minute; needs numpy, scipy)
     python3 glaze_guess.py --controls   moves an input of five checks; each must then fail
"""
import os
import re
import sys
from fractions import Fraction
from itertools import combinations, product
from math import comb, e, erfc, exp, floor, log, log2, pi, sqrt

import numpy as np
from scipy.optimize import linprog

import _glaze_rows as gr

CONTROL, failed = "--controls" in sys.argv, []
ROOT, Q, REACH, BALL, POOLS, POOL = os.path.join(gr.HERE, "..", "..", ".."), gr.Q, 9.5, 19, 128, 32768
P = 240 * Q * 2**13 + 1
GAMMA1, GAMMA2, BETA = 2**19, (gr.Q - 1) // 32, {"65": 196, "87": 120}
SPLIT = 41  # a set with no release has SPLIT pools that do not get ready, or POOLS + 1 - SPLIT ready pools with no pass
tail = lambda x: erfc(x / sqrt(2)) / 2
upper = lambda n, p, a: sum(comb(n, j) * p**j * (1 - p) ** (n - j) for j in range(a, n + 1))


def check(name, ok):
    print("ok  " if ok else "FAIL", name)
    failed.extend([] if ok else [name])


ALPHA = {}
for line in open(os.path.join(ROOT, "proofs", "glaze.md")):
    c = [x.strip() for x in line.split("|")[1:-1]]
    if len(c) == 8 and re.fullmatch(r"\d+ of \d+", c[0]) and re.fullmatch(r"0\.99\d+", c[4]):
        ALPHA[tuple(map(int, c[0].split(" of ")))] = float(c[1]), float(c[2] or 0)
CENTRED, key = {}, None
for line in open(os.path.join(ROOT, "specs", "glaze-centred.md")):
    c = [x.strip() for x in line.split("|")[1:-1]]
    if len(c) == 12 and c[0].isdigit() and int(c[0]) < 100:
        key = re.findall(r"[\d.]+", c[1]) or key
        t, n = map(int, c[2].split(" of "))
        s, d1, d2, d0, b, level, chain = (int(x.replace(",", "")) for x in c[3:10])
        CENTRED[int(c[0])] = gr.Row(gr.F65 if key[0] == "65" else gr.F87, tuple(round(1000 * float(x)) for x in key[1:]), t, n, s, d1, max(d2, d0), b, level, chain, 11)
BLOCKS = []
for name, width, place_kb in (("glaze.md", 7, 6), ("glaze.md", 9, 8), ("glaze-centred.md", 12, 10)):
    for line in open(os.path.join(ROOT, "specs", name)):
        c = [x.strip() for x in line.split("|")[1:-1]]
        if len(c) == width and any(re.fullmatch(r"\d+ of \d+", x) for x in c) and c[place_kb].isdigit():
            BLOCKS.append(int(c[place_kb]))
assert len(ALPHA) == 9 and len(CENTRED) == 28 and len(BLOCKS) >= 59


def widths(r, generated=False):
    """The deviations of the whole key on its two parts, raised by 1e-4 for variances that are rounded to 2^-16."""
    a, a0 = ALPHA.get((r.t, r.n), (1, 0))
    v = (a0 * (r.n / r.m if generated else 1)) or comb(r.n, r.t - 1) * a
    return [w / 1000 * sqrt(v) * 1.0001 for w in r.widths]


def place(r, s, b):
    """log2 of the bound of Lemma 2 for one place of all polynomials, over q^k."""
    g = lambda x: sqrt(e) * (1 + b * x * sqrt(2 * pi) / 16)
    return r.fmt.l * log2(g(s[0])) + r.fmt.k * log2(g(s[1])) - r.fmt.k * log2(Q)


def kernel(r, s, b, norm):
    terms = [log2(comb(256, j)) + 8 + (256 - j) * place(r, s, b) for j in range(floor(256 * log(norm) / log(Q)) + 1)]
    return max(terms) + log2(sum(2 ** (x - max(terms)) for x in terms))


def figures(r, generated=False):
    s, left, cell = widths(r, generated), r.signers - r.t + 1, (Q - 1) >> r.bits
    one, two, shift = r.dev1 / sqrt(r.signers), r.dev2 / sqrt(r.signers), [sqrt(r.fmt.tau) * BALL * x for x in s]
    f = {"first": (left + sqrt(left)) * REACH * one + 2 * shift[0], "second": (left + sqrt(left)) * REACH * two + left * cell + 2 * shift[1],
         "u": kernel(r, s, 2 * BALL, 2 * BALL * s[0]), "e": kernel(r, s, BALL, 2.0**18), "pre": 256 * place(r, s, BALL),
         "up": log2(comb(r.n, r.t - 1)), "low": log2(comb(r.n, r.t - 1) / comb(r.signers - 1, r.t - 1)), "width": s}
    f["fits"] = f["first"] <= 2 * (GAMMA1 - BETA[r.fmt.name] - 1) and f["second"] <= 4 * GAMMA2 + 2
    f["signs"] = shift[0] < GAMMA1 - BETA[r.fmt.name] and r.fmt.tau * 4096 + shift[1] <= GAMMA2
    sets, v, lam = comb(r.n, r.signers), r.signers * (r.big_b**2 + 2.0**-28), r.level / 1000
    f["tail"] = (sets * r.signers + comb(r.m, left)) * POOLS * POOL * sum(r.sizes) * 2 * tail(REACH - 1 / two) * 1.001
    f["rate"] = ((0.996 - 1.0041 * exp(-3.5)) * exp(-lam) * (1 - tail((lam - v / 2) / sqrt(v))) - 2.0**-r.chain - r.signers * 2.0**-77) * exp(lam)
    f["empty"] = (1 - exp(-lam) / 89) ** 32000
    f["unready"] = log2(sets * upper(POOLS, 0.1, SPLIT))
    f["slow"] = log2(sets * upper(POOLS, f["empty"], POOLS + 1 - SPLIT) + 2.0**-999)
    pools, draws = sets * POOLS, sets * POOLS * POOL * r.signers
    vectors = comb(r.n, r.t - 1) if r.t < 13 or r.n == r.t else r.n
    f["links"] = log2(pools * ((r.signers + 1) * P**-3.0 + POOL * P**-4.0))
    f["fresh"] = log2(2.0 ** (140 - 257) + draws * (2.0**-165 + 2.0**-169.9) + pools * r.signers * 2.0**-169 + 2.0**-218 + 2.0 ** (70 - 331))
    f["samplers"] = log2(draws * 2.0**-80.7 + sets * comb(r.signers, 2) * r.sizes[0] * 2.0**-105.1 + vectors * 2.0**-73.9)
    f["irregular"] = log2(draws * 2.0**-209)
    groups = [-(-u * POOL // 16384) for u in (2, r.chain - 1, 1, 1, 3)]
    f["ciphertexts"], f["pairs"] = (sum(a * b for a, b in zip(groups, w)) for w in ((6, 2, 2, 4, 6), (9, 2, 3, 7, 6)))
    return f


print("1. Checks")
x = BALL**2 / 256
out = exp(-128 * (x - 1 - log(x)))
check("a polynomial leaves its ball with chance under 2.03e-4: %.3e" % out, out * (1.1 if CONTROL else 1) < 2.03e-4)
sig, rad = (1.5, 2.0, 3.0, 0.7), 3.0
count = sum(sum(a * a / w / w for a, w in zip(p, sig)) <= rad * rad for p in product(range(-9, 10), repeat=4))
bound = exp(2) * np.prod([1 + w * rad / (2 if CONTROL else 1) * sqrt(2 * pi / 4) for w in sig])
check("the count of Lemma 2 in four dimensions: %d points under %.0f" % (count, bound), count <= bound)
zeta = [pow(3, a, 17) for a in range(1, 16, 2)]
sure = all(len({tuple(sum(y * pow(z, a + i, 17) for i, y in enumerate(p)) % 17 for z in roots) for p in product(range(17), repeat=j)}) == 17**j
           for j in (1, 2, 3) for roots in combinations(zeta, j - (CONTROL and j == 3)) for a in range(8))
check("j places in a cyclic run are fixed by j roots, modulo 17 in degree 8", sure)

rng, row = np.random.default_rng(5), gr.table_3()[5]
turn = lambda p: np.array([np.concatenate([-p[256 - i:], p[:256 - i]]) for i in range(256)], dtype=object).T
centre = lambda p: (p + Q // 2) % Q - Q // 2
draw = lambda w, n: [np.array(np.rint(rng.normal(0, w, 256)), dtype=np.int64).astype(object) for _ in range(n)]
A = [[turn(rng.integers(0, Q, 256).astype(object)) for _ in range(5)] for _ in range(6)]
image = lambda y: [sum(A[i][j].dot(y[j]) for j in range(5)) % Q for i in range(6)]
w1, w2 = widths(row)
s1, s2, y1, y2 = draw(w1, 5), draw(w2, 6), draw(row.dev1 / sqrt(11), 5), draw(row.dev2 / sqrt(11), 6)
c = np.zeros(256, dtype=object)
c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
C, t = turn(c), [(a + b) % Q for a, b in zip(image(s1), s2)]
cells = [(a + b) % Q // 8184 for a, b in zip(image(y1), y2)]
v = [a + C.dot(b) for a, b in zip(y1, s1)]
f = [centre(a - C.dot(b) - 8184 * d - 4092) for a, b, d in zip(image(v), t, cells)]
e1 = [centre(a - 8184 * d - 4092) for a, d in zip(image(y1), cells)]
back = np.linalg.inv(C.astype(float))
found = [np.rint(back.dot(p.astype(float))).astype(np.int64) for p in [a - b for a, b in zip(v, y1)] + [a - b * (-1 if CONTROL else 1) for a, b in zip(e1, f)]]
check("two views of one release give the key, at 11 of 15", all((a == b).all() for a, b in zip(found, s1 + s2)))
t0 = [(p + 4095) % 8192 - 4095 for p in t]
point = [centre(a - C.dot(p - z)) for a, p, z in zip(image([C.dot(p) for p in s1]), t, t0)]
check("the nonce zero signs: the verifier's point lies within gamma_2", max(abs(p).max() for p in point) * (9 if CONTROL else 1) <= GAMMA2 and max(abs(C.dot(p)).max() for p in s1) < GAMMA1 - 196)
if CONTROL:
    print(len(failed), "of 5 checks fail")
    sys.exit(len(failed) != 5)

print("\n2. Rows, all sets of the size listed: row | deviations of the key | kernel vector, first and second part | log2 of eps_u, eps_e, eps_pre | bits from above, from below")
worst, served = {}, []
for name, r in [(r.name + ", %d bits" % r.bits, r) for r in gr.table_3() + gr.TABLE_3B + gr.TABLE_3E] + [("centred %d: %s" % (n, r.name), r) for n, r in CENTRED.items()]:
    f = figures(r)
    print("%s | %.1f; %.1f | %d; %d | %.0f; %.0f; %.0f | %.1f; %s" % (name, *f["width"], f["first"], f["second"], f["u"], f["e"], f["pre"], f["up"], "%.1f" % f["low"] if f["fits"] else "past the bound"))
    assert f["fits"] or r.signers > r.t
    if f["fits"]:
        served.append(r)
        for g in [f] + ([figures(r, True)] if r.n > r.t else []):
            assert g["fits"] and g["signs"]
            for k in ("first", "second", "u", "e", "pre", "tail", "empty", "unready", "slow", "links", "fresh", "samplers", "irregular", "ciphertexts", "pairs"):
                worst[k] = max(worst.get(k, -1e9), g[k])
            worst["rate"] = min(worst.get("rate", 1), g["rate"])
print("\n3. Over the %d rows that are served, for dealt and generated keys" % len(served))
print("kernel vector at most %d; %d | eps_u 2^%.0f, eps_e 2^%.0f, eps_pre 2^%.0f" % tuple(worst[k] for k in ("first", "second", "u", "e", "pre")))
print("a key leaves X: %.5f (65), %.5f (87) | a nonce past its test: %.5f | window rate over e^-level: %.3f, and over 85: 1/%.1f" % (11 * out, 15 * out, worst["tail"], worst["rate"], 85 / worst["rate"]))
print("a ready pool with no pass: %.4f | some set with %d pools that do not get ready: 2^%.1f; with %d ready pools and no pass: 2^%.1f" % (worst["empty"], SPLIT, worst["unready"], POOLS + 1 - SPLIT, worst["slow"]))
inside = 1.0003 * (0.0031 + 0.00063 + 2.0**-16 + 2.0**-90) ** (1 - 2.0**-14)
gap, made = (-log2(0.999 - 0.004 * big - 0.001 - 0.01 - none) + log2(1.01) + max(figures(r)["low"] for r in served) / 5975 for big, none in ((1.03, 0), (0.98**-20, 0.02)))
print("the terms under R: %.5f | the factor lies under the count by %.3f bit at most, or %.3f on a generated key" % (inside, gap, made))
least = min(POOL // k * k for k in BLOCKS)
print("a pool has at least %d attempts, and at most %d ciphertexts and %d pairs" % (least, worst["ciphertexts"], worst["pairs"]))
print("false links and sums 2^%.1f | equal strings, short streams, refusals, failed proofs 2^%.1f | programs 2^%.1f and 2^%.1f" % tuple(worst[k] for k in ("links", "fresh", "samplers", "irregular")))
print("attempts 2^%.1f, runs 2^%.1f, copies of the solver 2^%.1f at most" % tuple(max(log2(g(r)) for r in served) for g in
      (lambda r: comb(r.n, r.signers) * POOLS * POOL, lambda r: comb(r.n, r.signers) * POOLS * r.signers, lambda r: comb(r.n, r.t - 1))))
assert worst["u"] < -225 and worst["tail"] < 0.00063 and 85 / worst["rate"] < 89 and worst["empty"] < 0.385
assert worst["unready"] < -16 and worst["slow"] < -16 and inside < 0.0039 and gap < 0.05 and made < 0.08 and 15 * out < 0.0031
assert least > 32000 and worst["ciphertexts"] <= 176 and worst["pairs"] <= 192
assert worst["links"] < -95 and worst["fresh"] < -95 and worst["samplers"] < -34 and worst["irregular"] < -160


def count_below(n, t, listed):
    """The count P of a list of sets of t among n, by a linear program over the weights on sets of t - 1."""
    ks = sorted({a & ~(1 << i) for a in listed for i in range(n) if a >> i & 1})
    rows = {tuple(int(k & o == k and not any(a & k == k and a & o == a for a in listed)) for k in ks) for o in range(1 << n)}
    res = linprog([0] * len(ks) + [1], A_ub=[list(x) + [-1] for x in rows], b_ub=[0] * len(rows), A_eq=[[1] * len(ks) + [0]], b_eq=[1])
    return 1 / res.fun


print("\n4. Lists: T of N, list | count from below | from above")
for t, n in ((5, 7), (7, 10)):
    runs = [sum(1 << ((a + i) % n) for i in range(t)) for a in range(n)]
    for name, listed in (("one set", runs[:1]), ("two neighbouring runs", runs[:2]), ("all cyclic runs", runs), ("all sets", [sum(1 << i for i in x) for x in combinations(range(n), t)])):
        held = 0
        for a in listed:
            held |= a
        print("%d of %d, %s | %.2f | %d" % (t, n, name, count_below(n, t, listed), comb(held.bit_count(), t - 1)))
sys.exit(bool(failed))
