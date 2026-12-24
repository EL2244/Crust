#!/usr/bin/env python3
"""The constants of proofs/glaze-lean.md: the two tests (Table 1), the cuts and the honest failure (Lemma J3), the layouts
(Table 3), and the comb of 64 points with its budgets (Lemma J5).
Run: python3 glaze_lean.py   (from code/calc/variants; needs mpmath, numpy, scipy; a few minutes)

The comb is read from the proof itself. The bound on the slack and the budget Q_a (Z - 1) come from the programs of the
proofs that this one changes. Each part has a control that returns a printed figure of those proofs or breaks a bound.
"""
import contextlib
import io
import math
import os
import re

import numpy as np
from mpmath import betainc, binomial, exp, expjpi, floor, log, mp, mpf, pi
from scipy.stats import chi2, norm

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, upto):
    src = open(os.path.join(HERE, name)).read()
    env = {"__name__": name, "__file__": os.path.join(HERE, name)}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(src[:src.index(upto)], env)
    return env


fail = load("vole_relation.py", 'print("3. An honest')["fail"]
gz = load("glaze_z.py", "c_sup, gap, rho = comb_constants()")
nodes = load("glaze_proof_size.py", "def size(")["nodes"]
mp.dps = 60
P, R, LN2 = 240 * 8380417 * 2 ** 13 + 1, 4101, math.log(2)
U, TOP_RADIUS, OP = LN2 / (3 * 2 ** 37), 24163, 1.016 * 2 ** 14
half = lambda x: (x - 1) // 2


def row_error(s, g, dmax):
    """The two values of Lemma J1 for one row, at the best t. The second is taken on pieces of the range of X."""
    b2, best = (1.05 * g * s * R) ** 2, (9.0, 0.0, 0.0)
    w = math.sqrt(b2) * np.exp(np.linspace(-0.5, 8, 1500))
    e, c = np.exp(b2 / (2 * w * w)), w * math.sqrt(2 * math.pi) / P
    for t in np.arange(2.5, 9, 0.05):
        q = 1 - dmax * t / (math.pi * s)
        if q <= 0.05:
            break
        tau = (math.exp(-t * t / 2) + 771 * math.exp(-math.pi ** 2 * s * s / 2)) * (1 + c)
        first = (e * (1 / (dmax + 1) + c + tau)).min()
        x = np.exp(np.linspace(math.log(P) / 2, math.log(t * P / (math.pi * s)), 61))
        second = max((e * (c + w / (s * x0) + (x1 / P + 1 / (s * math.sqrt(2 * math.pi))) / q + tau)).min() for x0, x1 in zip(x[:-1], x[1:]))
        best = min(best, (max(first, second), first, second))
    return best


def table_rest(s):
    """What the masses of D_s lack of 2^32 when each is rounded down."""
    z = sum(exp(-mpf(x) ** 2 / (2 * s * s)) for x in range(-40 * s, 40 * s + 1))
    return 2 ** 32 - sum(int(floor(exp(-mpf(x) ** 2 / (2 * s * s)) / z * 2 ** 32)) for x in range(-12 * s, 12 * s + 1))


def clip(m, g, big, sign):
    if sign:
        x = 2 * g * g * math.log(big)
        return -(x - m - m * math.log(x / m)) / 2 / LN2
    lam = np.linspace(0.5, g - 0.6, 8000)
    lam = lam[lam * lam + lam < g * g]
    return float((lam * np.log(lam) - (1 + lam) * np.log(1 + lam) - lam * math.log(big) - m / 2 * np.log(1 - (lam * lam + lam) / g ** 2)).min() / LN2)


print("1. The tests: log2 of the error per hash call and of the clip, with the factor of the table")
REST, PER_TEST = {s: table_rest(s) for s in (32, 256)}, {}
print("   the table lacks %d and %d of 2^32, under 6.3 s" % (REST[32], REST[256]))
for name, m, s, g, big, dmax, sign in (("hash-based", 101, 32, 60, 8, 3, 0), ("signed", 44, 256, 14, 2, 32, 1), ("228 bits", 116, 32, 60, 9, 3, 0),
                                       ("pairwise with no sign", 61, 256, 45, 10.5, 32, 0), ("control, 43 rows", 43, 256, 14, 2, 32, 1),
                                       ("control, 116 rows at M = 8", 116, 32, 60, 8, 3, 0)):
    top, first, second = row_error(s, g, dmax)
    factor = -257 * m * math.log2(1 - REST[s] / 2 ** 32)
    p, sigma, cl = chi2.cdf(1.05 ** 2 * m, m) - 2 * m * norm.sf(4), g * s * R, clip(m, g, big, sign) + factor
    PER_TEST[name] = (cl + math.log2(2 * big / p / (big - p)), 2 * big / p, m)
    print("   %s (%d; %d; %d; %g), d_max %d: error %.2f, bits per row %.3f and %.3f; clip %.2f; trials %.2f; entry of z %d bits; min-entropy of y %.0f; the cap of 2^12 fails at %.0f"
          % (name, m, s, g, big, dmax, m * math.log2(top) + factor, -math.log2(first), -math.log2(second), cl, big / p,
             math.ceil(math.log2(4 * sigma + 1)) + 1, m * math.log2(sigma * math.sqrt(2 * math.pi)), 4096 * math.log2(1 - p / big)))
print("   Lambda_z in nats over 2^72 attempts: T, h_max, K_b | hash-based | log2 pairwise | programs at 2^-92 and 2^-88, hash-based and pairwise")
for t, h, kb in ((5, 3, 8), (7, 4, 18), (13, 7, 12), (17, 9, 25), (17, 9, 9), (17, 9, 388), (17, 9, 1)):
    q, (a, ta, ma), (b, tb, mb) = 2.0 ** 72 * h / kb, PER_TEST["hash-based"], PER_TEST["signed"]
    print("   %d, %d, %d | %.5f | %.1f | %.4f, %.4f" % (t, h, kb, q * 2 ** a, math.log2(q * (t - 1)) + b, q * ta * (ma * 2.0 ** -92 + 2.0 ** -88),
                                                      q * (t - 1) * tb * (mb * 2.0 ** -92 + 2.0 ** -88)))

print("2. The cuts, as shares of P")
D1, D2, N1 = 2 ** 21, 32 * 11 ** 5, 1130059
m_one, m_two = lambda b4: -(-3981 * b4 // 100000), lambda b4: -(-7967 * b4 // 100000)
scale = lambda d, m0: 6 * d / (m0 * LN2)
print("   largest b for B from 0.03 to 0.16: %d and %d" % tuple(max(math.floor(scale(d, m(b4)) * b4 / 1e4) for b4 in range(300, 1601)) for d, m in ((D1, m_one), (D2, m_two))))
one = lambda d, rng: d * (rng + OP * 45600 * R) / P
print("   one cut: top weight %d; d = 3 gives %.4f; controls, d = 4 gives %.2f and 22 plain bits %.2f" % (2 * N1 - (D1 - 1), one(3, D1 * N1 + D1 // 2), one(4, D1 * N1 + D1 // 2), one(3, 2 ** 42 + D1 // 2)))
r1, r2, br = 11 ** 5 * half(11 ** 6) + half(11 ** 5), D2 * half(3 * 11 ** 4) + half(3 * 11 ** 6), 56000 * R
print("   two cuts: norm of the first matrix %.1f; d = 32 gives %.3f and %.3f; control, d = 33 gives %.3f; the event fails at 2^%.1f"
      % ((OP + 1700) / 32, 32 * (r1 + 574 * br) / P, 32 * (r2 + 1700 * br) / P, 33 * (r2 + 1700 * br) / P, 514 * math.log2(9) + 1 - 2 * 850 ** 2 / 1024 / LN2))
print("   the norm of a: %.4f; rows on the pad: %.4f and %.4f" % ((32 * R) ** 2 / P, (256 * (29524 + 60 * 364) ** 2 + 2 ** 32 + 2 ** 17 + 45600 ** 2) / P,
                                                               (256 * (14640 + 60 * 544) ** 2 + 11 ** 10 + 11 ** 5 + 56000 ** 2) / P))
S_ONE, S_TWO = 2 ** 31, half(11 ** 9) + 974374068
rem_one, rem_two = m_one(1600) * TOP_RADIUS * U / 2, m_two(1600) * TOP_RADIUS * U * (32 * half(11 ** 5) + half(3 * 11 ** 6)) / D2
print("   slack %.6f and %.6f nat, remainders %.1e and %.1e, margins %.6f and %.6f against 0.0038; control, ten plain digits hold %.4f"
      % (S_ONE * U, S_TWO * U, rem_one, rem_two, S_ONE * U + rem_one + 8e-5, S_TWO * U + rem_two + 8e-5, half(11 ** 10) * U))
lean_at = (((D1 * N1 + D1 // 2) / (45600 * R) - 7.743 - 2 ** 14 * 2 ** -16.2) / 2 ** 14 * R - math.sqrt(257) / 2) / 4096
print("   honest ranges: one cut needs a coordinate of %.4f, chance 2^%.2f at 0.7719, rounding 2^%.2f; two cuts hold %.0f and %.0f b r, coins 2^%.0f"
      % (lean_at, float(log(betainc(mpf(1) / 2, 128, mpf("0.7719") ** 2, 1, regularized=True), 2)), 1 - 2 * 7.743 ** 2 / LN2, r1 / br, r2 / br, 1 - 2 * 492 ** 2 / 1024 / LN2))
print("   the slack fails, log2: B | Glaze's scale (its proof prints -165.8 at 0.157) | one cut | two cuts | control, one cut with 31 bits")
for b4 in (452, 806, 1327, 1533, 1570):
    b, mg, m1, m2 = b4 / 1e4, -(-702 * b4 // 100000), m_one(b4), m_two(b4)
    print("   %.4f | %.1f | %.2f | %.2f | %.1f" % (b, fail(b, scale(9 ** 6, mg), mg, 2141450960 * U), fail(b, scale(D1, m1), m1, (S_ONE - 1) * U),
          fail(b, scale(D2, m2), m2, S_TWO * U - m2 * TOP_RADIUS * U * half(3 * 11 ** 6) / D2), fail(b, scale(D1, m1), m1, 2 ** 30 * U)))

print("3. The layouts: log2 of the errors per hash call, and bytes")
lb = lambda n, k: float(log(binomial(n, k), 2))
cd = lambda a, b: -(-a // b)


def layout(name, blocks, sent, extra, deg, s, beta, q, eta, rho, lp, lam, other=None):
    rows, dw = sum(cd(x, s) for x in blocks), s + lp - 1
    d1, d2 = deg * dw - s, 3 * s + 2 * lp - 3
    cols = [cd(max(1, d + 1 - lp), s) for d in (dw, d1, d2)]
    nu = rows * cols[0] + rho * (cols[1] + cols[2])
    nc = cd(nu, beta)
    d0 = nc + q - 1
    err = [lb(8192, d0 + 2) - eta * math.log2(P), -rho * math.log2(P), lb(max(deg * dw, d2), lp) - lb(P - 2 ** 20, lp), lb(d0, q) - lb(8192, q) - 12] + ([other] if other else [])
    hb, sb = cd(2 * lam, 8), cd(lam, 8)
    size = 5.5 * (eta * (nc + q) + sent + rho * (d1 + 1 + d2) + lp * (nu + beta * q) + q * beta * s) + extra + sb + nodes(q, 8192) * hb + q * sb + hb + 10
    total = math.log2(sum(2.0 ** (x + 200) for x in err)) - 200
    print("   %s: %d entries, %d rows, %d of %d, d0 %d, columns %s; errors %s; sum %.2f, with salt and seed %.3f; %.0f B"
          % (name, sum(blocks), rows, beta * (s + lp), nc, d0, cols, " ".join("%.1f" % x for x in err), total,
             math.log2(2.0 ** (total + 200) + 2.0 ** (200 - 8 * sb) + 2.0 ** -56) - 200, size))


BITS = 17 + 13 + 13 + 16 + 17 + 17 + 22 + 21 + 32
BUILT = [4 * 17 * 16, 7, 128, 386, 59, 32, 32, 32, 258, 258]
lean = lambda m: [257, 14, 128, 128, BITS, 32, 32, 32, m + 4]
layout("control, as built (-198.2, 55.5 kB)", BUILT, 1035 + 671, 0, 9, 16, 4, 27, 20, 5, 6, 192)
layout("a block", lean(101), 267 + 497, 101 * 26 / 8, 2, 14, 3, 25, 16, 5, 6, 192, -201.9)
layout("the key block", [772, 4], 0, 22 - 24, 3, 13, 3, 25, 16, 5, 6, 192)
layout("control, 24 positions", lean(101), 267 + 497, 101 * 26 / 8, 2, 14, 3, 24, 16, 5, 6, 192, -201.9)
layout("a block at 228 bits", lean(116), 267 + 512, 116 * 26 / 8, 2, 14, 3, 30, 18, 6, 6, 228, -231.9)
layout("the key block at 228 bits", [772, 4], 0, 22 - 29, 3, 13, 3, 30, 18, 6, 6, 228)
layout("control, at 228 bits, digests of 57 bytes, salts of 29 (67.7 kB)", BUILT, 1035 + 671, 0, 9, 16, 4, 32, 22, 6, 7, 228)
print("   vector OLE: errors sum to 2^%.2f; a message has %d + %d + %d + 86 B" % (math.log2(2 ** (200 - 5 * math.log2(P)) + 2 ** (200 - 221.77)) - 200,
      math.ceil(381 * math.log2(P) / 8), cd(44 * 27, 8), math.ceil(55 * math.log2(P) / 8)))

print("4. The comb")
text = open(os.path.join(HERE, "..", "..", "..", "proofs", "glaze-lean.md")).read()
COMBS = {64: [int(x) for x in re.search(r"\x60{3}text\n(.*?)\x60{3}", text, re.S).group(1).split()], 128: gz["array"]("COMB")}
M = 3 * 2 ** 37


def comb_figures(comb, ds):
    n, w = len(comb), [exp(mpf(x) / M * log(2)) for x in comb]
    ck = [abs(sum(a * expjpi(-2 * mpf(k * x % M) / M) for a, x in zip(w, comb))) / sum(w) for k in range(1, 260)]
    ripple = [float(log(2 * sum(c * exp(-(2 * pi * (k + 1) / log(2) * mpf(d)) ** 2 / 2) for k, c in enumerate(ck)), 2)) for d in ds]
    pts = sorted(comb)
    sup = max(float(exp(mpf(pts[j]) / M * log(2)) * (mpf(n - j) / (2 * n) + 0.5)) for j in range(n))
    gap = min([b - a for a, b in zip(pts, pts[1:])] + [pts[0] + M - pts[-1]]) * U
    return ripple, float(sum(w) / n / (2 * log(2))), sup, gap


FIG = {k: comb_figures(c, ("0.026", "0.016")) for k, c in COMBS.items()}
for k in (64, 128):
    print("   %d points in [0, ln 2): ripple 2^%.2f at 0.026 and 2^%.2f at 0.016; C %.5f, C' %.4f, least gap %.5f" % (len(COMBS[k]), *FIG[k][0], *FIG[k][1:]))
moved = list(COMBS[64])
moved[20] += 1000
print("   control, one point moved by 1,000 units: ripple 2^%.1f at 0.026" % comb_figures(moved, ("0.026",))[0][0])


def budget(k, t, n, signers, b, lam, chain, wide=False, margin=0.0038):
    """With wide, the part for the cut radius counts h_max signers at each h."""
    gz["EPS"], gz["MARGIN"] = np.array(COMBS[k]) * U, margin
    lm, best, wrap, hmax = gz["log_mgf_real"](gz["GRID"], b), 0.0, -1e9, min(signers, n - t + 1)
    for h in range(signers - t + 1, hmax + 1):
        d, _ = gz["e_delta"](b, lam, signers, h, margin=margin)
        small, w, _ = gz["far_tails"](b, lam, chain, signers, h, lm)
        ea = math.exp(gz["log_mx"](np.array([1 + 0j]), b, signers, h, margin, gz["LOW"], gz["HIGH"], gz["BETA"])[0].real)
        best, wrap = max(best, 2.0 ** 72 * (d + math.exp(small) + FIG[k][2] * math.exp(-lam) * ea * (hmax if wide else h) * gz["outside"](b))), max(wrap, w)
    ends = gz["ENDS"]
    post = (math.exp(b * b * (ends[-1] ** 2 / 514 - 0.5)) / FIG[k][3] + 2 * math.exp(gz["LOG_CU"] + b * b * ends[-1] ** 2 / 257) / (b * ends[0])) / k
    return best, wrap, post


print("   row | B, level, chain | Q_a (Z - 1) with 64 points, log2 of a total past 11 nats, the factor of Lemma 5 (c) | control, 128 points")
for name, t, n, signers, b, lam, chain in (("13 of 19", 13, 19, 13, 0.152, 5.15, 21), ("14 of 20", 14, 20, 14, 0.157, 5.52, 22), ("16 of 16", 16, 16, 16, 0.116, 4.39, 19),
                                           ("20 of 20", 20, 20, 20, 0.126, 5.31, 21), ("row 7", 13, 19, 13, 0.1327, 4.518, 19), ("row 12", 17, 25, 17, 0.1533, 5.93, 23),
                                           ("row 20, moved", 17, 17, 17, 0.1037, 4.057, 18), ("row 16, moved", 17, 25, 25, 0.0819, 3.919, 17),
                                           ("control, row 20 with its level not moved", 17, 17, 17, 0.1037, 4.038, 18)):
    row = (t, n, signers, b, lam, chain, "row" in name)
    print("   %s | %.4f, %.3f, %d | %.4f, %.0f, %.2f | %.4f" % (name, b, lam, chain, *budget(64, *row), budget(128, *row)[0]))
print("   control, ten plain digits on the slack (margin 0.0220): %.0f at 5 of 7 and %.0f on row 28, to two digits"
      % tuple(float("%.2g" % budget(128, *a, margin=0.022)[0]) for a in ((5, 7, 5, 0.091, 2.0, 12), (17, 17, 17, 0.055, 2.189, 13))))
