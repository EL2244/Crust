#!/usr/bin/env python3
"""Q_a (Z - 1) of proofs/glaze.md (Lemmas 3, 5 and 9) for every row of its Tables 3, 3b and 3e, and the figures beside it.
Run: python3 glaze_z.py   (from code/calc/variants; needs numpy, scipy)

Rows and levels come from _glaze_rows.py, and the ends of the shells and the comb from code/glaze/core/src/tables.rs.
With h honest signers and T - h cheaters, X = a+ + theta_H, where theta_H is normal with mean -V/2 and variance
V = h (B^2 + r1^2), and a+ is a sum of T - h copies of -B^2/2 + m + Y (Lemma 3): Y = q_hi xi_+ - q_lo xi_-, the shell
has chance 1/32 or 1/1024, its ends q_lo = LOW / 2^10 and q_hi = HIGH / 2^10 are those of the relation, and
xi = beta B u + G, with u the first coordinate of a uniform unit vector of R^257, beta = 1 + 5/2^12 and G the normal
that bounds the dithered rounding of the rotation in convex order (deviation sqrt(pi/2) beta B 2^-14).
  delta   = mass of X + E on [Lambda, oo) for the terms K < 0 of E_oo, on the integer comb itself
  delta'  = the best exponential majorant of the mass of a- + theta_H + E below Lambda + W for the terms K >= n
  delta'' = C' exp(a+ - Lambda) E[exp(theta_H); a radius outside the ends], C' = sup exp(x) mass of E_oo on [x, oo)
E[delta] is the inversion integral (1/2 pi) int M_X(s) exp(-s Lambda) L(s) / s dw on the line s = t + i w through the
saddle point, with L(s) = sum over K < 0 and J of 2^-(K+1)/128 exp(s (K ln 2 + eps_J)). The moment generating function
of Y is a Gauss-Legendre sum on each half line. Checks: another line (t + 3) and twice the nodes give the same value;
with normal scores the integral equals the closed sum of normal tails. Controls: a table of variant levels, with
margin 0.004, exact ends and the smooth lack, gives five values over 0.29.
On the rows of Tables 3b and 3e a set of T' signers holds h honest ones, from T' - T + 1 on, and T' - h cheaters. Controls there:
each level lowered by 0.05 breaks the budget, and cells of 5 bits or a dither below the gaps of the comb break
their bounds.
"""
import math
import os
import re
from fractions import Fraction

import numpy as np
from scipy.special import erfc, gammaln, log_ndtr, logsumexp

from _glaze_rows import F65, F87, Q, TABLE_3B, TABLE_3E, table_3

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.join(HERE, "..", "..", "glaze", "core", "src")
LN2 = math.log(2)
UNIT = LN2 / (3 * 2 ** 37)
P = 240 * 8380417 * 2 ** 13 + 1
QA, W, MARGIN, BETA, R1 = 2.0 ** 72, 3.5, 0.0038, 1 + 5 / 2 ** 12, 2.0 ** -14
OLD = {(5, 7): 199, (6, 9): 243, (14, 20): 550, (12, 12): 341, (16, 16): 438}


def array(name):
    text = open(os.path.join(CORE, "tables.rs")).read()
    body = re.search(r"pub const %s: \[\w+; \d+\] = \[(.*?)\];" % name, text, re.S).group(1)
    return [int(x) for x in body.replace(",", " ").split()]


def rows():
    return [(r.t, r.n, r.dev1, r.dev2, r.b // 10, r.level // 10, r.chain) for r in table_3()]


def b_on_scale(bt):
    one, l2 = 2 ** 64, 12786308645202655660
    m0 = (702 * bt + 9999) // 10000
    s = (531441 * 6 * one * one) // (m0 * l2)
    b = ((s * (bt * one // 1000) + one // 2) // one) >> 64
    return float(Fraction(b * one, s))


ENDS = np.array([x / 2 ** 64 for x in array("ENDS")])
LOW, HIGH = np.array(array("LOW")) / 1024, np.array(array("HIGH")) / 1024
EPS = np.array(array("COMB")) * UNIT
CHANCE = np.array([1 / 32] * 31 + [1 / 1024] * 32)
LOG_CU = gammaln(128.5) - gammaln(128) - 0.5 * math.log(math.pi)


def half_line(nodes):
    """Nodes and weights for the density of u on (0, 1); it is below 2^-300 beyond 0.9."""
    x, w = np.polynomial.legendre.leggauss(nodes)
    u = 0.45 * (x + 1)
    return u, 0.45 * w * np.exp(LOG_CU + 127 * np.log1p(-u * u))


def mgf_y(s, b, lo, hi, beta, nodes=160, dither=True):
    """E exp(s (Y(beta B u) + Y(G))) for complex s (an array). Y is sublinear, so Y(xi + G) <= Y(xi) + Y(G)."""
    u, w = half_line(nodes)
    sg = math.sqrt(math.pi / 2) * beta * b * 2.0 ** -14 if dither else 0.0
    out = np.zeros_like(s, dtype=complex)
    for c, ql, qh in zip(CHANCE, lo, hi):
        g = 0.5 * (np.exp((s * qh * sg) ** 2 / 2) * erfc(-s * qh * sg / math.sqrt(2)) +
                   np.exp((s * ql * sg) ** 2 / 2) * erfc(s * ql * sg / math.sqrt(2)))
        out += c * g * (np.exp(np.outer(s, beta * b * qh * u)) @ w + np.exp(np.outer(s, -beta * b * ql * u)) @ w)
    return out


def log_mgf_real(s, b):
    """The same for real s > 0, in logarithms, over all of u in (0, 1), for the far tails."""
    x, w = np.polynomial.legendre.leggauss(400)
    u = 0.5 * (x + 1)
    lw = np.log(0.5 * w) + LOG_CU + 127 * np.log1p(-u * u)
    sg = math.sqrt(math.pi / 2) * BETA * b * 2.0 ** -14
    terms = []
    for c, ql, qh in zip(CHANCE, LOW, HIGH):
        lg = np.logaddexp((s * qh * sg) ** 2 / 2 + log_ndtr(s * qh * sg), (s * ql * sg) ** 2 / 2 + log_ndtr(-s * ql * sg))
        both = np.concatenate([np.outer(s, BETA * b * qh * u) + lw, np.outer(s, -BETA * b * ql * u) + lw], axis=1)
        terms.append(math.log(c) + lg + logsumexp(both, axis=1))
    return logsumexp(np.array(terms), axis=0)


def log_mx(s, b, t, h, margin, lo, hi, beta, nodes=160, dither=True):
    v = h * (b * b + R1 * R1)
    out = -s * v / 2 + s * s * v / 2
    if t > h:
        out = out + (t - h) * (s * (margin - b * b / 2) + np.log(mgf_y(s, b, lo, hi, beta, nodes, dither)))
    return out


def lack(s, smooth):
    if smooth:
        return 1 / (s - 1)
    r = np.exp((1 - s) * LN2)
    return np.exp(np.outer(s, EPS)).mean(axis=1) * 0.5 * r / (1 - r)


def saddle(b, lam, t, h, margin, lo, hi, beta):
    ts = np.linspace(2, 90, 89).astype(complex)
    f = (log_mx(ts, b, t, h, margin, lo, hi, beta) - ts * lam + np.log(lack(ts, True) / ts)).real
    return float(ts[np.argmin(f)].real)


def e_delta(b, lam, t, h, margin=MARGIN, lo=LOW, hi=HIGH, beta=BETA, smooth=False, shift=0.0, nodes=160, dither=True):
    t0 = saddle(b, lam, t, h, margin, lo, hi, beta) + shift
    width = 1 / (b * math.sqrt(t))
    w = np.linspace(0, 14 * width, 281)
    s = t0 + 1j * w
    f = (np.exp(log_mx(s, b, t, h, margin, lo, hi, beta, nodes, dither) - s * lam) * lack(s, smooth) / s).real
    return float((f.sum() - f[0] / 2 - f[-1] / 2) * (w[1] - w[0]) / math.pi), t0


def comb_constants():
    """C' = sup exp(x) mass[x, oo) of E_oo, the least gap of the comb over one period, and the largest distance
    rho between the lack l(x) = mass[-x, 0) and exp(x) - 1, over exp(x)."""
    pts = np.sort(EPS)
    tail = np.array([(128 - j) / 256 + 0.5 for j in range(128)])  # mass at or above eps_j, for K = 0
    c_sup = float(np.max(np.exp(pts) * tail))
    gaps = np.diff(np.concatenate([pts, [pts[0] + LN2]]))
    # For x in (0, ln 2] the lack steps by 1/128 at x_j = ln 2 - eps; further periods scale by 2 with exp(x).
    xs = LN2 - pts[::-1]
    up = np.arange(1, 129) / 128
    rho = float(max(np.max((up - np.expm1(xs)) / np.exp(xs)), np.max((np.expm1(xs) - (up - 1 / 128)) / np.exp(xs))))
    return c_sup, float(gaps.min()), rho


GRID = np.concatenate([np.linspace(1.5, 100, 198), np.linspace(102, 500, 200)])


def far_tails(b, lam, n, t, h, lm):
    """ln E[delta'(a-)] = ln of 2^-n min over l of E exp(-l (a- + theta_H - Lambda - W + n ln 2)); log2 of Chernoff's
    bounds on P(a+ + theta_H >= 11) and P(a- + theta_H <= -11), added; log2 of the mass of the terms K < -40."""
    s, v = GRID, h * (b * b + R1 * R1)
    up = -s * v / 2 + s * s * v / 2 + (t - h) * (s * (MARGIN - b * b / 2) + lm)
    down = s * v / 2 + s * s * v / 2 + (t - h) * (s * (MARGIN + b * b / 2) + lm)
    small = float((down + s * (lam + W - n * LN2)).min()) - n * LN2
    wrap = float(np.logaddexp((up - 11 * s).min(), (down - 11 * s).min())) / LN2
    deep = float((up - s * lam + 40 * LN2 * (1 - s) - np.log1p(-np.exp((1 - s) * LN2))).min()) / LN2
    return small, wrap, deep


def outside(b):
    """A bound on E[exp(theta); radius outside the ends] for one honest signer: 2^-78 below E_0, where the mean of
    exp(theta) given the radius is below 1, and above E_63 the integral of the chi density against exp(B^2 r^2/514)."""
    r = np.linspace(ENDS[-1], ENDS[-1] + 12, 24001)
    logf = 256 * np.log(r) - r * r / 2 - (127.5 * LN2 + gammaln(128.5)) + b * b * (r * r / 514 - 0.5)
    f = np.exp(logf)
    return 2.0 ** -78 + float((f.sum() - f[0] / 2 - f[-1] / 2) * (r[1] - r[0]))


def ripple(d, slope=False):
    """Lemma 1's bound on the integer comb (glaze_ripple.py computes it at 60 digits), or with slope the same bound
    for the derivative of exp(x) times the ripple, where term k gains the factor |1 - i phi_k|."""
    k = np.arange(1, 200)
    turns = np.array([[(int(kk) * c) % (3 * 2 ** 37) for c in array("COMB")] for kk in k]) / (3 * 2 ** 37)
    ck = np.abs((np.exp(EPS) * np.exp(-2j * math.pi * turns)).sum(axis=1)) / np.exp(EPS).sum()
    phi = 2 * math.pi * k / LN2
    return float(2 * (ck * (np.hypot(1, phi) if slope else 1) * np.exp(-(phi * d) ** 2 / 2)).sum())


c_sup, gap, rho = comb_constants()
print("P = %.3f nat; far + e_J meets the window only at totals beyond %.2f and below %.2f nat" %
      (P * UNIT, P * UNIT / 2 - W / 2 - LN2, -(P * UNIT / 2 - W / 2)))
print("comb: C' = %.5f, least gap %.5f nat, largest distance of the lack from exp(x) - 1 over exp(x): %.5f" % (c_sup, gap, rho))
print("margin %.4f, beta = 1 + 5/2^12, Q_a = 2^72, W = %.1f" % (MARGIN, W))
eps = ripple(0.016)
order = math.sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * eps * eps))
bits_ripple = 0.51 * 2.0 ** 64 * order * eps * eps / LN2 + 192 / order
print("ripple 2^%.2f at D_0; at an advantage of 2^-192 and Q_s = 2^64 the best order is %.0f, where ripple and power cost %.3f bit"
      % (math.log2(eps), order, bits_ripple))
print("row       B        Lambda n   h*  Qa delta  log2 Qa delta'  Qa delta''  Qa(Z-1)  loss, bits  other line  more nodes")
worst, side = 0.0, []
for (t, n_, d1, d2, bt, lh, n) in rows():
    b, lam, hmax = b_on_scale(bt), lh / 100, min(t, n_ - t + 1)
    lm = log_mgf_real(GRID, b)
    best, wraps, deeps = None, [], []
    for h in range(1, hmax + 1):
        d, t0 = e_delta(b, lam, t, h)
        small, wrap, deep = far_tails(b, lam, n, t, h, lm)
        wraps.append(wrap)
        deeps.append(deep)
        ea = math.exp(log_mx(np.array([1 + 0j]), b, t, h, MARGIN, LOW, HIGH, BETA)[0].real)
        cut = c_sup * math.exp(-lam) * ea * h * outside(b)
        z = QA * (d + math.exp(small) + cut)
        if best is None or z > best[0]:
            best = (z, h, d, small, cut)
    z, h, d, small, cut = best
    worst = max(worst, z)
    loss = z / LN2 + bits_ripple + 2.0 ** 64 * 3 * hmax * 2.0 ** -77 / LN2
    print("%2d of %-2d  %.5f  %.2f   %2d  %d   %.4f    %7.1f         %.4f      %.4f   %.3f       %.4f      %.4f" %
          (t, n_, b, lam, n, h, QA * d, (small + 72 * LN2) / LN2, QA * cut, z, loss,
           QA * e_delta(b, lam, t, h, shift=3.0)[0], QA * e_delta(b, lam, t, h, nodes=320)[0]))
    # Lemma 9 (b): delta is convex if rho E[exp(B Z) |Z^2 - 1|] / B^2 < E[exp(B Z); Z > 0].
    zz = np.linspace(-12, 12, 48001)
    phi = np.exp(-zz * zz / 2) / math.sqrt(2 * math.pi) * (zz[1] - zz[0])
    conv = rho * float((np.exp(b * zz) * np.abs(zz * zz - 1) * phi).sum()) / (b * b)
    room = math.exp(b * b / 2 + float(log_ndtr(b)))
    # Lemma 10: the density of theta + E_oo given a radius, over exp(-v).
    post = (math.exp(b * b * (ENDS[-1] ** 2 / 514 - 0.5)) / gap + 2 * math.exp(LOG_CU + b * b * ENDS[-1] ** 2 / 257) / (b * ENDS[0])) / 128
    # Hoeffding: the random parts of the rounding move the cheaters' total by 0.01 or more.
    sd = HIGH[-1] * BETA * b * 2.0 ** -15
    err = (t - 1) - 0.01 ** 2 / (2 * (t - 1) * sd * sd) / LN2
    shift = 2 * 0.01 ** 2 / (b * b + R1 * R1)  # Lemma 9 (d), one honest signer: the best order gives 2 sqrt(L shift) + shift
    accept = -(2 * math.sqrt(280 * LN2 * shift) + shift) / LN2
    s1, s2 = d1 * d1 / t - 256, (12 * d2 * d2 - t * 8184 ** 2) / (12 * t) - 256
    om = max(1200 ** 2 / s2, 32 * 1183 ** 2 / s1)
    side.append("%2d of %-2d  %6.0f  %6.0f     %.3f < %.3f  %.2f       %5.0f     %5.1f       %.3f   %.4f   %s" %
                (t, n_, max(wraps), max(deeps), conv, room, post, err, accept, math.sqrt(s1 / s2), om,
                 "1200" if 1200 ** 2 / s2 >= 32 * 1183 ** 2 / s1 else "6692"))
print("largest Q_a (Z - 1): %.4f, so Z^Q_a costs %.3f bit" % (worst, worst / LN2))
print("row       log2 of wrap, K < -40  convexity      posterior  rounding  acceptance  s1/s2   omega^2  set by")
print("\n".join(side))
print("margin used: slack 0.0036, cut %.1e, left for the distance of the unrounded matrix from a Haar matrix %.1e" %
      (12 * HIGH[-1] * 1024 / 2 * UNIT, MARGIN - 0.0036 - 12 * HIGH[-1] * 1024 / 2 * UNIT))
# Lemma 9 (d): a round of the pick loop stops only if its image has no coefficient q - 1. The smaller share serves both formats.
IN_G = [(1 - 1 / Q) ** (256 * fmt.k) for fmt in (F65, F87)]
pick_fails = lambda rounds, mass: rounds * math.log2(1 - mass * min(IN_G) / 64)
print("32 or more heavy draws at Q_a (Z - 1) = 0.28: 2^%.1f; shares of images with no coefficient q - 1: %.6f and %.6f;"
      " 2^15 rounds of the pick loop fail: 2^%.1f; a void attempt: 2^%.1f"
      % (32 * math.log2(0.28 * math.e / 32), *IN_G, pick_fails(2 ** 15, 0.3), 64 * math.log2(1 - 0.196)))
# The rows of proofs/glaze-variants.md, Table 1: format, T, N, signers, B, Lambda, n. At least signers - T + 1 are honest.
LEVERS = [("65", 17, 25, 17, .1533, 5.930, 23), ("65", 17, 25, 18, .1250, 5.005, 20), ("65", 17, 25, 19, .1107, 4.570, 19),
          ("65", 17, 25, 21, .0961, 4.189, 18), ("65", 17, 25, 25, .0810, 3.877, 17), ("65", 13, 19, 13, .1327, 4.518, 19),
          ("65", 13, 19, 14, .1084, 3.846, 17), ("65", 13, 19, 16, .0890, 3.392, 16), ("65", 13, 19, 19, .0758, 3.164, 15),
          ("65", 17, 17, 17, .1032, 4.038, 18), ("87", 13, 19, 13, .0966, 3.312, 16), ("87", 17, 25, 17, .1100, 4.297, 18),
          ("87", 17, 17, 17, .0748, 2.952, 15), ("87", 13, 19, 13, .0715, 2.468, 13), ("87", 17, 25, 17, .0806, 3.175, 15),
          ("87", 17, 17, 17, .0550, 2.189, 13), ("87", 17, 25, 25, .0452, 2.212, 13)]
XS = np.concatenate([-(k * LN2 + EPS) for k in range(-1, -9, -1)])
MS = np.concatenate([np.full(128, 2.0 ** -(k + 1) / 128) for k in range(-1, -9, -1)])


def least_curvature(sd):
    """The least value of the second derivative of E l(y + sd Z), over exp(y), on a grid of y in [0, 3] of step sd/50."""
    y = np.arange(0, 3, sd / 50)
    z = (XS[None, :] - y[:, None]) / sd
    return float(((MS * z * np.exp(-z * z / 2)).sum(axis=1) / (sd * sd * math.sqrt(2 * math.pi)) / np.exp(y)).min())


print("rows of the two levers: format, T of N, signers | least h | Q_a (Z - 1) | log2 wrap | least curvature of delta")
for (fmt, t, n_, sg, b, lam, n) in LEVERS:
    h0, hmax = sg - t + 1, min(sg, n_ - t + 1)
    small, wrap, _ = far_tails(b, lam, n, sg, h0, log_mgf_real(GRID, b))
    ea = math.exp(log_mx(np.array([1 + 0j]), b, sg, h0, MARGIN, LOW, HIGH, BETA)[0].real)
    z = QA * (e_delta(b, lam, sg, h0)[0] + math.exp(small) + c_sup * math.exp(-lam) * ea * hmax * outside(b))
    print("  %s, %d of %d, %d | %d | %.3f | %.0f | %.2f" % (fmt, t, n_, sg, h0, z, wrap, least_curvature(b * math.sqrt(h0))))
print("control: at a deviation of 0.002, below the gaps of the comb, the least curvature is %.0f" % least_curvature(0.002))
# The share of admissible challenges, from 40,000 draws with a fixed seed.
rng = np.random.default_rng(1)
twist = np.exp(1j * math.pi * np.arange(256) / 256)
for tau, bound in ((49, 44.76), (60, 54.9)):
    c = np.zeros((40000, 256))
    for row in c:
        row[rng.choice(256, tau, replace=False)] = rng.choice([-1.0, 1.0], tau)
    spread = np.sqrt(((np.abs(np.fft.fft(c * twist, axis=1)) ** 2 - tau) ** 2).mean(axis=1))
    print("share of challenges of weight %d with spread at most %.2f: %.3f" % (tau, bound, (spread <= bound).mean()))
# Check of the integral: normal scores only, against the closed sum of normal tails on the comb.
b, lam, t = b_on_scale(157), 5.30, 14
v = t * (b * b + R1 * R1)
xs = np.concatenate([-(k * LN2 + EPS) for k in range(-1, -9, -1)])
ms = np.concatenate([np.full(128, 2.0 ** -(k + 1) / 128) for k in range(-1, -9, -1)])
closed = math.exp(logsumexp(np.log(ms) + log_ndtr(-(lam + xs + v / 2) / math.sqrt(v))))
print("check, 14 normal scores at level 5.30: integral %.6e, closed sum %.6e" % (e_delta(b, lam, t, t)[0], closed))
print("control, variant levels, margin 0.004, exact ends, smooth lack: " + ", ".join(
    "%d of %d: %.3f" % (t, n_, QA * e_delta(b_on_scale(bt), OLD.get((t, n_), lh) / 100, t, 1, 0.004, ENDS[:-1], ENDS[1:], BETA, True, dither=False)[0])
    for (t, n_, d1, d2, bt, lh, n) in rows()))
print("levels of Table 3 at margin 0.004, ends of the relation, integer comb: " + ", ".join(
    "%d of %d: %.3f" % (t, n_, QA * e_delta(b_on_scale(bt), lh / 100, t, 1, 0.004)[0]) for (t, n_, d1, d2, bt, lh, n) in rows()))


# ---------------------------------------------------------------- Table 3b
def budget(r, lam, h, lm):
    """Q_a times delta, delta' and delta'' at h honest signers, with log2 of the wrap and of the terms K < -40."""
    b, t = r.big_b, r.signers
    small, wrap, deep = far_tails(b, lam, r.chain, t, h, lm)
    ea = math.exp(log_mx(np.array([1 + 0j]), b, t, h, MARGIN, LOW, HIGH, BETA)[0].real)
    return QA * e_delta(b, lam, t, h)[0], QA * math.exp(small), QA * c_sup * math.exp(-lam) * ea * h * outside(b), wrap, deep


def posterior(b):
    return (math.exp(b * b * (ENDS[-1] ** 2 / 514 - 0.5)) / gap + 2 * math.exp(LOG_CU + b * b * ENDS[-1] ** 2 / 257) / (b * ENDS[0])) / 128


# The least value of exp(x) times the mass of E_oo on [x, oo), just after a point of the comb.
c_inf = min(1.0, float(np.min(np.exp(np.sort(EPS)) * np.array([(127 - j) / 256 + 0.5 for j in range(128)]))))


def third_part(b, lam, n, t):
    """log2 of a floor on the chance that a round for f_3 accepts. Given the shells, a+ + theta_H is at least
    -t (B^2 + r1^2) / 2 - 0.01 plus a symmetric variable, and then a term 0 <= K < n above the level suffices."""
    return math.log2((c_inf * math.exp(-lam - t * (b * b + R1 * R1) / 2 - 0.01) - 2.0 ** -n) / 2)


def larger(name, table, limits):
    """Prints the figures of a table of rows, and says whether they meet the bounds. limits gives, for each format, the
    bound on the density of Lemma 5 and log2 of the least acceptance of a round for f_1."""
    print(name + ": row | B | Lambda | n | h* | Qa delta | log2 Qa delta' | Qa delta'' | Qa(Z-1) | loss, bits | other line, more nodes"
          " | Qa(Z-1) for each h | control, level less 0.05")
    side, ok = [], True
    for r in table:
        b, lam, t, hs = r.big_b, r.level / 1000, r.signers, list(r.honest)
        lm = log_mgf_real(GRID, b)
        parts = [budget(r, lam, h, lm) for h in hs]
        totals = [sum(x[:3]) for x in parts]
        k = int(np.argmax(totals))
        z, lower = totals[k], sum(budget(r, lam - 0.05, hs[k], lm)[:3])
        ok = ok and z <= 0.274 < lower
        print("  %s | %.4f | %.3f | %d | %d | %.4f | %.1f | %.4f | %.4f | %.3f | %.4f, %.4f | %s | %.2f" %
              (r.name, b, lam, r.chain, hs[k], parts[k][0], math.log2(parts[k][1]), parts[k][2], z,
               z / LN2 + bits_ripple + 2.0 ** 64 * 3 * hs[-1] * 2.0 ** -77 / LN2,
               QA * e_delta(b, lam, t, hs[k], shift=3.0)[0], QA * e_delta(b, lam, t, hs[k], nodes=320)[0],
               " ".join("%.3f" % x for x in totals), lower))
        cheaters, sd, v = t - hs[0], HIGH[-1] * BETA * b * 2.0 ** -15, hs[0] * (b * b + R1 * R1)
        shift = 2 * 0.01 ** 2 / v
        v1, v2 = (float(x) for x in r.draw_variances)
        figures = (max(x[3] for x in parts), max(x[4] for x in parts), posterior(b), cheaters - 0.01 ** 2 / (2 * cheaters * sd * sd) / LN2,
                   -(2 * math.sqrt(280 * LN2 * shift) + shift) / LN2, third_part(b, lam, r.chain, t))
        clear = lam + W - P * UNIT < -11 and 11 + r.chain * LN2 < lam + P * UNIT
        density, ratio = limits[r.fmt]
        ok = (ok and figures[0] <= -212 and figures[1] <= -240 and figures[2] <= density and figures[3] <= -419 and figures[4] >= ratio
              and figures[5] >= -12 and clear and k == 0)
        side.append("  %s | %.1f | %.0f | %.3f | %.0f | %.2f, %.2f | %.2f | %.1e | %.1e | %s | %.3f | %.4f, %s" %
                    (r.name, *figures, least_curvature(math.sqrt(v)), (1 + 2.0 ** -21.5) ** cheaters - 1, 23.6 * b * BETA * 2.1e-5, clear,
                     math.sqrt(v1 / v2), float(r.omega2), "second" if 1200 ** 2 / v2 >= 32 * r.fmt.smooth ** 2 / v1 else "first"))
    print("row | log2 wrap | log2 K < -40 | posterior | log2 rounding | log2 acceptance, f_1 and f_3 | least curvature on a grid"
          " | (1 + 2^-21.5)^cheaters - 1 | move of a score | one copy of the window | s1/s2 | omega^2, the part that sets it")
    print("\n".join(side))
    return ok


ok = larger("Table 3b", TABLE_3B, {F65: (2.3, -7), F87: (2.36, -8)})
print("least value of exp(x) times the mass of E_oo on [x, oo): %.4f; on Table 3 a round for f_3 accepts with chance above 2^%.1f;"
      " 2^20 rounds at 2^-12 fail with chance 2^%.0f"
      % (c_inf, min(third_part(r.big_b, r.level / 1000, r.chain, r.t) for r in table_3()), 2 ** 20 * math.log2(1 - 2.0 ** -12)))
# For y >= 0, delta is the mean mass of E_oo above a normal point, whose second derivative is C exp(y + V/2) (1 +- slope),
# less the part of the terms K >= 0, a sum of normal distribution functions beyond their means, which is concave.
slope = ripple(0.016, True)
ok = ok and slope <= 2.0 ** -31 and 1 < ripple(0.002, True) and c_inf >= 0.996
print("rows of the two levers: the largest ratio of proposal and target in a heavy draw is 2^%.1f" % max(
    (2 * math.sqrt(280 * LN2 * x) + x) / LN2 for x in (2 * 0.01 ** 2 / ((sg - t + 1) * b * b) for _, t, _, sg, b, _, _ in LEVERS)))
print("convexity of delta for every V >= D_0^2: the ripple of the derivative is 2^%.1f at D_0, below 1; control, at 0.002: %.0f"
      % (math.log2(slope), ripple(0.002, True)))


def in_interval(bits, t):
    """The most values of the opened sum that one interval of HighBits, of 2 gamma_2 + 1 values at most, holds at any offset."""
    cell = (Q - 1) >> bits
    x = np.sort((cell * np.arange(2 ** bits) + t * cell // 2) % Q)
    return int((np.searchsorted(np.concatenate([x, x + Q]), x + (Q - 1) // 16 + 1) - np.arange(len(x))).max())


for fmt, bits, sizes, bound in ((F65, 10, table_3(), -6000), (F65, 11, TABLE_3B, -6000), (F87, 11, TABLE_3B, -8000)):
    most = max(in_interval(bits, r.signers) for r in sizes if r.fmt == fmt)
    ways, places = 12 + 6 * math.log2(512 * fmt.k + 1), 256 * fmt.k
    chance = ways + places * math.log2(most / 2 ** bits)
    coarse = ways + places * math.log2(max(in_interval(5, r.signers) for r in sizes if r.fmt == fmt) / 32)
    ok = ok and chance <= bound < coarse and most == (65 if bits == 10 else 129) and ways < (82 if fmt == F65 else 85)
    print("a string is a challenge input, format %s, cells of %d bits: 2^%.1f ways, %d cells, chance 2^%.0f, bound 2^%d; control, cells of 5 bits: 2^%.0f"
          % (fmt.name, bits, ways, most, chance, bound, coarse))

rng, turn, draws = np.random.default_rng(2), np.exp(1j * math.pi * np.arange(128) / 256), 10 ** 6
for fmt, hash_bits in ((F65, 384), (F87, 512)):
    hits = 0
    for _ in range(draws // 20000):
        c = np.zeros((20000, 256))
        np.put_along_axis(c, np.argpartition(rng.random(c.shape), fmt.tau, axis=1)[:, :fmt.tau], rng.choice([-1.0, 1.0], (20000, fmt.tau)), 1)
        power = np.abs(np.fft.ifft((c[:, :128] + 1j * c[:, 128:]) * turn, axis=1) * 128) ** 2
        hits += int((10000 * np.rint(((power - fmt.tau) ** 2).mean(axis=1)) <= round(100 * fmt.spread) ** 2).sum())
    p, err = hits / draws, math.sqrt(hits * (1 - hits / draws)) / draws
    floor = (1 - (1 - p - 10 * err) ** 64) / (16 * (p + 10 * err))
    challenges = math.log2(math.comb(256, fmt.tau)) + fmt.tau
    ok = ok and floor >= 0.3
    print("weight %d, spread at most %.2f: share %.4f, standard error %.4f in 10^6 draws; at ten errors off, pi 2^%d >= %.3f and a void attempt"
          " has 2^%.1f; the table is not balanced with chance under 2^(%.0f - 2^%.1f)"
          % (fmt.tau, fmt.spread, p, err, hash_bits, floor, 64 * math.log2(1 - p + 10 * err), challenges + 1.5,
             hash_bits - challenges - 148 - math.log2(2.001 * LN2)))
ok = ok and min(IN_G) > 0.9997 and pick_fails(2 ** 15, 0.3) < -221 and pick_fails(2 ** 18, 1 / 16) < -369 < -221 < pick_fails(2 ** 15, 1 / 16)
print("with no sample: a share of at most 1 gives pi >= 1/16, and 2^18 rounds of the pick loop fail with chance 2^%.1f; control, 2^15 rounds: 2^%.1f"
      % (pick_fails(2 ** 18, 1 / 16), pick_fails(2 ** 15, 1 / 16)))
print("Table 3b: all bounds and controls hold" if ok else "Table 3b: A BOUND OR A CONTROL FAILS")

# ---------------------------------------------------------------- Table 3e
ok = larger("Table 3e", TABLE_3E, {F65: (2.31, -7), F87: (2.44, -15)})
for fmt, bound in ((F65, -6000), (F87, -8000)):
    most = max(in_interval(11, r.signers) for r in TABLE_3E if r.fmt == fmt)
    chance = 12 + 6 * math.log2(512 * fmt.k + 1) + 256 * fmt.k * math.log2(most / 2 ** 11)
    ok = ok and most == 129 and chance <= bound
    print("a string is a challenge input, format %s: %d cells, chance 2^%.0f, bound 2^%d" % (fmt.name, most, chance, bound))
least = min(math.sqrt(r.honest[0]) * r.big_b for r in TABLE_3E)
short, long = (rounds * math.log2(1 - 2.0 ** -15) for rounds in (2 ** 20, 2 ** 23))
ok = ok and least >= 0.032 and long <= -369 < -165.5 < short and 2.44 / (0.999997 * (1 - eps)) <= 2.45
print("least root of V %.4f; at an acceptance of 2^-15, 2^23 rounds fail with chance 2^%.0f; control, 2^20 rounds: 2^%.0f" % (least, long, short))
print("Table 3e: all bounds and controls hold" if ok else "Table 3e: A BOUND OR A CONTROL FAILS")
