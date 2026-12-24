"""Numbers of proofs/lower-bounds/any-law.md: local nonces of any distribution, and two of reject.md, section 9.

Run:  python3 any_law.py              prints the figures and checks each against the text
      python3 any_law.py --controls   changes the error, the hints and the claims of the toys; each check must then fail
"""
import sys
from math import comb, cos, exp, factorial, lgamma, log, pi, sin, sqrt

import numpy as np
from scipy.optimize import brentq, linprog
from scipy.special import betainc, log_ndtr, ndtri

CONTROLS = "--controls" in sys.argv
EPS = 2.0 ** (-56 if CONTROLS else -64)
TAU, N1, N2, S1, S2 = 49, 1280, 1536, 124000.0, 24500.0
G1, BETA, G2, OMEGA = 2 ** 19, 196, 261888, (62 if CONTROLS else 55)
HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]   # (rho_2, rho_1)
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.06 * printed, f"{x:.4g}")


def xerr(k, factor=1.0):
    return sqrt(factor * EPS) * (1 + exp(-log_ndtr(-k) / 2))


def hazard(k):
    return exp(-k * k / 2 - 0.5 * log(2 * pi) - log_ndtr(-k))


# Section 3. Lemma 3 and Theorem 4.
K1, K2 = 3.8, 18.5


def steps(sign, end):
    d, out = 0.0, []
    while d < end:
        d += 0.0008 + 0.12 * d * d
        out.append(1 + sign * d)
    return out


GRID = np.array(sorted([x for x in steps(-1, 1) if x > 1e-3] + [1e-3, 1.0] + steps(1, 400)))
ONE = int(np.searchsorted(GRID, 1.0))


def ln_f(a, o1, o2, hb, k):
    lam = hazard(k) / (a + K1 * hb)
    return -N1 / (2 * TAU) * np.log1p(2 * lam * TAU * o1 / N1) - N2 / (2 * TAU) * np.log1p(2 * lam * TAU * o2 / N2) + lam * hb + (k * lam * hb) ** 2 / 8


def ln_f_one(a, o1, o2, hb, k):                      # only the trace o1 and the largest eigenvalue hb are known
    lam = hazard(k) / (a + K1 * hb)
    return -o1 / (2 * hb) * np.log1p(2 * lam * hb) + lam * hb + (k * lam * hb) ** 2 / 8


def mass(o1, o2, k, hb=None, f=ln_f, slopes=(1, 1.3, 2.2)):
    """The bound U of Lemma 3: a line over F in A^2, read at 1 + (K2 hb)^2, plus the rest."""
    hb = TAU * np.maximum(o1 / N1, o2 / N2) if hb is None else hb
    low, top = (K2 * hb) ** 2, 1 + (K2 * hb) ** 2
    s = np.concatenate([low[:, None], np.maximum(top[:, None] * GRID[None, :], low[:, None])], 1)
    val = np.exp(np.minimum(f(np.sqrt(s), o1[:, None], o2[:, None], hb[:, None], k), 5))
    peak = np.maximum(val[:, :-1], val[:, 1:])       # ln F is convex in lambda, so F peaks at an end of each step
    nu0 = (val[:, ONE + 2] - val[:, ONE]) / np.maximum(s[:, ONE + 2] - s[:, ONE], 1e-300)
    best = np.full(len(o1), 9.0)
    for c in slopes:
        nu = np.maximum(nu0 * c, 0)
        best = np.minimum(best, np.maximum((peak - nu[:, None] * (s[:, :-1] - top[:, None])).max(1), np.maximum(val[:, -1], 1) - nu * (s[:, -1] - top)))
    sg = max(1.2, hazard(k) / (K2 - k))
    rest = exp(log_ndtr(-K1)) + exp(log_ndtr(-(K2 - k)) - log_ndtr(-k)) + np.exp(-((o1 + o2) / (2 * hb) - 0.5) * log(1 + 2 * sg) + (k * sg) ** 2 / 8)
    return np.minimum(1, best + rest)


def gain(b1, b2, k):
    out, a0 = np.zeros(len(b1)), np.arctan2(np.sqrt(b2), np.sqrt(b1))
    for da, sc in ((0, 1), (-.04, 1), (-.08, 1), (.05, 1), (-.2, 1), (.2, 1), (0, .7), (0, .5)):
        a = np.clip(a0 + da, 0, pi / 2)
        out = np.maximum(out, -np.log(mass(sc * np.cos(a) * np.sqrt(b1) + 1e-12, sc * np.sin(a) * np.sqrt(b2) + 1e-12, k)))
    return out


def least(a, b):
    """The least a rho_1^2 + b rho_2^2 over hard pairs."""
    best, pts = np.full(np.shape(a), np.inf), [(log(x), log(y)) for x, y in HARD]
    for i in range(len(pts) - 1):
        (x0, y0), (x1, y1) = pts[i], pts[i + 1]
        sl = (y1 - y0) / (x1 - x0)
        x = np.clip((np.log(-sl * a / b) + 2 * y0 - 2 * sl * x0) / (2 - 2 * sl), -30 if i == 0 else x0, 30 if i == len(pts) - 2 else x1)
        best = np.minimum(best, a * np.exp(2 * (y0 + sl * (x - x0))) + b * np.exp(2 * x))
    return best


C1, C2 = N1 * TAU / S1 ** 2, N2 * TAU / S2 ** 2
B0 = sqrt(float(least(np.array(C1), np.array(C2))))


def g_zero(t, k):
    """A G_0 with sum of -ln U_j >= T G_0 for all hard pairs and all splits, by cells in (beta_1, beta_2)."""
    def axis(c):
        return np.concatenate([np.arange(-3.5, c - .45, .06), np.arange(c - .45, c + .45, .006), np.arange(c + .45, 2.6, .04)])
    r1, r2 = C1 * 6.3 ** 2 * t * np.exp(axis(-.05)), C2 * 1.41 ** 2 * t * np.exp(axis(0))
    lo1, lo2 = np.meshgrid(np.append(0, r1), np.append(0, r2), indexing="ij")
    hi1, hi2 = np.meshgrid(np.append(r1, 1e30), np.append(r2, 1e30), indexing="ij")
    g = np.concatenate([gain(lo1.ravel()[i:i + 4000], lo2.ravel()[i:i + 4000], k) for i in range(0, lo1.size, 4000)]).reshape(lo1.shape)
    ref = hazard(k) * B0 * sqrt(t)
    return max((g + least(v1 * t * C1 / hi1, v2 * t * C2 / hi2) - v1 - v2).min() for v1 in ref * np.arange(.175, .2, .005) for v2 in ref * np.arange(.27, .3, .005))


def joint(t, k):
    hb = np.array([TAU * 2 * B0 / N1])
    return (1 - xerr(k, t)) ** 2 / mass(np.array([t * B0]), np.array([0.0]), k, hb, ln_f_one, np.geomspace(.3, 3, 200))[0]


print("Control: the bound of the Gaussian file")
k, gam = 8.0, (1 - 2 * TAU * (11 / 28 / 5) / 256) ** (11 / 28) * (1 - 2 * TAU * (17 / 28 / 6) / 256) ** (17 / 28)
x = sqrt(EPS) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2)))
at_least("T = 17, 60,000", exp(17 * (k + k / (k * k + 2)) * sqrt(gam * 17) * B0) * max(1 - x, 0) ** 34, 60000)
print("Theorem 4 and Theorem 7")
for t, k, a, kd, d in ((9, 7.9, 61, 7.6, 52), (13, 7.95, 1280, 7.65, 950), (17, 8.0, 44000, 7.7, 27000)):
    g, x = g_zero(t, k), xerr(k)
    at_least(f"T = {t}, plain tests", exp(t * g) * max(1 - x, 0) ** t * max(1 - t * x, 0), a)
    at_least(f"T = {t}, free inputs", exp(t * g) * max(1 - x, 0) ** (2 * t), a)
    g, x, eta, lam = g_zero(t, kd), xerr(kd, t), 1e-4, 1e-5
    left = 1 - (1 + t * (t + 1) / eta ** 2) * t * EPS / lam - t * x / (1 - eta) ** 2
    at_least(f"T = {t}, dependent shares", exp(t * g) * max(1 - x, 0) ** t * ((1 - eta) / (1 + eta)) ** (2 * t) * max(left, 0), d)
for t, a in ((9, 3.9), (13, 7.5), (17, 12)):
    at_least(f"T = {t}, checked inputs", joint(t, 7.9 if t != 13 else 8.0), a)
whole = TAU, C1, C2, B0
for fixed, a in ((1, 40600), (6, 23800)):            # reject.md, section 9: a shift by a challenge with fewer terms
    TAU = whole[0] - fixed
    C1, C2 = N1 * TAU / S1 ** 2, N2 * TAU / S2 ** 2
    B0 = sqrt(float(least(np.array(C1), np.array(C2))))
    g, x = g_zero(17, 8.0), xerr(8.0)
    at_least(f"T = 17, plain tests, {fixed} of 49 coefficients fixed", exp(17 * g) * max(1 - x, 0) ** 17 * max(1 - 17 * x, 0), a)
TAU, C1, C2, B0 = whole

# Section 4. Theorem 6.
rng = np.random.default_rng(1)


def spectra(count):
    ch = np.zeros((count, 256))
    np.put_along_axis(ch, np.argsort(rng.random((count, 256)), 1)[:, :TAU], rng.choice([-1.0, 1.0], (count, TAU)), 1)
    return np.log(np.abs(np.fft.fft(ch * np.exp(1j * pi * np.arange(256) / 256), axis=1)) ** 2 / TAU).mean(1)


LG = np.sort(np.concatenate([spectra(10000) for _ in range(20)]))
SS, TS = np.geomspace(.004, 1.5, 90), np.geomspace(8, 60, 120)          # s, and theta (1 - e^-s)
LT = -np.append(0, np.geomspace(.02, 120, 160))
XS = np.linspace(G2, 3 * G2, 400)


def far(r, shift=0.0):
    """Some |e| above gamma_2: psi is at most 1 - (1 - e^-s) min(1, max |e| / 2 gamma_2)."""
    w = 2 * r * (2 * XS[1:]) ** (r - 1) * (XS[1] - XS[0])
    return (w[None, :] * np.exp(-TS[:, None] * np.minimum(1, (XS[None, :-1] - shift) / (2 * G2)))).sum(1)


def ln_i(r):
    out = []
    for s in SS:
        th = TS / (1 - exp(-s))
        def side(p):
            v = factorial(p) * np.ones_like(th)
            for i in range(1, p + 1):
                v = v * 2 * G2 / (th * (1 - exp(-s * i)))
            return v
        out.append(np.log(sum(comb(r, p) * side(p) * side(r - p) for p in range(r + 1)) + far(r)))
    return np.array(out)


def ln_i_t0(r, sd=16500.0):
    x, w = np.polynomial.hermite_e.hermegauss(24)
    w, e = w / w.sum(), np.linspace(-G2, G2, 2001 if r == 1 else 241)
    if r == 1:
        one, two = (np.abs(e[:, None] - sd * x[None, :]) * w).sum(1), 0 * e
    else:
        e1, e2 = np.meshgrid(e, e, indexing="ij")
        one, two = 0 * e1, 0 * e1
        for xi, wi in zip(x, w):
            a, b = e1 - sd * xi, e2 - sd * xi
            two = two + wi * np.where(a * b > 0, np.minimum(abs(a), abs(b)), 0)
            one = one + wi * np.where(a * b > 0, abs(abs(a) - abs(b)), abs(a) + abs(b))
    out = []
    for s in SS:
        l = np.log(1 - ((1 - exp(-s)) * one + (1 - exp(-2 * s)) * two) / (2 * G2)).ravel()
        out.append(np.log(np.array([np.exp(t * l).sum() for t in TS / (1 - exp(-s))]) * (e[1] - e[0]) ** r + far(r)))
    return np.array(out)


def ln_ball(n):
    return n / 2 * log(pi) - lgamma(n / 2 + 1)


def verifier(t, r, table, bits, is_joint, m1=4, m2=6, th0=.01, among=1, dep=False, only=None):
    if table is None:      # known places: each e has 2 gamma_2 inside its cell and 4 gamma_2 outside, and at most OMEGA lie outside
        v2 = np.full(len(LT), 256 * m2 * log(2 * G2) + log(sum(comb(256 * m2, i) * 2 ** i for i in range(OMEGA + 1))))
    else:
        th = TS[None, :] / (1 - np.exp(-SS))[:, None]
        v2 = np.array([(th * (OMEGA * r * SS[:, None] - lt + bits * log(2)) + 256 * m2 * table).min() for lt in LT])
    n = 256 * (m1 + m2)
    big = r * n
    ln_r = (r * 256 * m1 * log(2 * (G1 - BETA)) + v2 - ln_ball(big)) / big
    conv, lev = (r * ln_ball(n) - ln_ball(big)) / big, np.exp(LT)
    lr = ln_r[0] - .5 * log(t) - conv + np.append(np.arange(-.3, .6, .001), np.arange(.6, 4, .02))
    u = np.exp(2 * (ln_r[None, 1:] - lr[:-1, None] - conv)) / t * (big + 2) / big      # the left end of each step
    v = np.clip(1 - u, 0, th0)
    tail = np.log(np.minimum(1, ((lev[:-1] - lev[1:]) * np.exp(np.minimum(0, big / 2 * (np.log1p(-v) + u * v / (1 - v))))).sum(1) + lev[-1]))
    geo = min(m1 * log(r1) + m2 * log(r2) for r2, r1 in HARD) / (m1 + m2)
    qq = np.append([0, 1e-4, 1e-3, .004, .01, .02], np.arange(.04, 1.001, .04))
    low = np.quantile(LG, 1 - (1 - qq[:-1]) ** (1 / among))              # quantiles of the least of that many challenges
    best = 0
    for k0 in (only,) if only else (7.3, 7.4, 7.5, 7.6) if dep else (7.7, 7.8, 7.9, 8.0):
        x = xerr(k0, t if is_joint or dep else 1)
        k = -ndtri(exp(log_ndtr(-k0) / t)) if is_joint else k0
        pre = max(1 - x, 0) ** 2 if is_joint else max(1 - x, 0) ** t * max(1 - t * x, 0)
        if dep:
            pre = max(1 - x, 0) ** t * (.9999 / 1.0001) ** (2 * t) * max(1 - (1 + t * (t + 1) * 1e8) * t * EPS * 1e5 - t * x / .9999 ** 2, 0)
        tot = 0
        for q, w in zip(low, np.diff(qq)):
            b = (1 - th0) * n * np.exp(geo + .5 * log(TAU) + .5 * q - lr[1:])              # the right end
            tot += w * exp(max((t * r * (b * b / 2 + log_ndtr(-k - b) - log_ndtr(-k)) + tail).max(), tail[-1]))
        best = max(best, pre / tot ** (1 / r))
    return best


print("Theorem 6")
check("mean of ln(|c|^2 / tau) over the roots: -0.57", abs(LG.mean() + (.5 if CONTROLS else .57)) < .01, f"{LG.mean():.3f}")
T1, T2, T3, U1, U2 = ln_i(1), ln_i(2), ln_i(3), ln_i_t0(1), ln_i_t0(2)
for name, tabs, bits, j, printed in (("plain", ((1, T1),), 0, False, (8.5, 40, 240)), ("plain, c t0 counted", ((1, U1),), 0, False, (13, 85, 690)),
                                     ("plain, 2^12 points", ((2, T2), (3, T3)), 12, False, (5.7, 21, 95)), ("checked", ((1, T1),), 0, True, (1.8, 2.4, 3.0))):
    for t, a in zip((9, 13, 17), printed):
        at_least(f"T = {t}, {name}", max(verifier(t, r, tab, bits, j) for r, tab in tabs), a)
for bits, a, b in ((3, 155, 300), (5, 135, 230), (12, 95, 130), (16, 80, 105), (21, 70, 87)):
    at_least(f"T = 17, 2^{bits} points", max(verifier(17, 2, T2, bits, False), verifier(17, 3, T3, bits, False)), a)
    at_least(f"T = 17, 2^{bits} points, c t0 counted", verifier(17, 2, U2, bits, False), b)
at_least("T = 17, all eleven polynomials", verifier(17, 1, T1, 0, False, m1=5), 170)
for t, a, b in ((9, 2.0, 2.1), (13, 3.5, 3.7), (17, 6.5, 7.0)):
    x = verifier(t, 1, None, 0, False)
    y, m1, m2 = max((verifier(t, 1, None, 0, False, m1, m2, th0, only=k0), m1, m2) for m1 in range(6) for m2 in range(6 - m1, 7)
                    for th0 in (.01, .006, .003, .001) for k0 in (7.3, 7.4, 7.5, 7.6, 7.7, 7.8))
    check(f"T = {t}, pieces know the places of w: about {a} on 4 and 6 polynomials, and {b} at the best choice", abs(x / a - 1) < .02 and abs(y / b - 1) < .02, f"{x:.2f}; {y:.2f} on {m1} and {m2}")
for bits, a in ((3, 125), (12, 52)):
    at_least(f"T = 17, 2^{bits} points, a rule that reads the challenges", max(verifier(17, 2, T2, bits, False, among=2 ** bits), verifier(17, 3, T3, bits, False, among=2 ** bits)), a)
for t, a in zip((9, 13, 17), (7.8, 34, 185)):
    at_least(f"T = {t}, dependent shares", verifier(t, 1, T1, 0, False, dep=True), a)
at_least("T = 17, dependent shares, 2^12 points", max(verifier(17, 2, T2, 12, False, dep=True), verifier(17, 3, T3, 12, False, dep=True)), 75)
at_least("T = 17, dependent shares, 2^2 points", max(verifier(17, 2, T2, 2, False, dep=True), verifier(17, 3, T3, 2, False, dep=True)), 135)
for bits, dep, k0, a in ((5, False, 7.8, 135), (2, True, 7.5, 135)):
    grid = np.unique(np.append(np.arange(max(0, bits - 1.5), bits + 1.5, 1 / 16), np.arange(0, 30, .5)))
    cnt = np.array([max(verifier(17, r, tab, g, False, dep=dep, only=k0) for r, tab in ((1, T1), (2, T2), (3, T3))) for g in grid])
    chi = 2.0 ** -grid                                   # on a step the map lies under chi over the count at the smaller chance
    xs, ys, x0 = np.append(chi, 0), np.append(chi[:-1] / np.maximum(cnt[1:], 1e-9), [chi[-1], chi[-1]]), 2.0 ** -bits
    lo, hi = xs <= x0, xs >= x0
    wt = (x0 - xs[lo][:, None]) / np.maximum(xs[hi][None, :] - xs[lo][:, None], 1e-300)
    at_least(f"T = 17, 2^{bits} points of any chances" + (", dependent shares" if dep else ""), x0 / (ys[lo][:, None] + (ys[hi][None, :] - ys[lo][:, None]) * wt).max(), a)

print("Lemma 8 and section 6")
geo = exp(min(5 * log(r1) + 6 * log(r2) for r2, r1 in HARD) / 11 - (5 * log(S1) + 6 * log(S2)) / 11) * sqrt(2816 * TAU)
check("b at the reference widths, by geometric means: 0.0140", abs(geo * exp(LG.mean() / 2) / (.016 if CONTROLS else .0140) - 1) < .01, f"{geo * exp(LG.mean() / 2):.5f}")
top = (2.0 if CONTROLS else 7.4) * .6 * 2 ** (-1 / 2816)
line = exp(1.48) * (1 + 1.48 * (log(60000) + .5))
check("the tangent at b = 0.2 stays under the flat part, down to noise of deviation 1", exp(top) > line, f"{line:.1f} under {exp(top):.1f}")
check("n ln(1 + (8.01 b - b^2) / n) is at least 7.4 b up to b = 0.6, and K = 8.01 keeps the factor", all(2816 * log(1 + (8.01 * b - b * b) / 2816) >= 7.4 * b for b in np.linspace(0, .6, 61)) and 1 / .99 + EPS / (.01 * exp(log_ndtr(-8.01))) < 1.021, f"{1 / .99 + EPS / (.01 * exp(log_ndtr(-8.01))):.4f}")


def cap(phi):
    return .5 * betainc(255 / 2, .5, sin(phi) ** 2)


def sphere(t):
    best = 0
    for ld in np.arange(-40, -26, .25):
        p0 = brentq(lambda p: log(cap(p)) - ld, .3, 1.5)
        p1 = brentq(lambda p: (cos(p) + B0 * sqrt(t) / 16) / sin(p) - cos(p0) / sin(p0), p0, 1.56)
        best = max(best, max(max((1 - x) * (cap(p1) / exp(ld) - EPS / (x * exp(ld))), 0) ** t for x in np.geomspace(1e-4, .05, 60)))
    return best


def ln_m(a):
    e, s = np.append(1.0, np.zeros(TAU)), 0.0
    for xi in np.cosh(a):
        e[1:] = e[1:] + xi * e[:-1]
        s, e = s + log(e.max()), e / e.max()
    return s + log(e[TAU]) - log(comb(256, TAU))


def slope(a, ld):
    a, h = a / np.linalg.norm(a) * sqrt(256 / TAU), 1e-3
    def tail(l):
        k0, k1, k2 = ln_m((l - h) * a), ln_m(l * a), ln_m((l + h) * a)
        return k1 - l * (k2 - k0) / (2 * h) - log(l * sqrt(2 * pi * (k2 - 2 * k1 + k0) / h ** 2))
    l = brentq(lambda l: tail(l) - ld, 3, next(u for u in np.arange(6, 30, .5) if tail(u) < ld))
    k2 = (ln_m((l + h) * a) - 2 * ln_m(l * a) + ln_m((l - h) * a)) / h ** 2
    x = np.cosh(l * a)
    w = brentq(lambda w: (w * x / (1 + w * x)).sum() - TAU, 1e-9, 10)
    m = w * x / (1 + w * x) * np.tanh(l * a)
    return (l + 1 / (l * k2)) * (1 - m @ m / TAU)


for t, a in ((9, 55), (13, 1100), (17, 37000)):
    at_least(f"T = {t}, pieces that read the key, challenges on a sphere", sphere(t), a)
sl = np.mean([slope(rng.standard_normal(256), log(EPS) + 9) for _ in range(12)])
check("slope on real challenges near 7.7", abs(sl - 7.7) < .15, f"{sl:.2f}")


def ball(s, w):
    """Attempts of 17 pieces that are uniform on balls of unit covariance and keep an inner ball of e^-m times the volume, for squared shifts s of weights w.
    The error is the share of the inner ball outside the shifted outer one: a cap of the first less a cap of the second, cut by the plane through their common sphere."""
    n, b = N1 + N2, np.sqrt(s)
    cap = lambda height, radius2: betainc((n + 1) / 2, .5, 1 - height ** 2 / radius2) / 2

    def miss(m):
        outer, inner = n + 2, (n + 2) * exp(-2 * m / n)
        a = (outer - inner - s) / (2 * b)
        return w @ (cap(a, inner) - exp(m) * cap(a + b, outer))
    return exp(17 * brentq(lambda m: log(miss(m) / EPS), .3, 1.2))


def block(n, rho, sigma):
    """On a flat spectrum the squared shift on a block is a scaled chi-square, as in reject_talk.py: values and weights."""
    y = n + np.linspace(-9, 9, 73) * sqrt(2 * n)
    w = np.exp((n / 2 - 1) * np.log(y / n) - (y - n) / 2)
    return 17 * TAU * (rho / sigma) ** 2 * y, w / w.sum()


(s1, w1), (s2, w2) = block(N1, 6.3, S1), block(N2, 1.41, S2)      # the hard pair that gives B0
one, flat = ball(np.array([17 * B0 * B0]), np.ones(1)), ball(np.add.outer(s1, s2).ravel(), np.outer(w1, w2).ravel())
check("balls that keep an inner ball, T = 17: about 200,000 on a flat spectrum, and fewer on shifts of one length", abs(flat / 2e5 - 1) < .025 and one < flat, f"{flat:.4g}, {one:.4g}")

print("Toys")
worst = 0
pu = np.array([1e-6, .02, .2, .56 - 2e-6, .2, .02, 1e-6])
for trial in range(12):
    f = np.convolve(rng.random(24) ** 2, np.ones(9))
    f, e = f / f.sum(), 1e-5
    z = len(f) + 6
    sh = np.array([np.roll(np.append(f, np.zeros(6)), u) for u in range(7)])
    nv = 15 * z                                        # F (7 z), G (z), |F - G| (7 z)
    cost = np.zeros(nv)
    cost[:7 * z] = -np.repeat(pu, z)
    eye = np.eye(7 * z)
    gcol = np.tile(np.eye(z), (7, 1))
    rows = np.vstack([np.hstack([eye, -gcol, -eye]), np.hstack([-eye, gcol, -eye]), np.hstack([e * cost[:7 * z], np.zeros(z), np.repeat(pu, z)])[None, :]])
    p = -linprog(cost, A_ub=rows, b_ub=np.zeros(len(rows)), bounds=[(0, v) for v in sh.ravel()] + [(0, None)] * (8 * z), method="highs").fun
    def env(d):
        o = np.argsort(sh, 0)
        c = np.cumsum(pu[o], 0)
        return (np.take_along_axis(sh, o, 0) * np.clip(np.minimum(c, d) - (c - pu[o]), 0, None)).sum() / d
    bound = sh.min(0).sum() if CONTROLS else min(env(d) / (1 - sqrt(e) * (1 + d ** -.5)) ** 2 for d in (.003, .01, .02, .05))
    worst = max(worst, p / bound)
check("Theorem 2 on the integers: the best test of a linear program stays under the bound", worst <= 1, f"largest ratio {worst:.3f}")
worst, dim, k = 0, 40, 2.0
for trial in range(6):
    q = np.linalg.qr(rng.standard_normal((dim, dim)))[0]
    ev = rng.random(dim) ** 2 * .02
    hm, hb = q @ np.diag(ev) @ q.T, ev.max()
    for size in (12.5 * hb, .5, 1.0):
        a = (q[:, ev.argmax()] + .5 * q[:, ev.argmin()] if trial % 2 else rng.standard_normal(dim))
        a = a / np.linalg.norm(a) * size
        g = rng.standard_normal((300000, dim))
        ah = a + g @ hm
        est = np.mean(-(ah * g).sum(1) > k * np.linalg.norm(ah, axis=1)) / exp(log_ndtr(-k))
        lam = (1.5 if CONTROLS else 1) * hazard(k) / (size + K1 * hb)
        worst = max(worst, est / (np.prod(1 + 2 * lam * ev) ** -.5 * exp(lam * hb + (k * lam * hb) ** 2 / 8) + 1e-3))
check("Lemma 3 in 40 dimensions: sampled chances stay under the bound", worst <= 1, f"largest ratio {worst:.2f}")
ax = np.arange(256) - 128
xx, yy = np.meshgrid(ax, ax, indexing="ij")
ker = np.fft.fft2(np.fft.ifftshift(np.exp(-(xx ** 2 + yy ** 2) / 18.0)))
ker = ker / ker[0, 0]
def kept(s):
    return np.clip(1 - (1 - np.fft.ifft2(np.fft.fft2(s) * ker).real) / .05, 0, None).sum()
worst = 0
for trial in range(20):
    s = np.zeros((256, 256))
    for _ in range(rng.integers(1, 4)):
        x0, y0, w, h = rng.integers(60, 120), rng.integers(60, 120), rng.integers(20, 70), rng.integers(20, 70)
        s[x0:x0 + w, y0:y0 + h] = 1
    disc = np.zeros(256 * 256)
    disc[np.argsort((xx ** 2 + yy ** 2).ravel(), kind="stable")[:int(s.sum())]] = 1
    r = kept(s) / kept(disc.reshape(256, 256))
    worst = max(worst, 1 / r if CONTROLS else r)
check("Lemma 5 in the plane: no union of boxes keeps more than the disc of its area", worst <= 1, f"largest ratio {worst:.3f}")
print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
