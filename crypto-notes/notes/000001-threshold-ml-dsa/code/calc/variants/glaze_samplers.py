#!/usr/bin/env python3
"""The price of the samplers and of fixed point in proofs/glaze.md, Lemma 11, and the precision of the public rotation.
Run: python3 glaze_samplers.py   (from code/calc/variants; needs mpmath and numpy)

Parts: (A) the widths that Lemma 11 (b) needs on each row; (B) the rounding of deviation 16; (C) normals by inversion;
(D) the radius; (E) forward bounds on the errors of score and centre; (F) Lambda_s at the order a = 2^14 for Q_a = 2^72;
(G) the distance of the rotation from a Haar matrix; (H) the same figures on the rows of Table 3b, with the largest values
that the integer programs hold there; (I) the same on Table 3e. Divergences of Rime's sampler are read from glaze_nonce_sampler.out.
Each part but (D) has a control that must fail. The bounds on errors hold for all kept coins but those whose chances (C), (D) and (G) print.
"""
import os
import random
import re
from math import ceil, comb, exp, lgamma, log, log2, pi, sqrt

import numpy as np
from mpmath import mp, mpf

import _glaze_rows as gr
from _glaze_key_rows import ROWS as KEY_ROWS, read, rest

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.join(HERE, "..", "..", "glaze", "core", "src")
A = 2 ** 14
QA = 2.0 ** 72
U0 = log(2) / (3 * 2 ** 37)
R1 = 2.0 ** -14 / U0  # the dither's deviation in score units
BETA = 1 + 5 / 2 ** 12
KAPPA_MIN = 2.0 ** -10
mp.prec = 320


def table(name):
    text = open(os.path.join(CORE, "tables.rs")).read()
    return [int(x) for x in text.split("pub const " + name)[1].split("= [")[1].split("];")[0].replace(",", " ").split()]


def nonce_divergence():
    lines = [x for x in open(os.path.join(HERE, "glaze_nonce_sampler.out")) if re.match(r"\s*\d.* of .*2\^-[\d.]+\s*$", x)]
    assert all(x.split()[:3] == [str(r.t), "of", str(r.n)] for r, x in zip(ROWS, lines))
    assert [x.split(" | ")[0] for x in lines[len(ROWS):]] == [r.name for r in gr.TABLE_3B + gr.TABLE_3E]
    return {r: 2.0 ** float(x.split("2^")[-1]) for r, x in zip(ROWS + gr.TABLE_3B + gr.TABLE_3E, lines)}


def second_order(order, delta):
    """Divergence of this order of a ratio of mean 1 that lies within 1 +- delta."""
    return order * delta * delta / 2 * exp(order * delta)


RHO_MAX = table("HIGH")[-1] / 1024
ROWS = gr.table_3()
EIGHT = next(r for r in ROWS if (r.t, r.n) == (8, 8))

# (A) Widths.
print("(A) widths of Lemma 11 (b), in the convention s = sigma sqrt(2 pi), at epsilon = 2^-176")
eta = sqrt((log(2 * 2816) + 176 * log(2)) / pi)
width3 = sqrt(2 * pi) / sqrt(16.0 ** -2 + 1200.0 ** -2)
worst_ratio = 0
info = {}
for row in ROWS + gr.TABLE_3B + gr.TABLE_3E:
    s1, s2 = map(sqrt, row.draw_variances)
    info[row] = (s1, s2, sqrt(row.omega2), row.b / 10000)
for row in ROWS:
    s1, s2, omega, _ = info[row]
    worst_ratio = max(worst_ratio, s1 / s2)
least_first = lambda less: min(sqrt(r.omega2 * r.draw_variances[0]) for r in (row._replace(dev1=row.dev1 - less) for row in ROWS))
above_floor = lambda less: "holds" if least_first(less) >= 6877 > sqrt(32) * 1183 else "fails"
print("eta(Z^2816) <= %.3f; rounding width %.2f; largest sigma_1/sigma_2 %.4f, so eta(M Z^2816) <= %.2f against %.2f: %s"
      % (eta, 16 * sqrt(2 * pi), worst_ratio, worst_ratio * eta, width3, "holds" if worst_ratio * eta < width3 else "fails"))
print("least omega sigma_0,1 %.1f, against the floor 6877 of the proof, which lies above sqrt(32) 1183 = %.0f: %s" % (least_first(0), sqrt(32) * 1183, above_floor(0)))
print("control, first deviations lower by 100: least omega sigma_0,1 %.1f: %s" % (least_first(100), above_floor(100)))
print("control, a rounding of deviation 15: width %.2f against %.2f: %s"
      % (sqrt(2 * pi) / sqrt(15.0 ** -2 + 1200.0 ** -2), worst_ratio * eta, "holds" if sqrt(2 * pi) / sqrt(15.0 ** -2 + 1200.0 ** -2) > worst_ratio * eta else "fails"))
D_CONV = 4 * 2.0 ** -176

# (B) The rounding of deviation 16 around a real centre.
ONE, LN2 = 1 << 64, 12786308645202655660


def quot(a, b):
    return abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)


def fmul(a, b):
    return ((abs(a) * abs(b) + (1 << 63)) >> 64) * (1 if (a < 0) == (b < 0) else -1)


def fexp(x):
    n = quot(x + (LN2 // 2 if x >= 0 else -(LN2 // 2)), LN2)
    r = x - n * LN2
    term = total = ONE
    for k in range(1, 24):
        term = quot(fmul(term, r), k)
        total += term
    return total << n if n >= 0 else (total >> -n if n > -127 else 0)


def chebyshev(c, t):
    b1 = b2 = 0
    for k in range(len(c) - 1, 0, -1):
        b1, b2 = c[k] + (2 * t * b1 >> 112) - b2, b1
    return c[0] + (t * b1 >> 112) - b2


# The keep step: the series KEEP of tables.rs errs by 2^-75.8, its value is cut to 64 bits, f^2 is rounded, and the
# chance to keep is at least exp(-7/8 - 1/2048).
KEEP = table("KEEP")
delta_keep = (2.0 ** -64 + 2.0 ** -75.8 + 2.0 ** -100) / exp(-7 / 8 - 1 / 2048) + 2.0 ** -65 / 512
draws, seen = random.Random(16), 0
for _ in range(4000):
    y, f = draws.randrange(-224, 225), draws.randrange(-(ONE // 2), ONE // 2)
    keep = chebyshev(KEEP, (2 * y * f - fmul(f, f)) << 40) >> 48
    exact = mp.exp((2 * y * mpf(f) / ONE - (mpf(f) / ONE) ** 2 - 224) / 512)
    seen = max(seen, float(abs(mpf(keep) / ONE / exact - 1)))
norm16 = mp.nsum(lambda y: mp.exp(-y * y / 512), [-mp.inf, mp.inf])
q0 = {y: mp.exp(-mpf(y * y) / 512) / norm16 for y in range(-224, 225)}
tail = 2 * mp.nsum(lambda y: mp.exp(-(y - mpf(1) / 2) ** 2 / 512), [225, mp.inf]) / norm16
missing = (1 - sum(mp.floor(q * 2 ** 128) for q in q0.values()) / 2 ** 128) * mp.exp(mpf(224) / 512) + tail
d_round = (A - 0.5) / (A - 1) * (second_order(2 * A, 2 * delta_keep / (1 - delta_keep)) + float(-mp.log(1 - missing)))


def top_term(masses, total):
    """log2 of the largest term Q (P/Q)^a of the moment of order a, and the largest ratio P/Q."""
    best, ratio = -1e99, 0
    for y, m in masses.items():
        if m > 0:
            x = mpf(m) / total / q0[y]
            ratio = max(ratio, x)
            best = max(best, float(mp.log(q0[y], 2) + A * mp.log(x, 2)))
    return best, float(mp.log(ratio, 2))


weights = [fexp(quot(-(y * y * ONE), 512)) for y in range(-224, 225)]
acc, cdf = 0, [0]
for w in weights:
    acc += w
    cdf.append(min(acc * ONE // sum(weights), ONE))
old = {y: cdf[i + 1] - cdf[i] for i, y in enumerate(range(-224, 225))}
acc, cut = mpf(0), [0]
for y in range(-224, 225):
    acc += q0[y]
    cut.append(int(mp.floor(acc * 2 ** 128)))
sums = {y: cut[i + 1] - cut[i] for i, y in enumerate(range(-224, 225))}
floors = {y: int(mp.floor(q * 2 ** 128)) for y, q in q0.items()}
assert [floors[y] for y in range(225)] == table("ROUND")
print("(B) rounding: keep step within 2^%.2f relative (seen 2^%.2f in 4,000 draws); masses rounded down lack 2^%.2f; divergence 2^%.2f a value"
      % (log2(delta_keep), log2(seen), float(mp.log(missing, 2)), log2(d_round)))
for name, masses, total in (("masses rounded down at 128 bits, the table ROUND of tables.rs", floors, sum(floors.values())),
                            ("control, sums rounded down at 128 bits", sums, cut[-1]),
                            ("control, a table of 64 bits", old, ONE)):
    b, r = top_term(masses, total)
    print("    %s: largest log2 ratio %.3g, largest term of the moment 2^%.0f: %s" % (name, r, b, "priced" if b < 0 else "not priced"))

# (C) Normals by inversion: z = Phi^-1(1 - q) for q = 2^-l in [2^-96, 1/2], with a sign bit.
def z_of(l):
    z = mp.sqrt(2 * l * mp.log(2)) - mpf(1)
    for _ in range(60):
        tailq = mp.ncdf(-z)
        step = (mp.log(tailq) + l * mp.log(2)) * tailq / mp.npdf(z)
        z += step
        if abs(step) < mpf(2) ** -250:
            return z
    raise ArithmeticError(l)


def series_errors(f, terms):
    n = 72
    angle = [mp.pi * (2 * j + 1) / (2 * n) for j in range(n)]
    value = [f(mp.cos(a)) for a in angle]
    c = [mp.fsum(v * mp.cos(k * a) for v, a in zip(value, angle)) * (2 if k else 1) / n for k in range(n)]
    return {t: float(mp.fsum(abs(x) for x in c[t:64])) + t * 2.0 ** -113 for t in terms}


TERMS = (25, 32)
piece = [series_errors(lambda t, i=i: z_of(2 ** i * (3 + t) / 2), TERMS) for i in range(7)]
logs = series_errors(lambda x: -mp.log((3 + x) / 4, 2), TERMS)
mills = sqrt(pi / 2)
eps_n = {}
for t in TERMS:
    eps_n[t] = 2.0 ** -81 + max(p[t] for p in piece) + logs[t] * log(2) * mills + mills * 2.0 ** -96 + 2.0 ** -96
EPS_N = 2.0 ** -78
P_CUT = 2.0 ** -95
print("(C) normals by inversion, 80 bits after the point: error 2^%.1f with 32 terms (2^-78 asked: %s); control, 25 terms: 2^%.1f (%s); largest value %.2f"
      % (log2(eps_n[32]), "holds" if eps_n[32] <= EPS_N else "fails", log2(eps_n[25]), "holds" if eps_n[25] <= EPS_N else "fails", float(z_of(mpf(96)))))
eps_units = R1 * EPS_N + 2.0 ** -56
delta_dither = 2.0001 * eps_units + P_CUT + 2.0 ** -85
d_dither = (A - 0.5) / (A - 1) * (second_order(2 * A, delta_dither) + 2.0 ** -94.9)
rmax = sqrt(256 * log(2))
real = -128 + log2(sqrt(2 / R1 / rmax) / pi)
ideal = log2(exp(-rmax * rmax / 2) / sqrt(2 * pi) / R1)
print("    dither: cells within 1 +- 2^%.1f of the discrete Gaussian, divergence 2^%.2f a score" % (log2(delta_dither), log2(d_dither)))
print("    control, Box and Muller from 128 bits: the cell at |z| = %.2f has mass 2^%.1f against 2^%.1f, a term 2^%.0f: not priced"
      % (rmax, real, ideal, real + (A - 1) * (real - ideal)))
short = mp.gammainc(mpf(257) / 2, 0, 18, regularized=True)
long_ = min((1 - 2 * s) ** -128 * exp(-900 * s) for s in np.linspace(0.01, 0.49, 4000))
print("    a direction of norm under 6 has chance 2^%.1f; a draw n_0 with a part over 30 in the range of X has chance 2^%.1f"
      % (float(mp.log(short, 2)), log2(long_)))

# (D) The radius: within 2^-64 of the inverse at the drawn u (vectors/exact.txt of glaze/core); the cell of u adds width 2^-128 / f.
def density(r):
    return mp.exp(256 * mp.log(r) - r * r / 2 - mp.loggamma(mpf(257) / 2) - (mpf(257) / 2 - 1) * mp.log(2))


ends = [mpf(x) / 2 ** 64 for x in table("ENDS")]
worst_cell = max(2 ** -133 / density(ends[0]), 2 ** -138 / density(ends[63]))
lo, hi = ends[0], ends[1]
for _ in range(80):
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if 2 ** -133 / density(mid) > mpf(2) ** -68 else (lo, mid)
rare = mp.gammainc(mpf(257) / 2, 0, hi * hi / 2, regularized=True)
lo2, hi2 = ends[62], ends[63]
for _ in range(80):
    mid = (lo2 + hi2) / 2
    lo2, hi2 = (lo2, mid) if 2 ** -138 / density(mid) > mpf(2) ** -68 else (mid, hi2)
rare += mp.gammainc(mpf(257) / 2, lo2 * lo2 / 2, mp.inf, regularized=True)
print("(D) radius: the cell of u moves it by 2^%.1f at most, and by more than 2^-68 with chance 2^%.1f" % (float(mp.log(worst_cell, 2)), float(mp.log(rare, 2))))

# (E) Forward bounds on the errors of the latent, the score and the centre.
R_ROT = sqrt(128 * log(2))  # the largest radius of a pair of the rotation
START = 2.0 ** -21  # Newton's steps for kappa^-1 and phi start within this relative error


def errors(row, wide=True, radius=2.0 ** -64 + 2.0 ** -68, scale=None):
    s1, s2, omega, b = info[row]
    scale = scale or row.scale
    u80, u64 = 2.0 ** -80, 2.0 ** -64
    u = u80 if wide else u64
    eps = EPS_N if wide else 45 * u64  # the control takes only the error of ln at 64 bits, for a pair of radius 1
    direction = sqrt(257) * eps / 5.99 + (257 * 0.5 / 12 + 1) / 6 * u + sqrt(257) * u
    turn = sum(0.5 * sqrt(m) + (2 * R_ROT * sqrt(ceil(m / 2)) + 1) * 2.0 ** -12 for m in range(1, 258)) * u80
    if not wide:
        turn += 0.5 * sqrt(257) * u64
    dg = RHO_MAX * (direction + turn) + 0.5 * sqrt(257) * u + radius * 1.0001
    big_s = row.derived[1] / 2.0 ** 64
    arithmetic = RHO_MAX * u64 / big_s + 2 * u80 + 2.0 ** -88 if wide else (RHO_MAX + 3 + 2) * u64
    eta1 = b * dg + arithmetic
    gmax = b * b * sqrt(127) / row.fmt.spread
    xop = s1 * sqrt(gmax)
    e = 2.0 ** -81
    rk = 2.0 ** -88 / KAPPA_MIN + e * (1 + sqrt(gmax)) + START ** 4
    r2 = 2 * rk + e * gmax
    db = 2.0 ** -87 / KAPPA_MIN ** 2 + r2 + e
    ds = db / (2 * omega) * 1.0001 + 2.5 * e + 2.0 ** -88 + 3.4 * START ** 4
    dphi = ds + 3 * e + START ** 4 + r2 + gmax * e
    fold = scale * 2.0 ** -96 if scale > 1 else 0
    spot = scale * xop * 2.0 ** -89 if scale > 1 else 0
    parts = [s1 * dg,
             s1 * RHO_MAX * (rk + fold) + spot * RHO_MAX,
             s1 * 30 * (dphi + fold) + spot * 30 * sqrt(gmax),
             s1 * 32 * (2.0 ** -96 if wide else u64) / KAPPA_MIN,
             scale * xop * 16 * (256 * u80 if wide else 2 * (0.5 + 2.0 ** -9) * u64),
             sqrt(sum(row.sizes)) * 2.0 ** -65]
    return dg, eta1, sum(parts), rk, dphi


def shifts(eta1, eta2):
    return (2 * A - 1) * eta1 ** 2 / (2 * 2.0 ** -28), (2 * A - 1) * eta2 ** 2 / 512


# A play of key.rs (here design and starts in floating point, steps in integers) on dealt rests, to see the bounds on kappa^-1 and phi.
def mul_wide(a, b):
    out = [0] * 256
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            p = (abs(x) * abs(y) + (1 << 95)) >> 96
            p = p if (x < 0) == (y < 0) else -p
            if i + j < 256:
                out[i + j] += p
            else:
                out[i + j - 256] -= p
    return out


ANG = np.pi * (np.outer(2 * np.arange(256) + 1, np.arange(256)) % 1024) / 256
COS = np.cos(ANG)
EXACT_COS = [mp.cos(mp.pi * j / 256) for j in range(512)]


def at_roots(a, den):
    return [mp.fsum(x * EXACT_COS[((2 * k + 1) * i) % 512] for i, x in enumerate(a)) / den for k in range(128)]


def play(row, seed, steps=2):
    var = [(v.numerator, v.denominator) for v in row.draw_variances]
    rng, l, d = random.Random(seed), row.fmt.l, row.scale
    wider = sqrt(rest(row.t, row.n, *read(KEY_ROWS[row.t, row.n]), signers=row.signers)) if row.n > row.t else 1
    x = [[round(rng.gauss(0, d * wider * row.widths[j >= l] / 1000)) for _ in range(256)] for j in range(l + row.fmt.k)]
    sums = [[0] * 256, [0] * 256]
    for j in range(len(x)):
        full = np.convolve(np.array(x[j], dtype=object), np.array([x[j][0]] + [-v for v in x[j][:0:-1]], dtype=object))
        for i, v in enumerate(full):
            sums[j >= l][i % 256] += v if i < 256 else -v
    g = [sum(quot(sums[p][i] * var[p][1] << 96, var[p][0] * d * d) for p in range(2)) for i in range(256)]
    big, omega2 = row.derived[1], float(row.omega2)
    gv = COS @ np.array([v / 2.0 ** 96 for v in g])
    target = big / ONE * np.sqrt(np.maximum(gv, 0) / (1 - omega2))
    kf = COS.T @ target / 256
    kappa = [0] * 256
    kappa[0] = round(kf[0])
    for i in range(1, 128):
        kappa[i] = round(min(max(kf[i], -364), 364))
        kappa[256 - i] = -kappa[i]
    kappa[0] += ceil(max(0, max(target * (1 + 1e-9) - COS @ np.array(kappa, dtype=float)))) + 1
    start = lambda a, f: [int(v * 2.0 ** 96) for v in COS.T @ f(COS @ np.array([y / 2.0 ** 96 for y in a])) / 256]
    neg = lambda a, c: [c - a[0]] + [-v for v in a[1:]]
    kr = [quot((k << 96) * ONE, big) for k in kappa]
    inv = start(kr, lambda v: 1 / v)
    for _ in range(steps):
        inv = mul_wide(inv, neg(mul_wide(kr, inv), 2 << 96))
    inv2 = mul_wide(inv, inv)
    b = neg(mul_wide(g, inv2), 1 << 96)
    r = start(b, lambda v: 1 / np.sqrt(v))
    for _ in range(steps):
        r = [v >> 1 for v in mul_wide(r, neg(mul_wide(b, mul_wide(r, r)), 3 << 96))]
    s = mul_wide(b, r)
    s[0] += 1 << 96
    w = start(s, lambda v: 1 / v)
    for _ in range(steps):
        w = mul_wide(w, neg(mul_wide(s, w), 2 << 96))
    phi = mul_wide(inv2, w)
    if d > 1:  # both carry 1 / scale
        fold = lambda a: [quot(abs(v) * ((1 << 96) // d) + (1 << 95), 1 << 96) * (1 if v >= 0 else -1) for v in a]
        inv, phi = fold(inv), fold(phi)
    kx = at_roots(kappa, mpf(big) / ONE)
    gx = [a * var[0][1] / var[0][0] + c * var[1][1] / var[1][0] for a, c in zip(at_roots(sums[0], d * d), at_roots(sums[1], d * d))]
    ix, px = at_roots(inv, mpf(2) ** 96 / d), at_roots(phi, mpf(2) ** 96 / d)
    err_k = max(abs(a * c - 1) for a, c in zip(kx, ix))
    err_p = max(abs(gg * pp - (1 - mp.sqrt(1 - gg / kk ** 2))) for gg, pp, kk in zip(gx, px, kx))
    return float(err_k), float(err_p), float(min(kx))


bound = errors(EIGHT)
seen = [play(EIGHT, seed) for seed in (1, 2)]
bare = play(EIGHT, 1, steps=0)
print("(E) 8 of 8, two dealt rests: kappa^-1 within 2^%.1f (bound 2^%.1f), Gamma phi within 2^%.1f (bound 2^%.1f), least kappa 2^%.1f (floor 2^-10)"
      % (log2(max(s[0] for s in seen)), log2(bound[3]), log2(max(s[1] for s in seen)), log2(bound[4]), log2(min(s[2] for s in seen))))
print("    with no step of Newton, the start: 2^%.1f and 2^%.1f (2^-21 asked); as a control they exceed the bounds: %s"
      % (log2(bare[0]), log2(bare[1]), "seen" if bare[0] > bound[3] and bare[1] > bound[4] else "not seen"))

# (F) Lambda_s.
print("(F) row      h   |dg|     eta_1    eta_2    n_0      rounding centre   score    per attempt  Lambda_s (nat)  bits with the power   control, 64 bits: Lambda_s")
n0 = nonce_divergence()
AGAIN = {"65": 2.0 ** -12, "87": 2.0 ** -11.9}  # a bound on the chance that a nonce is drawn again


def price(row, wide):
    h, size = row.honest[-1], sum(row.sizes)
    dg, e1, e2, _, _ = errors(row, wide)
    d1, d2 = shifts(e1, e2)
    f1, f2 = shifts(*errors(row, wide, radius=2.0 ** -64 + float(worst_cell))[1:3])
    seldom = float(rare) * np.expm1(min((A - 1) * (f1 + f2 * 1.001), 700.0)) / (A - 1)
    nonce = (n0[row] + size * d_round + d2 + D_CONV) / (1 - AGAIN[row.fmt.name])
    attempt = nonce + d_dither + d1 + 257 * P_CUT * 1.0001 + seldom
    total = h * QA * attempt + comb(h, 2) * QA * row.sizes[0] * 2.0 ** -105.1 + 2.0 ** -74
    return dg, e1, e2, d1, d2, attempt, total


def asked_price(rows):
    """The price of an attempt at the hypotheses eta_1 = 2^-65 and eta_2 = 2^-44."""
    return max((n0[r] + sum(r.sizes) * d_round + shifts(0, 2.0 ** -44)[1] + D_CONV) / (1 - AGAIN[r.fmt.name]) for r in rows) \
        + d_dither + shifts(2.0 ** -65, 0)[0] + 257 * P_CUT


worst = 0
for row in ROWS:
    dg, e1, e2, d1, d2, attempt, total = price(row, True)
    worst = max(worst, total)
    print("    %2d of %-2d %d   2^%.2f 2^%.2f 2^%.2f 2^%.1f  2^%.1f  2^%.1f  2^%.1f  2^%.2f     %.4f          %.3f                 %.3g"
          % (row.t, row.n, row.honest[-1], log2(dg), log2(e1), log2(e2), log2(n0[row]), log2(2816 * d_round), log2(d2), log2(d1 + d_dither),
             log2(attempt), total, total / log(2) + 192 / A, price(row, False)[6]))
print("    largest Lambda_s %.4f nat; at the hypotheses eta_1 = 2^-65 and eta_2 = 2^-44 of Lemma 11 an attempt costs 2^%.2f"
      % (worst, log2(asked_price(ROWS))))

# (G) The rotation, for a form (bits of lnf and cossin, terms of lnf, bits dropped in Rounded, redraw below 2^cut).
def lnf_bound(bits, terms, exponents):
    err, total, term = 0.0, 0.0, 1 / 3
    for k in range(terms):
        total += err / (2 * k + 1) + 1
        err = err / 9 + term * 0.5 + 0.5
        term /= 9
    rest = 2 * 3.0 ** -(2 * terms + 1) / (2 * terms + 1) * 9 / 8 * 2.0 ** bits
    return (2 * total + 2.25 + 1 + rest + exponents * 0.5) * 2.0 ** -bits


def cossin_bound(bits):
    a, err, total, term = pi / 4, 0.0, 0.0, 1.0
    for k in range(1, 9):
        err = (a * a * err + term * 0.5 + 0.5) / ((2 * k - 1) * (2 * k)) + 1
        term *= a * a / ((2 * k - 1) * (2 * k))
        total += err
    return (total + 0.5 + 0.5 / 8) * 2.0 ** -bits + a ** 18 / exp(lgamma(19))


def lnf(x, bits, terms):
    mul = lambda a, b: (a * b + (1 << (bits - 1))) >> bits
    e = x.bit_length() - 1
    m = (x << bits) >> e
    t = ((m - (1 << bits)) << bits) // (m + (1 << bits))
    t2, term, s = mul(t, t), t, 0
    for k in range(terms):
        s += term // (2 * k + 1)
        term = mul(term, t2)
    return 2 * s + (e - 64) * int(mp.nint(mp.log(2) * 2 ** bits))


KEPT = {m: float(mp.gammainc(mpf(m) / 2, mpf(m) / 8 + mpf(1) / 10 ** 4, mp.inf, regularized=True)) - 2.0 ** -28 for m in range(1, 258)}
PAIRS = sum(ceil(m / 2) for m in range(1, 258))
SQUARES = 37600.0  # the squared radii of all kept pairs sum to less, except with chance at most 2^squares_chance
squares_chance = (-PAIRS * (SQUARES / (2 * PAIRS) - 1 - log(SQUARES / (2 * PAIRS))) - sum(log(k) for k in KEPT.values())) / log(2)
chi2 = lambda m, x: exp((m / 2 - 1) * log(x) - x / 2 - lgamma(m / 2) - m / 2 * log(2))


def rotation(name, bits, terms, down_bits, cut):
    unit, top = 2.0 ** -bits, sqrt(2 * (64 - cut) * log(2))
    d_ln = lnf_bound(bits, terms, 64 - cut) + 2.0 ** -56  # with 1/x for u >= 2^-8
    d_cs = cossin_bound(bits)
    seen = max(abs(mpf(lnf(x, bits, terms)) / 2 ** bits - mp.log(mpf(x) / 2 ** 64))
               for x in [draws.getrandbits(64 - k % 36) | 1 << (63 - k % 36) for k in range(3000)])
    least = lambda m: sqrt(m / 2) * (1 - 2.0 ** -22) - 2.0 ** -28  # a floor on the norm of w_t, from the rule on norms
    down = sum(2 * sqrt(m) * 2.0 ** (down_bits - 29) / least(m) for m in range(1, 258))
    round28 = sum(2 * (2 * sqrt(m) + 1) * 2.0 ** -29 / least(m) for m in range(1, 258))
    # Errors in proportion to the radii: cossin, the cut angle, and 1/x for u < 2^-8. The radii of a vector have sum of
    # squares under |x|^2 + top^2, and |w| >= sqrt(2) |x|. A second factor 2 covers the rounded norm.
    slope = sqrt(2) * d_cs + 2 * pi * unit + 2 * 2.0 ** -cut / top ** 2
    radial = sum(2 * 2 * 1.01 * slope * sqrt(1 + 4 * top ** 2 / m) / sqrt(2) for m in range(1, 258))
    small = sum(2 * (4 * sqrt(m + 1) * unit + 2.01 * (m + 1) * d_ln / sqrt(m)) / least(m) for m in range(1, 258))
    small += sum(2 * 2 * d_ln / 0.49 / least(m) for m in (1, 2))
    # A pair of radius r errs by min(sqrt(2 d), 2 d / r); Chernoff's bound on the weighted sum, by upper sums.
    edges = np.concatenate(([0.0], np.geomspace(sqrt(2 * d_ln), 12.0, 6000)))
    mass = np.append(np.exp(-edges[:-1] ** 2 / 2) - np.exp(-edges[1:] ** 2 / 2), exp(-72.0))
    mass[:-1] = np.where(edges[1:] < 1e-3, (edges[1:] ** 2 - edges[:-1] ** 2) / 2, mass[:-1])
    size = 1.0001 * np.append(np.minimum(sqrt(2 * d_ln), 2 * d_ln / np.maximum(edges[:-1], 1e-300)), 2 * d_ln / 12)

    def log_moment(lam):
        total = 0.0
        for m in range(3, 258):
            one = float((mass * np.expm1(lam * 2 / least(m) * size)).sum())
            total += log(1 + np.expm1(min(ceil(m / 2) * log(1 + one), 700.0)) / KEPT[m])
        return total

    near_zero = min((log_moment(lam) + 170 * log(2)) / lam for lam in np.geomspace(4, 40, 40) / sqrt(2 * d_ln))
    lengths = 257 * 258 / 2
    program = (2.002 * 2.0 ** (28 - down_bits) * sqrt(SQUARES * lengths) + lengths) * 2.0 ** -60 + lengths * 2.0 ** -41
    entry = ((2.002 * 2.0 ** (28 - down_bits) * sqrt(SQUARES * 257) + 2760) * 2.0 ** -60 + 1380 * 2.0 ** -40) * 2 ** 14
    haar = round28 + radial + small + near_zero
    delta0 = haar + down + program
    law = 0.0
    for m in range(1, 258):
        gap = (m + 1) * (d_ln + 2 * unit) + 1.01 * m * 2.0 ** -29 + (m / 2 + 2 * top ** 2) * slope
        assert gap < 2e-4
        law += (2 * gap * max(chi2(m, m / 4 - gap), chi2(m, m / 4 + gap)) + ceil(m / 2) * 2.0 ** (cut - 64)) / KEPT[m]
    print("  %s: lnf within 2^%.2f (seen 2^%.2f), cossin within 2^%.2f" % (name, log2(d_ln), float(mp.log(seen, 2)), log2(d_cs)))
    print("    O from a Haar matrix 2^%.2f: entries at 28 bits 2^%.2f, terms in the radii 2^%.2f, small terms 2^%.2f, radii near 0 2^%.2f"
          % (log2(haar), log2(round28), log2(radial), log2(small), log2(near_zero)))
    print("    reflections in w_t from O 2^%.2f; the program Rounded 2^%.2f (each entry within %.4f on the scale 2^14); in all %.2e = 2^%.2f"
          % (log2(down), log2(program), entry, delta0, log2(delta0)))
    print("    the law of the kept coins is within a factor 1 + 2^%.1f of one with uniform directions" % log2(np.expm1(law)))
    moves = [RHO_MAX * r.b / 10000 * BETA * delta0 for r in ROWS]
    print("    move of a score from %.1e to %.1e nat; against a room of 2.0e-4: %s; of 7.0e-4: %s"
          % (min(moves), max(moves), "holds" if max(moves) <= 2e-4 else "fails", "holds" if max(moves) <= 7e-4 else "fails"))
    return delta0


print("(G) rotation, in operator norm, but with chance 2^-170 for the radii near 0 and 2^%.0f for the sum of squared radii" % squares_chance)
asked = rotation("48 bits, 16 terms, w_t = v_t / 2^3, redraw below 2^28", 48, 16, 3, 28)
rotation("control, 40 bits, 14 terms, w_t = v_t / 2^3, redraw below 2^28", 40, 14, 3, 28)
rotation("control, 40 bits, 14 terms, w_t = v_t / 2^6, redraw below 2^28", 40, 14, 6, 28)
room = 2.0e-4 / (RHO_MAX * 0.157 * BETA) - asked
xs = [x for x in range(1, 40000) if 2 * sqrt(2) * log(1 + 1 / x) / (2 * (64 * log(2) - log(x))) > room]
print("  control, no redraw: one pair with u64 <= %d in a vector of length 3 to 10 takes the bound past 2.0e-4 at 14 of 20, chance 2^%.0f against 2^-160: fails"
      % (max(xs), log2(sum(ceil(m / 2) for m in range(3, 11)) * max(xs) * 2.0 ** -64)))

# (H) The rows of Table 3b.
print("(H) Table 3b: row | h | scale | sigma_1/sigma_2 times eta(Z^n), against %.2f | omega | log2 of eta_1, eta_2 | of the prices: n_0, rounding,"
      " centre, score, attempt | Lambda_s (nat) | bits with the power | control, 64 bits | move of a score (nat)" % width3)


def larger(rows, limits, centre):
    """Prints the figures of the rows. Returns whether they meet their bounds, and the largest Lambda_s."""
    good, worst = True, 0
    for row in rows:
        s1, s2, omega, b = info[row]
        size = sum(row.sizes)
        lattice = s1 / s2 * sqrt((log(2 * size) + 176 * log(2)) / pi)
        dg, e1, e2, d1, d2, attempt, total = price(row, True)
        move, worst = RHO_MAX * b * BETA * asked, max(worst, total)
        smooth, ratio, first = limits[row.fmt]
        good &= lattice <= smooth * ratio < width3 and s1 / s2 <= ratio and omega * s1 >= first > sqrt(32) * row.fmt.smooth
        good &= e1 <= 2.0 ** -66 and e2 <= 2.0 ** centre and move <= 7.8e-5 and price(row, False)[6] > 1
        print("    %s | %d | %d | %.2f | %.4f | %.2f, %.2f | %.1f, %.1f, %.1f, %.1f, %.2f | %.4f | %.3f | %.3g | %.1e"
              % (row.name, row.honest[-1], row.scale, lattice, omega, log2(e1), log2(e2), log2(n0[row]), log2(size * d_round), log2(d2),
                 log2(d1 + d_dither), log2(attempt), total, total / log(2) + 192 / A, price(row, False)[6], move))
    return good, worst


good, worst = larger(gr.TABLE_3B, {gr.F65: (6.45, 5.83, 6750), gr.F87: (6.46, 5.59, 6175)}, -44.4)
each = asked_price(gr.TABLE_3B)
top = 9 * QA * 2.0 ** -80.8 + comb(9, 2) * QA * 1792 * 2.0 ** -105.1 + 2.0 ** -73.9
good &= each + 2.0 ** -98 + 2.0 ** -97.5 <= 2.0 ** -80.8
print("    largest Lambda_s %.4f nat; at eta_1 = 2^-65 and eta_2 = 2^-44 an attempt costs 2^%.2f; at 2^-80.8 and h = 9, Lambda_s is %.4f nat,"
      " %.3f bit with the power" % (worst, log2(each), top, top / log(2) + 192 / A))
print("    eta(Z^3840) <= %.3f; eta_1 <= 2^-66, eta_2 <= 2^-44.4, the widths of Lemma 11 (b) and the price 2^-80.8: %s"
      % (sqrt((log(2 * 3840) + 176 * log(2)) / pi), "hold" if good else "FAIL"))
big_row = max(gr.TABLE_3B, key=lambda r: errors(r)[2])
over = next(d for d in range(2520, 10 ** 6, 10) if errors(big_row, scale=d)[2] > 2.0 ** -44)
print("    control, the row with the largest eta_2 (%s): it passes 2^-44 from a scale of %d on; at lcm(1..11) = 27720 it is 2^%.2f"
      % (big_row.name, over, log2(errors(big_row, scale=27720)[2])))
for k in (6, 8):
    again = -np.expm1(256 * k * np.log1p(-1 / gr.Q))
    print("    a nonce with %d rows is drawn again with chance 2^%.4f: under 2^-12: %s; under 2^-11.9: %s" % (k, log2(again), again < 2.0 ** -12, again < 2.0 ** -11.9))


def played(row):
    bound, seen, bare = errors(row), [play(row, seed) for seed in (1, 2)], play(row, 1, steps=0)
    fold, top_kappa = row.scale * 2.0 ** -96, info[row][3] * sqrt(sqrt(127) / row.fmt.spread)
    limits = (bound[3] + fold + row.scale * 2.0 ** -89 * top_kappa, bound[4] + fold + row.scale * 2.0 ** -89 * top_kappa ** 2)
    print("    %s, two rests on the scale %d: kappa^-1 within 2^%.1f (bound 2^%.1f), Gamma phi within 2^%.1f (bound 2^%.1f), least kappa 2^%.1f;"
          " with no step of Newton 2^%.1f and 2^%.1f, over the bounds: %s"
          % (row.name, row.scale, log2(max(s[0] for s in seen)), log2(limits[0]), log2(max(s[1] for s in seen)), log2(limits[1]),
             log2(min(s[2] for s in seen)), log2(bare[0]), log2(bare[1]), "seen" if bare[0] > limits[0] and bare[1] > limits[1] else "not seen"))


for row in (gr.TABLE_3B[2], min(gr.TABLE_3B, key=lambda r: r.b)):
    played(row)
# Sizes of the integers of key.rs and nonce.rs for a rest that passed the check and any output of the sampler (12.7 deviations),
# by the Cauchy-Schwarz inequality on each partial sum. The share sums all pieces of a party at their largest.
def integers(rows, over):
    sizes = {}
    for row in rows:
        s1, s2, _, b = info[row]
        d, n_max, gmax = row.scale, 12.7 * sqrt(sum(row.sizes)), b * b * sqrt(127) / row.fmt.spread
        x_norm, w_norm = s1 * b / sqrt(row.fmt.tau), sqrt(gmax) * n_max
        alpha = float(read(KEY_ROWS[row.t, row.n])[0]) if row.n > row.t else 1
        t = row.signers
        for name, value, cap in (("scaled rest", d * x_norm, 63),
                                 ("scaled share", d * comb(row.n - 1, row.t - 1) * 12.7 * sqrt(alpha) * row.widths[0] / 1000, 63),
                                 ("sum of x* n_0", d * x_norm * s1 * n_max * sqrt(row.fmt.l), 127),
                                 ("12 T 2^96", 12 * t * 2.0 ** 96, 127),
                                 ("variance times scale^2", 12.0 * max(row.dev1, row.dev2) ** 2 * d * d, 127),
                                 ("w", w_norm * 2.0 ** 96, 127),
                                 ("phi w", w_norm / KAPPA_MIN ** 2 * 2.0 ** 96, 127),
                                 ("x h", x_norm * (RHO_MAX / KAPPA_MIN + w_norm / KAPPA_MIN ** 2) * 2.0 ** 80, 127)):
            sizes[name] = (max(sizes.get(name, (0, 0))[0], log2(value)), cap)
    print("    largest integers over " + over + ", in bits, against their room: " + ", ".join("%s %.1f of %d" % (k, v, c) for k, (v, c) in sizes.items())
          + (": all fit" if all(v < c for v, c in sizes.values()) else ": OVER"))


integers(ROWS + gr.TABLE_3B, "both tables")

# (I) The rows of Table 3e.
print("(I) Table 3e, in the columns of (H)")
good, worst = larger(gr.TABLE_3E, {gr.F65: (6.45, 5.79, 6890), gr.F87: (6.46, 5.84, 6540)}, -44.2)
each = asked_price(gr.TABLE_3E)
top = 3 * QA * 2.0 ** -80.7 + comb(3, 2) * QA * 1792 * 2.0 ** -105.1 + 2.0 ** -73.9
good &= each + 2.0 ** -98 + 2.0 ** -97.5 <= 2.0 ** -80.7 and top <= 0.008
print("    largest Lambda_s %.4f nat; at eta_1 = 2^-65 and eta_2 = 2^-44 an attempt costs 2^%.2f; at 2^-80.7 and h = 3, Lambda_s is %.4f nat"
      % (worst, log2(each), top))
for fmt in (gr.F65, gr.F87):
    mine = [info[r] for r in gr.TABLE_3E if r.fmt == fmt]
    print("    format %s: largest sigma_1/sigma_2 %.4f; least omega sigma_1 %.0f, against sqrt(32) %d = %.0f"
          % (fmt.name, max(x[0] / x[1] for x in mine), min(x[2] * x[0] for x in mine), fmt.smooth, sqrt(32) * fmt.smooth))
print("    eta_1 <= 2^-66, eta_2 <= 2^-44.2, the widths of Lemma 11 (b) and the price 2^-80.7: %s" % ("hold" if good else "FAIL"))
for row in (gr.TABLE_3E[0], min(gr.TABLE_3E, key=lambda r: r.b)):
    played(row)
integers(gr.TABLE_3E, "Table 3e")
