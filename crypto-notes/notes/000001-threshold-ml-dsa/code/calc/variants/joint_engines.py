"""Numbers of proofs/lower-bounds/joint-engines.md: what engines for a joint nonce correlate, send and compute.

Run:  python3 joint_engines.py              prints the figures and checks each against the text
      python3 joint_engines.py --controls   changes inputs and claims; each check must then fail
      python3 joint_engines.py --solve      builds the solver (g++, libquadmath) and writes _joint_engines_frazil.txt again; about five core-minutes

_joint_engines_laws.txt holds distributions and scores that _joint_engines_solver.cpp found for Table 2, and _joint_engines_frazil.txt
those at the ratios and levels of Frazil's tables. This script computes their information and the dual bound again, by sums on grids.
Frazil's tables and counts of gates come from _frazil_levers.py. It needs a long double with a mantissa of 63 bits or more.
"""
import itertools
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from math import ceil, e, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq, minimize, minimize_scalar
from scipy.special import log_ndtr

import _frazil_levers as frazil
from _joint_engines import covered, kernel

assert np.finfo(np.longdouble).nmant >= 63
CONTROLS = "--controls" in sys.argv
LD = np.longdouble
N1, N2 = 1280, (1024 if CONTROLS else 1536)
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown)
    if not holds:
        failed.append(name)


def about(name, x, printed, tol=0.02):
    check(name, abs(x / printed - 1) < tol, f"{x:.4g}")


def under(name, x, printed, step):
    check(name, printed <= x < printed + step, f"{x:.5g}")


print("Section 1: calls on a pass, T = 17")


def transfers(p, slope, shift):
    rho = ((log(1 / p) + shift) / slope) ** 2
    if rho >= 17:
        return 0
    return -(N1 + N2) / 2 * log2(brentq(lambda x: sum(x ** i for i in range(17)) - rho, 1e-9, 1 - 1e-12))


for slope, shift, row in ((0.1037, 0.021, (380, 65, 0)), (0.162, 0.019, (1200, 400, 120))):
    for p, a in zip((0.8, 0.7, 0.6), row):
        v = transfers(p - (0.08 if CONTROLS else 0) + (0.3 if CONTROLS and a == 0 else 0), slope, shift)
        check(f"slope {slope}, p = {p}: {a}", a <= round(v) <= 1.09 * a, f"{v:.0f}")
s = 1.1 if CONTROLS else 1
about("the count ends at 1.5 attempts", exp(s * 0.1037 * sqrt(17) - 0.021), 1.5)
about("and at 1.9", exp(s * 0.162 * sqrt(17) - 0.019), 1.9)

print("Section 2: capacity for each pair")
B1, B2 = 0.0080, 0.0424


def shifts(g1, g2, t):
    return B1 ** 2 * (1 + t / g1) * (1 + 1 / g1), B2 ** 2 * (1 + t / g2) * (1 + 1 / g2)


def fitted(g1, g2, t):
    return 0.93 * exp(-9 * sqrt(sum(shifts(g1, g2, t))))


def shift(g1, g2, t):
    return sqrt(B1 ** 2 * (1 + t / g1) + B2 ** 2 * (1 + t / g2))


def passes(g1, g2, t, k=9, factor=0.93):              # a clip at k deviations of the exponent: no factor 1 + 1 / Gamma
    return factor * exp(-k * shift(g1, g2, t))


def clipped(k, b):                                    # log2 of the clipped part in Theorem 6 (c), for a nearly Gaussian nonce
    return log2(2 * (b / k) ** 2) / 2 + log_ndtr(-(k - b)) / log(2) / 2


def admitted(b, q):                                   # the clip at which such a nonce loses half a nat over 2^q passes
    return brentq(lambda k: 2 * clipped(k, b) + q, 4, 10)


def capacity(g1, g2):
    return N1 / 2 * log2(1 + g1) + N2 / 2 * log2(1 + g2)


def least(f):
    r = min((minimize(lambda v: f(*np.exp(v)), x0, method="Nelder-Mead") for x0 in ([0, 1], [-1, 1], [1, 2.5])), key=lambda r: r.fun)
    return r.fun, np.exp(r.x)


about("control: Table 2 of the file on squares, 0.195 MB", least(lambda a, b: (162 * capacity(a, b) + 158 * (N1 + N2) / fitted(a, b, 17)) / 8e6)[0], 0.195, 0.005)
about("and its row with no factor, 0.187 MB", least(lambda a, b: (162 * capacity(a, b) + 158 * (N1 + N2) / passes(a, b, 17)) / 8e6)[0], 0.187, 0.005)
eta = exp(2.0 ** -24 / 2816 * (5550 if CONTROLS else 555) ** 2 / 2) - 1
check("the lemma gives v under 2^-30", (eta + sqrt(13 * 2.0 ** (24 - 59))) ** 2 < 2.0 ** -30, f"2^{log2((eta + sqrt(13 * 2.0 ** -35)) ** 2):.1f}")
about("ratio 160: 10,300 bits", capacity(160, 160), 10300)
about("ratios of a whole dither: 8,300", capacity(36.1, 90.1), 8300)
v, g = least(lambda a, b: capacity(a, b) / passes(a, b, 17))
under("least capacity over the chance of a pass: 5,600", v, 5600, 100)
about("at a pass of 0.21", passes(*g, 17) * (1.2 if CONTROLS else 1), 0.21)
v, g = least(lambda a, b: capacity(a, b) / passes(a, b, 17, admitted(shift(a, b, 17), 59)))
about(f"the same at the nearest clip that half a nat over 2^59 passes admits: 4,800 (clip {admitted(shift(*g, 17), 59):.1f}, pass {passes(*g, 17, admitted(shift(*g, 17), 59)):.2f})", v, 4800, 0.01)
grid = np.geomspace(0.002, 300, 700)
at = {}
for p0, a, b in ((0.5, 3800, 7.1), (0.4, 2550, 4.8), (0.25, 1400, 2.6)):
    v, at[p0] = min((capacity(x, y), (x, y)) for x in grid for y in grid if passes(x, y, 17) >= p0)
    under(f"least capacity at a pass of {p0}: {a}", v, a, 50)
    under(f"15 times that: {b} kB", 15 * v / 8000, b, 0.1)
b = brentq(lambda b: 0.93 * exp(-admitted(b, 59) * b) - 0.4, 0.05, 0.3)
under("the nearest clip that half a nat over 2^59 passes admits, at a pass of 0.4: 2,150", min(capacity(x, y) for x in grid for y in grid if shift(x, y, 17) <= b), 2150, 50)
about("that clip: 7.9 deviations", admitted(b, 49 if CONTROLS else 59), 7.9, 0.01)
under("15 times the capacity at Moulin's ratios: 15 kB", 15 * capacity(36.1, 90.1) / 8000, 15, 1)
under("to 19 kB", 15 * capacity(160, 160) / 8000, 19, 1)


def nested(v):
    v = np.exp(v)
    v = v * (0.9 if CONTROLS else 0.5) / (v @ [2, 4, 8, 16])
    return sum(w / 15 * log2((1 + v.sum()) / v[i:].sum()) / 2 for i, w in enumerate((8, 4, 2, 1))), log2((1 + v.sum()) / v[3]) / 2


r = minimize(lambda v: nested(v)[0], [0, 0, 0, 0], method="Nelder-Mead", options=dict(xatol=1e-7, fatol=1e-9, maxiter=4000))
about("nested noise: the mean pair needs 2.0 bits", r.fun, 2.0, 0.03)
about("and each signer helps to hide 4.0", nested(r.x)[1], 4.0, 0.03)
about("flat noise: 2.5", nested([-40, -40, -40, 0])[0], 2.5, 0.03)

print("Section 3: long strings")


def book(g1, g2, lam=70):
    f = lambda s: (lam + sum(n * (s / 2 * log2(1 + g) - log2(1 - s * s * g / (1 + g)) / 2) for n, g in ((N1, g1), (N2, g2)))) / s
    return lam + minimize_scalar(f, bounds=(1e-4, 0.999), method="bounded").fun


for t, a in ((17, 8200), (67, 13600)):
    v, g = least(lambda x, y: (book(x, y) + 70) / passes(x, y, t))
    about(f"T = {t}: {a} bits per pair and signature", v, a)
    if t == 17:
        about("m = 2,570", book(*g), 2570)
        about("at a pass of 0.32", passes(*g, t) * (1.1 if CONTROLS else 1), 0.32)
v, g = least(lambda x, y: (book(x, y, 170) + 170) / passes(x, y, 17))
about("170 for 70: 9,700 bits", v, 9700)


def cut(k, b):                                        # log2 of what a clip at k deviations costs per attempt in total variation; e^(-kb) is the factor of a pass
    a, d = log_ndtr(-(k - b / 2)), k * b + log_ndtr(-(k + b / 2))
    return (a + log(1 - exp(d - a)) - k * b) / log(2)


about("the clip at nine costs 2^-70 there", cut(8 if CONTROLS else 9, shift(*g, 17)), -70, 0.01)
v, g = least(lambda x, y: (book(x, y, 170) + 170) / passes(x, y, 17, 14.5))
about("a clip at 14.5: 15,200 bits", v, 15200)
check("and it costs under 2^-164", cut(14 if CONTROLS else 14.5, shift(*g, 17)) < -164, f"2^{cut(14.5, shift(*g, 17)):.1f}")


def batch(g1, g2, j, lam=70):
    p = passes(g1, g2, 17)

    def f(s):                                       # the verdict adds at most two bits to the density on a pass, and log 1/(1 - p) on a failure
        x = 2 * s + sum(n * (s / 2 * log2(1 + g) - log2(1 - s * s * g / (1 + g)) / 2) for n, g in ((N1, g1), (N2, g2)))
        return (lam + j * (x + log2(p + (1 - p) * 2 ** (s * log2(1 / (1 - p)) - x)))) / s
    return (lam + minimize_scalar(f, bounds=(1e-7, 0.5), method="bounded", options=dict(xatol=1e-10)).fun + lam * j) / (j * p)


about("one choice for 2^16 attempts: 2,900", batch(*at[0.4], 2 ** 16), 2900)
about("with 170 for 70: 3,200", batch(*at[0.4], 2 ** 16, 170), 3200)
about("at a pass of 0.40", passes(*at[0.4], 17) * (1.1 if CONTROLS else 1), 0.40)

print("Section 4: messages")
worst = 0
for r in np.linspace(0.001, 0.9999, 4000):
    mu = 2 * r / (1 - r * r)
    worst = max(worst, (log((1 + r) / (1 - r)) - mu * log(r)) / log(e * ((1.9 if CONTROLS else 2) * mu + 1)))
check("the largest entropy at mean size mu is under log e(2 mu + 1)", worst <= 1, f"largest ratio {worst:.5f}")
W = 2 ** (19 if CONTROLS else 20)
sent = lambda d: log2(W) - d / 1280 - log2(e * (2 * 2 ** 20 * (2 - 2 * 2 ** (-d / 1280)) + 1))
for d, a, b in ((1, 7.4, 17.7), (10, 4.0, 9.7), (64, 1.3, 3.3)):
    under(f"deficit {d}: {a} bits", sent(d), a, 0.1)
    under(f"15 times, {b} kB", sent(d) * 160 * 15 / 1000, b, 0.1)
about("void from 160 bits", brentq(sent, 10, 1000), 160, 0.04)
about("Proposition 5: 0.13 bit", log2(6 / (5.5 if CONTROLS else 5)) / 2, 0.13)
for lam, a in ((1, 46), (10, 44), (64, 36)):
    n = N1 + N2
    under(f"deficit {lam}: {a} B", (-n / 2 * log2(1 - 2 ** (-2 * lam / n) / 6) - lam) / 8, a, 1)


def box(al, lam=1):
    """Proposition 5 for 1,280 uniform coordinates of variance al."""
    r, s = sqrt(3 * al), sqrt(1 - al)
    y = np.linspace(-12, 12, 24001)
    f = np.maximum((np.exp(log_ndtr((y + r) / s)) - np.exp(log_ndtr((y - r) / s))) / (2 * r), 1e-300)
    d = lam / 1280 + log2(2 * pi * e) / 2 + (f * np.log2(f)).sum() * (y[1] - y[0])
    return 160 * (-log2(1 - (al - 1 + 2 ** (-2 * d)) / 6) / 2 - d)


for lam, a in ((1, 10), (10, 9), (64, 1)):
    under(f"the standard's nonce at deficit {lam}: {a} B", max(box(x, lam + (30 if CONTROLS else 0)) for x in np.arange(0.3, 0.95, 0.01)), a, 1)


def entropy(rows, f, g=lambda r: 0):
    a, b = Counter((f(r), g(r)) for r in rows), Counter(g(r) for r in rows)
    return -sum(v / len(rows) * log2(v / b[k[1]]) for k, v in a.items())


def triangle(choice, feed, q=5):
    """A hidden sign among three signers: the product of one sign from each, shared modulo q, on one transfer for each pair.
    choice: signer 3 has one choice in both of its pairs. feed: signer 1 takes its share from the pair with 2 as its side in the pair with 3."""
    rows = []
    for dc, rc, bc, db, rb, bb, da, ra, ba in itertools.product((1, q - 1), range(q), (0, 1), range(q), range(q), (0, 1), range(q), range(q), (0, 1)):
        sc, sb, sa = (rc + bc * dc) % q, (rb + bb * db) % q, (ra + ba * da) % q
        u1, u2 = (dc + 2 * rc) % q, (-2 * sc) % q                 # shares of the sign of signers 1 and 2
        if choice and ba != bb or feed and db != u1:
            continue
        m1, m2, m3 = (u1 - db) % q, (u2 - da) % q, ba ^ bb
        t2, t3 = ((-ra) % q, sa) if m3 == 0 else ((da + ra) % q, (-sa) % q)
        y = (u1 + 2 * rb + u2 - 2 * t2 - 2 * (bb * m1 + sb) - 2 * (bb * m2 + t3)) % q
        assert y == dc * (1 - 2 * bc) * (1 - 2 * bb) % q
        rows.append(dict(a=(da, ra, ba), b=(db, rb, bb), c=(dc, rc, bc), pi=(m1, m2, m3) + ((bb,) if CONTROLS else ()), y=y,
                         v1=(dc, rc, db, rb), v2=(bc, sc, da, ra), v3=(bb, sb, ba, sa)))
    hid = [entropy(rows, lambda r: r["y"], lambda r: (r[x], r[z], r["pi"])) for x, z in (("v2", "v3"), ("v1", "v3"), ("v1", "v2"))]
    out = [entropy(rows, lambda r: r["pi"][i]) for i in range(3)]
    return [round(x, 3) + 0 for x in hid], [round(x, 3) + 0 for x in out]


h, o = triangle(False, False)
check("fresh pairs: one hidden bit, and the third signer sends one bit", h == [1, 1, 1] and o[2] == 1, f"{h}, {o}")
h, o = triangle(True, False)
check("one seed for the choices of signer 3: one hidden bit, and signer 3 alone falls silent", h == [1, 1, 1] and min(o[:2]) > 2 and o[2] == 0, f"{h}, {o}")
h, o = triangle(True, True)
check("seeds for all pairs: one hidden bit, and only signer 2 speaks", h == [1, 1, 1] and o[0] == o[2] == 0, f"{h}, {o}")
by = {}
for t in itertools.product(itertools.product(range(5), range(5), (0, 1)), repeat=3):    # the last of four signers, on ideal shares 1, 2, 3 of the others' bit
    m = tuple((u - t[i][0]) % 5 for i, u in enumerate((1, 2, 3))) + tuple(t[i][2] ^ t[0][2] for i in ((1,) if CONTROLS else (1, 2)))
    by.setdefault(m, []).append(t)
tc = sum(len(r) * (sum(entropy(r, lambda t: t[i]) for i in range(3)) - entropy(r, lambda t: t)) for r in by.values()) / 50 ** 3
check("four signers: the last one sends two bits, and the total correlation is two bits", abs(tc - 2) < 1e-9, f"{tc:.3f}")

print("Section 5: gates")
rng, worst = np.random.default_rng(1), 0
for trial in range(4000):                               # gates that are quadratic forms in earlier wires: each value has mass 2^-(g + r) or more
    nb, g, r = 10, int(rng.integers(1, 5)), int(rng.integers(1, 4))
    wires = [(np.arange(2 ** nb) >> i) & 1 for i in range(nb)]
    form = lambda: np.bitwise_xor.reduce([x for x in wires if rng.random() < 0.25] + [np.full(2 ** nb, rng.integers(2))])
    for _ in range(g):
        wires.append(np.bitwise_xor.reduce([form() & form() & (form() if CONTROLS else 1) for _ in range(rng.integers(1, 4))]))
    out = sum((wires[-1 - i] if rng.random() < 0.7 else form()) << i for i in range(min(r, g)))
    worst = max(worst, nb - log2(np.unique(out, return_counts=True)[1].min()) - g - min(r, g))
check("quadratic gates: no value has mass under 2^-(g + r)", worst <= 0, f"largest excess {worst:.2f}")


def information(xs, w, ab, top):
    h = LD("0.3") * np.sqrt(ab)
    g = h * np.arange(int((top + 13 * np.sqrt(ab)) / h) + 1, dtype=LD)
    wg = np.where(g == 0, h, 2 * h)
    k, a = kernel(g[None, :], xs[:, None], ab)
    f, s = w @ k, w @ a
    return (wg * s * s / f).sum(), g, wg, s / f


def certify(gam, tau, x, hf, w, stored):
    gam, hf, x = LD(float(gam)), LD(float(hf)), float(x)
    al = gam / (1 + gam)
    ab, top = 1 - al, LD(x) * np.sqrt(al)
    h, w, found = hf * np.sqrt(ab), w / w.sum(), []
    for e9, e14 in itertools.product((-1e-9, 1e-9), repeat=2):      # the solver's grid, finer near X; ties at a change of step go either way
        xs, p = [], top
        while p > h / 2:
            xs.append(p)
            d = (top - p) / np.sqrt(ab)
            p = p - h * (LD("0.5") if hf > 0.2 and d < 9 + e9 else LD("0.75") if hf > 0.2 and d < 14 + e14 else 1)
        if len(xs) + 1 == len(w):
            found.append(information(np.array(xs + [LD(0)], dtype=LD), w, ab, top))
    j, g, wg, psi = min(found, key=lambda r: r[0])
    xs, psi = w, stored[:len(g)]
    g, wg = g[:len(psi)], wg[:len(psi)]
    if CONTROLS:
        psi = psi * (1 + LD("0.001") * np.cos(g)) + LD(2) ** (tau // 2 + 3) * g
    k, a = kernel(g[None, :], (top * np.arange(8 * len(xs) + 1, dtype=LD) / (8 * len(xs)))[:, None], ab)
    t1, t2, best = 2 * (a @ (wg * psi)), k @ (wg * psi * psi), 1.0
    for sc in 0.25 * 1.03 ** np.arange(94):
        hh = LD(sc) * t1 - LD(sc) ** 2 * t2
        if hh.min() > LD(2) ** tau:
            return float(np.log2(j)), float(np.log2(w[0])), None
        if hh[-1] > hh.min():
            best = min(best, float((LD(2) ** tau - hh.min()) / (hh[-1] - hh.min())))
    return float(np.log2(j)), float(np.log2(w[0])), log2(best)


PRINTED = {(1.0, -40): 18, (1.0, -50): 24, (1.0, -56): 28, (1.0, -64): 33,
           (2.0, -40): 24, (2.0, -50): 31, (2.0, -56): 36, (2.0, -64): 41,
           (50.0, -40): 41, (50.0, -50): 51, (50.0, -56): 57, (50.0, -64): 64,
           (165.0, -40): 44, (165.0, -50): 54, (165.0, -56): 60, (165.0, -64): 68,
           (0.5, -40): 13, (0.5, -50): 18, (0.5, -56): 21, (0.5, -64): 24,
           (4.7, -40): 31, (4.7, -50): 39, (4.7, -56): 44, (4.7, -64): 51,
           (12.6, -40): 36, (12.6, -50): 45, (12.6, -56): 51, (12.6, -64): 58}
cells = {}
for line in (Path(__file__).parent / "_joint_engines_laws.txt").read_text().splitlines():
    if line and not line.startswith("#"):
        v = line.split()
        cells.setdefault((float(v[0]), int(v[1])), []).append((float(v[2]), *certify(v[0], int(v[1]), v[2], v[3], *np.split(np.array([LD(t) for t in v[5:]], dtype=LD), [int(v[4])]))))
table, gap = {}, 0
for (gam, tau), rows in sorted(cells.items()):
    live = [r for r in rows if r[3] is not None]
    top = max(live, key=lambda r: r[3])
    table[gam, tau] = -top[3] - 0.3
    gap = max(gap, top[3] - top[2])
    check(f"ratio {gam}, J = 2^{tau}: {PRINTED[gam, tau]}", int(table[gam, tau]) == PRINTED[gam, tau] and top[1] <= tau + 0.6, f"bound {top[3]:.1f}, mass {top[2]:.1f}, J {top[1]:.1f}")
    if len(rows) > 1:
        rows.sort()
        check(f"   a smaller X does not allow J, and larger X lower the bound", rows[0][3] is None and rows[-1][3] < rows[-2][3] < top[3], ", ".join("none" if r[3] is None else f"{r[3]:.1f}" for r in rows))
check("bound and mass meet within 0.5 bit", gap < 0.5, f"{gap:.1f}")
ROW, levels = frazil.C["ROW"]["3"], []                 # row 3 of Frazil: the variance 8/3 or 8 of a table, its depth t and the honest noise
for name, idx, t, deep, a, cost in (("wide", 3, ROW[5], 0, -67.4, 60), ("narrow", 4, ROW[7], 0, -68.7, 80), ("deeper wide", 3, 52, 1, -68.0, 35.1), ("deeper narrow", 4, 64, 1, -70.6, 41.7)):
    var, noise = LD(ROW[2]) / (3 if idx == 3 else 1), LD(ROW[6 if idx == 3 else 8])
    tab = frazil.table(t - (12 if CONTROLS else 0), frazil.mpf(ROW[2]) / (3 if idx == 3 else 1), idx)
    m, sc = np.array([LD(str(x)) for x in tab["m"][:tab["last"] + 1]]) / LD(2) ** tab["bits"], 1 / np.sqrt(var + noise)
    j = float(np.log2(information(np.arange(len(m), dtype=LD) * sc, m, noise * sc * sc, tab["last"] * sc)[0]))
    about(f"Frazil's {name} table: 2^{a}", j, a, 0.005)
    gates = frazil.gates(tab, 17, 64, 5)[0] if deep else frazil.gates(tab)[0]      # deep coins as in proofs/frazil-levers.md, section 1: depths 52 and 64, 17 own bits, groups of 64, five coins
    about(f"   gates, and a lifted bit for the sign and each bit of the magnitude: {cost}", gates + idx + 2, cost, 0.002)
    levels.append((f"{float(var / noise):.12f}", f"{ceil(100 * j) / 100:.2f}", "0.1" if idx == 3 else "0.25"))
FRAZIL = Path(__file__).with_name("_joint_engines_frazil.txt")
if "--solve" in sys.argv:
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(4) as pool:
        subprocess.run(["g++", "-O2", "-o", folder + "/solver", str(FRAZIL.with_name("_joint_engines_solver.cpp")), "-lquadmath"], check=True)
        solver = lambda gam, tau, x, hf, *more: subprocess.run([folder + "/solver", gam, tau, f"{x / 1000:.3f}", hf, *more], capture_output=True, text=True, check=True).stdout

        def first(gam, tau, hf, lo=6000, hi=10000):      # the least X, in thousandths, at which the solver reaches the level
            while hi - lo > 1:
                lo, hi = (lo, (lo + hi) // 2) if float(solver(gam, tau, (lo + hi) // 2, hf, "least").split()[1]) <= float(tau) else ((lo + hi) // 2, hi)
            return hi
        jobs = [(gam, tau, x + d, hf) for (gam, tau, hf), x in zip(levels, pool.map(lambda c: first(*c), levels)) for d in (-50, -10, 20, 300, 600)]
        FRAZIL.write_text("# python3 joint_engines.py --solve; the columns are those of _joint_engines_laws.txt, at 0.05 and 0.01 under the least X that reaches the level and at 0.02, 0.3 and 0.6 over it\n"
                          + "".join(out.splitlines()[0][4:] + "\n" for out in pool.map(lambda c: solver(*c), jobs)))
laws = {}
for line in FRAZIL.read_text().splitlines()[1:]:
    v = line.split()
    laws.setdefault((v[0], v[1], v[3]), []).append((v[2], *np.split(np.array([LD(t) for t in v[5:]], dtype=LD), [int(v[4])])))
check("the stored ratios and levels are those of the four tables, rounded toward the larger J", list(laws) == levels, ", ".join(f"{float(x[0]):.3f} at 2^{x[1]}" for x in laws))
for (gam, tau, hf), a in zip(laws, (35, 55, 36, 56)):
    rows = laws[gam, tau, hf]
    start, top, end = covered(gam, float(tau), [(float(x), psi) for x, w, psi in rows], CONTROLS)
    j, mass, _ = certify(gam, float(tau), rows[2][0], hf, *rows[2][1:])
    check(f"ratio {float(gam):.2f}, J = 2^{tau}: {a}, and {a + 1} for an even table", int(-top) == a and j <= float(tau) + 0.6 and top - mass < 0.5,
          f"no X under {start:.3f} allows J, the bound is {top:.2f} at most up to X = {rows[-1][0]} and {end:.1f} there; mass {mass:.2f} at X = {rows[2][0]}, J {j:.2f}")
b = 0.05 * (4 if CONTROLS else 1)
about("the clipped part: 2^-38", clipped(9, b), -38, 0.02)
about("half a nat over 2^64 passes: 2^-52", log2(12.7 / b ** 2) - 64, -52, 0.02)
about("the mean of scores: 2^-35", log2(3 * (0.82 * 17100) ** 2) - (60 if CONTROLS else 64), -35, 0.02)
gs, ts = sorted({g for g, _ in table}), sorted({t for _, t in table})
ip = RegularGridInterpolator((np.log(gs), ts), np.array([[table[g, t] for t in ts] for g in gs]), bounds_error=False, fill_value=None)


def fewest(level):                                    # level(b) is log2 of the bound on the sum of B^2 J over both parts, at the shift b
    best = (1e99,)
    for g1 in np.geomspace(gs[0], 12, 20):
        for g2 in np.geomspace(2, gs[-1], 24):
            b1, b2 = shifts(g1, g2, 17)
            y, lev = np.linspace(0.02, 0.98, 49), level(shift(g1, g2, 17))
            n = N1 * ip(np.c_[np.log(g1) + 0 * y, lev + np.log2(y / b1)]) + N2 * ip(np.c_[np.log(g2) + 0 * y, lev + np.log2((1 - y) / b2)])
            best = min(best, (n.min() / passes(g1, g2, 17), g1, g2, passes(g1, g2, 17)))
    return best


counts = []
for name, lev, a in (("half a nat, 2^59 passes", log2(12.7) - 59, 190000), ("half a nat, 2^64", log2(12.7) - 64, 210000), ("one bit at 2^-128", -8.5 - 64, 260000)):
    best = fewest(lambda b: lev)
    under(f"{name}: {a} (ratios {best[1]:.1f} and {best[2]:.0f}, pass {best[3]:.2f})", best[0], a, 10000)
    counts.append(best[0])
v = fewest(lambda b: 2 * log2(2 ** ((-8.5 - 64) / 2) + 1.5 * 2 ** clipped(7 if CONTROLS else 9, b)))[0]
check("the term of part (c) for the clip lowers the last count by about two percent", 0.015 < 1 - v / counts[2] < 0.025, f"{v:.0f}, or {2 * v / 8000:.1f} and {5.7 * v / 8000:.1f} kB at 2 and 5.7 bits each")
for q, k, a, b in ((59, 7.7, 170000, 165000), (64, 8.1, 195000, 185000)):      # a nearer clip, by part (c)
    best = (1e99,)
    for g1 in np.geomspace(gs[0], 12, 20):
        for g2 in np.geomspace(2, gs[-1], 24):
            b1, b2 = shifts(g1, g2, 17)
            y = np.linspace(0.02, 0.98, 49)
            for c in np.arange(admitted(shift(g1, g2, 17), q), 9, 0.1):
                lev = 2 * log2(sqrt(12.7 * 2.0 ** -q) + 1.5 * 2 ** clipped(c, shift(g1, g2, 17)))
                n = N1 * ip(np.c_[np.log(g1) + 0 * y, lev + np.log2(y / b1)]) + N2 * ip(np.c_[np.log(g2) + 0 * y, lev + np.log2((1 - y) / b2)])
                best = min(best, (n.min() / passes(g1, g2, 17, c), c))
    under(f"2^{q} passes, the best clip that half a nat admits: {a}", best[0], a, 5000)
    about(f"at {k} deviations", best[1] + (1 if CONTROLS else 0), k, 0.01)
    under(f"with 0.97 for 0.93: {b}", best[0] * 0.93 / 0.97, b, 5000)
about("the fit at Frazil's shift of 0.0583: 0.55", 0.93 * exp(-(8 if CONTROLS else 9) * 0.0583), 0.55, 0.01)
for bits, a, b, step in ((1, 24, 32, 1), (2, 48, 65, 1), (5.7, 137, 187, 1)):
    under(f"at {bits} bits each: {a} kB", counts[0] * bits / 8000, a, step)
    under(f"to {b} kB", counts[2] * bits / 8000, b, step)
print("Section 6: transfers")
worst = 9.0
for sd, sh in ((3, 3), (10, 10), (40, 40), (40, 5), (10, 40)):      # the two counts behind Theorem 7, for Gaussians on the integers
    xs = np.arange(-600, 601)
    m0, m1 = np.exp(-xs ** 2 / (2 * sd * sd)), np.exp(-(xs - sh) ** 2 / (2 * sd * sd))
    m0, m1 = m0 / m0.sum(), m1 / m1.sum()
    size, mass = np.abs(xs[:, None] - xs[None, :]) * sh / sd ** 2, m1[:, None] * m0[None, :]
    ov = np.minimum(m0, m1).sum()
    for t in (0.01, 0.1, 1):
        worst = min(worst, mass[size <= t].sum() / (ov * ov * t / ((0.12 if CONTROLS else 12) * log(4 / ov))))
    worst = min(worst, mass[np.tanh(size / 2) >= (1 - ov) / 2].sum() / ((1 - ov) / 2))
check("small and large sizes are as frequent as the proof says", worst >= 1, f"least ratio {worst:.2f}")
c = 2 * 2 * log(1 / (2 * exp(-(0.6 if CONTROLS else 0.5)) - 1))
check("the constants 6.2, 12.7 and 13", c <= 6.2 and 2 * 6.2 * exp(0.01) / (1 - 6.3 * exp(0.01) / 2 ** 20) <= 12.7 and 2 * 6.2 * 1.004 * exp(0.001) <= 13, f"{c:.3f}")
print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
