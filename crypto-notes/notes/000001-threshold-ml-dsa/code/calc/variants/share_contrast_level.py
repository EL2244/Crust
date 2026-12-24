"""The bound on contrast of proofs/lower-bounds/share-tests.md for proofs that lose a stated number of bits, with or without hints.

Run:  python3 share_contrast_level.py              prints the table and checks
      python3 share_contrast_level.py --controls   drops the shift from both tail sets; the last two checks must then fail
Two tail sets of the untested attempt give the factors A and B of Lemma 4. One cut-off serves all orders, since plays may differ in
their order. A linear program proposes the polynomial of Theorem 5, and exact arithmetic checks it. Q counts passes, and the proof
covers all keys but a mass delta = beta_0 = 2^-20 / Q. Counts are read only up to 1 / P0.
"""
import math
import sys
from fractions import Fraction as Fr
from math import comb, floor

import numpy as np
from scipy.optimize import linprog
from scipy.special import digamma, gammaln, log_ndtr, ndtr

CONTROLS = "--controls" in sys.argv
np.seterr(all="ignore")
TAU, LEVEL, P0, D = 49, 204, 2.0**-16, np.array([1280.0, 1536.0])
H, KS, GRID = D / (2 * TAU), np.arange(0.2, 9.6, 0.05), np.arange(-2, 12, 0.01)
line = lambda pts, n: np.array([[r1 ** (1 - u / n) * s1 ** (u / n), r2 ** (1 - u / n) * s2 ** (u / n)] for (r2, r1), (s2, s1) in zip(pts, pts[1:]) for u in range(n + 1)])
PAIRS = line([(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63)], 8)
EVEN = line([(1.40, 7.9), (1.45, 7.43), (1.475, 7.2), (1.70, 5.13), (2.65, 2.65)], 6)
lt = lambda x: log_ndtr(-x)
hazard = lambda x: np.exp(-x * x / 2 - 0.5 * math.log(2 * math.pi) - lt(x))


def masses(bits, q):
    """For sets of simulated mass Phibar(GRID): the least and largest real mass over all orders, eta, and beta_0 + delta."""
    b0, g = 2.0**-20 / q, np.exp(lt(GRID))
    orders = [LEVEL / bits * x for x in (1, 1.05, 1.12, 1.25, 1.5, 2, 2.5, 3.2, 4, 5.5, 8, 12, 20, 40, 100)] + [math.inf]
    least, most, eta = np.ones_like(g), np.zeros_like(g), 0
    for a1, a2 in zip(orders, orders[1:]):  # the moment of order a1 is at most exp(a1 Lambda / a) for each order a in [a1, a2]
        per = (bits - LEVEL / a2) * math.log(2)
        budget, r = math.expm1((a1 * per + b0) / q), math.sqrt(2 * (a1 * per - math.log(b0)) / (a1 - 1) / q)
        over = lambda m: g * np.exp(np.minimum(a1 * np.log(m), 700)) + np.expm1(a1 * np.log1p(-np.minimum(g * m, 1 - 1e-16)) + (1 - a1) * np.log1p(-g)) > budget
        for up in (False, True):
            lo, hi = (1 + 0 * g, np.minimum(1 / g, 1e4)) if up else (1e-300 + 0 * g, 1 + 0 * g)
            for _ in range(60):
                m = (lo + hi) / 2
                lo, hi = (np.where(over(m), lo, m), np.where(over(m), m, hi)) if up else (np.where(over(m), m, lo), np.where(over(m), hi, m))
            least, most = (least, np.maximum(most, g * hi)) if up else (np.minimum(least, g * lo), most)
        eta = max(eta, r / (1 - r))
    return least, most, eta, 2 * b0


def factors(q, bits, widths, pairs, kind):
    """(A, B) for every hard pair and width of a Gaussian key. kind: free, affine (a normal target whose centre reads the key) or split."""
    least, most, eta, small = masses(bits, q)
    e0 = TAU * D * pairs**2 / np.array(widths) ** 2
    e0 = e0[e0.sum(axis=1) < 1.3 * e0.sum(axis=1).min()]
    steps = [0.0, 0.0] if kind == "free" else [0.0, math.inf] if q > 2.0**35 else [0.0] + list(np.geomspace(0.02, 30, 12)) + [math.inf]
    cells = [((a, b), (c, d)) for a, c in zip(steps, steps[1:]) for b, d in zip(steps, steps[1:])]
    w0, w1 = np.array([c[0] for c in cells])[None], np.array([c[1] for c in cells])[None]
    e = (e0[:, None] * (1 + w0)).reshape(-1, 2)  # the summand that the sets read, at the lower end of a cell of widths
    beta = ((1 + w0) * (1 - 1 / (1 + w1)) + 0 * e0[:, None]).reshape(-1, 2)  # the budget at the upper end
    d, s, scale = np.sqrt(D * beta / q), np.sqrt(1 + beta.max(axis=1) / q)[:, None], np.sqrt(e / (1 + TAU * e / D))
    net = np.maximum(scale - d, 1e-9)
    u = net / np.hypot(*net.T)[:, None]
    move, k = s * (u * d).sum(axis=1)[:, None] + s - 1, s * KS
    sb = np.maximum(hazard(KS + (u * scale).sum(axis=1)[:, None])[..., None] / 2 * (u * scale)[:, None] * 1.05, 1e-6)
    x = ((u * scale)[:, None] * np.sqrt(np.exp((gammaln(H) - gammaln(H - sb)) / sb) / H)).sum(axis=2) * (not CONTROLS)
    lo, hi = 0 * k, 0 * k + 40
    for _ in range(45 * (kind == "split")):
        t = (lo + hi) / 2
        lo, hi = np.where(t * t * ndtr(t - k) > move * move, lo, t), np.where(t * t * ndtr(t - k) > move * move, t, hi)
    back = hi if kind == "split" else move + 0 * k
    y = (u * np.sqrt(e * np.exp(digamma(H)) / H)).sum(axis=1)[:, None] * (not CONTROLS)
    far = KS * np.sqrt(1 + (TAU * e / D).max(axis=1))[:, None] - y
    b = (fine(k - back, most) * (1 + eta) / (1 - eta) / (1 - small) + small / P0) / np.exp(lt(far))
    a = (fine(k + (move if kind == "affine" else move / np.sqrt(ndtr(k))), least) - small) * (1 - eta) * (1 - small / P0) / (1 + eta) / np.exp(lt(KS + x))
    big, low = max(1.0, a.max(axis=1).min()), min(1.0, np.where(KS[None, :] >= 6 * np.sqrt(e.sum(axis=1))[:, None], b, 9).min(axis=1).max())
    return Fr(floor(big * 10**4) - 1, 10**4), Fr(floor(low * 10**4) + 2, 10**4)


def fine(x, mass):
    """The mass at x, read as a ratio to the simulated mass, which varies slowly."""
    return np.interp(x, GRID, mass / np.exp(lt(GRID))) * np.exp(lt(x))


def cheb(t, d):
    rows = []
    for k in range(t + 1):
        x, row = Fr(2 * k, t) - 1, [Fr(1)]
        row.append(x)
        while len(row) <= d:
            row.append(2 * x * row[-1] - row[-2])
        rows.append(row[:d + 1])
    return rows


def certified(t, f, d, a, b):
    """An upper bound on the pass rate, as in share_contrast.py."""
    if a <= b:
        return Fr(1)
    g, v = [[Fr(comb(t - k, t - j), comb(t, t - j)) for k in range(t + 1)] for j in range(f + 1)], cheb(t, d)
    gf, vf, scale = np.array(g, float).T, np.array(v, float), 1e3
    r = linprog(np.r_[np.zeros(f + d + 2), 1], A_ub=np.r_[np.c_[float(b) * gf, -vf, -np.ones(t + 1)], np.c_[-float(a) * gf, vf, np.zeros(t + 1)]],
                b_ub=np.r_[-scale / float(a), np.zeros(2 * t + 1)], bounds=[(0, None)] * (f + 1) + [(None, None)] * (d + 2), method="highs-ds",
                options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    lam, q = [max(Fr(x), Fr(0)) / Fr(scale) for x in r.x[:f + 1]], [Fr(x) / Fr(scale) for x in r.x[f + 1:f + d + 2]]
    s, p = [sum(l * row[k] for l, row in zip(lam, g)) for k in range(t + 1)], [sum(c * w for c, w in zip(q, v[k])) for k in range(t + 1)]
    return max((k == 0) / a + b * s[k] - p[k] for k in range(t + 1)) + max(0, max(p[k] - a * s[k] for k in range(t + 1)))


CELLS = ((3, 1), (5, 2), (7, 3), (10, 3), (13, 6), (19, 6), (17, 8), (25, 8), (25, 12), (17, 2), (17, 3), (17, 4), (17, 5), (25, 2), (25, 3), (25, 4), (25, 5))
down = lambda x: "over 65,000" if x > 1 / P0 else f"{floor(x / 10 ** (floor(math.log10(x)) - 1)) * 10 ** (floor(math.log10(x)) - 1):,.10g}"
R = {}
print("least attempts for one pass; testers and corrupt, degree f:", CELLS)
for name, widths in (("reference, 2 bits", (124000, 24500)), ("136,000 and 30,000, level", (136000, 30000)), ("Moulin's widths, 2 bits", (68734, 17183))):
    for lq in (24, 30, 40, 44, 64):
        for kind in ("free", "affine", "split"):
            if lq > 35 and kind == "affine":
                continue
            rows = [(b, EVEN * (1 + 0.0315 * (b - 0.6))) for b in (0.6, 1, 1.5, 2, 3)] if "level" in name else [(2, PAIRS if "ref" in name else np.array([[2.58, 2.58]]))]
            ab = [factors(2.0**lq, b, widths, pairs, kind) for b, pairs in rows]
            ab = min(x[0] for x in ab), max(x[1] for x in ab)
            R[name, lq, kind] = {c: float(1 / certified(*c, c[1], *ab)) for c in CELLS}
            print(f"{name}, 2^{lq}, {kind}: A {float(ab[0]):.3f}, B {float(ab[1]):.3f} |", " | ".join(down(x) for x in R[name, lq, kind].values()), flush=True)
old = {c: float(1 / certified(*c, c[1], Fr(1162, 1000), Fr(866, 1000))) for c in ((17, 8), (25, 8))}
checks = [("the printed factors (1.162, 0.866) return 49,000 and 15", 48000 < old[17, 8] < 51000 and 15 <= old[25, 8] < 16, False),
          ("two bits lost at 2^64 ask more than the error 2^-64", all(R["reference, 2 bits", 64, "free"][c] > old[c] for c in old), True),
          ("25 testers with 8 corrupt take over 8 attempts from 2^40 on", all(v[25, 8] > 8 for k, v in R.items() if k[1] >= 40), True)]
for text, ok, control in checks:
    print("ok  " if ok else "FAIL", text)
sys.exit(0 if all(ok != (CONTROLS and control) for text, ok, control in checks) else 1)
