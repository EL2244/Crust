"""The bound of Theorem 1 of proofs/dealt-noise.md for its tables, in every case of Lemma 2, with controls.

Run: python3 dealt_noise.py

Formula (3) of proofs/moment-matching.md with h honest signers beside hidden variance rho', in double precision
and on grids, as obstacles/moment_matching_bounds.py does it for rho' = 0. The tables are in _dealt_noise_tables.txt.
"""
import re
from math import comb, exp, expm1, log, log1p, log2, pi, sqrt
from pathlib import Path

import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import log_ndtr, ndtr

e = np.array([-np.inf] + [-10 + k / 10 for k in range(201)] + [np.inf])
dPhi = lambda a, b: np.where(a > 0, ndtr(-a) - ndtr(-b), ndtr(b) - ndtr(a))
class Table:
    def __init__(s, W, B, alpha=256.0, eps=2.0**-110, eps_theta=2.0**-57, J=70):
        s.W, s.B, s.alpha, s.eps, s.et, s.J = W, B, alpha, eps, eps_theta, J
        s.p = float(np.sum(W * dPhi(e[:-1], e[1:]))); s.c = W * exp(-B * B / 2) / s.p
        gx, gw = leggauss(40); Rh = np.zeros(J + 1)
        for k in range(202):
            cuts = np.linspace(max(e[k], -40.0), min(e[k + 1], 40.0), 2 if 0 < k < 201 else 201)
            for a1, b1 in zip(cuts[:-1], cuts[1:]):
                t = (a1 + b1) / 2 + (b1 - a1) / 2 * gx; wt = (b1 - a1) / 2 * gw * np.exp(-t * t / 2) / sqrt(2 * pi)
                h = [np.ones_like(t), t + B]
                for j in range(1, J): h.append(((t + B) * h[j] - sqrt(j) * h[j - 1]) / sqrt(j + 1))
                Rh += W[k] * np.array([h[j] @ wt for j in range(J + 1)]) / s.p
        s.Rh = Rh
        s.chi2 = exp(B * B) * float(np.sum(W**2 * dPhi(e[:-1] - B, e[1:] - B))) / s.p**2 - 1
        s.rest = max(s.chi2 - float(np.sum(Rh[1:] ** 2)), 0)
        s.jump = np.abs(np.diff(W)) * np.exp(B * (e[1:-1] + B) - B * B / 2) / s.p
        s.D0 = 2 * eps_theta * float(np.sum(np.abs(np.diff(W)) * np.exp(-e[1:-1] ** 2 / 2))) / sqrt(2 * pi) / s.p
        s.X = np.arange(0, 60.0001, 0.01); s.z = np.arange(0, 12, 0.004); s.wz = 2 * np.exp(-s.z**2 / 2) / sqrt(2 * pi) * 0.004; s.wz[0] /= 2
        s.Y = np.arange(0, 45.0001, 0.04)
        s.Rbar = np.maximum.accumulate(np.maximum(s.smoothed(s.X, 0), s.smoothed(-s.X, 0))) + 1
        s.slope = (-log(s.p) - B * B / 2) / B
    def smoothed(s, x, sd):
        B = s.B
        if sd == 0: return s.c[np.clip(np.searchsorted(e, x - B, side="right") - 1, 0, 201)] * np.exp(B * x) - 1
        out = []
        for i in range(0, len(x), 3000):
            u = x[i:i + 3000, None]
            out.append(np.exp(B * u + B * B * sd * sd / 2) * dPhi((e[:-1] + B - u) / sd - B * sd, (e[1:] + B - u) / sd - B * sd) @ s.c - 1)
        return np.concatenate(out)
    def Psi(s, d):
        with np.errstate(divide="ignore", over="ignore"): val = np.expm1(s.alpha * np.log1p(d)) - s.alpha * d
        return np.where(np.abs(s.alpha * d) < 1e-3, s.alpha * (s.alpha - 1) / 2 * d**2, val)
    def main(s, h, H):
        N = [sqrt(float(np.sum((r / H) ** np.arange(1, s.J + 1) * s.Rh[1:] ** 2)) + (r / H) ** (s.J + 1) * s.rest) for r in range(h + 1)]
        return N, sum(comb(h, r) * N[r] ** r for r in range(1, h + 1))
    def whole(s, h, rho, terms):
        H = h + rho; N, L = s.main(h, H)
        d = [2 * s.et * float(np.sum(s.jump)) / sqrt(2 * pi * (1 - r / H)) if r < H else sqrt(2 * s.et * float(np.sum(s.jump**2)) / sqrt(2 * pi)) for r in range(h + 1)]
        LD = 2 * sum(comb(h, r) * comb(r, k) * N[r] ** (r - k) * d[r] ** k for r in range(1, h + 1) for k in range(1, r + 1))
        l1m = expm1((h + terms) * log1p(2 * s.eps / (1 - s.eps)) - h * log1p(-s.D0))
        assert L + LD / 2 <= 1 and s.D0 <= 0.4
        Lp = sqrt(L * L + 6.1 * s.eps) + LD + 2 * l1m
        T1 = np.zeros_like(s.Y)
        for r in range(1, h + 1):
            sd = sqrt(max(1 - r / H, 0))
            Db = np.maximum.accumulate(np.maximum(np.abs(s.smoothed(s.X, sd)), np.abs(s.smoothed(-s.X, sd)))) + 1e-15
            T1 += comb(h, r) * np.array([np.interp(y / sqrt(H) + sqrt(r / H) * s.z, s.X, Db) ** r @ s.wz for y in s.Y])
        T2 = np.array([np.interp(y / sqrt(H) + s.z, s.X, s.Rbar) ** h @ s.wz for y in s.Y]) - 1
        Dp = np.minimum(T1, T2) * (1 + l1m) + l1m
        g = np.maximum(s.Psi(Dp), s.Psi(-np.minimum(1, T1 + l1m)))
        lead = s.alpha**2 / 2 * np.exp(np.minimum(s.alpha * Dp, 700)) * Lp**2
        tail = 4 * h * np.exp(log_ndtr(-s.Y))
        up, i = min((lead[i] + float(tail[i:-st:st] @ g[i + st::st]), i) for i in range(100, 400) for st in (3, 5, 12))
        return up, s.alpha**2 / 2 * Lp**2, s.Y[i], L


here = Path(__file__).parent
tab = re.search(r'TABLE = """(.*?)"""', (here / "../obstacles/moment_matching.py").read_text(), re.S).group(1)
old = np.array([1.0] * 60 + [int(w, 16) / 2.0**64 for line in tab.split("\n") if line.strip() for w in line.split()[1:]])
print("control, the table of the masked-sum file at h = 6 with no term (printed there: -59.0): %.1f" % log2(Table(old, 0.0175, alpha=128.0).whole(6, 0, 0)[0]))
rows = re.split(r"\n(?=\d+ of )", (here / "_dealt_noise_tables.txt").read_text())[1:]
for n, row in enumerate(rows):
    first, words = row.split("\n", 1)
    name, B, T, d, rho = first.split("; ")
    B, T, d, rho = float(B), int(T), int(d), float(rho)
    W = np.array([int(x, 16) / 2.0**64 for x in words.split()])
    t = Table(W, B, alpha=128.0)
    case = lambda t, T, d, rho: [log2(t.whole(h, rho * (d - min(h - 1, d)) / d, d - min(h - 1, d))[0]) for h in range(1, T + 1)]
    print("%s: B = %.3f, rho = %.1f, p = %.4f, slope %.2f; log2 Xi at order 128 for h = 1, 2, ...: %s" % (name, B, rho, t.p, t.slope, " ".join("%.1f" % x for x in case(t, T, d, rho))))
    if n == 0:
        xs = np.arange(-13, 13.0001, 0.002)
        quad = lambda v: log2(float(t.smoothed(sqrt(v) * xs, sqrt(1 - v)) ** 2 @ np.exp(-xs * xs / 2)) * 0.002 / sqrt(2 * pi))
        chi = lambda v: log2(float(np.sum(v ** np.arange(1, t.J + 1) * t.Rh[1:] ** 2)) + v ** (t.J + 1) * t.rest)
        print("  log2 chi^2 of one score at b = B: beside the term %.1f, term answered twice %.1f, four times %.1f, stripped %.1f" % (chi(1 / 4), chi(4 / 7), chi(10 / 13), log2(t.chi2)))
        print("  stripped, at the longest shift of the key check %.1f, at a typical shift (b^2 = 0.72 B^2) %.1f" % (quad(1 - 2.8e6 / 6.3e7), quad(0.72)))
        print("  control, three dealers of the same width: largest log2 Xi %.1f" % max(case(t, 4, 3, 2.25)))
        W2 = W.copy()
        W2[100] += 2.0**-30
        print("  control, one entry moved by 2^-30: log2 Xi at h = 1 is %.1f" % log2(Table(W2, B, alpha=128.0).whole(1, 3, 4)[0]))
print("least variance of a part after K = 1, 2, 3 fresh dealings at T = 7:", [round((1 + sqrt(K) * 6) ** 2 / 49, 2) for K in (1, 2, 3)])
