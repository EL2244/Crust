"""Checked inputs beyond 13 signers (proofs/lower-bounds/any-law.md, end of section 3): one weight on all key parts, and a product of weights.

Run:  python3 any_law_products.py   (about two minutes)

Error, widths, hard pairs, Lemma 3 and the cells of Theorem 4 are those of any_law.py. One weight of height 1/delta, with delta = Phi(-K), meets a shift
of length T b0. Past an exponent of 2 the best line over F touches it far from A = 1, so this column takes a finer grid in A^2 and more slopes.
In a product each signer has the height delta^(-1/T) and meets sqrt(T) b0, and Lemma 3 asks for delta^(1/T) < 1/2.
First order means F = exp(-L times the length). The cells bound G0 over all hard pairs and all splits of the covariance.
"""
import sys
from math import exp, log, sqrt
from pathlib import Path

import numpy as np
from scipy.special import log_ndtr, ndtri

A, F, bad = {"__name__": "part"}, {"__name__": "part"}, []
for space in (A, F):
    exec((Path(__file__).resolve().parent / "any_law.py").read_text().split('print("Control')[0], space)
F["GRID"] = np.unique(np.r_[F["GRID"], np.geomspace(1e-3, 400, 4000)])
F["ONE"] = int(np.searchsorted(F["GRID"], 1.0))
EPS, TAU, N1, B0, hazard, xerr, g_zero = (A[n] for n in ("EPS", "TAU", "N1", "B0", "hazard", "xerr", "g_zero"))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


each = lambda t, k: float(-ndtri(exp(log_ndtr(-k) / t)))      # Phi(-each) = Phi(-k)^(1/t)
kept = lambda t, k: 2 * log(1 - xerr(k, t))      # the factor (1 - x')^2 of Theorem 2 (2)
first = lambda t, k: t * hazard(each(t, k)) * sqrt(t) * B0 + kept(t, k)
best = lambda t: max((k for k in np.arange(7.5, 8.5, 0.01) if each(t, k) > 0), key=lambda k: first(t, k))
joint = lambda t, k: exp(kept(t, k)) / F["mass"](np.array([t * B0]), np.array([0.0]), k, np.array([TAU * 2 * B0 / N1]), F["ln_f_one"], np.geomspace(.2, 30, 400))[0]
one = lambda t: max(joint(t, k) for k in np.arange(7.4, 8.3, 0.1))
gauss = lambda t: -ndtri(EPS) * t * B0 + (t * B0) ** 2 / 2      # a joint test on Gaussian pieces that clips the mass EPS, at the mean length

print("One weight. T: the exponent L T b0 at K = 8; ln of the bound on attempts")
for t in (9, 11, 12, 13, 14, 17):
    print(f"   {t}: {hazard(8.0) * t * B0:.2f}; {log(one(t)):.2f}")
check("the exponent passes 2 between T = 12 and 13", hazard(8.0) * 12 * B0 < 2 < hazard(8.0) * 13 * B0)

print("A product of weights. T: K, and K of one signer | first order: attempts, ln over T | by cells: the same | one weight: attempts, and over T^2")
got = {}
for t in (17, 25, 33, 34, 40, 50):
    k = best(t)
    got[t] = first(t, k), t * g_zero(t, each(t, k)) + kept(t, k), log(one(t)), t * log_ndtr(-each(t, k)) - log_ndtr(-k)
    a, b, c = got[t][:3]
    print(f"   {t}: {k:.2f}, {each(t, k):.2f} | {exp(a):.1f}, {a / t:.3f} | {exp(b):.1f}, {b / t:.3f} | {exp(c):.1f}, {exp(c) / t ** 2:.3f}", flush=True)
print("the largest T with delta^(1/T) < 1/2 at K = 8 and 8.2:", [max(t for t in range(2, 99) if each(t, k) > 0) for k in (8.0, 8.2)])
check("the heights of the signers multiply to 1/delta", all(abs(x[3]) < 1e-9 for x in got.values()))
check("the cells lie under first order, within 5% of the exponent", all(0.95 * x[0] < x[1] < x[0] for x in got.values()))
check("one weight leads the cells up to T = 33, and the cells lead from 34 on", all((x[2] > x[1]) == (t <= 33) for t, x in got.items()))
check("each bound lies under the attempts of a joint test on Gaussian pieces, %.0f at T = 17 and %.0f at 50" % (exp(gauss(17)), exp(gauss(50))), all(max(x[:3]) < gauss(t) for t, x in got.items()))
whole = 17 * hazard(8.0) * sqrt(17) * B0 + kept(17, 8.0)
check("control: with the height 1/delta at each signer the product would give %.0f at T = 17, above that test" % exp(whole), whole > gauss(17))
sys.exit(1 if bad else 0)
