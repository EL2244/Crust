#!/usr/bin/env python3
"""Chooses set II again for other values of M under the same constraints, with a model of the byte counts,
and prices the baseline of Section H. The model's widths are real numbers and q need not be prime."""
import os
import sys
from math import comb, e, log, log2, pi, sqrt
import numpy as np
from scipy.optimize import brentq, minimize
from scipy.stats import norm

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, shape_randomized

d, k = 128, 31
rng = np.random.default_rng(1)
twist = np.exp(1j * pi * np.arange(d) / d)
p, v = k / d, (int(65536 * sqrt(k / d / 3)) + 1) / 65536
pwt = log(comb(d, k)) + k * log(p) + (d - k) * log(1 - p)


def spectra(x):
    """sum of |x_i(zeta)|^2 over the components, at one root of each conjugate pair"""
    return (abs(np.fft.fft(x * twist)) ** 2).sum(axis=1)[:, :d // 2]


def gauss_bits(w):
    return log2(w * sqrt(2 * pi * e))


def hint_bits(w, step):
    """Entropy of a hint, given the place of the verifier's value in its cell."""
    j, f = np.arange(-40, 41)[:, None], (np.arange(64)[None, :] + .5) / 64
    pr = np.maximum(norm.cdf((j + 1 - f) * step / w) - norm.cdf((j - f) * step / w), 1e-300)
    return -(pr * np.log2(pr)).sum() / 64


def sig_bytes(m1, n, w1, w2, step):
    return 17 + 5 + 30 + (m1 * gauss_bits(w1) + n * hint_bits(w2, step)) / 8


def norm_bound(m1, n, w1, w2, step, t):
    """Mean length of (z', e') plus t deviations, for independent coordinates."""
    u = step * step / 12
    mean = m1 * w1 ** 2 + n * (w2 ** 2 + u)
    var = 2 * m1 * w1 ** 4 + n * (2 * w2 ** 4 + 4 * w2 ** 2 * u + .8 * u * u)
    return sqrt(mean) + t * sqrt(var / mean) / 2


class Shape:
    def __init__(s, l1, l2):
        s.l1, s.l2, s.m1, s.n = l1, l2, l1 * d, l2 * d
        s.key = [spectra(rng.binomial(4, .5, (2000, l, d)) - 2.) for l in (l1, l2)]
        s.r = [spectra(rng.normal(size=(2000, l, d))) for l in (l1, l2)]
        lo, hi = 10 ** 5, 10 ** 7
        while hi - lo > 100:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if lwe_block(s.m1, s.n, mid, 1) >= 624 else (lo, mid)
        s.qmax = lo

    def delta(s, s1, s2, M, g, pk):
        """log2 of the bound Delta that a fraction pk of the keys meet"""
        P = s.key[0] / s1 ** 2 + s.key[1] / s2 ** 2
        lam, bar = g * (g + 1) / 2, P.mean(axis=1)
        br = 1 - 2 * lam * v * (P - bar[:, None])
        x = lam * k * bar - np.log(np.maximum(br, 1e-300)).sum(axis=1)
        return (np.quantile(x, pk) + g * log(g / M) - (1 + g) * log(1 + g) - pwt) / log(2)

    def sigma(s, a, M):
        """least sigma1, over gamma, at sigma2 = a sigma1"""
        one = lambda g: brentq(lambda w: s.delta(w, a * w, M, g, TARGET['pk']) + 131, 200, 40000, xtol=.5)
        g = minimize(lambda g: one(g[0]), [160 / log(M)], method='Nelder-Mead', options={'xatol': 1, 'fatol': .5}).x[0]
        return min((one(h), h) for h in (int(g), int(g) + 1))

    def masking(s, q, s1, s2, r1, r2):
        K = [s.n * log2(q) + sum(c / 2 * log2((r ** -2 + a * k * w ** -2) / (4 * pi)) for c, r, w in ((s.m1, r1, s1), (s.n, r2, s2))) for a in (0, 2)]
        u = np.linspace(.5, 1, 1001)
        psi = lambda u: -(s.m1 + s.n) / 2 * (u - 1 - np.log(u)) * log2(e)
        return np.logaddexp2(np.logaddexp2(psi(u), (51 + K[0]) / 2), (51 + K[1] + psi(2 * u)) / 2).min() - log2(TARGET['pok'])

    def spec(s, r1, r2):
        return sqrt(np.quantile((s.r[0] * r1 ** 2 + s.r[1] * r2 ** 2).max(axis=1), TARGET['pok']))

    def price(s, q, s1, s2, b):
        """Bytes at modulus q and rho2 = b rho1, or None"""
        f = lambda r: s.masking(q, s1, s2, r, b * r) - TARGET['mask']
        if q > s.qmax or f(2000) > 0:
            return None
        r1 = brentq(f, 1, 2000)
        r2, beta = b * r1, min(q / 2, np.exp(shape_randomized(q, s.n, s.m1 + d, 637)[2][0]))
        Bs = s.spec(r1, r2)
        B, w1, w2 = beta - sqrt(k) * Bs, sqrt(s1 ** 2 + k * r1 ** 2), sqrt(s2 ** 2 + k * r2 ** 2)
        f = lambda st: norm_bound(s.m1, s.n, w1, w2, st, TARGET['t']) - B
        if f(w2 / 4) > 0:
            return None
        step = brentq(f, w2 / 4, q)
        # the grid step keeps the pass rate of step 2 of Rand, which is about exp(-2 n exp(-2 pi^2 rho2^2 / step^2))
        grid = r2 * pi * sqrt(2 / log(s.n / TARGET['grid']))
        return s.n * log2(q / grid) / 8 + sig_bytes(s.m1, s.n, w1, w2, step) + 32, r1, r2, q / grid, q / step, B, Bs


S = Shape(9, 8)
w1, w2 = sqrt(1201 ** 2 + k * 133 ** 2), sqrt(1431 ** 2 + k * 193 ** 2)
TARGET = {'pk': .3583, 'pok': .1257, 'grid': 1024 * np.exp(-2 * (pi * 193 * 891 / 288733) ** 2),
          't': brentq(lambda t: norm_bound(1152, 1024, w1, w2, 288733 / 70, t) - 91550, 0, 20)}
TARGET['mask'] = S.masking(288733, 1201, 1431, 133, 193)
print('set II in the model: bytes %.0f, log Delta %.1f, B_s %.0f, B at %.1f deviations, masking %.1f' % (
    1024 * log2(891) / 8 + sig_bytes(1152, 1024, w1, w2, 288733 / 70) + 32, S.delta(1201, 1431, 16, 58, TARGET['pk']),
    S.spec(133, 193), TARGET['t'], TARGET['mask']))
shapes = [S] + [Shape(l1, l2) for l1, l2 in ((9, 9), (10, 7), (10, 8), (10, 9), (11, 8))]
for M in 16, 8, 4:
    best = None
    for s in shapes:
        ratios = np.arange(.7, 1.8, .15)
        sig = [s.sigma(a, M) for a in ratios]

        def at(x):
            s1 = np.interp(x[0], ratios, [w for w, g in sig])
            r = .7 <= x[0] <= 1.75 and min(x) > .1 and s.price(s.qmax * min(1, x[1]), s1, x[0] * s1, x[2])
            return r and r + (s.l1, s.l2, s.qmax * min(1, x[1]), s1, x[0] * s1, np.interp(x[0], ratios, [g for w, g in sig]))

        starts = [(a, f, b) for a in (1, 1.3) for f in .9 ** np.arange(15) for b in (1.3, 1.8, 2.4)]
        cost = lambda x: (at(x) or [1e9])[0]
        r = at(minimize(cost, min(starts, key=cost), method='Nelder-Mead', options={'xatol': 1e-3, 'fatol': .2}).x)
        if r and (best is None or r[0] < best[0]):
            best = r
    print('M = %d: bytes %.0f; rho %.0f %.0f, J_T %.0f, J %.0f, B %.0f, B_s %.0f; ranks %d %d, q %.0f, sigma %.0f %.0f, gamma %.0f' % ((M,) + best))

# The baseline: set I's widths and modulus, no shift, the key rounded to J_K levels, and B as large as set I's beta.
q, best = 319733, None
for JK in range(64, 1024, 4):
    w2 = sqrt(913 ** 2 + k * (q / JK) ** 2 / 12)
    f = lambda st: norm_bound(1152, 896, 793, w2, st, TARGET['t']) - 87900
    if f(1) < 0:
        step = brentq(f, 1, q)
        r = 896 * log2(JK) / 8, sig_bytes(1152, 896, 793, w2, step)
        if best is None or sum(r) < best[0]:
            best = (sum(r),) + r + (log2(JK), q / step)
print('baseline: bytes %.0f = key %.0f + signature %.0f, key bits a coordinate %.1f, J %.0f' % best)
