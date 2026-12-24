"""Shaped nonces: the key check in floating point, the cost Lambda, and the search for a row."""
from fractions import Fraction
from math import ceil, comb, e, exp, isqrt, log, log1p, sqrt

import numpy as np

from _fit import BUDGET, MARGIN, ROUNDING, attempts, hint_curve, price, range_bits, up4
from _keycheck import COS, CUT, denominator, draw, nominal, spectra, weights
from _mldsa import SETS
from _steer import z_rate

A, P, XI, TOP, D0, ES = 4096, 1 + 1 / 256, 1 - 2**-10, 1 / 32, 2**-57.5, 1 + 2**-108
FILTER = {65: 64, 87: 78}  # the root of twice the bound in _steer.py: the longest that coefficients 1 to 255 of c c* can be under the filter


class Shaped:
    """T N K(masked) K(flags) V hid lnM nom order b2 mean worst nb. lnM, mean and worst are in units of 2^-30."""

    def __init__(self, name, line):
        self.ps, self.name = SETS[name], name
        (self.t, self.n, self.k, self.kf, self.v, self.hid, self.lnm, self.nom, self.order, self.b2,
         self.mean, self.worst, self.nb) = line
        self.signers, self.d = self.t, denominator(self.t, self.n)

    z = property(lambda r: 64 * r.d**2 * r.v)
    ln_m = property(lambda r: r.lnm / 2**30)
    h0 = property(lambda r: 2 * r.nom / r.z)
    kh = property(lambda r: (1 + r.order * XI) * r.b2 * r.h0)  # kappa h0
    gamma = property(lambda r: r.kh / (1 + r.kh))
    half = property(lambda r: r.order * (r.order + 1) / 2 * (1 + 2**-15))
    fixed = property(lambda r: r.ps.tau * r.half * r.h0 / (1 + r.kh) + 128 * ((r.order + 1) * r.b2 * r.h0 - log1p(r.kh)) + 0.01)

    def line(self):
        return [self.t, self.n, self.k, self.kf, self.v, self.hid, self.lnm, self.nom, self.order, self.b2, self.mean, self.worst, self.nb]


def statistics(row, gram):
    """The two statistics of the key check, for lines of spectra of gram; infinity at a refusal."""
    x, g, tau = gram / row.nom - 1, row.gamma, row.ps.tau
    w, inv = 1 + g * x, 2 / 3
    for _ in range(4):
        inv = inv * (2 - inv * w)  # at most 1 / w, whatever the start
    p = row.half * row.h0 / (1 + row.kh)**2 / g * (1 - inv)
    base = 128 * (((row.order + 1) * row.b2 * row.h0 - g) * x + g**2 * x**2 / 2 - g**3 * x**3 / 3 + g**4 * x**4 / (4 * (1 - g))).mean(axis=1)
    p0 = p.mean(axis=1)
    f = p - p0[:, None]
    ok = 2 * row.b2 * (gram.mean(axis=1) + 2 * abs(gram @ COS.T).sum(axis=1) / 128) <= row.z * TOP
    worst, out = base + tau * p0 + FILTER[row.name] * np.sqrt((f**2).mean(axis=1)), base + tau * p0
    for k in range(tau, 1, -1):
        a, sq = abs(f @ COS.T) / 128, (f**2).mean(axis=1)
        cut = 2 * np.sqrt(sq / 255) * CUT[k - 2] / 256
        u = (k - 1) * cut + 2 * np.maximum(2 * a - cut[:, None], 0).sum(axis=1)
        ok &= (a.max(axis=1) <= 1 / 8) & (u <= 8)
        u = np.clip(u, 1e-9, 8)
        r = np.where(ok, 4 * (np.cosh(u) - 1) / (u**2 * (257 - k)), 0)
        out = out + (k - 1) * r * sq
        f = f + r[:, None] * (f**2 - sq[:, None])
    return np.where(ok, out, np.inf), np.where(ok, worst, np.inf)


def grams(name, t, n, keys, seed):
    ps, rng, w = SETS[name], np.random.default_rng(seed), weights(t, n)
    return np.stack([spectra(ps, draw(ps, None, comb(n, t - 1), rng), w) for _ in range(keys)])


def ln_dither(row):
    """The logarithm of the factor that randomized rounding adds to the moment."""
    if row.d == 1:
        return 0.0
    k1, q, dim = row.order / P, 257, row.ps.n1 + row.ps.n2
    eta, w0 = q * k1**2 / (4 * row.v), (1 + TOP) * sqrt(row.ps.tau * TOP / row.b2) + 0.01
    return k1 * dim / (2 * row.v) + (-dim / 2 * log1p(-17 / 16 * (1 + TOP)**2 * eta) + 17 * eta * w0**2 - 128 * log1p(-34 * eta * TOP)) / q


def cost(row, k, log_qs=64):
    """The loss Lambda of a row, with its parts."""
    m, k1 = exp(row.ln_m), row.order / P
    moment = lambda budget: ES**2 * exp(min(0, ln_dither(row) + (row.fixed + budget / 2**30 + 1e-5 - row.order * row.ln_m) / P))
    clip = moment(row.worst) / (e * k1) + ES * m * D0
    if clip > 2**-30:
        return dict(lam=float("inf"))
    flag = 3 * 2**-110 + ES * clip
    g_flag = A**2 * flag**2 / (2 * (m - 1)) * exp(A * flag * max(1, 1 / (m - 1)))
    release = lambda mu: exp(2 * A * clip) * (A * mu * (1 / (e * k1) + D0) + 8 * A**2 * D0**2 * m * m)
    g_rel, mean = release(moment(row.worst)), release(8 * moment(row.mean))
    lam = 2.0**log_qs * k * (max(h * m**-h for h in range(1, row.t + 1)) * exp(256 * row.t * g_rel) * mean + row.t * (g_flag + A * 2**-109))
    return dict(lam=lam, clip=clip, flag=g_flag, rel=g_rel, mean=mean)


def least_m(row, c):
    lo, hi = 0.05, 2.0
    for _ in range(40):
        mid = (lo + hi) / 2
        row.lnm = ceil(mid * 2**30)
        lo, hi = (lo, mid) if cost(row, attempts("masked", c * exp(-row.t * mid)))["lam"] <= BUDGET - 5 else (mid, hi)
    row.lnm = up4(hi * 2**30)
    p = c * exp(-row.t * row.ln_m)
    row.k, row.kf = attempts("masked", p), attempts("flags", p)


def budgets(row, sample, rate=0.988):
    a, b = (x.reshape(sample.shape[:2]).max(axis=1) for x in statistics(row, sample.reshape(-1, 128)))
    row.worst = ceil(np.quantile(np.append(b[np.isfinite(b)], 0), 0.999, method="higher") * 100) * 2**30 // 100
    row.mean = ceil(min(np.quantile(a, rate, method="higher"), 50) * 100) * 2**30 // 100
    return int(((a <= row.mean / 2**30) & (b <= row.worst / 2**30)).sum())


def fit(job):
    name, t, n, hid0 = job
    ps, (curve, _, _), best = SETS[name], hint_curve(name), None
    nom = up4(nominal(ps, None, t, n) / ps.tau)
    shares = t * comb(n, t)
    small = grams(name, t, n, max(150, 2400 // shares), 7 * name + 10 * t + n)
    for hidden in (hid0 - 500, hid0 - 250, hid0, hid0 + 250):
        v = (hidden**2 // t - ROUNDING) // 10**5 * 10**5
        hid = isqrt(t * (v + ROUNDING))
        c = curve(hid) * z_rate(ps, (32 * v * t)**0.5) - MARGIN
        for reach in (10.5, 11.5, 12.5):
            for depth in (0.36, 0.43, 0.5):
                row = Shaped(name, [t, n, 1, 1, v, hid, 1, nom, 1, 1, 0, 0, range_bits(ps, None, t, n)])
                row.order = round(reach / sqrt(ps.tau * row.h0))
                row.b2 = max(12, round(depth / (row.order * row.h0)))
                budgets(row, small)
                least_m(row, c)
                if best is None or t * row.ln_m - log(c) < best[0]:
                    best = (t * row.ln_m - log(c), row, c)
    _, row, c = best
    keys = 3000 if shares > 20 else 4000
    budgets(row, grams(name, t, n, keys, 11 * name + 10 * t + n))
    least_m(row, c)
    fresh = grams(name, t, n, keys, 13 * name + 10 * t + n)
    a, b = (x.reshape(fresh.shape[:2]).max(axis=1) for x in statistics(row, fresh.reshape(-1, 128)))
    passed = int(((a <= row.mean / 2**30) & (b <= row.worst / 2**30)).sum())
    return dict(set=name, line=row.line(), c=round(float(c), 4), keys=keys, passed=passed)


if __name__ == "__main__":
    import json
    from multiprocessing import Pool
    from _table import rows
    jobs = [(s, r.t, r.n, r.hidden) for s in (65, 87) for r in rows("STOCK_%d" % s)]
    with Pool(7) as pool:
        out = []
        for r in pool.imap_unordered(fit, sorted(jobs, key=lambda j: -j[1] * comb(j[2], j[1]))):
            row = Shaped(r["set"], r["line"])
            print(r, round(exp(row.ln_m), 4), round(cost(row, row.k)["lam"]), round(price("masked", row, row.k, r["c"], 10)["up"] / 1000, 1),
                  round(price("flags", row, row.kf, r["c"])["up"] / 1000, 1), flush=True)
            out.append(r)
    json.dump(sorted(out, key=lambda r: (r["set"], r["line"][:2])), open("_rows_shaped.json", "w"))
