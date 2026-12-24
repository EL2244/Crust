"""The smoothed rounding: the rule that simulates a crossing from a rare Gaussian hint, for hidden noise that is a Gaussian plus a uniform
choice among offsets. Its cost, its matrix Chernoff budget and its Renyi moment."""
from math import comb, log, sqrt

import numpy as np
from scipy.special import log_ndtr, logsumexp

G = 523776.0
lphi = lambda t: -t * t / 2 - 0.5 * np.log(2 * np.pi)
lQ = lambda t: log_ndtr(-t)

class Noise:
    def __init__(self, sig, spans=(), step=0.0):
        off, w = np.array([0.0]), np.array([1.0])
        for m in spans: w = np.convolve(w, np.ones(m) / m)
        if spans: off = (np.arange(len(w)) - (len(w) - 1) / 2) * step
        self.sig, self.off, self.lw = sig, off, np.log(w)
        self.dev = sqrt(sig * sig + (w * off * off).sum())
    def lp(self, d): return logsumexp(self.lw + lQ((d[..., None] - self.off) / self.sig), axis=-1)
    def derivs(self, d):
        t = (d[:, None] - self.off) / self.sig; l = self.lw + lphi(t); l1 = logsumexp(l, axis=1); w = np.exp(l - l1[:, None])
        return l1 - log(self.sig), (w * t).sum(1) / self.sig     # log slope, curvature over slope

def moment(lp, lq, a):
    p, q = np.exp(lp), np.exp(lq); d1 = lp - lq; d0 = np.log1p((q - p) / (1 - q))
    def h(d):
        ad = a * d
        return np.where(np.abs(ad) < 1e-3, a * (a - 1) * d * d / 2 * (1 + (a + 1) * d / 3), np.expm1(np.minimum(ad, 600)) - a * np.expm1(np.minimum(d, 600)))
    return np.where(a * d1 > 50, np.exp(np.minimum(lq + a * d1, 100)), q * h(d1)) + (1 - q) * h(d0)

class Rule:
    """At distance d: look with chance pi at a hint of deviation g and cross if it passes tau g; cross unseen with chance pi1."""
    def __init__(self, noise, a, emax, mu, n=900, closed=None):
        self.noise, self.a, self.emax = noise, a, emax
        top = noise.off.max() + 16.5 * noise.sig + emax
        self.d = d = np.linspace(0, top, n); lp = noise.lp(d); ls, rho = noise.derivs(d)
        if closed:
            t = d / noise.sig; tau = np.where(t <= 1, t, np.maximum(1 + closed[0] * (t - 1), t - closed[1])); gs = (noise.sig * np.where(t <= 1, 1, tau / np.maximum(t, 1e-9)))[:, None]
        else: gs = np.broadcast_to(np.geomspace(noise.sig / 6, noise.dev * 1.6, 160), (n, 160))
        tau = rho[:, None] * gs; lpi = ls[:, None] + np.log(gs) - lphi(tau)
        share = np.exp(np.minimum(lpi + lQ(tau) - lp[:, None], 5)); other = np.exp(np.minimum(lpi + lQ(-tau), 5)) / (1 - np.exp(lp))[:, None]
        good = (share <= 1 + 1e-9) & (other <= 1 + 1e-9)
        with np.errstate(divide="ignore"): lfix = lp[:, None] + np.log1p(-np.minimum(share, 1))
        obj = np.exp(np.minimum(lpi, 5)) / gs**2 * noise.dev**2
        if not closed:
            for e in (emax * .8, -emax * .8):
                lq = np.minimum(np.logaddexp(lfix, lpi + lQ(tau - e / gs)), -1e-300)
                with np.errstate(all="ignore"): obj = obj + np.nan_to_num(moment(noise.lp(d - e)[:, None], lq, a), nan=1e300) / mu
        k = np.where(good, obj, np.inf).argmin(1); i = np.arange(n); assert good[i, k].all()
        self.g, self.tau, self.lpi, self.lfix = gs[i, k], tau[i, k], lpi[i, k], lfix[i, k]
        self.mean = 2 / G * np.trapezoid(np.exp(self.lpi) / self.g**2, d)          # mean precision of one coefficient
    def budget(self, B, stat):
        lam = log(6 * 256) + stat * log(2); best = np.inf
        for th in np.geomspace(1e3, 1e8, 200):
            x = 49 * th / self.g**2
            psi = 2 / G * np.trapezoid(np.exp(np.minimum(self.lpi + x, 600)) - np.exp(self.lpi), self.d) / 49
            best = min(best, (lam + psi * B) / th)
        return best
    def table(self, m=36):
        es = np.linspace(0, self.emax, m + 1)[1:]; out = []
        for e in es:
            v = 0
            for s in (e, -e):
                lq = np.logaddexp(self.lfix, self.lpi + lQ(self.tau - s / self.g))
                v = v + np.expm1(6 * np.log1p(moment(self.noise.lp(self.d - s), lq, self.a)))
            out.append(np.trapezoid(v, self.d) / G)
        return es, np.array(out)

class Mixed(Rule):
    """Near the ends of a dithered noise the simulator draws the offset itself and uses the rule for a Gaussian. The switch is at distance cut."""
    def __init__(self, noise, a, emax, mu, cut, gam, D):
        Rule.__init__(self, noise, a, emax, mu)
        self.far = self.d >= cut; t = (self.d[self.far][:, None] - noise.off) / noise.sig; s = np.abs(t); self.sgn = np.where(t >= 0, 1.0, -1.0)
        self.t2 = np.where(s <= 1, s, np.maximum(1 + gam * (s - 1), s - D)); self.r2 = np.where(s <= 1, 1.0, s / np.maximum(self.t2, 1e-9))
        self.lpi2 = np.where(s <= 1, 0.0, lphi(s) - lphi(self.t2) - np.log(self.r2))
        with np.errstate(divide="ignore"): self.lfix2 = lQ(s) + np.log1p(-np.minimum(np.exp(self.lpi2 + lQ(self.t2) - lQ(s)), 1))
        self.mean = 2 / G * np.trapezoid(self.mgf(None), self.d)
    def mgf(self, th):
        w = np.exp(self.noise.lw); x1, x2 = 1 / self.g**2, self.r2**2 / self.noise.sig**2
        if th is None: v, v2 = np.exp(self.lpi) * x1, np.exp(self.lpi2) * x2
        else: v, v2 = (np.exp(np.minimum(self.lpi + 49 * th * x1, 600)) - np.exp(self.lpi)) / 49, (np.exp(np.minimum(self.lpi2 + 49 * th * x2, 600)) - np.exp(self.lpi2)) / 49
        v = v.copy(); v[self.far] = (w * v2).sum(1); return v
    def budget(self, B, stat):
        lam = log(6 * 256) + stat * log(2)
        return min((lam + 2 / G * np.trapezoid(self.mgf(th), self.d) * B) / th for th in np.geomspace(3e3, 1e7, 60))
    def lq(self, e):
        lq = np.logaddexp(self.lfix, self.lpi + lQ(self.tau - e / self.g))
        l = np.logaddexp(self.lfix2, self.lpi2 + lQ(self.t2 - self.sgn * self.r2 * e / self.noise.sig))
        with np.errstate(divide="ignore"): l = np.where(self.sgn > 0, l, np.log1p(-np.exp(l)))
        lq[self.far] = logsumexp(self.noise.lw + l, axis=1); return lq
    def table(self, m=24):
        es = np.linspace(0, self.emax, m + 1)[1:]
        return es, np.array([np.trapezoid(sum(np.expm1(6 * np.log1p(moment(self.noise.lp(self.d - s), self.lq(s), self.a))) for s in (e, -e)), self.d) / G for e in es])

class Closed:
    """The printed rule: exact up to t = 1, and tau^2 = 1 + g^2 (t^2 - 1) beyond, in units of the hidden width. M is 0 beyond t_max."""
    def __init__(self, sig, a, emax, g, n=4001):
        self.sig, self.a, self.emax = sig, a, emax
        self.t = t = np.linspace(1e-6, 16.5 + emax / sig, n); self.tau = tau = np.where(t <= 1, t, np.sqrt(1 + g * g * np.maximum(t * t - 1, 0))); self.r = r = t / tau
        self.lpi = lphi(t) - lphi(tau) - np.log(r); share = np.exp(self.lpi + lQ(tau) - lQ(t)); assert share.max() <= 1 + 1e-9 and self.lpi.max() <= 1e-9
        with np.errstate(divide="ignore"): self.lfix = lQ(t) + np.log1p(-np.minimum(share, 1))
        self.cost = np.trapezoid(np.exp(self.lpi) * r * r, t); self.mean = 2 * self.cost / (G * sig); self.looks = 2 * sig / G * np.trapezoid(np.exp(self.lpi), t)
        self.ths = np.geomspace(1e3, 1e8, 400)
        self.psi = np.array([2 * sig / G * np.trapezoid(np.exp(self.lpi) * np.expm1(np.minimum(49 * th * r * r / sig**2, 600)), t) / 49 for th in self.ths])
    def budget(self, B, stat): return float(((log(6 * 256) + stat * log(2) + self.psi * B) / self.ths).min())
    def table(self, m=48):
        es = np.geomspace(self.emax / 40, self.emax, m); out = []
        for e in es:
            v = sum(np.expm1(6 * np.log1p(moment(lQ(self.t - x), np.logaddexp(self.lfix, self.lpi + lQ(self.tau - self.r * x)), self.a))) for x in (e / self.sig, -e / self.sig))
            out.append(np.trapezoid(v, self.t) * self.sig / G)
        return es, np.array(out)

def exact_law(poly):
    """The law of one coefficient of c times poly: 49 places without replacement, random signs."""
    m = int(np.sort(abs(poly))[-49:].sum()); T = np.zeros((50, 2 * m + 1)); T[0, m] = 1
    for s in abs(poly):
        s = int(s); U = T[:-1]
        add = U.copy() if s == 0 else np.zeros_like(U)
        if s: add[:, s:] += U[:, :-s] / 2; add[:, :-s] += U[:, s:] / 2
        T[1:] += add
    return np.arange(-m, m + 1), T[49] / comb(256, 49)
def phi(law, table, scale=1.0):
    """The mean of (1 + F(e))^256 - 1 over the law of e, from a table of F."""
    es, F = table; e, w = law; e = np.abs(e) * scale; assert e.max() <= es[-1] * (1 + 1e-9)
    f = np.where(e < es[0], F[0] * (e / es[0])**6, np.exp(np.interp(np.log(np.maximum(e, 1e-9)), np.log(es), np.log(F))))
    return float((w * np.expm1(np.minimum(256 * np.log1p(f), 700))).sum())
def edge_law(rng):
    """The law for a polynomial of width 16 at the edge of the key check."""
    polys = np.rint(rng.normal(0, 16, (4000, 256))); top = np.sort(abs(polys), 1)[:, -49:].sum(1) / 16
    return exact_law(polys[np.argsort(top)[int(.99 * 4000)]])
