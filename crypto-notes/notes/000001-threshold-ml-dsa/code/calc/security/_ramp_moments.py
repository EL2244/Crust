"""The bound Xi of the masked-sum theorem on the tables of code/rime-wider, and the bound Xi' of proofs/rime-wider-adaptive.md.
Norms come from Hermite coefficients at 60 digits. Envelopes and tails are in double precision on a grid, as in ../all-live/tables.py."""
import re
from functools import lru_cache
from math import comb, expm1, log, log1p, pi, sqrt
from pathlib import Path

import numpy as np
from mpmath import mp, mpf
from scipy.special import log_ndtr, ndtr

mp.dps = 60
EPS, ETA, STEP, TERMS = 2.0**-110, 2.0**-57, 0.0125, 700
X = np.arange(0, 44.0001, STEP)
Z = np.arange(0.02, 13.001, 0.02)
ZMASS = 2 * (ndtr(-(Z - 0.02)) - ndtr(-Z))  # |xi| falls in (z - 0.02, z]
Y = np.concatenate([np.arange(2, 16, 0.025), np.arange(16, 60.01, 0.25)])
FAR = np.arange(60, 600.0)


def tables():
    text = (Path(__file__).resolve().parents[2] / "rime-wider" / "src" / "tables.rs").read_text()
    found = re.findall(r"/// B = (\d+)/(\d+),.*?(\d+) cells a unit.*?const (\w+): .*?= \[(.*?)\];", text, re.S)
    return {name: (int(b), int(d), int(cells), [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", body)]) for b, d, cells, name, body in found}


class Rule:
    """R(u) = W(u - B) exp(B u - B^2 / 2) / p for a table W, or for 1 - W if refused is set, and delta = R - 1."""

    def __init__(self, b, d, cells, entries, refused=False):
        exact = [1 - mpf(v) / 2**64 if refused else mpf(v) / 2**64 for v in entries]
        edges, B = [-10 + mpf(j) / cells for j in range(len(exact) - 1)], mpf(b) / d
        jumps = [y - x for x, y in zip(exact, exact[1:])]
        p = exact[0] + sum(j * mp.ncdf(-e) for j, e in zip(jumps, edges))
        weight = [j * mp.npdf(e) for j, e in zip(jumps, edges)]
        low, now, s, whole, self.coef = [mpf(0)] * len(edges), [mpf(1)] * len(edges), p - exact[0], mpf(1), []
        for j in range(TERMS):  # s_j = sum over edges of jump times the integral of phi(z) h_j(z + B) above the edge
            s, whole = (B * s + sum(w * h for w, h in zip(weight, now))) / mp.sqrt(j + 1), whole * B / mp.sqrt(j + 1)
            self.coef.append((s + exact[0] * whole) / p)
            low, now = now, [((e + B) * h - mp.sqrt(j) * g) / mp.sqrt(j + 1) for e, h, g in zip(edges, now, low)]
        cut = [-mp.inf] + edges + [mp.inf]
        self.alone = mp.exp(B * B) * sum(w * w * (mp.ncdf(y - B) - mp.ncdf(x - B)) for w, x, y in zip(exact, cut, cut[1:])) / p**2 - 1
        self.B, self.p, self.psi, self.e = float(B), float(p), np.array([float(v) for v in exact]), np.array([float(e) for e in edges])
        self.jump = np.diff(self.psi)
        self.mass = 2 * ETA * np.abs(self.jump) * np.exp(-np.maximum(np.abs(self.e) - ETA, 0)**2 / 2) / sqrt(2 * pi) / self.p
        self.D0, self.window = float(self.mass.sum()), 2 * ETA * float(np.abs(self.jump) @ np.exp(self.B * (self.e + self.B + ETA))) / self.p

    @lru_cache(None)
    def norm(self, c):
        """The norm of T_rho delta for rho^2 = c <= 1."""
        return float(mp.sqrt(self.alone if c >= 1 else sum(mpf(c)**(j + 1) * v * v for j, v in enumerate(self.coef)) + mpf(c)**TERMS * self.alone))

    def rounding(self, c):
        """A bound on the norm of T_rho (R+ - R-)."""
        if c >= 1:
            return sqrt(float(np.abs(self.jump) @ (self.mass * np.exp(self.B * (np.abs(self.e) + 1)))) / self.p)
        return float(self.mass @ np.exp(c * (np.abs(self.e + self.B) + ETA)**2 / (2 * (1 + c)))) / (1 - c * c)**.25

    def smoothed(self, x, s):
        """E delta(x + s xi)."""
        B, out, total = self.B, np.empty(len(x)), np.concatenate([[0], np.cumsum(self.jump)])
        for i in range(0, len(x), 256):
            u = x[i:i + 256] - B * (1 - s * s)
            lo, hi = np.searchsorted(self.e, [u.min() - 9.5 * s, u.max() + 9.5 * s])
            mean = self.psi[0] + total[lo] + ndtr((u[:, None] - self.e[None, lo:hi]) / s) @ self.jump[lo:hi]
            out[i:i + 256] = mean * np.exp(B * x[i:i + 256] - B * B * (1 - s * s) / 2) / self.p - 1
        return out

    @lru_cache(None)
    def raw(self):
        """Nondecreasing bounds on |delta| and on max(R, 1) over |u| <= x."""
        d, r = np.zeros(len(X)), np.ones(len(X))
        for sign in (1, -1):
            for x in (sign * X, sign * np.maximum(X - STEP, 0)):
                for off in (-STEP, 0, STEP):
                    v = self.psi[np.searchsorted(self.e, x - self.B + off, side="right")] * np.exp(self.B * x - self.B**2 / 2) / self.p
                    d, r = np.maximum(d, np.abs(v - 1)), np.maximum(r, v)
        return np.maximum.accumulate(d), np.maximum.accumulate(r)

    @lru_cache(None)
    def envelope(self, s):
        x = X[:1 + int(16 / STEP)]
        v = np.maximum(np.abs(self.smoothed(x, s)), np.abs(self.smoothed(-x, s)))
        v = np.maximum(v, np.append(v[1:], v[-1])) * 1.01 + 1e-13 + self.window / (s * sqrt(2 * pi))
        return np.concatenate([np.maximum.accumulate(v), np.ones(len(X) - len(x))])

    def mean_power(self, env, h, rho, r):
        at = np.minimum(np.ceil((Y[:, None] / sqrt(h) + rho * Z[None, :]) / STEP + 1e-9).astype(int), len(X) - 1)
        return env[at]**r @ ZMASS + env[-1]**r * 2 * ndtr(-13.0)

    def slack(self, h):
        return expm1(h * (2.0001 * EPS - log1p(-self.D0)))

    @lru_cache(None)
    def parts(self, h, gamma):
        """L', and D+ and D- on the grid Y, of the masked-sum theorem for h parties, with the damping gamma r / h in the norms."""
        N, d = ([0] + [f(gamma * r / h) for r in range(1, h + 1)] for f in (self.norm, self.rounding))
        L, LD, l1 = sum(comb(h, r) * N[r]**r for r in range(1, h + 1)), 2 * sum(comb(h, r) * r * d[r] * (N[r] + d[r])**(r - 1) for r in range(1, h + 1)), self.slack(h)
        dbar, rbar = self.raw()
        assert L + LD / 2 <= 1 and self.D0 <= 0.4 and dbar[-1] <= 1 and self.psi[-1] == 0
        T1 = sum(comb(h, r) * self.mean_power(dbar if r == h else self.envelope(sqrt(1 - r / h)), h, sqrt(r / h), r) for r in range(1, h + 1))
        T2 = self.mean_power(rbar, h, 1.0, h) - 1
        return sqrt(L * L + 6.1 * EPS) + LD + 2 * l1, np.maximum.accumulate(np.minimum(T1, T2) * (1 + l1) + l1), np.maximum.accumulate(np.minimum(1, T1 + l1))

    def floor(self, y, h):
        """log of a lower bound on E R-(x + s xi) for |x| <= y / sqrt(h) and 1 - 1 / h <= s^2 <= 1, from the mass that falls in [-1, 1]."""
        near = np.abs(self.e + self.B) <= 1.2
        least = min(self.psi[:-1][near].min(), self.psi[1:][near].min()) * np.exp(-self.B - self.B**2 / 2) / self.p
        return log(2 * least / sqrt(2 * pi)) - (y / sqrt(h) + 1)**2 / (2 * (1 - 1 / h))

    @lru_cache(None)
    def single(self, h, gamma):
        """For the factor G of one victim among h: its norm, and logs of its upper and lower bounds on Y."""
        T = np.maximum.accumulate(self.mean_power(self.envelope(sqrt(1 - 1 / h)), h, sqrt(1 / h), 1))
        with np.errstate(all="ignore"):
            low = np.minimum.accumulate(np.maximum(np.log(np.maximum(1 - T, 0)), self.floor(Y, h)))
        return sqrt(self.norm(gamma / h)**2 + 6.1 * EPS) + 2 * self.rounding(gamma / h), np.log1p(np.minimum(T, self.raw()[1][-1] - 1)), low


def log_psi(a, d):
    """log Psi(1 + d), for d >= -1."""
    with np.errstate(all="ignore"):
        big = a * np.log1p(np.maximum(d, -1 + 1e-300))
        exact = np.where(big > 30, big, np.log(np.maximum(np.expm1(np.minimum(big, 30)) - a * d, 1e-300)))
        return np.where(np.abs(a * d) < 1e-3, np.log(a * a / 2 * 1.001 * np.maximum(d * d, 1e-300)), exact)


def xi(R, h, k, gamma, a, drop=False):
    """log2 Xi'(h, k) at order a, for h honest signers of whom k fall later. At k = 0 it is Xi(h). drop leaves out the victims' norms (a control)."""
    rest, counts, l, top = h - k, range(h - k + 1, h + 1), R.slack(h) + 4 * EPS, R.raw()[1][-1]
    Lp, Dp, Dm = R.parts(rest, gamma)
    one = [R.single(m, gamma) for m in counts]
    up, low = sum((x[1] for x in one), np.zeros(len(Y))), sum((x[2] for x in one), np.zeros(len(Y)))
    hi, lo = np.expm1(np.log1p(Dp) + up + l), -np.expm1(np.log(np.maximum(1 - Dm, 1e-300)) + low - l)
    norm = Lp * (1 + l) + l + (0 if drop else 1) * (1 + Dp) * np.exp(up + l) * sum((x[0] * np.sqrt((1 + l) * (1 + R.parts(m, gamma)[1])) for x, m in zip(one, counts)), np.zeros(len(Y)))
    tail = np.exp(log_ndtr(-Y)) * 4 * rest * (1 + l)
    logtail = log_ndtr(-Y) + log(4 * rest * (1 + l))
    for m in counts:  # the tilt by later victims weighs the tail: summation by parts on the bound 1 + D+
        w = np.log(np.maximum(np.diff(np.append(R.parts(m, gamma)[1], top**m)), 1e-300)) + log_ndtr(-Y)
        above = np.logaddexp.accumulate(w[::-1])[::-1]
        logtail = np.logaddexp(logtail, log(4 * m * (1 + l)) + np.logaddexp(log_ndtr(-Y) + np.log1p(R.parts(m, gamma)[1]), above))
    g = np.maximum.accumulate(np.maximum(log_psi(a, hi), log_psi(a, -lo)) - low + l)
    far = log_ndtr(-FAR) + log(4 * h * (k + 1)) + (a + 1) * (l + h * log(top)) + log(1 + a) - sum((R.floor(FAR + 1, m) for m in counts), np.zeros(len(FAR)))
    assert far[-1] < -5000 and far[-1] < far[-2] - 1
    cost = np.full(len(Y), np.inf)
    cost[-1] = np.logaddexp.reduce(far)
    for i in range(len(Y) - 2, -1, -1):
        cost[i] = np.logaddexp(logtail[i] + g[i + 1:i + 80], cost[i + 1:i + 80]).min()
    return float(np.logaddexp(log(a * a / 2) + a * hi - low + l + 2 * np.log(norm), cost).min()) / log(2)
