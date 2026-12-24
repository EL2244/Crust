"""The model behind proofs/glaze-small-keys.md: families of holder sets, hidden variance, rests and the tail of the key check."""
import hashlib
from functools import lru_cache
from math import comb, exp, lgamma, log, log2, sqrt

import numpy as np
from numba import njit
from scipy.stats import binom, gamma, hypergeom


def family(T, N, g, m):
    """m sets of g holders, as masks of bits, from SHAKE256 of the row."""
    top, stream = 256 - 256 % N, np.frombuffer(hashlib.shake_256(b"small-keys/family" + bytes([T, N, g]) + m.to_bytes(4, "little")).digest(4 * g * m), np.uint8)
    return draw(stream, top, N, g, m)


@njit
def draw(stream, top, N, g, m):
    out, at = np.zeros(m, np.int64), 0
    for k in range(m):
        count = 0
        while count < g:
            b = stream[at]
            at += 1
            if b < top and not out[k] >> (b % N) & 1:
                out[k] |= 1 << (b % N)
                count += 1
    return out


@njit(inline="always")
def ones(x):
    x = x - (x >> 1 & 0x5555555555555555)
    x = (x & 0x3333333333333333) + (x >> 2 & 0x3333333333333333)
    return ((x + (x >> 4) & 0x0F0F0F0F0F0F0F0F) * 0x0101010101010101) >> 56 & 127


@njit
def below(x, n):
    """Sums over subsets, in place."""
    for j in range(n):
        step = 1 << j
        for a in range(0, 1 << n, 2 * step):
            for b in range(a, a + step):
                x[b + step] += x[b]


@njit
def hidden(fam, N, f, low, table):
    """For each count H of hidden sets, the largest Q over the sets of f parties with this count. The top N - low parties go by cases."""
    best, mask = np.zeros(len(fam) + 1, np.int64), (1 << low) - 1
    h, q = np.zeros(1 << low, np.int32), np.zeros(1 << low, np.int32)
    for top in range(1 << (N - low)):
        left = N - f - ones(top)
        if left < 0 or left > low:
            continue
        sets = fam[(fam >> low) & ~top == 0]
        h[:], q[:] = 0, 0
        for a in range(len(sets)):
            x = sets[a]
            h[x & mask] += 1
            q[x & mask] += table[ones(x)]
            for b in range(a):
                y = x | sets[b]
                if ones(y) <= N - f:
                    q[y & mask] += 2 * table[ones(x & sets[b])]
        below(h, low)
        below(q, low)
        for k in range(1 << low):
            if ones(k) == left:
                best[h[k]] = max(best[h[k]], q[k], 1)
    return best


@njit
def idle_sums(own, value, n, size, edges):
    """The histogram, over all idle sets J of the given size, of the sum of t[|V & J|] over the sets V in own. value[a] is the a-th finite difference at 0 of the table t."""
    x = np.zeros(1 << n)
    for u in own:
        x[~u & ((1 << n) - 1)] += 1
    below(x, n)  # x[~B] counts the sets that hold B
    y = np.zeros(1 << n)
    for k in range(1 << n):
        if ones(k) <= size:
            y[k] = value[ones(k)] * x[~k & ((1 << n) - 1)]
    below(y, n)
    out = np.zeros(len(edges), np.int64)
    for k in range(1 << n):
        if ones(k) == size:
            out[np.searchsorted(edges, y[k])] += 1
    return out


class Row:
    """T of N with f corrupt, m sets of g holders, estimates for all groups of s. Variances are in units of the hidden variance."""

    def __init__(self, T, N, f, g, m, S=3):
        self.T, self.N, self.f, self.g, self.m, self.n, self.s = T, N, f, g, m, N - f, S
        j = np.arange(N - T + 1)  # idle holders of a piece that the signer holds
        self.chance = np.array([comb(N - T, x) * comb(T - 1, g - 1 - x) for x in j]) / comb(N, g)
        self.feature = np.array([[comb(g - x - 1, a) * comb(x, S - 1 - a) for a in range(S)] for x in j], float)
        self.part, self.groups = 1 / (g - j), np.array([comb(T - 1, a) * comb(N - T, S - 1 - a) for a in range(S)], float)
        self.mu, self.p = comb(g, S)**2 / comb(self.n, S), comb(self.n, g) / comb(N, g)

    def weights(self, v, w, lean=1.0):
        """The weights by least squares, in units of 2^-20. lean gives rare counts of holders more weight."""
        mass = self.m * self.chance**lean * self.chance.sum() / (self.chance**lean).sum() * v
        b = np.linalg.solve(self.feature.T @ (self.feature * mass[:, None]) + np.diag(self.groups * w), self.feature.T @ (mass * self.part))
        return np.rint(b * 2**20) / 2**20

    def left(self, beta): return (self.part - self.feature @ beta)**2
    def noise(self, beta): return float(self.groups @ beta**2)

    def spread(self, beta, cells=4000):
        """(values, log masses) of the sum of squared weights on pieces, over the draw of the family: Chernoff's bound on each tail."""
        r, t = self.left(beta), np.geomspace(1e-2, 3e4, 400)
        mean = self.m * self.chance @ r
        cum = self.m * np.log1p((self.chance * np.expm1(np.minimum(t[:, None] * r, 600))).sum(axis=1))
        x = mean * np.geomspace(1, 60, cells)
        return x, np.minimum((cum[None, :] - t[None, :] * x[:, None]).min(axis=1), 0)

    def eigen(self):
        g, n, S = self.g, self.n, self.s
        return [comb(g - d, g - S) * comb(n - S - d, g - S) / comb(n, g) for d in range(S + 1)]

    def excess(self, h, nats):
        """t with Pr(|S_h|^2 > t) <= 2 exp(-nats), for h hidden sets: increments cut at r_k, then the recursion on exp(l_k |S_k|^2)."""
        g, n, S, top = self.g, self.n, self.s, self.eigen()[1]
        x = np.arange(max(0, 2 * g - n), g + 1)
        kernel, mass = np.array([comb(a, S) for a in x]) - self.mu, hypergeom.pmf(x, n, g, g)
        th = np.geomspace(1e-6, 0.3, 300)
        cum = np.log((mass * np.exp(np.minimum(th[:, None] * kernel, 600))).sum(axis=1))
        r = ((np.arange(h)[:, None] * cum + nats + log(h)) / th).min(axis=1)
        c2, best = comb(g, S) - self.mu, np.inf
        lam = np.geomspace(0.02, 0.98, 60) / (2 * top * h)
        now, total = lam.copy(), np.zeros(60)
        for k in range(h - 1, -1, -1):
            total += now
            z = np.minimum(2 * now * r[k], 50)
            now = np.minimum(now + 4 * now**2 * top * np.where(z > 1e-4, (np.expm1(z) - z) / np.maximum(z, 1e-4)**2, 0.5001), 1e6)
        return float(((c2 * total + nats) / lam).min())

    def least_noise(self, v, bits):
        """The least w at which all sets of f parties keep the hidden variance 1, but with chance 2^-bits over the family."""
        budget = -log(comb(self.N, self.f)) - bits * log(2) - log(3)
        mean = self.m * self.p
        h0 = next(h for h in range(1, int(mean)) if binom.logcdf(h, self.m, self.p) > budget)
        assert binom.logsf(2.5 * mean, self.m, self.p) < budget
        if h0 * v <= 1.01:
            return np.inf, h0
        grid = np.unique(np.rint(np.geomspace(h0, 2.5 * mean, 14)).astype(int))
        need = 0
        for a, b in zip(grid, list(grid[1:]) + [grid[-1]]):  # the bound rises with h, so its value at b serves [a, b]
            nats = max(binom.logcdf(b, self.m, self.p) - budget + log(2 * len(grid)), 1)
            need = max(need, (self.mu + self.excess(b, nats) / a**2) / (1 - 1 / (a * v)))
        return need, h0


# T, N, f, holders, sets, variances of a piece and a noise, weights in units of 2^-20, receivers that share a key with a dealer
ROWS = ((17, 25, 8, 10, 30000, 0.084, 24.70, (10905, 4014, 2982), 4), (21, 31, 10, 12, 90000, 0.075, 43.11, (6215, 2121, 1655), 4),
        (23, 34, 11, 13, 150000, 0.08, 55.25, (4890, 1596, 1289), 4), (27, 40, 13, 15, 600000, 0.055, 92.35, (3162, 973, 823), 4),
        (33, 49, 16, 18, 3000000, 0.045, 164.5, (1814, 524, 467), 3))
KEYS = {"65": (65, 7.2, 1.475), "87 narrow": (87, 1.0, 0.663), "87 level": (87, 3.5, 0.9), "87 lifted": (87, 2.7, 2.03)}

fine = lambda row, rho: 2**18 if row[6] * rho * rho * 2**20 > 496 * 4**12 else 2**20  # squared steps in a unit: the grid is 2^-9 where Sample's range ends


def bins(row, count=8):
    """Upper ends of classes of the variance of a rest, log2 of the mean number of rests in each, and the sum of squared weights.
    The last end is the bound above which a set is refused."""
    R, v, w, beta = Row(*row[:5]), row[5], row[6], np.array(row[7]) / 2**20
    x, lp = R.spread(beta)
    total = log(R.N * comb(R.N - 1, R.T - 1))
    at = np.unique(np.linspace(0, np.argmax(lp < -total - 10 * log(2)), count + 1).astype(int))
    return 1.001 * (v * x[at] + w * R.noise(beta)), (total + np.append(0, lp[at[:-1]])) / log(2), x[at[-1]] + R.noise(beta), w * R.noise(beta)


def classes(row):
    """The two bounds on the public variance, rounded up: the usual class, which a rest passes with chance under 2^-6 by Chernoff's bound, and the long one."""
    R, beta = Row(*row[:5]), np.array(row[7]) / 2**20
    x, lp = R.spread(beta)
    usual = 1.001 * (row[5] * x[np.argmax(lp < -6 * log(2))] + row[6] * R.noise(beta))
    return np.ceil(usual * 1e4) / 1e4, np.ceil(bins(row)[0][-1] * 1e4) / 1e4


@njit
def longest(fam, idle, left, N):
    """For each idle set, the largest sum of squared weights on pieces among the signers."""
    out = np.zeros(len(idle))
    for a in range(len(idle)):
        total = np.zeros(N)
        for u in fam:
            x, rest = left[ones(u & idle[a])], u & ~idle[a]
            while rest:
                low = rest & -rest
                total[ones(low - 1)] += x
                rest ^= low
        out[a] = total.max()
    return out


SHAPE = {65: (5, 6, 49, 44.76), 87: (7, 8, 60, 54.9), "rime": (5, 6, 49, 50)}
TOP, STEP = 30.0, 0.004


@lru_cache(None)
def law(name, load):
    l, k = SHAPE[name][:2]
    x = np.arange(0, TOP + STEP / 2, STEP)
    def cells(n, scale):
        s, c = gamma.sf(x, n, scale=scale), gamma.cdf(x, n, scale=scale)
        return np.where(s[:-1] < 0.5, s[:-1] - s[1:], c[1:] - c[:-1])
    return x[:-1], np.convolve(cells(l, load / l), cells(k, (1 - load) / k))[:len(x) - 1], gamma.sf(TOP - 2 * STEP, l + k, scale=max(load / l, (1 - load) / k))


def tail(name, cap, load, down=0.0, up=0.0, floor=0.0, grid=0.03):
    """log2 of a bound on the chance that mean + r sd of y^2 passes cap, for 128 values y in [root - down, max(root, floor) + up]."""
    x, m, beyond = law(name, load)
    r, out, mu = SHAPE[name][3] / SHAPE[name][2], 0.0, 1.06
    lo, hi = np.maximum(np.sqrt(x) - down, 0)**2, (np.maximum(np.sqrt(x + 2 * STEP), floor) + up)**2
    for a in max(0.45, cap - 1.15 + 0.6 * load - 0.15) + np.array([-0.1, 0, 0.1]):
        f, base = (lambda y: y + r * (y - mu)**2 / (2 * a)), mu - a / (2 * r)
        size = int(128 * (cap - r * a / 2 - base) / grid) + 1
        if size > 1:
            one = np.bincount(np.minimum(np.ceil((np.maximum(f(lo), f(hi)) - base) / grid).astype(int), size - 1), m, size)
            one[-1] += beyond
            for _ in range(7):
                w = np.convolve(one, one)
                one = w[:size].copy()
                one[-1] += w[size:].sum()
            out = min(out, log2(max(one[-1], 1e-320)))
    return out


def fails(row, key, first, second, cell, b, scale, at=None):
    """log2 of the bound on the chance that some rest fails Shape, at the scale 2^scale / delta: for every list if all rests are read at the variance 'at',
    and otherwise by the mean counts of rests."""
    (name, r1, r2), T = KEYS[key], row[0]
    l, k, tau, theta = SHAPE[name]
    v1, v2, unit = first**2 // T, second**2 // T - 4.0**(23 - cell) / 12, 2**scale * 256 / log(2)
    one, two, omega = 256 * l * r1**2 / v1, 256 * k * r2**2 / v2, max(1200**2 / v2, 32 * 1183**2 / v1) if name == 65 else max(960**2 / v2, 32 * 941**2 / v1, 1 / 99)
    var, many, squares, least = bins(row)
    if at:  # 1.0001 covers the variances rounded up
        var, many, squares = [1.0001 * at], many[:1], (at - least) / row[5] + least / row[6]
    load, top = one / (one + two), int(b * unit)
    assert 1.5 * ((1 - least / var[-1]) / row[5] + 1 / row[6]) / (min(r1, r2)**2 * fine(row, r1)) < 2e-5  # the share that normal draws lack
    room = top**2 - 16 * top * (sqrt(tau) + sqrt(theta * sqrt(127))) - 64 * tau - 656 * theta
    mean = lambda x: unit * sqrt(x * (one + two) / (1 - omega))
    widest = (l + k + sqrt(240 * (l + k)) + 120) * max(load / l, (1 - load) / k)  # a gamma sum passes this with chance under exp(-120)
    grid = sqrt(1.5 * squares / (least * min(r1, r2)**2 * fine(row, r1)) * widest) + 1e-4
    out = [m + tail(name, room / (tau * mean(x)**2), load, grid, grid + 84 / mean(least), unit / 1024 / mean(least)) for x, m in zip(var, many)]
    out.append(log2(128 * row[1] * comb(row[1] - 1, T - 1)) - 120 / log(2))
    return float(np.logaddexp2.reduce(out))
