"""Rows of Rime's accept test for two wider forms of Rime, in ML-DSA-65 with accept bits first.

Run: python3 rime_wider_rime_rows.py   (the controls, and each stored row checked again; about five minutes on one core)
     OMP_NUM_THREADS=1 python3 rime_wider_rime_rows.py --fit FORM T N [PROCESSES [KEYS [FRESH]]]
     (fits one row from scratch and prints it as JSON; FORM is rime, groups, ramp or ramp3; minutes at 7 of 10, about
     an hour of 24 cores at 3 of 64)
     OMP_NUM_THREADS=1 RWR_LINE="..." python3 rime_wider_rime_rows.py --fresh FORM T N PROCESSES FIRST LAST
     (more fresh keys of the fit's fresh seed for a fitted row)

Forms. *rime* is Rime with estimates of the share, as code/calc/rime/variant_rates.py deals it (the control). *groups*
is Rime with group estimates: one piece for each set of T - 1 parties, an integer Gaussian of variance gamma rho^2 with
rho = (7.2, 1.475); a family of groups of g parties from one SHAKE-256 stream (family(); a group drawn twice counts
twice); each group's estimate is the sum of the pieces that all its parties hold plus integer noise of variance v rho^2,
with v = N_G / (1 - 1/gamma) for the largest number N_G of groups that miss one set of T - 1 parties; each party
subtracts from each of its pieces the posterior mean given its own groups' estimates, and its rest is the even split of
what is left. *ramp* and *ramp3* are Rime on a ramp key: one piece for each set of g = N - T + 1 holders, of variance v
on the grid 2^-10 Z in units of a hard key (7.04^2, 1.403^2), with estimates of pairs (ramp) or of triples (ramp3; at 7
of 10, pairs add nothing beside triples); the rest is the even split less a weighted sum of the party's estimates, with
weights that depend on how many other members of the group sign. Each line ends with the form's numbers: for groups,
g, the count of groups, and the noise's variance on s_1 and on 4 s_2 (rounded); for the ramp, f, then for each size the
noise's variance on s_1 and on 4 s_2, and the weights times L 2^16 for 0, 1, ... other members that sign. The variances
in a line for groups are rounded to nearest, and so miss the condition 1/gamma + N_G/v <= 1 in one part, by about 10^-4 at most.
code/rime-wider/src/params.rs stores them rounded up, and the check reads them there.

Method. Each row is fitted as code/calc/rime/_fit.py fits Rime's rows, with its functions: nom is raised until the
check refuses almost no pilot key, the bound is the 98.7% point over keys of the largest statistic over all shares of a
key, and the nonce width, M and K follow from the measured curves and the Renyi budget, with accept bits first. Only
the sampler changes: in place of stock pieces split evenly, each key draws the form's pieces and estimates, and the
key check reads the rest of every share, for every signer set and every party in it. The nominal energy is the exact
mean of the rests, nb bounds every coefficient of a key's rests but with chance 2^-20, and the whole key's width is
added to the nonce's where the rates of hints and responses are read. The statistic is _keycheck.statistic, compiled.
The rate of combining and the kB of a row are those of Rime's session, with its filter and up to four responses asked.
On the large rows (RWR_NUS), the pilot keys pick the tilt and all keys price it and its two neighbours; a fit may be given
gamma (RWR_GAMMA), the matrices of load (RWR_STORE) and the scale (RWR_SCALE), and finds each one not given. The columns are
those of ESTIMATES_65, with the rest scaled as the share is, (L r_1, 4 L r_2); for the ramp's crate, with shares
scaled by 2^10 L, nom and lnMZ are 2^20 times larger and nb is 10 larger. The ramp rows therefore stand outside Rime's
proof as it is written: their Z is near 2^58, above the 2^46 that the proof of the accept test assumes.
"""
import importlib.util
import itertools
import json
import os
import re
import sys
import tempfile
import time
from fractions import Fraction
from hashlib import shake_256
from math import ceil, comb, exp, inf, isqrt, lcm, log, log2, sqrt
from multiprocessing import get_context
from pathlib import Path

import numpy as np
from numba import njit
from scipy.linalg import cho_factor, cho_solve, cholesky, solve_triangular
from scipy.optimize import minimize
from scipy.special import ndtr, ndtri
from scipy.stats import binom

RIME = Path(__file__).resolve().parent.parent / "rime"
sys.path.insert(0, str(RIME))


def load(name):
    """A module of code/calc/rime, read in place."""
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name, RIME / f"{name}.py")
        sys.modules[name] = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(sys.modules[name])
    return sys.modules[name]


_fit = load("_fit")
_keycheck, _renyi, _steer, _mldsa = (load(x) for x in ("_keycheck", "_renyi", "_steer", "_mldsa"))
PS = _mldsa.SETS[65]
N1, N2 = PS.n1, PS.n2  # 1,280 and 1,536 coefficients
RHO_G = (7.2, 1.475)  # the width that the hidden piece keeps under group estimates, as in Rime's rows with estimates
RHO_H = (7.04, 1.403)  # a hard key, the unit of the ramp
RATE = 0.987  # whole keys that pass the key check
CHUNK = 2048  # shares at a time in the statistic


def denominator(t, n):
    return lcm(*range(1, min(t, n - t + 1) + 1))


def by_block(a, b):
    """A vector of 2,816 values: a for the 1,280 coefficients of s_1, b for the 1,536 of s_2."""
    return np.repeat([a, b], [N1, N2])


_TABLES = {}


def integers(rng, count, var, keep=None):
    """count x 2,816 integers with P(x) proportional to exp(-x^2 / 2 var), var = (var_1, var_2), drawn 1,024 rows at a
    time; only the rows in keep (sorted) are returned, and the draws do not depend on keep."""
    keep = np.arange(count) if keep is None else np.asarray(keep)
    out, at = np.empty((len(keep), N1 + N2), np.float32), 0
    for lo in range(0, count, 1024):
        rows = keep[(keep >= lo) & (keep < lo + 1024)] - lo
        for a, b, v in ((0, N1, var[0]), (N1, N1 + N2, var[1])):
            if v not in _TABLES:
                r = int(15 * sqrt(v)) + 2
                x = np.arange(-r, r + 1)
                c = np.cumsum(np.exp(-x.astype(float) ** 2 / (2 * v)))
                _TABLES[v] = (x.astype(np.float32), c / c[-1])
            x, c = _TABLES[v]
            u = rng.random((min(1024, count - lo), b - a))[rows]
            out[at:at + len(rows), a:b] = x[np.minimum(np.searchsorted(c, u), len(x) - 1)]
        at += len(rows)
    return out


def on_grid(rng, count, var):
    """count x 2,816 values on the grid 2^-10 Z, close to Gaussians of variance var = (var_1, var_2)."""
    return np.rint(rng.standard_normal((count, N1 + N2)) * np.sqrt(by_block(*var)) * 1024) / 1024


def spectra(x):
    """For rests x = (D r_1, D r_2), rows of 2,816: the Gram spectrum at the 128 pairs of roots, block 2 weighted by 32,
    as _keycheck.spectra makes it, and the largest size of a coefficient of (D r_1, 4 D r_2)."""
    f = np.fft.ifft(x.reshape(len(x), 11, 256) * _keycheck.TWIST, axis=2)[:, :, :128] * 256
    p = f.real**2 + f.imag**2
    big = np.maximum(np.abs(x[:, :N1]).max(axis=1), 4 * np.abs(x[:, N1:]).max(axis=1))
    return p[:, :5].sum(axis=1) + 32 * p[:, 5:].sum(axis=1), big


@njit(cache=False, fastmath=True)
def _statistic(xi, nu, tau, e0, cap, cuts, half):
    n, out = xi.shape[0], np.empty(xi.shape[0])
    f, s, d = np.empty(128), np.empty(64), np.empty(64)
    for q in range(n):
        xi0 = xi[q].sum() / 128
        for j in range(128):
            f[j] = nu * (xi[q, j] - xi0)
        ok = (e0 * (f * f).sum() / 128 / nu**2 < (cap - tau * xi0) ** 2) and (tau * xi0 < cap)
        acc = tau * nu * xi0
        for k in range(tau, 1, -1):
            sq = (f * f).sum() / 128
            for j in range(64):
                s[j], d[j] = f[j] + f[127 - j], f[j] - f[127 - j]
            cut, usum, amax = 2 * np.sqrt(sq / 255) * cuts[k - 2] / 256, 0.0, 0.0
            for m in range(127):  # the coefficient m + 1 of the Gram polynomial
                t = 0.0
                if m % 2 == 1:
                    for j in range(64):
                        t += s[j] * half[m, j]
                else:
                    for j in range(64):
                        t += d[j] * half[m, j]
                a = abs(t) / 128
                amax = max(amax, a)
                usum += max(2 * a - cut, 0.0)
            u = (k - 1) * cut + 2 * usum
            ok = ok and amax <= 1 / 8 and u <= 8
            u = min(max(u, 1e-9), 8.0)
            r = 4 * (np.cosh(u) - 1) / (u * u * (257 - k)) if ok else 0.0
            acc += (k - 1) * r * sq
            for j in range(128):
                f[j] += r * (f[j] * f[j] - sq)
        out[q] = acc if ok else np.inf
    return out


def statistic(xi, nu):
    """_keycheck.statistic for ML-DSA-65, compiled, with the sums over the 128 roots folded: cos(m theta_(127 - j)) is
    (-1)^m cos(m theta_j). The default run checks that both give the same values."""
    e0, cap = _keycheck.E0_CAP[65]
    return _statistic(np.ascontiguousarray(xi, dtype=np.float64), float(nu), PS.tau, float(e0), float(cap),
                      np.array(_keycheck.CUT, dtype=np.float64), np.ascontiguousarray(_keycheck.COS[:, :64]))


def range_bits(sd, shares):
    """The least nb such that a key's rests, Gaussian with the largest deviation sd, leave [-2^nb, 2^nb) with chance
    at most 2^-20."""
    z = -ndtri(2.0**-20 / (2 * shares * (N1 + N2)))
    return ceil(log2(z * sd))


def family(t, n, g, m):
    """m groups of g parties from one stream, SHAKE-256 of b"rime-wider/groups" || bytes([T, N, g]) || m (4 bytes, little
    endian): each group takes the first g distinct values b mod N of the bytes b below 256 - 256 mod N, where party p is
    numbered p + 1 in the crate; m = 0 gives all groups of g parties."""
    if m == 0:
        return list(itertools.combinations(range(n), g))
    stream = shake_256(b"rime-wider/groups" + bytes([t, n, g]) + m.to_bytes(4, "little")).digest(64 * m * g)
    top, at, out = 256 - 256 % n, 0, []
    for _ in range(m):
        held = []
        while len(held) < g:
            b = stream[at]
            at += 1
            if b < top and b % n not in held:
                held.append(b % n)
        out.append(tuple(sorted(held)))
    return out


def members(sets, n):
    m = np.zeros((len(sets), n), np.float32)
    for k, s in enumerate(sets):
        m[k, list(s)] = 1
    return m


class Local:
    """Sets of the N - 1 other parties in a party's own labels: the rests of all its signer sets by sums over subsets.

    A piece C (T - 1 others) weighs D / (T - |S' & C|) in the share for signers S = S' + the party. With f(k) = D / (T - k)
    = sum_j a_j binom(k, j), the rest is sum_j a_j sum over J in S', |J| = j, of Y_J, where Y_J sums the pieces C >= J."""

    def __init__(self, t, n):
        self.t, self.d = t, denominator(t, n)
        self.levels = [list(itertools.combinations(range(n - 1), j)) for j in range(t)]
        pos = [{c: k for k, c in enumerate(level)} for level in self.levels]
        self.down = [np.array([[pos[j + 1][tuple(sorted(J + (x,)))] for x in range(n - 1) if x not in J]
                               for J in self.levels[j]], np.int64).reshape(len(self.levels[j]), n - 1 - j) for j in range(t - 1)]
        self.sub = [np.array([[pos[j][J] for J in itertools.combinations(S, j)] for S in self.levels[t - 1]], np.int64)
                    .reshape(len(self.levels[t - 1]), comb(t - 1, j)) for j in range(t)]
        f = [self.d / (t - k) for k in range(t)]
        self.a = [sum((-1) ** (j - k) * comb(j, k) * f[k] for k in range(j + 1)) for j in range(t)]

    def rests(self, r):
        """D times the rest of each signer set, from the residual pieces r (rows in the order of levels[T - 1])."""
        t, y = self.t, [None] * self.t
        y[t - 1] = r
        for j in range(t - 2, -1, -1):
            y[j] = np.concatenate([y[j + 1][self.down[j][lo:lo + 256]].sum(axis=1) for lo in range(0, len(self.down[j]), 256)]) / (t - 1 - j)
        out = np.zeros_like(r)
        for j in range(t):
            for lo in range(0, len(out), 1024):
                out[lo:lo + 1024] += self.a[j] * y[j][self.sub[j][lo:lo + 1024]].sum(axis=1)
        return out

    def weights(self):
        """The dense matrix of the same map, without D: W[S', C] = 1 / (T - |S' & C|)."""
        m = members(self.levels[self.t - 1], len(self.levels[1]))
        return 1.0 / (self.t - m @ m.T).astype(np.float64)


class Groups:
    """Rime with group estimates, at T of N with groups of g parties (m of them, or all if m = 0)."""
    kind = "groups"

    def __init__(self, t, n, g, m, gamma=None, rho=RHO_G):
        self.t, self.n, self.g, self.m, self.rho, self.d = t, n, g, m, rho, denominator(t, n)
        self.sets = list(itertools.combinations(range(n), t - 1))
        self.groups = family(t, n, g, m)
        cm, gm = members(self.sets, n), members(self.groups, n)
        self.miss = np.concatenate([(gm[lo:lo + 2048] @ cm.T) == 0 for lo in range(0, len(gm), 2048)])  # group misses piece
        self.hits = self.miss.sum(axis=0)  # for each set of T - 1 parties, the groups that miss it
        self.worst = int(self.hits.max())
        self.pieces_of = [np.flatnonzero(cm[:, i] == 0) for i in range(n)]
        self.groups_of = [np.flatnonzero(gm[:, i] == 1) for i in range(n)]
        self.local = Local(t, n)
        self.shares, self.store, self.cache = n * comb(n - 1, t - 1), None, {}
        if gamma:
            self.set_gamma(gamma)

    def set_gamma(self, gamma):
        self.gamma, self.v = gamma, self.worst / (1 - 1 / gamma)
        self.var = (gamma * self.rho[0] ** 2, gamma * self.rho[1] ** 2)
        self.noise = (self.v * self.rho[0] ** 2, self.v * self.rho[1] ** 2)
        self.key_var = tuple(len(self.sets) * x for x in self.var)

    def precision(self, i, gamma):
        """The precision of party i's pieces given its own estimates, in units of 1 / rho^2, and its matrix F."""
        f = self.miss[self.groups_of[i]][:, self.pieces_of[i]].astype(np.float32)
        p = (f.T @ f).astype(np.float64) / (self.worst / (1 - 1 / gamma))
        p[np.diag_indices_from(p)] += 1 / gamma
        return p, f

    def party_m(self, i, gamma):
        """m for each signer set of party i: the variance of its rest, in units of rho^2, from the posterior exactly."""
        c = cholesky(self.precision(i, gamma)[0], lower=True, overwrite_a=True, check_finite=False)
        sets = members(self.local.levels[self.t - 1], self.n - 1)
        out = []
        for lo in range(0, len(sets), 2048):
            w = 1.0 / (self.t - sets[lo:lo + 2048] @ sets.T).astype(np.float64)
            out.append((solve_triangular(c, w.T, lower=True, check_finite=False) ** 2).sum(axis=0))
        return np.concatenate(out)

    def attach(self, store):
        """Keeps the matrices of load in the folder store."""
        self.store, self.cache = store, {}

    def prepare(self, i):
        """Writes, as float32, K_i, the map from the noises of party i's estimates to the posterior means of its pieces,
        and B_i = I - K_i F_i, so that the residual pieces are B_i E_i - K_i Z_i."""
        p, f = self.precision(i, self.gamma)
        c = cho_factor(p, lower=True, overwrite_a=True, check_finite=False)
        k = np.lib.format.open_memmap(os.path.join(self.store, f"k{i}.npy"), "w+", np.float32, (f.shape[1], f.shape[0]))
        b = np.lib.format.open_memmap(os.path.join(self.store, f"b{i}.npy"), "w+", np.float32, (f.shape[1], f.shape[1]))
        b[:] = np.eye(f.shape[1], dtype=np.float32)
        for lo in range(0, f.shape[0], 2048):
            part = cho_solve(c, f[lo:lo + 2048].T.astype(np.float64), check_finite=False) / self.v
            k[:, lo:lo + 2048] = part
            b -= (part @ f[lo:lo + 2048].astype(np.float64)).astype(np.float32)
        k.flush()
        b.flush()
        return k.shape

    def matrix(self, name):
        if name not in self.cache:
            self.cache[name] = np.load(os.path.join(self.store, name + ".npy"), mmap_mode="r")
        return self.cache[name]

    def key(self, rng, parties=None):
        """For each party, D times the rest of each of its signer sets (float32 rows of 2,816). Every party reads the
        same pieces and noises, drawn in full from rng."""
        one = parties is not None and len(parties) == 1
        e = integers(rng, len(self.sets), self.var, self.pieces_of[parties[0]] if one else None)
        z = integers(rng, len(self.groups), self.noise, self.groups_of[parties[0]] if one else None)
        for i in range(self.n) if parties is None else parties:
            r = self.matrix(f"b{i}") @ (e if one else e[self.pieces_of[i]]) - self.matrix(f"k{i}") @ (z if one else z[self.groups_of[i]])
            yield self.local.rests(r)

    def drop(self):
        self.cache = {}


def ramp_optimum(t, n, f, sizes, starts=4):
    """Rime on a ramp: the piece's variance, the noises and the weights that make the rest least, with the hidden sum
    kept at precision 1, in units of a hard key. A weight w[s][p] multiplies the estimate of a group of s parties that
    holds the party and p other signers."""
    g, u, h = n - t + 1, n - t, n - f
    a = np.arange(0, min(g - 1, t - 1) + 1)  # other holders of a piece among the signers
    cnt = np.array([comb(t - 1, x) * comb(u, g - 1 - x) for x in a], float)
    share, cols = 1 / (a + 1), [(s, p) for s in sizes for p in range(s)]
    x = np.array([[comb(int(y), p) * comb(g - 1 - int(y), s - 1 - p) for s, p in cols] for y in a], float)
    groups = np.array([comb(t - 1, p) * comb(u, s - 1 - p) for s, p in cols], float)
    cost, hidden = [comb(g, s) ** 2 / comb(h, s) for s in sizes], comb(h, g)

    def solve(y):
        q = np.exp(y - y.max())
        q /= q.sum()
        v, sig = 1 / (q[0] * hidden), [c / max(z, 1e-300) for c, z in zip(cost, q[1:])]
        noise = np.array([groups[k] * sig[sizes.index(s)] for k, (s, p) in enumerate(cols)])
        gram, rhs = v * (x.T * cnt) @ x + np.diag(noise), v * (x.T * cnt) @ share
        w = np.linalg.solve(gram, rhs)
        return v * (cnt * share**2).sum() - rhs @ w, v, sig, w

    best = min((minimize(lambda y: solve(y)[0], np.random.default_rng(s).normal(size=len(sizes) + 1), method="Nelder-Mead",
                         options=dict(xatol=1e-7, fatol=1e-12, maxiter=20000)) for s in range(starts)), key=lambda r: r.fun)
    e, v, sig, w = solve(best.x)
    weights, k = {}, 0
    for s in sizes:
        weights[s] = [float(z) for z in w[k:k + s]]
        k += s
    return dict(e=float(e), v=float(v), gamma=float(v * hidden), sig=[float(z) for z in sig], w=weights)


class Ramp:
    """Rime on a ramp key at T of N with f corrupt parties, and estimates of groups of the given sizes."""
    kind = "ramp"

    def __init__(self, t, n, f, sizes, opt=None, rho=RHO_H):
        self.t, self.n, self.f, self.sizes, self.rho, self.d = t, n, f, sizes, rho, denominator(t, n)
        self.opt = opt or ramp_optimum(t, n, f, sizes)
        self.g = n - t + 1
        self.holders = list(itertools.combinations(range(n), self.g))
        self.v = self.opt["v"]
        self.var = (self.v * rho[0] ** 2, self.v * rho[1] ** 2)
        self.key_var = tuple(len(self.holders) * x for x in self.var)
        self.groups = {s: list(itertools.combinations(range(n), s)) for s in sizes}
        hold = members(self.holders, n)
        self.inside = {s: (members(gr, n) @ hold.T == s).astype(np.float64) for s, gr in self.groups.items()}
        places = [(S, i) for S in itertools.combinations(range(n), t) for i in S]
        self.shares = len(places)
        self.share = np.array([[self.d / len(set(U) & set(S)) if i in U else 0 for U in self.holders] for S, i in places])
        self.take = {s: np.array([[self.d * self.opt["w"][s][len(set(G) & set(S)) - 1] if i in G else 0 for G in gr]
                                  for S, i in places]) for s, gr in self.groups.items()}

    def key(self, rng):
        p = on_grid(rng, len(self.holders), self.var)
        rest = self.share @ p
        for k, s in enumerate(self.sizes):
            sig = self.opt["sig"][k]
            rest -= self.take[s] @ (self.inside[s] @ p + on_grid(rng, len(self.groups[s]), (sig * self.rho[0] ** 2, sig * self.rho[1] ** 2)))
        yield rest


class RimeOwn:
    """Rime with estimates of the share, a row of ESTIMATES_65 as variant_rates.py deals it."""
    kind = "rime"

    def __init__(self, t, n):
        self.row = next(r for r in load("_variant_rows").rows(7) if (r["T"], r["N"]) == (t, n))
        self.dealer = load("variant_rates").Dealer(PS, self.row)
        self.t, self.n, self.d, self.shares = t, n, denominator(t, n), comb(n, t) * t
        self.key_var = (comb(n, t - 1) * self.row["vp1"] / 256, comb(n, t - 1) * self.row["vp2"] / 256)

    def key(self, rng):
        rest = self.dealer.deal(rng)[2].astype(np.float64)
        rest[:, N1:] /= 4
        yield rest


GROUPS = {(3, 10): (5, 0), (3, 25): (12, 1725), (3, 64): (32, 3906), (5, 25): (9, 29516)}  # group size, family (0: all)
RAMPS = {"ramp": {(5, 7): (2, [2]), (7, 10): (3, [2])}, "ramp3": {(7, 10): (3, [3])}}  # f, sizes of groups (pairs add nothing beside triples)
GAMMAS = (1.5, 2, 2.5, 3, 3.5, 4, 5, 6, 8, 10, 14, 20)
FORM = None  # the form that the worker processes sample, set before they start


def task_m(job):
    return FORM.party_m(*job)


def task_k(i):
    return FORM.prepare(i)


def key_maxima(job):
    """For key k of a seed: the largest statistic over all its shares for each (nom, nu), where a share out of range
    counts as refused; the mean Gram energy of its rests; and the largest variance of a coefficient of one share."""
    k, seed, pairs, nb = job
    rng = np.random.default_rng([seed, k])
    best, energy, count, var = np.full(len(pairs), -inf), 0.0, 0, 0.0
    for x in FORM.key(rng):
        for lo in range(0, len(x), CHUNK):
            y = np.asarray(x[lo:lo + CHUNK], np.float64)
            spec, big = spectra(y)
            energy, count = energy + spec.mean(axis=1).sum(), count + len(spec)
            var = max(var, (y[:, :N1] ** 2).mean(axis=1).max(), 16 * (y[:, N1:] ** 2).mean(axis=1).max())
            out = big >= 2.0**nb
            for j, (nom, nu) in enumerate(pairs):
                s = statistic(spec / nom, nu)
                s[out] = inf
                best[j] = max(best[j], s.max())
    return best, energy / count, var


def party_maxima(job):
    """key_maxima for one party of a form with group estimates, over a batch of keys: the largest statistic over that
    party's shares for each key and (nom, nu), the sum of their Gram energies, their count, and the largest variance."""
    i, keys, seed, pairs, nb = job
    best, energy, count, var = np.full((len(keys), len(pairs)), -inf), np.zeros(len(keys)), 0, 0.0
    for row, k in enumerate(keys):
        for x in FORM.key(np.random.default_rng([seed, k]), [i]):
            for lo in range(0, len(x), CHUNK):
                y = np.asarray(x[lo:lo + CHUNK], np.float64)
                spec, big = spectra(y)
                energy[row] += spec.mean(axis=1).sum()
                count += len(spec) if row == 0 else 0
                var = max(var, (y[:, :N1] ** 2).mean(axis=1).max(), 16 * (y[:, N1:] ** 2).mean(axis=1).max())
                out = big >= 2.0**nb
                for j, (nom, nu) in enumerate(pairs):
                    s = statistic(spec / nom, nu)
                    s[out] = inf
                    best[row, j] = max(best[row, j], s.max())
    FORM.drop()
    return best, energy, count, var


def collect(pool, processes, form, keys, seed, pairs, nb):
    """For keys 0 to keys - 1 of a seed: the largest statistic over all shares of each key for each (nom, nu), the mean
    Gram energy of a rest, and the largest variance of a coefficient of one rest."""
    if form.kind != "groups":
        r = pool.map(key_maxima, [(k, seed, pairs, nb) for k in range(keys)], 1)
        return np.array([b for b, _, _ in r]).reshape(keys, len(pairs)), float(np.mean([e for _, e, _ in r])), max(v for _, _, v in r)
    jobs = [(i, [k], seed, pairs, nb) for k in range(keys) for i in range(form.n)]
    best, energy, count, var = np.full((keys, len(pairs)), -inf), 0.0, 0, 0.0
    for (i, batch, *_), (b, e, c, v) in zip(jobs, pool.map(party_maxima, jobs, 1)):
        best[batch] = np.maximum(best[batch], b)
        energy, count, var = energy + e.sum(), count + c * len(batch), max(var, v)
    return best, energy / count, var


def choose_gamma(form, pool, parties):
    """The gamma that makes the largest m over the signer sets of the given parties least, on a grid and then finer."""
    def worst(gs):
        r = pool.map(task_m, [(i, g) for g in gs for i in parties], 1)
        return [max(r[k * len(parties) + j].max() for j in range(len(parties))) for k in range(len(gs))]

    tried = dict(zip(GAMMAS, worst(GAMMAS)))
    g0 = min(tried, key=tried.get)
    fine = [round(g0 * x, 3) for x in (0.85, 0.92, 1.08, 1.16)]
    tried.update(zip(fine, worst(fine)))
    return min(tried, key=tried.get), tried


def make(kind, t, n, processes):
    """The form, with gamma chosen and the matrices of load written where the form needs them."""
    global FORM
    info = {}
    if kind == "rime":
        form = RimeOwn(t, n)
        form.energy = form.nb = None
    elif kind == "groups":
        g, m = GROUPS[t, n]
        FORM = form = Groups(t, n, g, m)
        heavy = int(os.environ.get("RWR_MATRIX_PROCS", processes))
        given = os.environ.get("RWR_STORE")  # a folder of stored matrices at the gamma RWR_GAMMA
        form.attach(given or tempfile.mkdtemp(prefix="rwr-", dir=os.environ.get("RWR_TMP")))
        with get_context("fork").Pool(heavy) as pool:
            if os.environ.get("RWR_GAMMA"):
                gamma, tried = float(os.environ["RWR_GAMMA"]), {}
            else:
                gamma, tried = choose_gamma(form, pool, list(range(n)) if comb(n - 1, t - 1) <= 2000 else [0, n // 4, n // 2, 3 * n // 4])
            note("gamma", gamma, "worst", form.worst, {str(k): round(float(v), 4) for k, v in sorted(tried.items())})
            ms = pool.map(task_m, [(i, gamma) for i in range(n)], 1)
            note("m", float(max(x.max() for x in ms)), float(np.mean(np.concatenate(ms))))
        form.set_gamma(gamma)
        if not given:
            with get_context("fork").Pool(heavy) as pool:
                pool.map(task_k, range(n), 1)
        form.miss = None  # the sampling processes need only the matrices written above
        form.m_max, form.m_mean = float(max(x.max() for x in ms)), float(np.mean(np.concatenate(ms)))
        form.energy = form.d**2 * form.m_mean * (N1 * form.rho[0] ** 2 + 32 * N2 * form.rho[1] ** 2)
        form.nb = range_bits(form.d * sqrt(form.m_max) * max(form.rho[0], 4 * form.rho[1]), form.shares)
        info = dict(g=g, family=len(form.groups), per_party=[len(x) for x in form.groups_of], gamma=gamma, v=form.v,
                    worst=form.worst, hits_mean=float(form.hits.mean()), m_max=form.m_max, m_mean=form.m_mean,
                    m_party_max=[float(x.max()) for x in ms], gammas_tried={str(k): float(v) for k, v in sorted(tried.items())})
    else:
        f, sizes = RAMPS[kind][t, n]
        form = Ramp(t, n, f, sizes)
        form.energy = form.d**2 * form.opt["e"] * (N1 * form.rho[0] ** 2 + 32 * N2 * form.rho[1] ** 2)
        form.nb = range_bits(form.d * sqrt(form.opt["e"]) * max(form.rho[0], 4 * form.rho[1]), form.shares)
        info = dict(f=f, sizes=sizes, **form.opt)
    FORM = form
    return form, info


_Z_RATE, _HINT_CURVE = _fit.z_rate, _fit.hint_curve
_fit.range_bits = lambda ps, dist, t, n, signers=None: dist.nb


def widen(form):
    """Adds the whole key's width to the nonce's where the rates of responses and hints are read (form None: not)."""
    if form is None:
        _fit.z_rate, _fit.hint_curve = _Z_RATE, _HINT_CURVE
        return
    _fit.z_rate = lambda ps, sigma: _Z_RATE(ps, sqrt(sigma**2 + ps.tau * form.key_var[0]))

    def curve(name):
        f, lo, hi = _HINT_CURVE(name)
        return (lambda h: f(sqrt(h * h + PS.tau * form.key_var[1]))), lo, hi

    _fit.hint_curve = curve


def line(form, row, info):
    """The row in the columns of ESTIMATES_65, then the form's own numbers."""
    head = [form.t, form.n, round(256 * form.var[0]) if form.kind != "rime" else form.row["vp1"],
            round(256 * form.var[1]) if form.kind != "rime" else form.row["vp2"],
            row.k, row.v, row.hidden, row.ell, row.nom, row.nu, row.off, row.nb]
    if form.kind == "groups":
        tail = [form.g, len(form.groups), round(form.v * form.rho[0] ** 2), round(16 * form.v * form.rho[1] ** 2)]
    elif form.kind == "ramp":
        tail = [form.f]
        for k, s in enumerate(form.sizes):
            sig = form.opt["sig"][k]
            tail += [round(sig * form.rho[0] ** 2 * 1024) / 1024, round(16 * sig * form.rho[1] ** 2 * 1024) / 1024]
            tail += [round(w * form.d * 2**16) for w in form.opt["w"][s]]
    else:
        tail = form.row["more"]
    return " ".join(map(str, head)) + " | " + " ".join(map(str, tail))


def note(*parts):
    """Progress of a long fit, on standard error."""
    print(time.strftime("%H:%M:%S"), *parts, file=sys.stderr, flush=True)


def fit(form, info, processes, keys, fresh, pilot, seed=7):
    """fit.py's fit, on samples of the form's own rests."""
    start = time.time()
    note("fit", form.kind, form.t, form.n, "shares", form.shares, "nb", form.nb, {k: v for k, v in info.items() if k in ("gamma", "v", "worst", "m_max", "m_mean", "e")})
    statistic(np.ones((1, 128)), 16)  # compiled once, before the processes start
    widen(form)
    with get_context("fork").Pool(processes) as pool:
        run = lambda keys, seed, pairs, nb: collect(pool, processes, form, keys, seed, pairs, nb)
        if form.energy is None:  # Rime's own sampler: the energy and the range from its keys
            _, form.energy, var = run(pilot, seed, [], 60)
            form.nb = range_bits(sqrt(var), form.shares)
        base = PS.tau * form.energy
        for scale in np.arange(1, 1.8, 0.05):
            if os.environ.get("RWR_SCALE"):  # given in place of the search on pilot keys
                scale = float(os.environ["RWR_SCALE"])
                break
            if np.isinf(run(pilot, seed, [(base * scale, 16)], form.nb)[0][:, 0]).mean() <= 0.002:
                break
        nom = _fit.up4(base * (scale + 0.05))
        note("scale", round(float(scale), 2), "nom", nom)
        nus, chosen = list(range(2 * round(10 * scale), 2 * round(16 * scale) + 1, 2)), None
        if os.environ.get("RWR_NUS"):  # large rows: the pilot keys pick tilt, and all keys price it and its two neighbours
            quick = np.quantile(run(pilot, seed, [(nom, nu) for nu in nus], form.nb)[0], RATE, axis=0, method="higher")
            chosen = _fit.best_row(PS, form, form.t, form.n, 32, [(nom, nu, float(o)) for nu, o in zip(nus, quick) if np.isfinite(o)], "flags", 64)[0].nu
            nus = [nu for nu in nus if abs(nu - chosen) <= 2]
        note("tilts", nus, "pilot's pick", chosen)
        maxima, energy, _ = run(keys, seed + 1, [(nom, nu) for nu in nus], form.nb)
        quant = np.quantile(maxima, RATE, axis=0, method="higher")
        found = [(nom, nu, float(o)) for nu, o in zip(nus, quant) if np.isfinite(o)]
        refused = {nu: int(np.isinf(maxima[:, j]).sum()) for j, nu in enumerate(nus)}
        note("tilts", nus, "points", [round(float(x), 5) for x in quant], "keys with a refused share", refused)
        if not found:  # every tilt refuses too many keys: no row at this nom
            return dict(form=form.kind, t=form.t, n=form.n, line=None, nom=nom, nus=nus, refused=refused, keys=keys, **info)
        fitted = time.time()
        row, c = _fit.best_row(PS, form, form.t, form.n, 32, found, "flags", 64)
        note("row", line(form, row, info), "c", float(c), "K", row.k, "quantiles", [round(float(x), 5) for x in quant], "energy", energy)
        passed = int((run(fresh, seed + 10**6, [(nom, row.nu)], form.nb)[0][:, 0] <= row.o).sum())
    widen(None)
    plain, c0 = _fit.best_row(PS, form, form.t, form.n, 32, found, "flags", 64)
    unit = form.d**2 * (N1 * RHO_G[0] ** 2 + 32 * N2 * RHO_G[1] ** 2) if form.kind == "groups" else \
        form.d**2 * (N1 * RHO_H[0] ** 2 + 32 * N2 * RHO_H[1] ** 2) if form.kind == "ramp" else None
    return dict(form=form.kind, t=form.t, n=form.n, line=line(form, row, info), K=row.k, M=exp(row.ln_m), c=float(c),
                lam=float(_renyi.cost(row)["lam"]), flags=_fit.price("flags", row, row.k, float(c)), keys=keys, fresh=fresh,
                pilot=pilot, passed=passed, shares=form.shares, nb=form.nb, energy=form.energy, measured=energy,
                m_measured=energy / unit if unit else None, scale=float(scale), nom=nom, nus=nus,
                quantiles=[float(x) for x in quant], pilot_nu=chosen, nu=row.nu, o=row.o, key_var=list(form.key_var),
                plain=dict(K=plain.k, V=plain.v, hid=plain.hidden, lnMZ=plain.ell, tilt=plain.nu, c=float(c0)),
                given={k: os.environ[k] for k in ("RWR_GAMMA", "RWR_STORE", "RWR_SCALE") if os.environ.get(k)},
                secs=[round(fitted - start), round(time.time() - fitted)], **info)


ROWS = {  # the fits' own output, cut to what the checks read
    ('rime', 5, 7): {'line': '5 7 48629 2033 64 106000000 23621 157000000000 529300000 32 -36802501018 9 | 329 222 91275 22856 593 399 76219', 'K': 64, 'M': 1.9019, 'c': 0.7791, 'lam': 1636.9, 'up': 151721, 'keys': 1500, 'fresh': 1500, 'pilot': 500, 'passed': 1486, 'shares': 105, 'nu': 32, 'quantiles': [21.1938, 23.34541, 25.50577, 27.67584, 29.85699, 32.05023, 34.27486], 'nus': [20, 22, 24, 26, 28, 30, 32], 'plain_c': 0.7792, 'plain_K': 64},
    ('groups', 3, 10): {'line': '3 10 153944 6461 11 159400000 22248 195300000000 568700000 32 -37083821376 9 | 5 252 3177 2133', 'K': 11, 'M': 1.70196, 'c': 0.896, 'lam': 1620.5, 'up': 32878, 'keys': 1500, 'fresh': 1500, 'pilot': 500, 'passed': 1475, 'shares': 360, 'nu': 32, 'quantiles': [21.34813, 23.514, 25.69086, 27.87777, 30.0762, 32.28795, 34.53601], 'nus': [20, 22, 24, 26, 28, 30, 32], 'plain_c': 0.8961, 'plain_K': 11, 'family': 252, 'per_party_max': 126, 'gamma': 11.6, 'v': 61.283019, 'worst': 56, 'm_max': 1.7715153, 'm_mean': 1.7715153, 'm_measured': 1.7718, 'm_party_max': [1.7715153, 1.7715153, 1.7715153, 1.7715153, 1.7715153, 1.7715153, 1.7715153, 1.7715153, 1.7715153, 1.7715153]},
    ('groups', 3, 25): {'line': '3 25 61047 2562 16 163100000 22496 241400000000 827400000 32 -37754910016 10 | 12 1725 33252 22329', 'K': 16, 'M': 1.90102, 'c': 0.8781, 'lam': 1633.1, 'up': 44051, 'keys': 1500, 'fresh': 300, 'pilot': 500, 'passed': 294, 'shares': 6900, 'nu': 32, 'quantiles': [23.93058, 26.14692, 28.36954, 30.61711, 32.88508, 35.16187, inf, inf], 'nus': [22, 24, 26, 28, 30, 32, 34, 36], 'plain_c': 0.8783, 'plain_K': 16, 'family': 1725, 'per_party_max': 874, 'gamma': 4.6, 'v': 641.44444, 'worst': 502, 'm_max': 2.7198542, 'm_mean': 2.353582, 'm_measured': 2.3528, 'm_party_max': [2.566013, 2.5565043, 2.5836895, 2.5609707, 2.6648291, 2.6559531, 2.4711026, 2.5816063, 2.6406439, 2.6045566, 2.5315465, 2.5090913, 2.4738248, 2.4706304, 2.5956001, 2.7198542, 2.555894, 2.5540411, 2.5264593, 2.5845951, 2.7034136, 2.6806436, 2.6284456, 2.6858511, 2.6417708]},
    ('groups', 3, 64): {'line': '3 64 50165 2105 19 165000000 22622 269500000000 964000000 28 -34337189790 10 | 32 3906 74646 50124', 'K': 19, 'M': 2.03178, 'c': 0.8671, 'lam': 1631.5, 'up': 51081, 'keys': 200, 'fresh': 100, 'pilot': 24, 'passed': 100, 'shares': 124992, 'nu': 28, 'quantiles': [31.97856, inf, inf], 'nus': [28, 30, 32], 'plain_c': 0.8684, 'plain_K': 19, 'pilot_nu': 30, 'given': {'RWR_SCALE': '1.05'}, 'family': 3906, 'per_party_max': 2035, 'gamma': 3.78, 'v': 1439.9353, 'worst': 1059, 'm_max': 3.2672767, 'm_mean': 2.8665794, 'm_measured': 2.8666, 'm_party_max': [3.1727555, 3.0763746, 3.1103537, 3.1899023, 3.2426342, 3.2217173, 3.2164426, 3.1885449, 3.1236211, 3.172123, 3.1647377, 3.1099823, 3.0736219, 3.130057, 3.1372579, 3.2353178, 3.2471121, 3.1954832, 3.1365072, 3.2023858, 3.0962609, 3.1162053, 3.1702352, 3.1497808, 3.1129319, 3.1205896, 3.1360575, 3.1795304, 3.2672767, 3.1275705, 3.0683044, 3.0976621, 3.1422967, 3.1686584, 3.1824302, 3.2497495, 3.093475, 2.9182723, 3.1908845, 3.1264876, 3.1471791, 2.9474795, 3.141063, 3.2305183, 3.116062, 3.1568917, 3.1066017, 3.1523656, 3.0566067, 3.1912167, 3.2005851, 3.189575, 3.1766672, 3.0831382, 3.1008708, 3.1288635, 3.1872808, 3.0434261, 3.049251, 3.052287, 3.1799568, 3.0971495, 3.0344264, 3.0814091]},
    ('groups', 5, 25): {'line': '5 25 61047 2562 210 109600000 23999 21830000000000 90270000000 26 -30607010694 13 | 9 29516 298610 200513', 'K': 210, 'M': 2.3738, 'c': 0.7175, 'lam': 1621.7, 'up': 477136, 'keys': 40, 'fresh': 20, 'pilot': 40, 'passed': 20, 'shares': 265650, 'nu': 26, 'quantiles': [21.80073, 24.02219, 26.25609, 28.50496, inf, inf, inf, inf], 'nus': [20, 22, 24, 26, 28, 30, 32, 34], 'plain_c': 0.7164, 'plain_K': 205, 'given': {'RWR_GAMMA': '4.6', 'RWR_SCALE': '1.05'}, 'family': 29516, 'per_party_max': 10828, 'gamma': 4.6, 'v': 5760.2222, 'worst': 4508, 'm_max': 2.8985539, 'm_mean': 2.6844712, 'm_measured': 2.6855, 'm_party_max': [2.8985539, 2.8396406, 2.8484526, 2.8334713, 2.8367779, 2.8479082, 2.8347896, 2.8112058, 2.8491581, 2.8339336, 2.8425467, 2.8504065, 2.8256302, 2.8505073, 2.8214065, 2.8582413, 2.8444952, 2.7899081, 2.8492151, 2.8058227, 2.8508856, 2.8552524, 2.8473044, 2.8148361, 2.8569211]},
    ('ramp', 5, 7): {'line': '5 7 1614 64 10 93400000 22247 64890000000 108500000 32 -36558761624 8 | 2 208.650390625 132.58984375 28354 17755', 'K': 10, 'M': 1.35194, 'c': 0.9014, 'lam': 1616.3, 'up': 30602, 'keys': 1500, 'fresh': 1500, 'pilot': 500, 'passed': 1477, 'shares': 105, 'nu': 32, 'quantiles': [21.0711, 23.20893, 25.35505, 27.51031, 29.67725, 31.85676, 34.04746], 'nus': [20, 22, 24, 26, 28, 30, 32], 'plain_c': 0.9014, 'plain_K': 10, 'e': 0.36539245, 'm_measured': 0.3654},
    ('ramp', 7, 10): {'line': '7 10 944 37 22 70800000 23124 208700000000 355800000 32 -37127844791 9 | 3 137.96484375 87.671875 91683 51305', 'K': 22, 'M': 1.37692, 'c': 0.8393, 'lam': 1599.6, 'up': 58032, 'keys': 1500, 'fresh': 1500, 'pilot': 500, 'passed': 1486, 'shares': 840, 'nu': 32, 'quantiles': [21.33221, 23.49397, 25.67485, 27.84889, 30.05254, 32.27976, 34.57796], 'nus': [20, 22, 24, 26, 28, 30, 32], 'plain_c': 0.8393, 'plain_K': 22, 'e': 0.29973542, 'm_measured': 0.29977},
    ('ramp3', 7, 10): {'line': '7 10 2133 85 21 69900000 22987 203400000000 343600000 32 -37029060543 9 | 3 27.294921875 17.3447265625 173770 84387 58360', 'K': 21, 'M': 1.37128, 'c': 0.8515, 'lam': 1624.2, 'up': 55712, 'keys': 1500, 'fresh': 1500, 'pilot': 500, 'passed': 1479, 'shares': 840, 'nu': 32, 'quantiles': [21.31406, 23.47074, 25.63233, 27.81506, 30.00702, 32.22096, 34.48589], 'nus': [20, 22, 24, 26, 28, 30, 32], 'plain_c': 0.8515, 'plain_K': 21, 'e': 0.28948523, 'm_measured': 0.28959},
}



def verdict(ok):
    return "pass" if ok is True else "FAIL" if ok is False else "not run"


def parse(line):
    head, tail = line.split("|")
    return [int(x) for x in head.split()], [float(x) for x in tail.split()]


def lam_of(line):
    """Lambda of a row, from its line alone."""
    t, n, _, _, k, v, hid, ell, nom, nu, off, nb = parse(line)[0]
    return _renyi.cost(_renyi.Row(PS, t, n, None, k, v, hid, ell, nom, nu, off, nb))["lam"]


def passes(form, line, keys, seed, cut=1.0):
    """Fresh keys, drawn in this process, whose largest statistic over all shares lies within the row's bound, and within
    the bound times cut (the control: a bound cut by 10% must refuse most keys)."""
    global FORM
    FORM = form
    t, n, _, _, _, _, _, _, nom, nu, off, nb = parse(line)[0]
    best = np.array([key_maxima((k, seed, [(nom, nu)], nb))[0][0] for k in range(keys)])
    return int((best <= -off / 2**30).sum()), int((best <= cut * -off / 2**30).sum())


def pairs_as_groups(t, n):
    """The least largest m over gamma with all pairs as groups, for party 0 (all parties are alike)."""
    form = Groups(t, n, 2, 0)
    f = lambda lg: float(form.party_m(0, float(np.exp(lg))).max())
    r = minimize(lambda y: f(y[0]), [np.log(2.0)], method="Nelder-Mead", options=dict(xatol=1e-4, fatol=1e-7))
    return float(np.exp(r.x[0])), r.fun, form


def enough(keys):
    """The least count of passing keys that is not below the 0.1% point of the binomial at the rate RATE."""
    return int(binom.ppf(0.001, keys, RATE))


def crate_line(line):
    """A ramp row with shares scaled by D = 2^10 L (pieces on the grid 2^-10): nom and lnMZ times 2^20, nb plus 10."""
    head, tail = line.split("|")
    x = head.split()
    x[7], x[8], x[11] = str(int(x[7]) << 20), str(int(x[8]) << 20), str(int(x[11]) + 10)
    return " ".join(x) + " |" + tail


def stored():
    """The variances of a piece and of a noise in both parts, times 256, as the crate stores them for each row of groups."""
    text = (RIME.parents[1] / "rime-wider" / "src" / "params.rs").read_text()
    body = text[text.index("const OWN_GROUPS"):]
    body = body[body.index("= [") + 3:body.index("\n];")]
    rows = [[int(x) for x in r.split(",") if x.strip()] for r in re.findall(r"\[([^\]]*)\]", body)]
    return {(x[0], x[1]): (x[6:8], x[8:10]) for x in rows}


def precision_kept(worst, piece, noise):
    """1 / gamma + N_G / v less 1 in both parts, exactly, from variances times 256."""
    return [256 * Fraction(str(rho)) ** 2 * (Fraction(1, p) + Fraction(worst) / x) - 1 for rho, p, x in zip(RHO_G, piece, noise)]


def check():
    print("Rows of Rime's test with accept bits first, ML-DSA-65, for Rime with group estimates and Rime on a ramp key.")
    print("Columns: t n vp1 vp2 K V hid lnMZ nom tilt off nb | the form's own numbers (see the first lines of this script).")
    bad = []

    def say(text, ok):
        ok = None if ok is None else bool(ok)
        print(f"  {text}: {verdict(ok)}")
        if ok is False:
            bad.append(text)

    print("\nControl 0. The compiled statistic against _keycheck.statistic, on the rests of two keys of Rime's own sampler")
    own = RimeOwn(5, 7)
    spec = np.concatenate([spectra(next(own.key(np.random.default_rng([5, k]))))[0] for k in range(2)])
    for nom, nu in ((504200000, 32), (504200000, 20), (300000000, 16)):
        a, b = _keycheck.statistic(PS, spec / nom, nu), statistic(spec / nom, nu)
        fin = np.isfinite(a)
        say(f"nom {nom:,}, tilt {nu}: {int(fin.sum())} of {len(a)} finite; the largest relative difference is under 1e-12, "
            "and the refusals are alike",
            (not fin.any() or np.max(np.abs(a[fin] - b[fin]) / a[fin]) < 1e-12) and (np.isinf(a) == np.isinf(b)).all())
    b = statistic(spec / 504200000, 30)
    gap = float(np.max(np.abs(_keycheck.statistic(PS, spec / 504200000, 32) - b)))
    say(f"control: the compiled statistic at tilt 30 against the reference at tilt 32 differs by {gap:.2f} (over 0.1)", gap > 0.1)

    print("\nControl 1. Rime's own sampler at 5 of 7, against the printed row of ESTIMATES_65")
    r, p = ROWS["rime", 5, 7], own.row
    printed = " ".join(str(p[x]) for x in ("T", "N", "vp1", "vp2", "K", "V", "hid", "lnMZ", "nom", "tilt", "off", "nb")) + " | " + " ".join(map(str, p["more"]))
    print(f"  printed: {printed}\n  fitted:  {r['line']}   ({r['keys']} keys, {r['passed']} of {r['fresh']} fresh keys pass)")
    (_, _, _, _, k0, v0, _, l0, n0, u0, o0, b0), (_, _, _, _, k1, v1, _, l1, n1, u1, o1, b1) = parse(printed)[0], parse(r["line"])[0]
    e0, e1 = n0 * o0 / u0, n1 * o1 / u1
    say(f"the bound on the energy of c times a rest, nom times the bound over tilt, {-e0 / 2**30:,.0f} printed and "
        f"{-e1 / 2**30:,.0f} fitted ({e1 / e0 - 1:+.1%}; within 2%)", abs(e1 / e0 - 1) <= 0.02)
    m0, m1 = exp(l0 / (64 * 36 * v0)), exp(l1 / (64 * 36 * v1))
    say(f"M {m0:.4f} and {m1:.4f}, V {v0:,} and {v1:,}, K {k0} and {k1}, tilt {u0} and {u1}, nb {b0} and {b1} (within 5%)",
        abs(m1 / m0 - 1) <= 0.05 and abs(v1 / v0 - 1) <= 0.05 and abs(k1 / k0 - 1) <= 0.05 and u0 == u1 and b0 == b1)
    print(f"  nom differs by the 5% step that fit.py adds to the scale of the check ({n1 / n0 - 1:+.1%}), and hid by the rounding cell")
    print("  of the printed rows, (q / 1024)^2 / 12, where fit.py uses 2^26 / 12.")
    ok, cut = passes(own, printed, 300, 11, 0.9)
    say(f"the printed row's key check passes {ok} of 300 fresh keys (at least {enough(300)})", ok >= enough(300))
    say(f"control: with its bound cut by 10% it passes {cut} of 300 (under half)", cut < 150)

    print("\nControl 2. The new sampler with all pairs as groups gives the rest that rime/_sharing.py counts for pair estimates")
    for t, n in ((3, 25), (3, 64)):
        gamma, m, form = pairs_as_groups(t, n)
        want = load("_sharing").Pieces(t, n).rest(gamma, comb(n - t + 1, 2) / (1 - 1 / gamma), None)
        say(f"{t} of {n}: gamma {gamma:.3f}, largest m {m:.3f} (within 0.001 of {want:.3f})", abs(m - want) <= 0.001)
    half = load("_sharing").Pieces(t, n).rest(gamma, comb(n - t + 1, 2) / (1 - 1 / gamma) / 2, None)
    say(f"control: with the noise of each estimate halved, rime/_sharing.py counts {half:.3f} (not within 0.001 of {m:.3f})", abs(m - half) > 0.001)

    print("\nControl 3. The ramp's optimizer at f = T - 1 with pairs gives Rime's rows (variants.py: 1.50, 1.71, 1.96, 1.87)")
    for (t, n), want in (((3, 5), 1.50), ((4, 7), 1.71), ((5, 9), 1.96), ((6, 9), 1.87)):
        e = ramp_optimum(t, n, t - 1, [2])["e"]
        say(f"{t} of {n}: e {e:.4f} (within 0.01 of {want})", abs(e - want) <= 0.01)
    say("control: at 5 of 7 with f = 2, a wrong count of hidden pieces (f = 1) changes e", abs(ramp_optimum(5, 7, 1, [2])["e"] - ramp_optimum(5, 7, 2, [2])["e"]) > 0.01)

    for (kind, t, n), r in ROWS.items():
        if kind == "rime":
            continue
        print(f"\n{'Rime with group estimates' if kind == 'groups' else 'Rime on a ramp key'}, {t} of {n}"
              + ("" if kind == "groups" else f", {'triple' if kind == 'ramp3' else 'pair'} estimates"))
        print(f"  {r['line']}")
        print(f"  K {r['K']}, M {r['M']:.4f}, rate of combining {r['c']:.3f}, {r['up'] / 1e3:.1f} kB up a signature; fitted on "
              f"{r['keys']} keys; {r['passed']} of {r['fresh']} fresh keys pass the check over all {r['shares']:,} shares")
        if r.get("pilot_nu"):
            print(f"  tilt picked on {r['pilot']} pilot keys ({r['pilot_nu']}) and priced with its neighbours {r['nus']} on all keys")
        if "RWR_SCALE" in r.get("given", {}):
            print(f"  given to the fit: {', '.join(f'{k}={v}' for k, v in r['given'].items())} (without them --fit finds these values itself)")
        print(f"  without the key's width in the rates of hints and responses: rate of combining {r['plain_c']:.4f}, K {r['plain_K']}")
        lam = lam_of(r["line"])
        say(f"Lambda from the line {lam:.1f} (at most 1,640)", lam <= 1640)
        head = parse(r["line"])[0]
        z = log2(64 * denominator(t, n) ** 2 * head[5]) + (20 if kind != "groups" else 0)
        if kind == "groups":
            say(f"Z = 64 L^2 V = 2^{z:.1f}, within the 2^30 to 2^46 that the accept test's proof assumes (proofs/rime.md)", 30 <= z <= 46)
        else:
            print(f"  Outside Rime's proof as it is written: the pieces lie on the grid 2^-10, so the integer test scales shares by "
                  f"2^10 L, and Z = 2^{z:.1f} exceeds the 2^46 that the accept test's proof assumes (proofs/rime.md).")
        if kind == "groups":
            g, m = GROUPS[t, n]
            form = Groups(t, n, g, m, r["gamma"])
            print(f"  groups of {g}, {len(form.groups):,} of them ({'all' if m == 0 else 'from SHAKE-256, family()'}; at most "
                  f"{max(len(x) for x in form.groups_of):,} hold one party), gamma {r['gamma']}, noise v {form.v:.4f} rho^2, "
                  f"N_G {form.worst} (mean over sets {form.hits.mean():.2f})")
            piece, noise = stored()[t, n]
            gamma, unit = Fraction(str(r["gamma"])), [256 * Fraction(str(rho)) ** 2 for rho in RHO_G]
            say(f"the fit has this count ({r['worst']}), and the crate stores its variances times 256, rounded up: piece {piece[0]:,} and "
                f"{piece[1]:,}, noise {noise[0]:,} and {noise[1]:,}", form.worst == r["worst"] and piece == [ceil(gamma * u) for u in unit]
                and noise == [ceil(r["worst"] / (1 - 1 / gamma) * u) for u in unit])
            both = lambda x: " and ".join(f"{float(y):+.1e}" for y in x)
            kept = precision_kept(form.worst, piece, noise)
            say(f"at these integers, for the worst set of {t - 1} parties, 1 / gamma + N_G / v less 1 is {both(kept)} (at most 0)", max(kept) <= 0)
            tail = [int(x) for x in parse(r["line"])[1]]
            near, half = precision_kept(form.worst, head[2:4], (256 * tail[2], 16 * tail[3])), precision_kept(form.worst, piece, [Fraction(x, 2) for x in noise])
            say(f"control: it is {both(near)} at the line's own numbers (over 0 in one part), and {both(half)} with the noise "
                "halved (over 0 in both)", max(near) > 0 and min(half) > 0)
            few, some = comb(n - 1, t - 1) <= 400, comb(n - 1, t - 1) <= 2000
            if some:
                ms = [form.party_m(i, form.gamma) for i in (range(n) if few else [0])]
                got = max(x.max() for x in ms)
                want = r["m_max"] if few else r["m_party_max"][0]
                say(f"m over all signer sets of {'all parties' if few else 'party 0'}: largest {got:.4f}, mean {np.mean(np.concatenate(ms)):.4f} "
                    f"(the fit: {want:.4f}; all parties {r['m_max']:.4f}, mean {r['m_mean']:.4f})", abs(got / want - 1) < 1e-6)
            else:
                say(f"m over the signer sets of party 0 (the fit: largest {r['m_party_max'][0]:.4f}; all parties {r['m_max']:.4f}, "
                    f"mean {r['m_mean']:.4f}; a minute and 3 GB here)", None)
            print(f"  m measured on the fit's keys: {r['m_measured']:.4f} on average")
            if few:
                form.attach(tempfile.mkdtemp(prefix="rwr-"))
                try:
                    for i in range(n):
                        form.prepare(i)
                    keys = 150 if n <= 10 else 20
                    ok, cut = passes(form, r["line"], keys, 12, 0.9)
                finally:
                    import shutil
                    shutil.rmtree(form.store, ignore_errors=True)
                say(f"fresh keys drawn here pass: {ok} of {keys} (at least {enough(keys)})", ok >= enough(keys))
                say(f"control: with the bound cut by 10%, {cut} of {keys} pass (under half)", cut < keys / 2)
            else:
                say("fresh keys drawn here (the fit ran on many cores)", None)
        else:
            f, sizes = RAMPS[kind][t, n]
            form = Ramp(t, n, f, sizes)
            print(f"  {f} corrupt, estimates of {' and '.join({2: 'pairs', 3: 'triples'}[s] for s in sizes)}; a piece's variance "
                  f"{form.v:.4f} hard keys (the hidden sum's prior {form.opt['gamma']:.3f}), noise {', '.join(f'{x:.4f}' for x in form.opt['sig'])}, "
                  f"weights {', '.join(f'{x:.5f}' for s in sizes for x in form.opt['w'][s])} (by the count of other members that sign, from 0)")
            print(f"  with shares scaled by D = 2^10 L: {crate_line(r['line'])}")
            say(f"the rest's variance e {form.opt['e']:.4f} hard keys, as in the fit ({r['e']:.4f}; measured {r['m_measured']:.4f})",
                abs(form.opt["e"] / r["e"] - 1) < 1e-5)
            keys = 300 if n <= 7 else 100
            ok, cut = passes(form, r["line"], keys, 12, 0.9)
            say(f"fresh keys drawn here pass: {ok} of {keys} (at least {enough(keys)})", ok >= enough(keys))
            say(f"control: with the bound cut by 10%, {cut} of {keys} pass (under half)", cut < keys / 2)
    print(f"\n{'all checks pass' if not bad else 'FAILED: ' + '; '.join(bad)}")
    return 1 if bad else 0


def more_fresh(kind, t, n, line, processes, first, last, seed=7):
    """More fresh keys for a fitted row: keys first to last - 1 of the fit's fresh seed, and how many pass its check."""
    global FORM
    _, _, _, _, _, _, _, _, nom, nu, off, nb = parse(line)[0]
    form, _ = make(kind, t, n, processes)
    statistic(np.ones((1, 128)), 16)
    with get_context("fork").Pool(processes) as pool:
        if form.kind == "groups":
            jobs = [(i, [k], seed + 10**6, [(nom, nu)], nb) for k in range(first, last) for i in range(form.n)]
            best = {}
            for (i, (k,), *_), (b, *_rest) in zip(jobs, pool.map(party_maxima, jobs, 1)):
                best[k] = max(best.get(k, -inf), b[0, 0])
            best = np.array([best[k] for k in range(first, last)])
        else:
            best = np.array([b[0] for b, _, _ in pool.map(key_maxima, [(k, seed + 10**6, [(nom, nu)], nb) for k in range(first, last)], 1)])
    return dict(form=kind, t=t, n=n, line=line, first=first, last=last, passed=int((best <= -off / 2**30).sum()))


def main():
    if sys.argv[1:2] == ["--fresh"]:  # --fresh FORM T N PROCESSES FIRST LAST, with the row's line in RWR_LINE
        kind, t, n, processes, first, last = sys.argv[2], *map(int, sys.argv[3:8])
        print(json.dumps(more_fresh(kind, t, n, os.environ["RWR_LINE"], processes, first, last)), flush=True)
        return 0
    if sys.argv[1:2] == ["--fit"]:
        kind, t, n = sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
        processes = int(sys.argv[5]) if len(sys.argv) > 5 else os.cpu_count()
        keys = int(sys.argv[6]) if len(sys.argv) > 6 else 1500
        fresh = int(sys.argv[7]) if len(sys.argv) > 7 else keys
        pilot = int(os.environ.get("RWR_PILOT", min(keys, 500)))
        form, info = make(kind, t, n, processes)
        try:
            print(json.dumps(fit(form, info, processes, keys, fresh, pilot)), flush=True)
        finally:
            if getattr(form, "store", None) and not os.environ.get("RWR_STORE"):
                import shutil
                shutil.rmtree(form.store, ignore_errors=True)
        return 0
    return check()


if __name__ == "__main__":
    sys.exit(main())
