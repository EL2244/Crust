"""The constants of the bound on sessions of Nilas that fail with no named cheater (proofs/nilas-progress.md, Table 1).

Three figures of a row are sampled, each with a margin that errs with chance 2^-20. All others are formulas.
It takes about fifty core-minutes, a quarter of an hour on four cores.
Run: python3 nilas_miss.py
"""
import math
import sys
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.optimize import linprog, minimize_scalar
from scipy.stats import binom

from _rows import NILAS, Q, nilas, width

G2, N, LOG_ERR = 261888, 1536, 20 * math.log(2)
THETA, MARGIN = 1.35e-4, 112
SHARES, LESS = (0.04, 0.11), np.array([0, 0.001])  # the chances of the two filters, and a slack on their constants
MATRICES, DRAWS, SETS = 2048, 8192, 32768
US, XS = np.arange(-0.6, 1.2001, 0.01), np.arange(0.2, 2.0001, 0.03)  # energy over its mean, less 1; the cosine level
BETAS = np.concatenate([[0.0], np.geomspace(2.0, 36.0, 19)])
MU0, MU1, STEP = 49.0, 74.0, 0.1


@njit(cache=True)
def fill(state, out):
    """32-bit values from SplitMix64."""
    for i in range(0, len(out), 2):
        state[0] += np.uint64(0x9E3779B97F4A7C15)
        z = state[0]
        z = (z ^ (z >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        z ^= z >> np.uint64(31)
        out[i], out[i + 1] = np.uint32(z & np.uint64(0xFFFFFFFF)), np.uint32(z >> np.uint64(32))


@njit(cache=True)
def worst_tail(mu, g, lf):
    """The largest mean of g[H] over sums H of 1,536 independent bits with mean 2 mu: chances 0, 1 and one other value."""
    best = np.zeros(7)
    for ones in range(int(2 * mu + 1e-9) + 1):
        rest = 2 * mu - ones
        for n in range(max(1, math.ceil(rest - 1e-9)), N - ones + 1):
            a = min(rest / n, 1.0)
            acc, mass = np.zeros(7), 0.0
            if a > 1 - 1e-12 or a < 1e-12:
                acc[:], mass = g[ones + (n if a > 0.5 else 0)], 1.0
            else:
                mode, odds = min(int((n + 1) * a), n), a / (1 - a)
                p0 = math.exp(lf[n] - lf[mode] - lf[n - mode] + mode * math.log(a) + (n - mode) * math.log1p(-a))
                p, k = p0, mode
                while k <= n and p > 1e-12:
                    mass += p
                    for t in range(7):
                        acc[t] += p * g[ones + k, t]
                    p *= odds * (n - k) / (k + 1)
                    k += 1
                p, k = p0, mode - 1
                while k >= 0:
                    p *= (k + 1) / (odds * (n - k))
                    if p < 1e-12:
                        break
                    mass += p
                    for t in range(7):
                        acc[t] += p * g[ones + k, t]
                    k -= 1
            best = np.maximum(best, acc + max(0.0, 1 - mass) + 1e-9)
    return best


def tail_job(mu):
    n = np.arange(N + 1)
    g = np.stack([binom.sf(55 - near, n, 0.5) for near in range(7)], 1)
    return worst_tail(mu, g, np.cumsum(np.log(np.maximum(n, 1))))


def tail_table(pool):
    """tail[near, i] bounds the chance of 56 - near crossings at a mean of at most i STEP."""
    low = np.arange(0, MU0 + 1e-9, STEP)
    rows = [np.stack([binom.sf(55 - near, N, low / N) for near in range(7)], 1)]
    rows.append(np.array(pool.map(tail_job, np.arange(MU0 + STEP, MU1 + 1e-9, STEP))))
    t = np.minimum(1, np.maximum.accumulate(np.vstack(rows + [np.ones((1, 7))]), 0)).T
    return np.vstack([t, np.ones_like(t[:1])])


def levels(radius):
    """Bounds on the coarse score for the two filters, and their exact chances."""
    term = np.maximum(0, radius - np.arange(2**18)) ** 2 >> 22
    mass = np.fft.irfft(np.fft.rfft(np.bincount(term) / 2**18, 2**20) ** N, 2**20)
    cdf = np.cumsum(mass)
    cuts = np.array([np.searchsorted(cdf, s) for s in SHARES])
    return cuts, cdf[cuts] + 1e-9


@njit(cache=True)
def coarse(r, beta, radius):
    """The coarse score of the distances to the moved edges, in units of q/2^23."""
    u, s = np.uint32, np.uint32(0)
    for p in range(N):
        t = u(u(r[p] - beta[p]) & u(0xFFFFFFF))
        x = np.int32(u(u(t ^ u(u(0xFFFFFFF) * u(t >> u(27)))) >> u(9)))
        y = u(max(np.int32(np.int32(radius) - x), np.int32(0)))
        s = u(s + u(u(y * y) >> u(22)))
    return s


@njit(cache=True)
def true_score(w, a, radius):
    """The score of Challenge at one offset, in 32-bit steps."""
    i, score, room = np.int32, np.uint64(0), np.int32(radius - G2)
    for p in range(N):
        v = i(i(w[p] + a[p]) - i(Q))
        v = i(v + i(i(v >> i(31)) & i(Q)))
        high = i(i(i(i(v + i(G2 - 1)) >> i(9)) * i(16401)) >> i(24))
        low = i(i(v - i(high * i(2 * G2))) - i(high >> i(4)))  # LowBits, checked below on all residues
        y = np.uint32(max(i(room + i(abs(low))), i(0)))
        score += np.uint64(np.uint32(y * y))
    return score


@njit(cache=True)
def rough_score(w, a, radius):
    """The score over 2^11, from residues modulo 2 gamma2. Below 2^27 it is within 2^16 of the true one."""
    i, u, score = np.int32, np.uint32, np.uint32(0)
    for p in range(N):
        y = u(max(i(i(radius) - i(abs(i(i(abs(i(w[p] + a[p]))) - i(G2))))), i(0)))
        score = u(score + u(u(y * y) >> u(11)))
    return np.int64(score)


@njit(cache=True)
def agrees(r, w, a, beta):
    """Whether w1 is the cell of the unrounded point between the moved edges, at all places."""
    i, off = np.int32, np.int32(0)
    for p in range(N):
        v = i(i(w[p] + a[p]) - i(Q))
        v = i(v + i(i(v >> i(31)) & i(Q)))
        high = i(i(i(i(v + i(G2 - 1)) >> i(9)) * i(16401)) >> i(24))
        off = i(off | i(i(high - i(np.uint32(r[p] - beta[p]) >> np.uint32(28)) - i(1)) & i(15)))
    return off == 0


@njit(cache=True)
def steer(seed, b, radius, cuts, draws, same, exact=False):
    """For one matrix: the shares of draws that pass a filter, kappa = k and w1 on the moved edges, and the moves r_k."""
    state = np.array([seed], np.uint64)
    r, w = np.empty(N, np.uint32), np.empty(N, np.int32)
    a, beta, s = np.empty((16, N), np.int32), np.empty((16, N), np.uint32), np.empty((16, N))
    col, got = np.empty(N, np.int64), 0
    while got < N:
        fill(state, r)
        for p in range(N):
            if got < N and (r[p] & 0x7FFFFF) < Q:
                col[got] = r[p] & 0x7FFFFF
                got += 1
    for k in range(16):
        for p in range(N):
            j = p % 256 - (0 if same else k)
            a[k, p] = col[p - p % 256 + j] if j >= 0 else (Q - col[p - p % 256 + j + 256]) % Q
            twice = (2 * G2 + 1 - 2 * np.int64(a[k, p])) % (2 * Q)
            u0 = (twice << b) // (2 * Q)
            beta[k, p] = np.uint32(((2 * u0 + 1) << (31 - b)) & 0xFFFFFFFF)
            s[k, p] = Q * (u0 + 0.5) / 2**b - twice / 2
    wins, rough = np.zeros((16, len(cuts))), np.empty(16, np.int64)
    a_low, w_low = (a % (2 * G2) - 2 * G2).astype(np.int32), np.empty(N, np.int32)
    for _ in range(draws):
        fill(state, r)
        for p in range(N):
            u = ((np.int64(r[p]) + (1 << (31 - b))) >> (32 - b)) & ((1 << b) - 1)
            w[p] = (2 * Q * u + (1 << b)) >> (b + 1)
            w_low[p] = w[p] - 2 * G2 * (u >> (b - 4))  # the residue modulo 2 gamma2
        for k in range(16):
            rough[k] = rough_score(w_low, a_low[k], radius)
        near = rough.min() + (1 << 17) if rough.min() < (1 << 27) - (1 << 17) else 1 << 40
        kappa, least = np.argmin(rough), np.uint64(1 << 62)
        if exact or (rough <= near).sum() > 1:
            for k in range(16):
                if exact or rough[k] <= near:
                    score = true_score(w, a[k], radius)
                    if score < least:
                        kappa, least = k, score
        c = coarse(r, beta[kappa], radius)
        if c <= cuts[-1]:
            if agrees(r, w, a[kappa], beta[kappa]):
                for i in range(len(cuts)):
                    wins[kappa, i] += c <= cuts[i]
    return wins / draws, s


@njit(cache=True)
def crossings(seed, radius, cut, sets, q_levels, xs, betas, tail):
    """Mean and second moment, over sets Z that pass a filter, of the bound on 56 crossings at each level of energy and cosine."""
    state = np.array([seed], np.uint64)
    r, zero = np.empty(N, np.uint32), np.zeros(N, np.uint32)
    total, square = np.zeros((len(q_levels), len(xs))), np.zeros((len(q_levels), len(xs)))
    u, n, chi = np.empty(N + 1), np.empty(N + 1), np.empty(N + 1)
    hull, mu = np.empty(N + 1, np.int64), np.empty((len(q_levels), len(xs)))
    done = 0
    while done < sets:
        fill(state, r)
        if coarse(r, zero, radius) > cut:
            continue
        done += 1
        x = np.empty(N)
        for p in range(N):
            t = r[p] & 0xFFFFFFF
            x[p] = ((t ^ (0xFFFFFFF * (t >> 27))) >> 9) * (Q / 2**23) - MARGIN
        x.sort()
        near = np.searchsorted(x, 0.0, side="right")
        m = N - near + 1  # on the stretch from x[i - 1] to x[i], n counts half of the distances that a value can pass
        for i in range(m):
            lo = 0.0 if i == 0 else x[near + i - 1]
            hi = x[near + i] if i < m - 1 else lo + 1e6
            u[i], n[i] = lo * lo, 0.5 * i
            chi[i] = max(0.0, min(1 - math.cos(THETA * lo), 1 - math.cos(THETA * hi)) - (THETA * (hi - lo)) ** 2 / 8)
        mu[:] = 1e9
        for beta in betas:
            h = 0
            for i in range(m):
                f = n[i] - beta * chi[i]
                while h >= 2:
                    i1, i2 = hull[h - 2], hull[h - 1]
                    f1, f2 = n[i1] - beta * chi[i1], n[i2] - beta * chi[i2]
                    if (f2 - f1) * (u[i] - u[i2]) > (f - f2) * (u[i2] - u[i1]):
                        break
                    h -= 1
                hull[h] = i
                h += 1
            j, top = 0, -1e9
            for i in range(len(q_levels)):
                while j + 2 < h and u[hull[j + 1]] < q_levels[i]:
                    j += 1
                i1, i2 = hull[j], hull[j + 1]
                f1, f2 = n[i1] - beta * chi[i1], n[i2] - beta * chi[i2]
                top = max(top, f1 + (f2 - f1) * (q_levels[i] - u[i1]) / (u[i2] - u[i1]))
                for k in range(len(xs)):
                    mu[i, k] = min(mu[i, k], top + beta * xs[k])
        row = tail[min(near, 7)]
        for i in range(len(q_levels)):
            for k in range(len(xs)):
                v = row[min(int(math.ceil(max(mu[i, k], 0.0) / STEP)), len(row) - 1)]
                total[i, k] += v
                square[i, k] += v * v
    return total / sets, square / sets


def upper_cells(mean, square, n, count):
    """Upper bounds on count means of values in [0, 1]: the product of 1 + (u - x)/2 passes count 2^20, by ln(1 + y) >= y - 0.78 y^2."""
    need = (LOG_ERR + math.log(count)) / n + 0.195 * np.maximum(square - mean**2, 0)
    return mean + (0.5 - np.sqrt(0.25 - 0.78 * need)) / 0.39


def upper_mean(x, span):
    """The least u at which the product of 1 + (u - x)/span passes 2^20."""
    lo, hi = 0.0, span
    for _ in range(50):
        u = (lo + hi) / 2
        lo, hi = (lo, u) if np.log1p((u - x) / span + 1e-300).sum() >= LOG_ERR else (u, hi)
    return hi


def sizes(row):
    """The variance v, the bounds on the energy of the moves r_k in all and at a root, and the padded mean energy."""
    step = Q / 2 ** row["b"]
    v = (8192**2 - 1) / 12 + width(row["s2"]) ** 2
    edge, peak = 1.1 * N * step**2 / 12, 5 * N * step**2 / 12
    return v, edge, peak, 49 * N * v + (row["t"] - 1) * row["e_norm"] ** 2 + edge + N * width(row["y2"]) ** 2


def spread(row, root=147):
    """A bound on the mean square of the padded energy about its mean, over the squared mean."""
    (v, edge, peak, mean), n, e2, y2 = sizes(row), row["t"] - 1, row["e_norm"] ** 2, width(row["y2"]) ** 2
    l0, l1 = ((1 + 2**-12) * root * 128 * row[k] for k in ("v0", "vs"))
    kappa, tau, f = 1 - 1 / n, N * v, np.linspace(0, 1, 401)[:, None]
    l4 = np.geomspace(49**2, 49**3, 2001)
    rms = lambda share, l: n * (l1 * np.sqrt(l + 110) / 2 + np.sqrt(l0 * e2 * share + l1**2 * (l + 110) / 4))
    l = l4[None, 1:]  # each term rises with l and with its share, so a cell takes the upper ends
    xe, xb = rms(1 - f[:-1], l), rms(f[1:], l)
    moves = 7 / 3 * tau * np.sqrt(l * peak * edge) + peak * edge + 2 * peak * n * e2 * f[1:]
    mixed = 4 * xe * np.sqrt(7 / 6 * tau**2 * l + kappa * xb**2 + tau * xb * np.sqrt(l) / 3 + moves) / 256 + 4 * v * xb * np.sqrt(l)
    g = mixed.max(0) + (1 + kappa) * rms(1, l[0]) ** 2 / 256 + 12 * 256 * v**2 * l[0]
    at = lambda slope: (g - slope * l4[:-1]).max() + slope * 4753
    main = min(at(s) for s in np.geomspace(0.05, 2, 200) * g[0] / 2401)
    rest = 4 * peak * (n * e2 / 256 + 49 * v) + 4 * y2 * mean + N * (2 * y2**2 + 14 * y2)
    return (main + rest) / mean**2


def cosine():
    """A bound on the mean size of the mean cosine of one polynomial."""
    a = (4096 * THETA) ** 2 / 6
    bend = (math.cosh(96 * a) - 1) / 48**2
    return math.sqrt(((1 + math.exp(-196 * a)) / 2 + 1.001 * math.exp(-98 * a) * (255 + bend * 49 * 48)) / 256)


def minorant(phi, s2, xbar):
    """a0 to a3 with a0 - a1 u - a2 u^2 - a3 x under Phi on each cell and under 1/2 at x = 1, and their value."""
    h = US[1] - US[0]
    low = np.arange(-1, US[0] - h / 2, h)
    edges, table = np.concatenate([low, US]), np.vstack([np.tile(phi[0], (len(low) - 1, 1)), phi])
    left = np.concatenate([[0], XS[:-1]])
    rows, rhs = [], []
    for i in range(len(edges) - 1):
        for u in edges[i : i + 2]:  # a parabola passes its chord by a2 h^2/4 at most
            rows += [[1, -u, h * h / 4 - u * u, -x] for x in left] + [[1, -u, h * h / 4 - u * u, -1]]
            rhs += list(table[i]) + [0.5]
    rows.append([1, -edges[-1], -edges[-1] ** 2, 0])
    rhs.append(0)
    out = linprog([-1, 0, s2, xbar], A_ub=rows, b_ub=rhs, bounds=[(0, None)] * 4)
    x = np.ceil(out.x * 1e5) / 1e5  # five places: a0 goes down by enough to bear the rise of a1 at u = -1
    x[0] -= 3e-5
    return x, x[0] - x[2] * s2 - x[3] * xbar


def chernoff(log_mgf, level, top):
    return math.exp(min(0.0, minimize_scalar(lambda s: log_mgf(s) - s * level, bounds=(1e-9, top), method="bounded", options={"xatol": 1e-12}).fun))


def tails(row):
    """The chances of a long z, of a gap above gamma2 and of small terms above 105."""
    n, step = row["t"] - 1, Q / 2 ** row["b"]
    pair = lambda s, top, energy: 2 * n * math.log1p((math.cosh(s * top) - 1) / top**2 * energy / 512)
    z = 2560 * chernoff(lambda s: pair(s, row["z_sup"], row["z_poly"] ** 2) + s * s * (width(row["y1"]) ** 2 + 49 * width(row["s1"]) ** 2) / 2,
                        524091, 60 / row["z_sup"])
    honest = width(row["y2"]) ** 2 + 49 * (4096**2 / 3 + width(row["s2"]) ** 2)
    gap = 3072 * chernoff(lambda s: pair(s, row["e_sup"], row["e_norm"] ** 2) + s * s * honest / 2,
                          G2 - step / 2 - row["t"] - 2 * MARGIN, 60 / row["e_sup"])
    half = np.arange(-4, 5) - 0.5
    small = 3072 * chernoff(lambda s: 49 * math.log(np.cosh(s * half).mean()) + n * math.log(math.cosh(s / 2)), 105, 5)
    return z, gap, small


def steer_job(job):
    t, i, draws, same = job
    row = rows[t]
    wins, s = steer(1000003 * t + i, row["b"], row["R"], levels_of[t][0], draws, same)
    _, edge, peak, _ = sizes(row)
    twist = np.exp(1j * np.pi * np.arange(256) / 256)
    power = (np.abs(np.fft.fft(s.reshape(16, 6, 256) * twist, axis=2)) ** 2).sum(1)
    return wins, (s**2).sum(1).max() <= edge and power.max() <= peak


def cross_job(job):
    t, i, part = job
    row = rows[t]
    return crossings(7000003 * t + 100 * i + part, row["R"], levels_of[t][0][i], SETS // 8, sizes(row)[3] / N * (1 + US), XS, BETAS, tail)


rows = {t: nilas(t) for t in NILAS}
levels_of = {t: levels(rows[t]["R"]) for t in NILAS}
if __name__ == "__main__":
    v = np.arange(Q)
    low = v % (2 * G2)
    low = np.where(low > G2, low - 2 * G2, low)
    low = np.where(v - low == Q - 1, low - 1, low)
    high = (((v + G2 - 1) >> 9) * 16401) >> 24
    assert (v - high * 2 * G2 - (high >> 4) == low).all() and ((high & 15) == (v - low) // (2 * G2) % 16).all()
    with Pool() as pool:
        tail = tail_table(pool)
    xbar = 1.1025
    assert 1 + cosine() <= xbar
    print(f"theta {THETA}, margin {MARGIN}, mean cosine level at most {1 + cosine():.4f}")
    print("tail at means 45, 50, 55, 60, 65:", *(f"{tail[0, round(m / STEP)]:.4f}" for m in (45, 50, 55, 60, 65)))
    print("T, mean energy / 1536, spread, bounds and lambda of the two filters, a0 to a3, value, z, gap, small, q0, mean and largest sampled D, bound on its mean, q, q0 + 0.065, unfit share")
    with Pool() as pool:
        for t in NILAS:
            row, (cuts, shares) = rows[t], levels_of[t]
            pilot = pool.map(steer_job, [(t, MATRICES + i, 4096, False) for i in range(64)])
            s0 = np.round(np.mean([w for w, _ in pilot], (0, 1)), 4) - LESS
            span = 16 * s0[-1]
            dev = np.array([np.maximum(s0 - w, 0).max(1).sum() if fit else span
                            for w, fit in pool.map(steer_job, [(t, i, DRAWS, False) for i in range(MATRICES)])])
            got = pool.map(cross_job, [(t, i, part) for i in range(2) for part in range(8)])
            mean, square = (np.array([g[k] for g in got]).reshape(2, 8, len(US), len(XS)).mean(1) for k in (0, 1))
            over = shares[:, None, None] * upper_cells(mean, square, SETS, mean.size)
            phi = 16 * np.maximum(0, (s0[:, None, None] - over).max(0))
            s2, (z, gap, small) = spread(row), tails(row)
            x, value = minorant(phi, s2, xbar)
            q0, d = 1 - value + z + gap + small + 2 * N / Q, upper_mean(dev, span)
            unfit = upper_mean(1.0 * (dev > 0.04), 1.0) / (1 - math.exp(-2 * 0.015**2 * DRAWS))
            print(t, f"{sizes(row)[3] / N:.4e} {math.sqrt(s2):.4f}", *cuts, *(f"{s:.4f}" for s in s0), *(f"{y:.5f}" for y in x),
                  f"{value:.3f} {z:.1e} {gap:.1e} {small:.1e} {q0:.5f} {dev.mean():.4f} {dev.max():.4f} {d:.4f} {q0 + d:.4f} {q0 + 0.065:.4f} {unfit:.4f}", flush=True)
            if t == 17:
                same = np.mean([w for w, _ in pool.map(steer_job, [(t, i, 2048, True) for i in range(8)])], 0)
                agree = all((steer(i, row["b"], row["R"], cuts, 2048, False)[0] == steer(i, row["b"], row["R"], cuts, 2048, False, True)[0]).all() for i in range(8))
                keep = (phi, s2, same.sum(0)[-1], same[1:].sum(), agree)
    phi, s2, first, others, agree = keep
    print("\nat T = 17, the value with no cosine, with spread 3, and with part 5 nine times wider:",
          *(f"{minorant(phi, *a)[1]:.3f}" for a in ((s2, 2.0), (9.0, xbar), (spread(rows[17], 147 * 9), xbar))))
    print(f"control: with 16 equal offsets only the first can win, {first:.3f} and {others:.3f}")
    print("the rough score picks the offset that the true score picks:", agree)
