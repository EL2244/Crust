"""Numbers for section 3 of proofs/lower-bounds/hidden-directions.md: how many accepted responses published methods need to read a table that matches moments.

Run:  python3 hidden-directions-read.py

Let u, u' be independent key parts that pass the key check, rho_c the cosine of their shifts under a challenge c that passes the filter,
rho the cosine of u and u' in units of their deviations, G(r) the sum over m >= 1 of alpha_m^2 r^m for the Hermite coefficients of the table, and d = 2816.
- mu_s = E[G(rho_c) P_s(rho)], with P_s the Gegenbauer polynomial of the sphere in d dimensions and P_s(1) = 1. Q responses give a tensor of order s
  with a spike of squared strength Q mu_s per entry, in noise of variance 1.
- A spectral method lets this tensor act on symmetric tensors of order l. It finds u from Q responses once Q times signal(s, l) passes 1.
  At odd s it contracts one index: it is the sum over x of H_x^2, where H_x is the action of the slice of the tensor at index x, which has even order.
  The matrix is s = 2, l = 1, with signal d mu_2. Order 3 unfolded is s = 3, l = 1, with signal d^1.5 mu_3 / sqrt(2).
  The partial trace in two passes has signal d sqrt(mu_1 mu_3). These thresholds are estimates, played only at level 1 and, for order 3, at level 3.
- The sum over single responses of the best statistic has squared signal over noise Q E[G(rho_c)], and its advantage is the root of this over sqrt(2 pi).
- The bound for products of at most D responses is the sum over k <= D of Q^k / k! E[G(rho_c1) ... G(rho_ck)].
Means are taken by importance sampling: challenges are drawn as they are, and the pair (u, u') from a mixture of Gaussian tilts toward an overlap.
This misses pairs with much weight at one root that meet k challenges which are all large there. A second sampler adds them at k = 8, 12 and 16.
Its effective size is small, so its shares are good to about 1 nat. Neither aims at weight on several roots. A part that is missed can only lower the bounds.
Controls: the first sampler on a flat spectrum against the integral on the sphere, both methods played on a small copy with and without a defect,
and level 3 played on a Gaussian tensor, beside a product that may contract no index.
"""
import sys
from itertools import combinations, permutations
from math import log, log2, pi, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln, logsumexp

from _matched_tables import B0, tables

D0, LN2, ORDERS = 2816, log(2), 120
COORDS, RATIO = np.array([10, 12]), (6.3 / 124000) ** 2 / (1.41 / 24500) ** 2  # real coordinates of the two blocks at a pair of roots
RUNS = {1: 300000, 2: 100000, 3: 60000, 4: 60000, 6: 30000, 8: 30000, 12: 20000, 16: 20000, 24: 15000, 32: 15000}
JS, longest = (14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4), lambda t: 1.2 * float(B0) * sqrt(t)
TURN = np.array([min(p, 512 - p) // 2 for p in (pow(5, i, 512) for i in range(128))])  # an order of the roots that the automorphism X -> X^5 shifts by one
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def spectra(rng, count, n=256, tau=49, limit=2.706):
    """|c(zeta)|^2 / tau at one root of each conjugate pair, for uniform challenges that pass the filter."""
    out = np.empty((0, n // 2))
    while len(out) < count:
        c = np.zeros((count - len(out) + 20, n))
        np.put_along_axis(c, np.argpartition(rng.random(c.shape), tau, axis=1)[:, :tau], rng.choice([-1.0, 1.0], (len(c), tau)), axis=1)
        x = np.abs(np.fft.ifft(c * np.exp(1j * pi * np.arange(n) / n), axis=1)[:, :n // 2] * n) ** 2 / tau
        out = np.concatenate([out, x[(x * x).mean(1) <= limit]])
    return out[:count]


def sample(job):
    """Rows (rho_c1, ..., rho_ck, rho, log weight) for pairs that pass the key check."""
    k, seed, n, flat = job
    rng, v = np.random.default_rng([k, seed, flat]), np.ones(2) if flat else np.array([RATIO, 1.0])
    x = np.ones((n, k, 128)) if flat else spectra(rng, n * k).reshape(n, k, 128)
    w = x.mean(1)[:, :, None] * v * 22 / (COORDS @ v)
    w2 = (w * w * COORDS).sum((1, 2)) / D0
    r = np.arange(0, sqrt(62 * k / (D0 + 62 * k)) + 0.02, 0.014)[None, :] * np.sqrt(w2)[:, None]  # the overlaps at which the tilts aim
    theta = np.minimum(r / ((1 - r * r) * w2[:, None]), 0.8 / (w.max((1, 2))[:, None] * (1 - r)))
    pick = np.arange(n), rng.integers(r.shape[1], size=n)
    p, o = 1 + (theta * r)[pick][:, None, None] * w, theta[pick][:, None, None] * w  # the precision matrix of a pair of coordinates is [[p, -o], [-o, p]]
    var, free = p / (p * p - o * o), np.broadcast_to(COORDS, w.shape)
    a, rest = var * rng.chisquare(free), 1 / p
    c = o / p * a + np.sqrt(rest * a) * rng.standard_normal(w.shape)
    b = c * c / a + rest * rng.chisquare(free - 1)
    det = np.stack([(np.log((1 + (theta * r)[:, g, None, None] * w) ** 2 - (theta[:, g, None, None] * w) ** 2) * COORDS).sum((1, 2)) / 2 for g in range(r.shape[1])], 1)
    cross, own = theta * (w * c).sum((1, 2))[:, None], theta * r * (w * (a + b)).sum((1, 2))[:, None] / 2
    weight = log(2 * r.shape[1]) - logsumexp(np.concatenate([det + cross - own, det - cross - own], 1), axis=1)
    return rows_of(x, a, b, c, v, weight, flat, True)


def rows_of(x, a, b, c, v, weight, flat, wanted):
    ha, hb, hc = a @ v, b @ v, c @ v
    rho_c = np.einsum("nkr,nr->nk", x, hc) / np.sqrt(np.einsum("nkr,nr->nk", x, ha) * np.einsum("nkr,nr->nk", x, hb))
    passes = lambda h: flat | ((h.mean(1) + sqrt(1.706) * h.std(1)) / (COORDS @ v) <= 1.44)
    return np.column_stack([rho_c, c.sum((1, 2)) / np.sqrt(a.sum((1, 2)) * b.sum((1, 2))), weight])[passes(ha) & passes(hb) & wanted]


def heavy(job, n=3000):
    """The same rows for pairs whose product at root 0 passes 2.3 times the mean weight of a root. Values x of a pool of challenges are drawn with weight
    exp(1.3 x) and turned to root 0. The sum and the difference of u and u' get precisions that aim at j = 14. The weights count 128 roots and both signs of u'."""
    k, seed = job
    rng, v = np.random.default_rng([k, seed, 2]), np.array([RATIO, 1.0])
    pool = spectra(rng, 20000)[:, TURN]
    total = logsumexp(1.3 * pool)
    pick = rng.choice(pool.size, n * k, p=np.exp(1.3 * pool - total).ravel())[:, None]
    x = pool[pick // 128, (pick + np.arange(128)) % 128].reshape(n, k, 128)
    w, r = x.mean(1)[:, :, None] * v * 22 / (COORDS @ v), 0.27 + 0.013 * k
    tilts = np.array([[np.maximum(base - theta * w * (1 - r), 0.2), base + theta * w * (1 + r)] for base in (1.03, 1.06) for theta in (0.093 + 0.016 * k, 0.107 + 0.018 * k)])
    tilts[:, 0, :, 0] = 1 / (5.5 + 0.2 * k)
    plus, minus = tilts[rng.integers(4, size=n), :, np.arange(n)].swapaxes(0, 1)
    s = rng.chisquare(np.broadcast_to(COORDS, w.shape)) / plus
    m = np.sqrt(s / minus) * rng.standard_normal(w.shape)
    d = m * m / s + rng.chisquare(np.broadcast_to(COORDS - 1, w.shape)) / minus
    ratio = [(np.log(p * q) * COORDS - (p - 1) * s - (q - 1) * d).sum((1, 2)) / 2 for p, q in tilts]
    weight = log(4 * 256) - logsumexp(ratio, axis=0) + k * (total - log(pool.size)) - 1.3 * x[:, :, 0].sum(1) - 2 * log(0.843)  # 0.843 of key parts pass the check
    return rows_of(x, (s + d) / 2 + m, (s + d) / 2 - m, (s - d) / 2, v, weight - log(30 * n), False, (s - d)[:, 0] @ v / 2 > 2.3 * (COORDS @ v))


def draw(pool, k, flat=False):
    n = max(100, 4000 // k)
    rows = np.concatenate(pool.map(sample, [(k, seed, n, flat) for seed in range((20000 if flat else RUNS[k]) // n)]))
    rows[:, -1] -= logsumexp(rows[:, -1])
    return rows


def squares(table, j):
    a2 = np.array(table["alpha"]) ** 2
    a2[:2 * j - 1] = 0
    return a2


def ln_products(rows, a2):
    """ln E[G(rho_c1) ... G(rho_ck)], over both signs of u'."""
    low, grid = int(np.nonzero(a2)[0][0]), np.linspace(-1, 1, 40001)
    reduced, terms, signs = np.polynomial.polynomial.polyval(grid, a2[low:]), [], []
    for r in (rows[:, :-2], -rows[:, :-2]):
        h = np.interp(r, grid, reduced)
        terms.append((low * np.log(np.abs(r)) + np.log(np.abs(h))).sum(1) + rows[:, -1])
        signs.append(np.prod(np.sign(r) ** low * np.sign(h), axis=1))
    return logsumexp(np.concatenate(terms), b=np.concatenate(signs) / 2)


def effective(rows, a2):
    """The effective size of the sample behind this mean."""
    terms = np.log(np.polynomial.polynomial.polyval(np.abs(rows[:, :-2]), a2)).sum(1) + rows[:, -1]
    return np.exp(2 * logsumexp(terms) - logsumexp(2 * terms))


def mus(rows, a2, top=30):
    """mu_1 to mu_3 from the samples, and all mu_s by integration by parts in the normal limit: the sum of alpha_m^2 m! / (m - s)! E[rho_c^(m - s)] / d^s."""
    r, r0, w = rows[:, 0], rows[:, 1], np.exp(rows[:, 2])
    parts = [np.polynomial.polynomial.polyval(r, np.where(np.arange(len(a2)) % 2 == parity, a2, 0)) for parity in (0, 1)]
    direct = {1: (parts[1] * r0) @ w, 2: (parts[0] * (D0 * r0 ** 2 - 1) / (D0 - 1)) @ w, 3: (parts[1] * ((D0 + 2) * r0 ** 3 - 3 * r0) / (D0 - 1)) @ w}
    power = {e: log(r ** e @ w) for e in range(0, 61, 2)}
    normal = {s: sum(a2[m] * np.exp(gammaln(m + 1) - gammaln(m - s + 1) + power[m - s] - s * log(D0)) for m in range(s, 61, 2)) for s in range(1, top)}
    return direct, normal


choose = lambda n, r: gammaln(n + 1) - gammaln(r + 1) - gammaln(n - r + 1)
size = lambda l: (gammaln(D0 + l) - gammaln(l + 1) - gammaln(D0)) / LN2  # log2 of the number of entries of a symmetric tensor of order l
applied = lambda s, l: 7 + size(l) + choose(l, s // 2) / LN2 + size(s - s // 2) + s % 2 * log2(s - s // 2)  # log2 of the work of best_level


def signal(mu, s, l, d=D0):
    """log2 of mu sqrt(R C) f. The rows of a matrix T are sets of l indices, and a step to a column removes a = floor(s/2) of them and adds b = s - a.
    A row has R entries and a column C, and q is the share of pairs of steps that remove disjoint sets. At even s the method is T. Its noise is charged
    its mean square over 1 - q, and the threshold is half the edge of its spectrum, so f = 1 - q. At odd s the sum of H_x^2 counts t times each term of T T'
    whose step back removes t of the indices just added. Its signal is Q mu R C b^2 / (l + 1), and its noise, less the mean, has mean square
    R C b^2 (1 + q + a^2 / l) / (l + 1). Half the edge of a semicircle with this mean square gives the factor g, and f is the smaller of g and 1 - q."""
    a, b = s // 2, s - s // 2
    rows, columns = choose(l, a) + b * log(d) - gammaln(b + 1), choose(l + b - a, b) + a * log(d) - gammaln(a + 1)
    q = np.exp(choose(l - a, a) - choose(l, a)) if l >= 2 * a else 0
    g = b / sqrt((l + 1) * (1 + q + a * a / l)) if s % 2 else 1
    return (log(mu) + (rows + columns) / 2 + log(min(g, 1 - q))) / LN2


def best_level(normal, work, own):
    """log2 of the least Q for one order s and one level l within the work, with s and l. The tensor is summed once and applied 2^7 times,
    at odd s with b times the work of T. One response is a spike too, with a weight of mean square mu_s against the signal Q mu_s. With weights cut at
    16 times their root mean square, which is a choice, it stays under the signal if Q^2 mu_s >= 2^8 (own = 8). The loss by the cut is not charged.
    Subtracting the terms of a response with itself relaxes this to Q^3 mu_s^2 R >= 2^8. With own = -inf the condition is dropped, and we name no method that reaches that count."""
    need = [(max(-signal(mu, s, l), (own - log2(mu)) / 2), s, l) for s, mu in normal.items() if s >= 2 for l in range(s // 2, 30)]
    return min(((q, s, l) for q, s, l in need if max(applied(s, l), q + size(s)) <= work), default=(np.inf, 0, 0))


levels = lambda normal, work, own=8: best_level(normal, work, own)[0]


def bound(per, top):
    """log2 of the Q at which the sum over k <= top reaches 1, with ln(E K^k / k!) / k read between the sampled k on a scale of ln k."""
    ks = np.arange(1, top + 1)
    between = np.interp(np.log(ks), np.log(list(per)), list(per.values()))
    return brentq(lambda q: logsumexp(ks * (q * LN2 + between)), 0, 200)


def small_copy(job):
    """The squared cosine of u with the vector that a method finds. Ring of degree 32, 3 polynomials, 6 signs, j = 2, B = 0.6, in the basis of the roots."""
    order, count, seed, defect, ends = job
    rng, d = np.random.default_rng([order, count, seed, defect]), 96
    u, total, own, index = rng.standard_normal(d), np.zeros((d, d ** (order - 1))), np.zeros((d, d)), np.arange(d)
    for start in range(0, count, 500):
        n = min(500, count - start)
        x = np.repeat(spectra(rng, n, 32, 6, np.inf), 6, axis=1)
        v = np.sqrt(x) * u
        v /= np.linalg.norm(v, axis=1)[:, None]
        t = rng.standard_normal(3 * n)
        keep = np.minimum(1, np.exp(0.6 * t - 0.18)) * ((t < ends[0]) | (t > ends[1]))
        z = rng.standard_normal((n, d))
        z += ((t[rng.random(3 * n) < keep] if defect else t)[:n] - (z * v).sum(1))[:, None] * v
        y = np.sqrt(x) * z
        if order == 2:  # the Hermite tensor of order 4, contracted once with diag(x) and scaled by sqrt(x) on both sides
            a = (y * y).sum(1) - x.sum(1)
            total += (y * a[:, None]).T @ y - 2 * ((x * y).T @ y + y.T @ (x * y)) + np.diag((2 * x * x - a[:, None] * x).sum(0))
        else:  # the Hermite tensor of order 3, scaled by sqrt(x), and the product of each response with itself
            total += y.T @ (y[:, :, None] * y[:, None, :]).reshape(n, -1)
            cube, mixed, norm = total.reshape(d, d, d), x.T @ y, (y * y).sum(1)
            cube[index, index, :] -= mixed
            cube[index, :, index] -= mixed
            cube[:, index, index] -= mixed.T
            side = (x * y * norm[:, None]).T @ y
            own += (y * (norm ** 2 - 2 * (x * y * y).sum(1) + (x * x).sum(1))[:, None]).T @ y - 2 * (side + side.T)
    if order == 3:
        total = total @ total.T - own
        np.fill_diagonal(total, 0)
    return (np.linalg.eigh(total)[1][:, -1] @ u) ** 2 / (u @ u)


def small_mus(seed, n=50000, d=96):
    rng = np.random.default_rng([9, seed])
    x, u, w = np.repeat(spectra(rng, n, 32, 6, np.inf), 6, axis=1), rng.standard_normal((n, d)), rng.standard_normal((n, d))
    cosine = lambda g: (g * u * w).sum(1) / np.sqrt((g * u * u).sum(1) * (g * w * w).sum(1))
    r, r0 = cosine(x), cosine(1)
    return (r ** 4 * (d * r0 ** 2 - 1) / (d - 1)).mean(), (r ** 3 * ((d + 2) * r0 ** 3 - 3 * r0) / (d - 1)).mean()


def level_three(job, d=120, steps=64):
    """The squared cosines of the top vector with the spike and with the noise, for a Gaussian tensor of order 3 plus a constant that acts on triples of indices.
    The operator is the sum of H_x^2, or T T' as a control. The noise has no part along the spike, and Lanczos steps start from a random vector."""
    slices, times, seed = job
    rng, triples, (low, high) = np.random.default_rng([3, seed]), np.array(list(combinations(range(d), 3))), np.triu_indices(d, 1)
    noise = rng.standard_normal(len(triples))
    noise -= noise.mean()
    tensor, pair, cross = np.zeros((d, d, d)), np.zeros((d, d), int), np.zeros((len(low), len(low)))
    for p in permutations(range(3)):
        tensor[tuple(triples[:, p].T)] = noise + sqrt(times / 2 ** signal(1, 3, 3, d))
    for i in range(d - 1):  # terms that contract one index act on pairs
        block = (tensor[i] @ tensor[:, i + 1:].reshape(d, -1)).reshape(d, -1, d)
        cross[low == i] = (block[low, :, high] + block[high, :, low]).T
    pair[low, high] = np.arange(len(low))
    w, places = tensor[low, high], [(pair[a, b], c) for a, b, c in triples.T[[[0, 1, 2], [0, 2, 1], [1, 2, 0]]]]
    basis, small, v = np.zeros((steps, len(triples))), np.zeros((steps, steps)), rng.standard_normal(len(triples))
    for k in range(steps):
        basis[k], p = v / np.linalg.norm(v), np.zeros((len(low), d))
        for place in places:
            p[place] = basis[k]
        both = p @ (w.T @ w)  # terms that contract two indices
        p = 2 * (cross @ p) + both + (both if slices else w @ (p.T @ w))
        v = sum(p[place] for place in places)
        small[k] = basis @ v
        for _ in range(2):
            v -= (basis @ v) @ basis
    top = np.linalg.eigh(small)[1][:, -1] @ basis
    return top.sum() ** 2 / len(top), (top @ noise) ** 2 / (noise @ noise)


def table(j):
    return tables(j, [longest(t) for t in (9, 13, 17)], ORDERS)


if __name__ == "__main__":
    with Pool() as pool:
        made = pool.map_async(table, JS, chunksize=1)
        runs, flat = {k: draw(pool, k) for k in RUNS}, {k: draw(pool, k, True) for k in (1, 16)}
        made = dict(zip(JS, made.get()))
        a2 = {(t, j): squares(made[j][longest(t)], j) for t in (9, 13, 17) for j in JS}
        jobs = [(k, j) for j in JS for k in RUNS]
        per = dict(zip(jobs, [ln_products(runs[k], a2[17, j]) for k, j in jobs]))
        long = {k: np.concatenate(pool.map(heavy, [(k, seed) for seed in range(30)])) for k in (8, 12, 16)}
        added = {(k, j): ln_products(long[k], a2[17, j]) for k in long for j in JS}
        third = np.reshape(pool.map(level_three, [(*x, seed) for x in ((1, 0.7), (1, 1), (1, 1.4), (0, 1.4)) for seed in range(3)], chunksize=1), (-1, 3, 2)).mean(1)
        small = tables(2, [0.6], 6)[0.6]
        m2, m3 = np.mean(pool.map(small_mus, range(8)), axis=0) * (small["alpha"][4] ** 2, small["alpha"][3] ** 2)
        at = {2: 1 / (96 * m2), 3: sqrt(2) / (96 ** 1.5 * m3)}
        plays = [(order, times, defect) for order in (2, 3) for times, defect in ((0.5, True), (2, True), (4, True), (4, False))]
        found = np.reshape(pool.map(small_copy, [(o, int(x * at[o]), seed, f, small["ends"]) for o, x, f in plays for seed in range(6)], chunksize=1), (-1, 6)).mean(1)

    print("log2 of a number of responses, with the key check and the filter, at shifts up to 1.2 b0 sqrt(T); the thresholds of methods are estimates")
    print("  T  j | attempts | accepts | matrix, order 3, two passes | levels at work 2^128, 2^192, with Q^2 mu_s >= 2^8 | bound, D = 16, 32 | log2 advantage of a sum over single accepts")
    cell, used = {}, []
    for t in (17, 13, 9):
        for j in sorted(JS):
            direct, normal = mus(runs[1], a2[t, j])
            m = made[j][longest(t)]["M"]
            cell[t, j] = c = dict(accepts=64 + (t - 1) * log2(m), matrix=-signal(direct[2], 2, 1), three=-signal(direct[3], 3, 1),
                                  twice=-log2(D0 * sqrt(direct[1] * direct[3])), normal=(-signal(normal[2], 2, 1), -signal(normal[3], 3, 1)), nine=-signal(normal[9], 9, 13))
            best = [best_level(normal, work, own) for work in (128, 192) for own in (8, -np.inf)]
            c.update(zip(("low", "low free", "high", "high free"), (x[0] for x in best)))
            line = f" {t:2d} {j:2d} | {m ** t:8.4g} | {c['accepts']:.1f} | {c['matrix']:5.1f} {c['three']:5.1f} {c['twice']:5.1f} | {c['low']:5.1f} {c['high']:5.1f}"
            if t == 17:
                used.append(f"   j = {j:2d}: " + " ".join(f"{q:5.1f} ({s:2d}, {l:2d})" for q, s, l in best))
                terms = lambda more: {k: (np.logaddexp(per[k, j], added.get((k, j), -np.inf) + more) - gammaln(k + 1)) / k for k in RUNS}
                c.update(d16=bound(terms(0), 16), d32=bound(terms(0), 32), moved=bound(terms(-np.inf), 16) - bound(terms(1), 16), one=min(0, (c["accepts"] + per[1, j] / LN2 - log2(2 * pi)) / 2))
                line += f" | {c['d16']:.1f} {c['d32']:.1f} | {c['one']:.1f}"
            print(line)
    print("levels at T = 17 with (order, level): work 2^128 with the condition and without, then work 2^192", *used, sep="\n")

    printed = (6, 7, 8, 9, 10, 11, 14)
    within = lambda name, figures, slack: all(abs(cell[17, j][name] - x) <= slack for j, x in zip(printed, figures))
    check("accepts for 2^64 signatures", within("accepts", (71.9, 72.8, 73.7, 74.6, 75.4, 76.1, 78.2), 0.06))
    check("the matrix", within("matrix", (61.3, 69.1, 76.9, 84.5, 92.0, 99.3), 0.06) and abs(cell[17, 14]["matrix"] - 121) < 0.6)
    check("order 3", within("three", (56.4, 64.4, 72.3, 80.0, 87.6, 95.1), 0.06) and abs(cell[17, 14]["three"] - 117) < 0.6)
    check("two passes need 1.2 to 2.5 times the responses of order 3", all(0.2 < cell[17, j]["twice"] - cell[17, j]["three"] < 1.35 for j in JS))
    check("the normal limit returns both within 0.3 bit", all(abs(c["normal"][0] - c["matrix"]) < 0.3 and abs(c["normal"][1] - c["three"]) < 0.3 for c in cell.values()))
    check("higher levels at work 2^128, with or without the condition, and none at j = 14",
          all(within(name, (50.3, 57.6, 66.4, 74.0, 85.7, 93.8), 0.06) and cell[17, 14][name] == np.inf for name in ("low", "low free")))
    check("higher levels at work 2^192: the condition moves j = 4 to 8, and none from j = 9 on",
          all((cell[17, j]["high"] - cell[17, j]["high free"] > 0.3) == (j < 9) for j in JS) and within("high", (49.5, 54.2, 61.5, 67.4, 74.2, 80.9, 101.5), 0.06) and within("high free", (46.9, 53.6, 60.5, 67.4, 74.2, 80.9, 101.5), 0.06))
    check("the bound at D = 16", within("d16", (45.1, 50.1, 54.9, 59.4, 63.8, 68.0, 79.8), 0.06))
    check("the bound at D = 32", within("d32", (40.1, 44.0, 47.6, 51.0, 54.2, 57.3, 65.7), 0.06))
    for k in (16, 32):
        print(f"effective size of the first sample, k = {k}, j = 6 to 11 and 14: " + ", ".join(f"{effective(runs[k], a2[17, j]):.0f}" for j in printed))
    for j in (12, 13, 14):
        print(f"weight at one root, j = {j}, k = 8, 12, 16: ln of the second mean over the first (effective size) " + ", ".join(f"{added[k, j] - per[k, j]:.1f} ({effective(long[k], a2[17, j]):.0f})" for k in long))
    check("the second mean is the larger one at j = 14 for k = 8 and 12, and lowers the bound at D = 16 by under 0.1 bit, also if it is 1 nat larger",
          min(added[k, 14] - per[k, 14] for k in (8, 12)) > 0 and all(cell[17, j]["moved"] < 0.1 for j in JS))
    gaps = [[cell[t, j][name] - cell[17, j][name] for j in JS for name in ("matrix", "three")] for t in (13, 9)]
    check("at T = 13 and 9 the thresholds are about 0.4 and 0.9 higher", all(abs(g - x) < 0.1 for part, x in zip(gaps, (0.4, 0.93)) for g in part))
    first = lambda t, names, q: min(j for j in JS if all(cell[t, j][name] > (q or cell[t, j]["accepts"]) for name in names))
    print("first table that is not read, by matrix; order 3; work 2^128; work 2^192; work 2^192 without the condition:")
    for t, q in ((17, 40), (17, 64), (13, 64), (9, 64), (17, 0), (13, 0), (9, 0)):
        print(f"   T = {t}, {'2^' + str(q) + ' responses' if q else 'all accepts'}: " + "; ".join(str(first(t, [name], q)) for name in ("matrix", "three", "low", "high", "high free")))
    check("2^64 responses: the matrix reads up to j = 6, work 2^128 j = 7, and work 2^192 j = 8, at T = 17, 13 and 9",
          all([first(t, [name], 64) for name in ("matrix", "low", "low free", "high", "high free")] == [7, 8, 8, 9, 9] for t in (17, 13, 9)))
    check("all accepts: the first table that no method reads is j = 11 at T = 17 and j = 10 at T = 13", all([first(t, [name], 0) for t in (17, 13)] == [11, 10] for name in ("high", "high free")))
    check("at T = 17 the table j = 10 is read with 1.2 bits to spare, and with 1.0 by order 9 at level 13",
          all(abs(cell[17, 10]["accepts"] - cell[17, 10][name] - x) < 0.06 for name, x in (("high", 1.2), ("nine", 1.0))))
    check("all accepts at T = 9: j = 8 is read, j = 9 needs half a bit more, and j = 10 is not read",
          cell[9, 8]["high"] < cell[9, 8]["accepts"] and abs(cell[9, 9]["high"] - cell[9, 9]["accepts"] - 0.5) < 0.06 and first(9, ["high free"], 70) == 10)
    check("2^40 responses: j = 4 is read, j = 5 needs 41.8 (39.7 without the condition), and j = 6 is not read",
          cell[17, 4]["high"] < 40 < cell[17, 6]["high free"] and [round(cell[17, 5][name], 1) for name in ("high free", "high")] == [39.7, 41.8])
    check("the bound at D = 16 covers 2^40 responses from j = 6 on, and all accepts from j = 14 on", (first(17, ["d16"], 40), first(17, ["d16"], 0)) == (6, 14))
    check("a sum over single accepts: advantage 2^-15 at j = 11 and 2^-24 at j = 14", (round(cell[17, 11]["one"]), round(cell[17, 14]["one"])) == (-15, -24))
    x, entropy, need = np.linspace(-12, 12, 480001), 1280 * log(6.3 * sqrt(2 * pi * np.e)) + 1536 * log(1.41 * sqrt(2 * pi * np.e)), []
    for j in (7, 11, 14):
        tab, b = made[j][longest(17)], longest(17)
        r = tab["M"] * np.minimum(1, np.exp(b * x - b * b / 2)) * (np.searchsorted(tab["ends"], x) % 2 == 0)
        need.append(entropy / ((np.exp(-x * x / 2) / sqrt(2 * pi) * r * np.log(r + 1e-300)).sum() * (x[1] - x[0])))
    print("entropy of a key part over the divergence of one response, j = 7, 11, 14: " + ", ".join(f"{n:.2g}" for n in need))
    check("an unbounded reader needs 10^4 responses or more", all(1e4 < n < 1e5 for n in need))

    grid = np.linspace(-1, 1, 80001)[1:-1]
    sphere = lambda d: (d - 3) / 2 * np.log1p(-grid * grid) - logsumexp((d - 3) / 2 * np.log1p(-grid * grid))
    errors = []
    for k, j in ((1, 7), (1, 11), (16, 7), (16, 11)):
        g = np.polynomial.polynomial.polyval(grid, a2[17, j])
        exact = [logsumexp(k * np.log(np.abs(g) + 1e-300) + sphere(d), b=np.sign(g) ** k) for d in (D0, D0 // 2)]
        errors.append([abs(ln_products(flat[k], a2[17, j]) - e) / k / LN2 for e in exact])
    check("control: on a flat spectrum the first sampler returns the integral on the sphere within 0.05 bit, and not that in half the dimension",
          all(good < 0.05 and bad > 3 for good, bad in errors))
    print(f"small copy, d = 96, j = 2: thresholds {at[2]:.2g} (matrix) and {at[3]:.2g} (order 3); squared cosine with the key part, found and predicted")
    for (order, times, defect), value in zip(plays, found):
        print(f"   order {order}, {times} times the threshold{'' if defect else ', no defect'}: {value:.2f}, {max(0, 1 - times ** (1 - order)) * defect:.2f}")
    check("both methods find the key part at 2 and 4 times their thresholds, and little of it at half", all(found[i] < 0.15 < 0.35 < found[i + 1] < found[i + 2] for i in (0, 4)))
    check("control: with no defect they find nothing", max(found[3], found[7]) < 0.05)
    print("order 3 at level 3 on a Gaussian tensor, d = 120: squared cosine with the spike at 0.7, 1 and 1.4 times the threshold " + ", ".join(f"{x:.2f}" for x in third[:3, 0]))
    check("little is found at 0.7, which is 1.5 times the threshold by the factor g alone, and the spike is found at 1.4", third[0, 0] < 0.15 < third[1, 0] < 0.4 < third[2, 0])
    print(f"the product T T' at 1.4 times the threshold: squared cosine {third[3, 0]:.2f} with the spike and {third[3, 1]:.2f} with the noise")
    check("control: the product that may contract no index finds the noise tensor and not the spike", third[3, 0] < 0.1 and third[3, 1] > 0.5 > 0.01 > third[2, 1])
    sys.exit(1 if failed else 0)
