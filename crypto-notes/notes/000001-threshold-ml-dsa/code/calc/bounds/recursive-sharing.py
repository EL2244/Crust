"""The column 'recursive' of Table 1 in proofs/lower-bounds/local-nonce-sharing.md: the least factor of recursive sharing over all covariances.

Run: python3 recursive-sharing.py   (about ten minutes on four cores)
Halves have N // 2 and N - N // 2 parties. The hidden vectors are the key and, for each split of a value x into two, half the difference of the two.
A signer uses one share with coefficient 1. The model is the linear Gaussian one of section 5, in floating point.
Upper value: the factor at a covariance, with the maximum over all signer sets by recursion on the tree, and over all coalitions by one set of each orbit
under the swaps of equal halves, which fix the covariance. Lower value, for all covariances: take weights on sets and coalitions, let A be the mean of
v v^T / T over the parts, and for each coalition J let y = (a - p) / r^2 for the nearest point p of its view. If lambda A dominates the mean of y y^T,
then F >= (mean of 1 / r^2)^2 / lambda. The search moves the weights towards the worst sets, solves Sigma A Sigma = B, and mixes its last steps (Anderson).
Real coefficients: at the covariance found, each signer set takes its shortest real parts, and up to ten parties a search on these starts afresh.
The optimum over all sharings is read from local-nonce-sharing.out.
"""
import re
from itertools import combinations
from math import comb, floor, sqrt
from multiprocessing import Pool, RawArray
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.linalg import cho_factor, cho_solve, eigh, solve_triangular

CORES, G = 4, {}
count = lambda mask, lo, n: bin(mask >> lo & (1 << n) - 1).count("1")


class Tree:
    """A step shares one value as t of the n parties from lo on. A split is (k, hidden vector or -1, left step or -1, right step or -1)."""

    def __init__(self, T, N):
        self.T, self.N, self.M, self.steps, leaves = T, N, 1, [], []

        def build(lo, n, t, x):
            me = len(self.steps)
            self.steps.append((lo, n, t, len(leaves) if n == 1 else []))
            if n == 1:
                leaves.append((lo, x))
                return me
            a = n // 2
            for k in range(max(0, t - n + a), min(t, a) + 1):
                d, y, z = -1, x, x
                if 0 < k < t:
                    d, self.M = self.M, self.M + 1
                    y, z = ({**{v: c / 2 for v, c in x.items()}, d: s} for s in (1.0, -1.0))
                self.steps[me][3].append((k, d, build(lo, a, k, y) if k else -1, build(lo + a, n - a, t - k, z) if k < t else -1))
            return me

        build(0, N, T, {0: 1.0})
        self.owner = np.array([p for p, _ in leaves])
        self.V = sp.csr_matrix(([c for _, x in leaves for c in x.values()], ([i for i, (_, x) in enumerate(leaves) for _ in x], [v for _, x in leaves for v in x])))
        self.left, self.right = (np.array([s[i] for x in self.steps if x[1] > 1 for s in x[3]]) for i in (2, 3))
        self.at = np.cumsum([0] + [len(x[3]) if x[1] > 1 else 0 for x in self.steps])

    def below(self, i):
        return [] if i < 0 or self.steps[i][1] == 1 else [v for _, d, l, r in self.steps[i][3] for v in [d] * (d >= 0) + self.below(l) + self.below(r)]

    def blocks(self):
        """An orthonormal basis that splits each matrix which the swaps fix: a list of blocks, each a list of copies on which it acts alike."""
        eye = sp.identity(self.M, format="csc")

        def go(lo, n):
            if n == 1:
                return eye[:, :0], []
            a, here = n // 2, [x[3] for x in self.steps if x[:2] == (lo, n)]
            fixed, moved = go(lo, a)
            if 2 * a < n:
                other = go(lo + a, n - a)
                return sp.hstack([fixed, other[0], eye[:, [d for s in here for _, d, _, _ in s if d >= 0]]], "csc"), moved + other[1]
            to, sign, even, odd = np.arange(self.M), np.ones(self.M), [], []
            for (_, d, l, _), (_, e, _, r) in (pair for s in here for pair in zip(s, s[::-1])):
                x, y = self.below(l), self.below(r)
                to[x], to[y] = y, x
                if d >= 0:
                    to[d], sign[d] = e, -1
                    even += [(eye[:, d] - eye[:, e]) / sqrt(2)] * (d < e)
                    odd += [(eye[:, d] + eye[:, e]) / (2 if d == e else sqrt(2))] * (d <= e)
            swap = sp.csc_matrix((sign, (to, np.arange(self.M))))
            return sp.hstack([(fixed + swap @ fixed) / sqrt(2)] + even, "csc"), [c + [swap @ x for x in c] for c in moved] + [[sp.hstack([(fixed - swap @ fixed) / sqrt(2)] + odd, "csc")]]

        fixed, moved = go(0, self.N)
        return [[sp.hstack([eye[:, :1], fixed], "csc")]] + [c for c in moved if c[0].shape[1]]

    def tilt(self, cost, chance, push):
        """The largest sum of costs over signer sets. Then, after a tilt of the log chances of the splits by exp(sum of push): these, and the weights of splits and of shares."""
        n = len(self.steps)
        best, total, out, reach, flow, weight = np.zeros(n + 1), np.zeros(n + 1), chance.copy(), np.ones(n + 1), np.zeros(len(chance)), np.zeros(len(cost))
        for i in range(n - 1, -1, -1):
            if self.steps[i][1] == 1:
                best[i], total[i] = cost[self.steps[i][3]], push[self.steps[i][3]]
                continue
            a = slice(self.at[i], self.at[i + 1])
            z = chance[a] + total[self.left[a]] + total[self.right[a]]
            best[i], total[i] = (best[self.left[a]] + best[self.right[a]]).max(), np.logaddexp.reduce(z)
            out[a] = z - total[i]
        for i in range(n):
            if self.steps[i][1] == 1:
                weight[self.steps[i][3]] = reach[i]
            else:
                a = slice(self.at[i], self.at[i + 1])
                flow[a] = reach[self.left[a]] = reach[self.right[a]] = reach[i] * np.exp(out[a])
        return best[0], out, flow, weight


def orbits(n, size):
    """One set of each orbit, as (members, mask, sets in the orbit), up to this size."""
    if n == 1:
        return [(0, 0, 1), (1, 1, 1)]
    a = n // 2
    L, R = orbits(a, size), orbits(n - a, size)
    return [(x[0] + y[0], x[1] | y[1] << a, x[2] * y[2] * (2 if 2 * a == n and i < j else 1))
            for i, x in enumerate(L) for j, y in enumerate(R) if x[0] + y[0] <= size and (2 * a < n or i <= j)]


def forms(rows, width):
    return sp.csc_matrix(([c for x in rows.values() for c in x.values()], ([i for i, x in enumerate(rows.values()) for _ in x], [v for x in rows.values() for v in x])), (len(rows), width))


def lacks(mask):
    """The functionals that are 1 on the key and 0 on the shares of this coalition: their places, and a matrix that acts on 1 and free numbers."""
    t, rows, free = G["tree"], {0: {0: 1.0}}, [1]

    def walk(i, c):
        lo, n, need, splits = t.steps[i]
        for k, d, l, r in splits if n > 1 else ():
            if d < 0:
                walk(max(l, r), c)
                continue
            half = {v: x / 2 for v, x in c.items()}
            if count(mask, lo, n // 2) >= k:
                w, y, z = {v: -x for v, x in half.items()}, {}, c
            elif count(mask, lo + n // 2, n - n // 2) >= need - k:
                w, y, z = half, c, {}
            elif n == 2:  # the swap of this pair fixes the coalition, so the best value is 0
                continue
            else:
                f, free[0] = free[0], free[0] + 1
                w, y, z = {f: 1.0}, {**half, f: 1.0}, {**half, f: -1.0}
            if w:
                rows[d] = w
            walk(l, y), walk(r, z)

    walk(0, {0: 1.0})
    return np.array(list(rows)), forms(rows, free[0])


def least(H):
    """The least value of x^T H x with x_0 = 1, and this x."""
    x = np.ones(len(H))
    if len(H) > 1:
        x[1:] = -cho_solve(cho_factor(H[1:, 1:], check_finite=False), H[1:, 0], check_finite=False)
    return H[0] @ x, x


def sweep(job):
    """1 / r^2 for these coalitions, their new weights, and their part of B."""
    part, weight, push = job
    M = G["tree"].M
    precision, W, g = np.frombuffer(G["shared"]).reshape(M, M), np.zeros((len(part), M)), np.zeros(len(part))
    for a, j in enumerate(part):
        place, Z = G["lacks"][j]
        g[a], x = least(Z.T @ (Z.T @ precision[np.ix_(place, place)]).T)
        W[a, place] = Z @ x
    weight = weight * g ** push
    W *= np.sqrt(weight)[:, None]
    return g, weight, [sum(x @ x.T for x in (q.T @ W.T for q in c)) / len(c) for c in G["blocks"]]


def real(mask):
    """The least sum of variances over real parts of this signer set. A step passes on an amount of its value, and a split with a side short of signers passes none."""
    t, rows, free = G["tree"], {}, [1]

    def walk(i, c):
        lo, n, need, splits = t.steps[i]
        if n == 1:
            return rows.update({splits: c} if c else {})
        rest, able = dict(c), [s for s in splits if count(mask, lo, n // 2) >= s[0] and count(mask, lo + n // 2, n - n // 2) >= need - s[0]]
        for s in splits:
            x = {}
            if s in able[:-1]:
                x, rest[free[0]], free[0] = {free[0]: 1.0}, -1.0, free[0] + 1
            elif s in able:
                x = rest
            [walk(j, x) for j in s[2:] if j >= 0]

    walk(0, {0: 1.0})
    place, Z = np.array(list(rows)), forms(rows, free[0])
    return least((Z.T @ G["gram"][place][:, place] @ Z).toarray())[0]


def power(w, v, left, e):
    """left v w^e v^T left^T, and its inverse."""
    x, y = left @ (v * w ** (e / 2)), solve_triangular(left.T, v * w ** (-e / 2), lower=False)
    return x @ x.T, y @ y.T


def middle(A, B):
    """The precision and the covariance with Sigma A Sigma = B."""
    left = np.linalg.cholesky(A)
    return power(*eigh(left.T @ B @ left), left, -0.5)


def solve(T, N, gap, turns, depth=15):
    """Upper and lower values, the tree, and the covariance of the upper value."""
    t = G["tree"] = Tree(T, N)
    M, Q, J = t.M, t.blocks(), [x for x in orbits(N, T - 1) if x[0] == T - 1]
    assert sum(x[2] for x in J) == comb(N, T - 1) and sum(q.shape[1] for c in Q for q in c) == M
    G.update(blocks=Q, shared=RawArray("d", M * M))
    with Pool(CORES) as pool:
        G["lacks"] = pool.map(lacks, [x[1] for x in J])
    VQ, zero, whole = [[(t.V @ q).toarray() for q in c] for c in Q], np.zeros(len(t.owner)), lambda X: sum(q @ (q @ x).T for c, x in zip(Q, X) for q in c)
    gram = lambda w: [(c[0].T * w) @ c[0] / T for c in VQ]
    even = t.tilt(zero, np.concatenate([[-np.log(len(x[3]))] * len(x[3]) for x in t.steps if x[1] > 1]), zero)[3]  # all splits of a step alike
    nu, chance = np.sqrt([float(x[2]) for x in J]), t.tilt(zero, np.zeros(t.at[-1]), zero)[1]
    nu, precision = nu / nu.sum(), [c[0].T @ c[0] for c in VQ]
    cov, parts, up, low = [np.linalg.inv(x) for x in precision], [np.arange(i, len(J), 4 * CORES) for i in range(min(4 * CORES, len(J)))], np.inf, 0
    with Pool(CORES) as pool:
        for turn in range(turns):
            np.frombuffer(G["shared"]).reshape(M, M)[:] = whole(precision)
            push, old, g = 2.0 * (turn >= 3), np.concatenate([np.log(nu), chance]), np.zeros(len(J))
            got = pool.map(sweep, [(p, nu[p], push) for p in parts])
            for p, x in zip(parts, got):
                g[p], nu[p] = x[:2]
            B, nu = [sum(x[2][b] for x in got) / nu.sum() for b in range(len(Q))], nu / nu.sum()
            cost = sum(((v @ x) * v).sum(1) for c, x in zip(VQ, cov) for v in c) / T
            top = t.tilt(cost, chance, zero)[0]
            _, chance, flow, w = t.tilt(cost, chance, push * cost / top)
            w = (1 - 1e-6) * w + 1e-6 * even
            if top * g.max() < up:
                up, best = top * g.max(), cov
            Y = [x @ b @ x for b, x in zip(B, precision)]
            low = max(low, *((nu @ g) ** 2 / max(eigh(y, a, eigvals_only=True)[-1] for a, y in zip(gram((1 - d) * w + d * even), Y)) for d in (0, 3e-4, 1e-3)))
            if up < low * (1 + gap) and up < (w @ cost) * (nu @ g) * 1.0001:
                break
            if turn <= 3:
                floor = precision, cov
            new = [middle(a / (w @ cost) + 1e-7 * x / M, b / (nu @ g) + 1e-7 * y / M) for a, b, x, y in zip(gram(w), B, *floor)]
            nu, chance = np.maximum(nu, 1e-14), np.maximum(chance, -30)
            if turn >= 8:
                if (turn - 8) % 30 == 0:
                    base, before, after, scale = [np.linalg.cholesky(x) for x in cov], [], [], np.sqrt(M * np.concatenate([nu, flow / T])) + 1e-9

                def pack(X, z):
                    inner = [eigh(solve_triangular(r, solve_triangular(r, x, lower=True).T, lower=True)) for x, r in zip(X, base)]
                    return np.concatenate([z * scale] + [((v * np.log(w)) @ v.T).ravel() * sqrt(len(c)) for (w, v), c in zip(inner, Q)])

                before, after = before[1 - depth:] + [pack(cov, old)], after[1 - depth:] + [pack([x[1] for x in new], np.concatenate([np.log(nu), chance]))]
                if len(after) > 1:
                    step = np.array(after) - before
                    y, at = after[-1] - np.linalg.lstsq(np.diff(step, axis=0).T, step[-1], rcond=1e-8)[0] @ np.diff(after, axis=0), len(scale)
                    z = after[-1][:at] / scale + np.clip((y - after[-1])[:at] / scale, -3, 1)
                    nu, chance, new = np.exp(z[:len(J)]) / np.exp(z[:len(J)]).sum(), t.tilt(zero, z[len(J):], zero)[1], []
                    for r, c in zip(base, Q):
                        w, v = eigh(y[at:at + r.size].reshape(r.shape) / sqrt(len(c)))
                        new.append(power(np.exp(w), v, r, 1)[::-1])
                        at += r.size
            precision, cov = zip(*new)
    return up, low, t, whole(best)


def with_real_parts(t, cov):
    """For one signer set of each orbit: its mask, and the sums of the variances of its parts with coefficients 0 and 1 and with real ones."""
    gram, masks = (t.V @ (t.V @ cov).T) * (t.owner[:, None] == t.owner), [x[1] for x in orbits(t.N, t.T) if x[0] == t.T]
    G.update(tree=t, gram=sp.csr_matrix(gram))
    with Pool(CORES) as pool:
        short = np.array(pool.map(real, masks))
    return masks, np.array([gram.diagonal()[path(t, [p for p in range(t.N) if m >> p & 1])].sum() for m in masks]), short


def shortest(t, cov, S):
    """The same least sum from the definition, by projections on the spans of the parties."""
    root = np.linalg.cholesky(cov)
    return (np.linalg.lstsq(np.hstack([np.linalg.qr((t.V[t.owner == p] @ root).T)[0] for p in S]), root[0], rcond=1e-10)[0] ** 2).sum()


def kept(t, cov, J):
    """r^2 from the definition: the distance of the key from the span of the shares of J."""
    root = np.linalg.cholesky(cov)
    rows = t.V[np.isin(t.owner, J)] @ root
    left = root[0] - np.linalg.lstsq(rows.T, root[0], rcond=1e-10)[0] @ rows
    return left @ left


def path(t, S, i=0):
    """The shares that the signers S use."""
    lo, n, _, splits = t.steps[i]
    return [splits] if n == 1 else [x for k, _, l, r in splits if k == sum(lo <= p < lo + n // 2 for p in S) for j in (l, r) if j >= 0 for x in path(t, S, j)]


def afresh(job, turns=150):
    """A search on whole matrices with real parts, from a random covariance and with no symmetry. It need not end at the least value."""
    T, N, seed = job
    t = Tree(T, N)
    V, key, x = t.V.toarray(), np.eye(t.M)[0], np.random.default_rng(seed).normal(size=(t.M, 2 * t.M))
    Ss, Js = (list(combinations(range(N), s)) for s in (T, T - 1))
    cov, mu, nu, up = x @ x.T, np.ones(len(Ss)), np.ones(len(Js)), np.inf
    for turn in range(turns):
        root = np.linalg.cholesky(cov)
        span = [np.linalg.qr((V[t.owner == p] @ root).T)[0] for p in range(N)]
        a, project = root[0], [q @ q.T for q in span]
        parts = [np.array([project[p] @ y for p in S]) for S in Ss for y in [np.linalg.lstsq(sum(project[p] for p in S), a, rcond=1e-10)[0]]]
        left = np.array([a - y @ np.linalg.lstsq(y, a, rcond=1e-10)[0] for J in Js for y in [np.hstack([span[p] for p in J])]])
        c, g = np.array([(v ** 2).sum() / T for v in parts]), 1 / (left ** 2).sum(1)
        up, mu, nu = min(up, c.max() * g.max()), mu * (c / c.max()) ** 2, nu * (g / g.max()) ** 2
        mu, nu = mu / mu.sum(), nu / nu.sum()
        A, B = sum(m * v.T @ v for m, v in zip(mu, parts)) / (T * mu @ c), (left.T * nu * g ** 2) @ left / (nu @ g)
        cov = root @ middle(A + 1e-6 * np.eye(t.M) / t.M, B + 1e-6 * np.eye(t.M) / t.M)[1] @ root.T
    return up


if __name__ == "__main__":
    ok, found, rng = True, {}, np.random.default_rng(1)
    optimum = {(int(T), int(N)): float(x) for T, N, x in re.findall(r"(\d+) of (\d+): C.*optimum ([\d.]+),", Path(__file__).with_name("local-nonce-sharing.out").read_text())}
    print("T of N | M; vectors at a party, at most | orbits of coalitions | F | no covariance gives 0.2% less | the lower value, rounded down | root of F over the optimum | real parts there lower F by under 0.02%, and the sum of each set by under 0.1%")
    for T, N in ((3, 5), (5, 9), (7, 10), (7, 25), (9, 25), (17, 25), (2, 64), (3, 64)):
        up, low, t, cov = solve(T, N, *((2e-3, 90) if N == 25 else (5e-4, 300)))
        _, plain, short = with_real_parts(t, cov)
        held, found[T, N], gain = max(np.linalg.matrix_rank(t.V[t.owner == p].toarray()) for p in range(N)), up, 1 - short.max() / plain.max() < 2e-4 and -1e-9 < (1 - short / plain).min() and (1 - short / plain).max() < 1e-3
        ok = ok and low <= up < 1.002 * low and gain
        print("%d of %d | %s; %d | %s | %.2f | %s | %.2f | %.2f | %s" % (T, N, f"{t.M:,}", held, f"{len(G['lacks']):,}", up, up < 1.002 * low, floor(100 * low) / 100,
                                                                      sqrt(up / optimum[T, N]), gain), flush=True)
        every = N <= 10
        Ss, Js = (list(combinations(range(N), s)) if every else [rng.choice(N, s, replace=False) for _ in range(12)] for s in (T, T - 1))
        direct = max(np.trace(v @ cov @ v.T) / T for S in Ss for v in [t.V[path(t, S)].toarray()]) / min(kept(t, cov, J) for J in Js)
        sums = all(abs(t.V[path(t, S)].sum(0) - np.eye(t.M)[0]).max() < 1e-12 and sorted(t.owner[path(t, S)]) == sorted(S) for S in Ss)
        good = sums and (abs(direct / up - 1) < 1e-8 if every else 0.97 * up < direct < up * (1 + 1e-8))
        ok = ok and good
        print("   check by the definition, on %s: %s" % ("all sets, the same value" if every else "12 random sets and coalitions, no more and at most 3% less", good), flush=True)
        if every:
            x = rng.normal(size=(t.M, 2 * t.M))
            masks, plain, short = with_real_parts(t, x @ x.T)
            same = all(abs(shortest(t, x @ x.T, [p for p in range(N) if m >> p & 1]) / v - 1) < 1e-9 for m, v in zip(masks, short))
            alone = t.tilt(np.asarray(t.V.multiply(t.V).sum(1)).ravel(), np.zeros(t.at[-1]), np.zeros(len(t.owner)))[0] / T / min(kept(t, np.eye(t.M), J) for J in Js)
            ok = ok and same and (1 - short / plain).max() > 0.02 and alone > 1.5 * up
            print("   at a random covariance the real parts meet the definition: %s; controls: there they gain up to %.0f%%, and independent hidden vectors of one variance give F = %.1f"
                  % (same, 100 * (1 - short / plain).max(), alone))
    jobs = [(T, N, seed) for T, N in ((3, 5), (5, 9), (7, 10)) for seed in range(4)]
    with Pool(CORES) as pool:
        ends = pool.map(afresh, jobs, 1)
    for T, N in ((3, 5), (5, 9), (7, 10)):
        mine = [x for x, job in zip(ends, jobs) if job[:2] == (T, N)]
        ok = ok and min(mine) > 0.9998 * found[T, N]
        print("%d of %d, real parts from four random covariances: %.2f to %.2f; none 0.02%% under F: %s" % (T, N, min(mine), max(mine), min(mine) > 0.9998 * found[T, N]))
    print("all checks and controls hold" if ok else "FAILED")
