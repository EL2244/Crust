"""Epochs on all signer sets: the bound for any refresh, keys on seeds beside it, and roads that do not pay (proofs/lower-bounds/epochs.md).

Run: python3 renewal_bound.py   (about three minutes)
Variances are in units of the part that must stay hidden. r is the number of parties that are read in an epoch, m = N - T + 1 and h the size of a group.
Part 8 takes the bytes of unaided Moulin at 17 of 25 from moulin/costs.out and moulin/counts.out.
"""
import re
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, product
from math import comb, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.linalg import null_space
from scipy.optimize import brentq, minimize, minimize_scalar, nnls

from _group_keys import KEYS, Key, windows
from group_keys_bound import solve

C = lambda n, k: comb(n, k) if 0 <= k <= n else 0
checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)


@lru_cache(None)
def parts(T, N, r):
    """The projections P_k a of a(U) = [i not in U] / |S - U|, on the orbits (i in U, |U & (S - i)|), and the numbers o_k = (d_k |P_k a|^2 / n)^(1/2)."""
    n = C(N, r)
    orb = [(e, a) for e in (0, 1) for a in range(T) if 0 <= r - e - a <= N - T]
    count = {o: C(T - 1, o[1]) * C(N - T, r - sum(o)) for o in orb}
    near = {}
    for o in orb:  # the sum of a(U') over the sets U' at each distance from a set U of the orbit o
        row = [Fr(0)] * (r + 1)
        for e, a in orb:
            if not e:
                for x, y in product(range(a + 1), range(r - a + 1)):
                    k = C(o[1], x) * C(T - 1 - o[1], a - x) * C(r - sum(o), y) * C(N - T - r + sum(o), r - a - y)
                    if k:
                        row[r - x - y] += Fr(k, T - a)
        near[o] = row
    out, proj = [], []
    for k in range(min(r, N - r) + 1):
        d = C(N, k) - C(N, k - 1)
        ker = [Fr(d * sum((-1) ** s * C(k, s) * C(r - k, j - s) * C(N - r - k, j - s) for s in range(j + 1)), n * C(r, j) * C(N - r, j)) if C(N - r, j) else 0 for j in range(r + 1)]
        p = {o: sum(a * b for a, b in zip(near[o], ker)) for o in orb}
        proj.append((d, p))
        out.append(sqrt(d * sum(count[o] * p[o] ** 2 for o in orb) / n))
    return out, proj, count


o_ = lambda T, N, r: np.array(parts(T, N, r)[0] + [0.0] * N)[:N]
F = lambda T, N, r: o_(T, N, r).sum() ** 2
G = lambda T, N, r: o_(T, N, r)[1:].sum() ** 2
old = lambda T, r: r * (T - 1) / ((T - r) * T * T)
def dealt(T, N, *profiles):
    """The least variance of a rest if the key bears each profile (a dict from r to a number of epochs), in any order."""
    sq = [sum(E * o_(T, N, r)[1:] ** 2 for r, E in p.items()) for p in profiles]
    at = lambda x: (1 / T + np.sqrt(x * sq[0] + (1 - x) * sq[-1]).sum()) ** 2
    return max(at(0), at(1), -minimize_scalar(lambda x: -at(x), bounds=(0, 1), method="bounded").fun)


def weights(T, N, r):
    """The reader's weights mu(t) on the differences of the sets with t unread signers, for many epochs, and the sum of the weights over all sets."""
    o, proj, _ = parts(T, N, r)
    mu = {T - a: sum(float(p[0, a]) * d / o[k] for k, (d, p) in enumerate(proj) if k and o[k]) for e, a in proj[0][1] if not e}
    sets = {t: C(N - r, t) * C(r, T - t) for t in mu}
    total = sum(mu[t] * sets[t] for t in mu)
    return {t: mu[t] / total for t in mu}, sets


beta = lambda m, M, z: C(m, z) / C(M, z)
share = lambda k: {z: C(k.m, z) * k.omega[z] / float(k.alpha[z]) for z in k.alpha}
def cost(k, p, shared=0):
    """What one unit of budget on sets of z parties costs over a profile. For z <= shared the mean over all sets is common to all epochs and is paid once."""
    return {z: sum(E * (beta(k.m, k.n - r, z) - (z <= shared) * beta(k.m, k.n, z)) for r, E in p.items()) + (z <= shared) * beta(k.m, k.n, z) for z in k.omega}
pi = lambda k, r: sum(b * cost(k, {r: 1})[z] for z, b in share(k).items())
def printed(k, *profiles): return k.variance(k.t) * max(sum(E * pi(k, r) for r, E in p.items()) for p in profiles)
def tuned(k, *profiles, shared=0, turns=300, show=False, single=None):
    """The least variance on the key of the file on small groups, with variances and weights fitted again."""
    cs = [cost(k, p, shared) for p in profiles]
    def at(x):
        c, b = {z: x * cs[0][z] + (1 - x) * cs[-1][z] for z in k.omega}, {z: 1 / k.m for z in k.omega}
        for _ in range(turns):
            terms, w, d = k.least(k.t, {z: C(k.m, z) * k.omega[z] / b[z] for z in b})
            part = {z: sqrt(b[z] * sum(y * y * v for (p, *_), y, v in zip(terms, w, d) if p[0] == z)) for z in b}
            v, s = float((w * w * d).sum()), sum(part[z] * sqrt(c[z]) for z in b)
            b = {z: max(part[z] / sqrt(c[z]) / s, 1e-9) for z in b}
            if single and b[1] < k.m / single:  # a cap on the variance of a single copy
                b = {z: k.m / single if z == 1 else b[z] * (1 - c[1] * k.m / single) / (1 - c[1] * b[1]) for z in b}
        return (v, [C(k.m, z) * k.omega[z] / b[z] for z in b]) if show else v
    return at(1) if len(cs) == 1 else max(at(0), at(1), -minimize_scalar(lambda x: -at(x), bounds=(0, 1), method="bounded", options={"xatol": 1e-3}).fun)


def rows(T, N, h, f):
    """As blocks() of group_keys_bound.py, with the vector of each j kept apart."""
    k, X, out = N - T, N - f, {}
    ts = [t for t in range(max(1, T - f), min(X, T) + 1) if X - t <= k]
    count = np.array([C(X, t) * C(f, T - t) for t in ts], float)
    for g in range(1, h + 1):
        n, a = N - g, X - g
        for e in range(min(a, n - a) + 1):
            for j in range(max(1, g - k), min(g, T) + 1):
                b = k - g + j
                if e <= min(b, n - b):
                    W = min(a, b)
                    sig = [sqrt(C(n - w - e, a - w) * C(a - e, w - e) * C(n - w - e, b - w) * C(b - e, w - e)) for w in range(W + 1)]
                    ind = lambda s: sum((-1) ** (w - s) * C(w, s) * sig[w] for w in range(s, W + 1))
                    out[g, e, j] = sqrt(C(g, j) * j / C(N, X)) * np.array([ind(X - t - g + j) if 0 <= X - t - g + j <= W and t >= j else 0.0 for t in ts]) / count
    return len(ts), out
def seeds(T, N, h, p, turns=1500):
    """Lower and upper value of the least variance on fresh seeds of groups up to h, for a profile with two sizes in any order, with the weights of the lower value and their largest squared norm,
    and the shares and weights of the upper value. A share is a positive semidefinite matrix of order 2 for each size of a group and eigenspace, and the traces sum to 1."""
    (r1, E1), (r2, E2) = p.items()
    (n1, a), (n2, b) = rows(T, N, h, r1), rows(T, N, h, r2)
    places = sorted({x[:2] for x in a} | {x[:2] for x in b})
    V = np.zeros((len(places), h, 2, n1 + n2))
    for x, (g, e) in enumerate(places):
        for j in range(1, g + 1):
            V[x, j - 1, 0, :n1], V[x, j - 1, 1, n1:] = a.get((g, e, j), 0) / sqrt(E1), b.get((g, e, j), 0) / sqrt(E2)
    form = lambda eta: np.einsum("xab,xjai,xjbk->ik", eta, V, V, optimize=True)
    eta = even = np.array([np.eye(2)] * len(places)) / (2 * len(places))
    d = np.sqrt(np.diag(form(eta)))
    w, U = np.linalg.eigh(form(eta) / np.outer(d, d))
    R = U / np.sqrt(w) / d[:, None]
    V, one = V @ R, R.sum(0)
    def top(y):
        u = V @ y
        Q = np.einsum("xja,xjb->xab", u, u)
        return (*np.linalg.eigh(Q), u, Q)
    for _ in range(turns):  # a start for the search on weights; as an upper value it stalls above the least one
        y = np.linalg.lstsq(form(eta), one, rcond=1e-14)[0]
        w, U = np.linalg.eigh(eta @ top(y)[3] @ eta)
        eta = (U * np.sqrt(np.maximum(w, 0))[:, None, :]) @ U.transpose(0, 2, 1) + 1e-13 * np.eye(2)
        eta /= np.trace(eta, axis1=1, axis2=2).sum()
    def slope(y):
        _, U, u, _ = top(y)
        return -2 * np.einsum("xj,xa,xjai->xi", np.einsum("xja,xa->xj", u, U[:, :, 1]), U[:, :, 1], V)
    s = np.linalg.norm(one)
    x = minimize(lambda y: -one @ y / s, .99 * y / sqrt(top(y)[0].max()), jac=lambda y: -one / s, method="SLSQP", options={"maxiter": 2000, "ftol": 1e-13},
                 constraints=[{"type": "ineq", "fun": lambda y: 1 - top(y)[0][:, 1], "jac": slope}]).x
    w, U, u, _ = top(x)
    tight = w > (1 - 1e-6) * w.max()  # shares lie along the top eigenvector where the norm is reached, and along any direction where both eigenvalues reach it
    ways = [(i, U[i] @ (np.sin(t), np.cos(t))) for i in range(len(places)) if tight[i, 1] for t in (np.pi * np.arange(180) / 180 if tight[i, 0] else (0,))]
    mu = nnls(np.array([np.einsum("j,a,jai->i", u[i] @ v, v, V[i]) for i, v in ways]).T, one / s)[0]  # the multipliers at the best weights
    eta = 1e-8 * even
    for m, (i, v) in zip((1 - 1e-8) * mu / mu.sum(), ways):
        eta[i] += m * np.outer(v, v)
    y = np.linalg.solve(form(eta), one)
    return (one @ x) ** 2 / w.max() / (T * C(N, T)), one @ y / (T * C(N, T)), R @ x, w.max(), dict(zip(places, eta)), R @ y
def stacked(T, N, h, p, lam):
    """The largest squared norm of the two matrices of a group, one over the other, on whole matrices."""
    most = 0
    for g in range(1, h + 1):
        H, at, M = set(range(g)), 0, []
        Ss = [set(s) for s in combinations(range(N), T) if H & set(s)]
        for r, E in p.items():
            ts = [t for t in range(max(1, T - r), min(N - r, T) + 1) if N - r - t <= N - T]
            w = {t: lam[at + x] / (C(N - r, t) * C(r, T - t) * sqrt(C(N, r) * E)) for x, t in enumerate(ts)}
            M += [[w[len((H | set(c)) & s)] * sqrt(len(H & s)) for s in Ss] for c in combinations(range(g, N), N - r - g)]
            at += len(ts)
        most = max(most, np.linalg.norm(np.array(M), 2) ** 2)
    return most
def built(T, N, h, p, off=1.0):
    """The sharing of the upper value on whole matrices: the largest variance of a rest times the largest precision that a reader gets over the profile. off scales the weights of the second size."""
    *_, eta, lam = seeds(T, N, h, p)
    Ss, w, at, cols, owner = [set(s) for s in combinations(range(N), T)], [], 0, [], []
    for x, (r, E) in enumerate(p.items()):
        ts = [t for t in range(max(1, T - r), min(N - r, T) + 1) if N - r - t <= N - T]
        w.append({t: lam[at + y] * (off if x else 1) / (C(N - r, t) * C(r, T - t) * sqrt(C(N, r) * E)) for y, t in enumerate(ts)})
        at += len(ts)
    for (g, e), share in eta.items():
        n = N - g
        inside = lambda a, b: np.array([[set(x) <= set(y) for y in combinations(range(n), b)] for x in combinations(range(n), a)], float)
        low = null_space(inside(e - 1, e)) if e else np.ones((1, 1))  # eigenspace e on the sets of size e, then lifted to the unread sets of both sizes
        lift = [inside(e, N - r - g).T @ low if e <= min(N - r - g, r) else None for r in p]
        d, U = np.linalg.eigh(share)
        root = U * np.sqrt(np.maximum(d, 0)) / sqrt(C(N, g) * low.shape[1])
        for H in combinations(range(N), g):
            rest, c = [i for i in range(N) if i not in H], 0
            for x, r in enumerate(p):
                if lift[x] is not None:
                    M = np.array([[w[x][len((set(H) | {rest[i] for i in y}) & S)] if S & set(H) else 0 for y in combinations(range(n), N - r - g)] for S in Ss])
                    c = c + np.kron(M @ lift[x] / np.linalg.norm(lift[x][:, 0]), root[x])
            cols.append(c)
            owner += [set(H)] * c.shape[1]
    c, met = np.hstack(cols), np.array([[len(H & S) for H in owner] for S in Ss])
    most = max(sum(c[y, z] ** 2 for z, H in enumerate(owner) if i in H) for y, S in enumerate(Ss) for i in S)
    def precision(J):
        W = (c * met)[:, [z for z, H in enumerate(owner) if not H & set(J)]]
        b = np.linalg.lstsq(W, np.ones(len(Ss)), rcond=1e-11)[0]
        return float(b @ b) if abs(W @ b - 1).max() < 1e-6 else float("inf")
    return most * sum(E * max(precision(J) for J in combinations(range(N), r)) for r, E in p.items())


def hidden(a, view):
    """The squared distance of a from the span of the rows of view."""
    r = a - view.T @ np.linalg.lstsq(view.T, a, rcond=1e-10)[0]
    return float(r @ r)
def whole(T, N, sizes, common=True):
    """The dealt sharing of Theorem 1 on whole matrices: pieces on sets of T - 1, one sum in all epochs. The largest variance of a rest over the least hidden variance."""
    Us, E = list(combinations(range(N), T - 1)), len(sizes)
    w, v = np.linalg.eigh(np.array([[len(set(x) & set(y)) == T - 2 for y in Us] for x in Us], float))
    P = [v[:, np.round(w, 6) == y] for y in sorted(set(np.round(w, 6)), reverse=True)]
    o, tot = o_(T, N, T - 1), np.sqrt(sum(o_(T, N, r) ** 2 for r in sizes))
    tot[0] = 1 / T if common else sqrt(E) / T
    n = len(Us)
    root = [B * sqrt(tot[k] * B.shape[1] / (o[k] ** 2 * n)) for k, B in enumerate(P)]  # the variance on space k is tot_k d_k / (o_k^2 n), up to one scale
    def piece(e):
        cols = [np.zeros((n, E)), np.zeros((n, E * (n - 1)))]
        cols[0][:, 0 if common else e] = root[0][:, 0]
        cols[1][:, e * (n - 1):(e + 1) * (n - 1)] = np.hstack(root[1:])
        return np.hstack(cols)
    ps = [piece(e) for e in range(E)]
    x = [{(S, i): np.array([0 if i in U else 1 / len(set(S) - set(U)) for U in Us]) @ p for S in combinations(range(N), T) for i in S} for p in ps]
    if common:
        return ratio(ps[0].sum(0), x, N, sizes)[0]
    wide = [{k: np.append(y, 0) for k, y in xe.items()} for xe in x]
    return ratio(np.append(0 * ps[0][0], 1e4), wide, N, sizes)[0]
def ratio(s, x, N, sizes):
    """For a key s and rests x[e][S, i]: the mean variance over the least hidden variance in any order, and over the squared mean deviation in the given order."""
    looks = [s - sum(xe[S, i] for i in S) for xe in x for S in {k[0] for k in xe}]
    left = lambda us: hidden(s, np.array(looks + [y for xe, U in zip(x, us) for (S, i), y in xe.items() if i in U]))
    v = np.mean([y @ y for xe in x for y in xe.values()])
    mine = [left(us) for us in product(*[list(combinations(range(N), r)) for r in sizes])]
    rest = [left(us) for us in product(*[list(combinations(range(N), r)) for r in sizes[::-1]])] if sizes != sizes[::-1] else []
    return v / min(mine + rest), v / np.mean(np.sqrt(mine)) ** 2


def table(k, size=None, w=None, n=None):
    """All copies of a key on n parties, and for each set the weights of its summed rests."""
    n, w, place = n or k.n, w or {p: float(x) for p, x in k.weights(k.t).items()}, {}
    sums = []
    for S in combinations(range(n), size or k.t):
        row = {}
        for i in S:
            for c, x in k.rest(i, S, w).items():
                row[c] = row.get(c, 0) + x
        sums.append(row)
    return sums
def least(views, var, known):
    """The least sum of b^2 / var over shifts b of unknown copies that move each summed rest by one. It is the precision that the view gives on the key, or infinity."""
    names = sorted({c for row in views for c in row if not known(c)}, key=repr)
    at = {c: x for x, c in enumerate(names)}
    W = np.zeros((len(views), len(names)))
    for y, row in enumerate(views):
        for c, x in row.items():
            if c in at:
                W[y, at[c]] = x * sqrt(var(c))
    b = np.linalg.lstsq(W, np.ones(len(W)), rcond=1e-11)[0]
    return float(b @ b) if abs(W @ b - 1).max() < 1e-6 else float("inf")
def leavers(k, f, L, mode):
    """f parties are read for all time, and in epoch e one more party is read, whose place then gets a new machine. Seeds are kept, renewed on its groups, or all renewed."""
    base, views, seen = table(k), [], set()
    age = lambda H, e: {"kept": 0, "groups": sum(f + y in H for y in range(e)), "all": e}[mode]
    for e in range(L):
        for row in base:
            views.append({(Z, H, age(H, e)): x for (Z, H), x in row.items()})
        seen |= {(Z, H, age(H, e)) for row in base for Z, H in row if f + e in H}
    return least(views, lambda c: float(k.alpha[len(c[0])]), lambda c: c in seen or min(c[1]) < f)
def capped(k, r, looks):
    """The precision that a reader of r stores can reach on the printed key, at most, from releases worth looks: n tau T rho^2 / sigma^2. Shifts read the size of a set only."""
    m, M, w = k.m, k.n - r, k.weights(k.t)
    ts = [t for t in range(k.t - r, min(k.t, M) + 1) if 0 <= M - t <= k.n - k.t]
    A = np.array([[t * sum(float(x) * k.kappa[z] * C(t - 1, j - 1) * C(M - t, z - j) for (y, j), x in w.items() if y == z) for z in k.alpha] for t in ts])
    A = A / np.sqrt([C(M, z) * k.omega[z] / float(k.alpha[z]) for z in k.alpha])
    if looks is None:
        b = np.linalg.lstsq(A, np.ones(len(ts)), rcond=1e-13)[0]
        return float(b @ b)
    n, K, best = np.ones(len(ts)) / len(ts), A @ A.T, 0  # the reader spreads its releases over the sizes t; the value is concave in this spread
    for _ in range(3000):
        u = np.linalg.solve(K + np.diag(np.array(ts) / (looks * n)), np.ones(len(ts)))
        best, n = max(best, u.sum()), np.maximum(abs(u) * np.sqrt(ts), 1e-12)
        n /= n.sum()
    return float(best)
def wider(k):
    """One more absent party on old copies and old weights: the variance of the part of a rest on these copies."""
    w = k.weights(k.t)
    return float(sum(x ** 2 * k.alpha[z] * k.kappa[z] * C(k.t - 2, j - 1) * C(k.m, z - j) for (z, j), x in w.items()))
def lower(k, fix, own=False):
    """The views if sets of T - 1 sign after sets of T, on old copies and weights, with a new copy for each set of m + 1 at the variance fix (None: no such copy).
    With own, the new sets take the plain weights of the class for T - 1 on the old copies."""
    m, big = k.m, Key(k.t - 1, k.n, k.h, 1)
    w = {p: float(x) for p, x in (big if own else k).weights(big.t if own else k.t).items() if p[0] <= m}
    new = table(k, k.t - 1, w)
    for S, row in zip(combinations(range(k.n), k.t - 1), new):
        for i in S if fix else ():
            Z = tuple(sorted(set(range(k.n)) - set(S) | {i}))
            row.update({(Z, H): 1 / ((m + 1) * big.kappa[m + 1]) for H in windows(Z, k.h) if i in H})
    return max(least(table(k) + new, lambda c: float(k.alpha.get(len(c[0]), fix)), lambda c: bool(set(c[1]) & set(J))) for J in combinations(range(k.n), k.t - 2)), big.omega[m + 1]
def mixed(k, w, fresh, newcomer):
    """The least variance of the longest rest that mixes the old part with copies under new labels, whose class has the factor fresh."""
    z, best = (k.m + 1) / k.h / (k.m + 1) ** 2, 1e9
    for b, th in product(np.arange(.005, 1, .005), np.arange(0, 1.001, .01)):  # b is the share of the budget for the new labels
        g, own = 1 - pi(k, k.t - 2) / w - b, 1 - pi(k, k.t - 1) / w - b
        if g > 0 and (own > 0 or not newcomer):
            best = min(best, max(th ** 2 * (w * wider(k) + z / g), th ** 2 / own if newcomer else 0) + (1 - th) ** 2 * fresh / b)
    return best


if __name__ == "__main__":
    print("1. r: F; G; the fixed set | least factor on fresh seeds, h = 3, 4, 5, m | pi, and pi times the variance of a rest, on the printed keys and at h = m")
    for T, N, rs in ((17, 25, (16, 15, 14, 12, 10, 8, 4, 0)), (13, 19, (12, 11, 9, 6, 3, 0))):
        ks = [KEYS[c] for c in KEYS if c[:2] == (T, N) and c[2] > 2] + [Key(T, N, N - T + 1)]
        for r in rs:
            print("   %d of %d, r = %d: %.4f; %.4f; %.4f | %s | %s" % (T, N, r, F(T, N, r), G(T, N, r), old(T, r), ", ".join("%.3f" % solve(T, N, h, r)[0] for h in (3, 4, 5, N - T + 1)),
                  ", ".join("h = %d: %.3f, %.3f" % (k.h, pi(k, r), printed(k, {r: 1})) for k in ks)), flush=True)
    check("control: the printed 2.21, 2.05, 1.67 and 0.886", [round(F(*c), 2) for c in ((17, 25, 16), (13, 19, 12), (7, 10, 6))] == [2.21, 2.05, 1.67] and round(G(17, 17, 16), 3) == round(old(17, 16), 3) == .886)
    check("N = T gives the bound of the fixed set at each r, and all sets give more", all(abs(G(17, 17, r) - old(17, r)) < 1e-9 and G(17, 25, r) >= old(17, r) - 1e-9 for r in range(1, 17)))
    print("2. whole matrices: T of N, reads | the dealt sharing; the formula | control, no common sum")
    good = True
    for T, N, sizes in ((3, 5, (2, 2)), (3, 5, (2, 2, 2)), (3, 5, (2, 1)), (4, 6, (3, 3)), (4, 6, (3, 1)), (3, 6, (2, 1))):
        a, b, c = whole(T, N, sizes), dealt(T, N, {r: sizes.count(r) for r in sizes}), whole(T, N, sizes, False)
        good &= abs(a / b - 1) < 1e-8 and c > 1.1 * b
        print("   %d of %d, %s | %.4f; %.4f | %.4f" % (T, N, sizes, a, b, c), flush=True)
    check("the dealt sharings meet the formula, and fresh sums miss it", good)
    rng, worst = np.random.default_rng(1), 1e9
    k = Key(3, 5, 2)
    names = sorted({c for row in table(k) for c in row})
    base = {(S, i): np.array([float(k.rest(i, S, k.weights(3)).get(c, 0)) * sqrt(k.alpha[len(c[0])]) for c in names]) for S in combinations(range(5), 3) for i in S}
    for turn in range(24):  # a second epoch whose copies keep a random part of the first ones, under random scales
        keep, scale = rng.random(len(names)) ** (1 + turn % 3), np.exp(rng.normal(0, .3, (2, len(names))))
        x = [{p: np.concatenate([y * scale[0], 0 * y, [0]]) for p, y in base.items()}, {p: np.concatenate([y * scale[1] * keep, y * scale[1] * np.sqrt(1 - keep ** 2), [0]]) for p, y in base.items()}]
        for sizes in ((2, 2), (1, 1)):
            s = np.append(rng.normal(0, .3, 2 * len(names)), 30 * (turn % 2))
            worst = min(worst, ratio(s, x, 5, sizes)[1] / (1 / 3 + sqrt(2 * G(3, 5, sizes[0]))) ** 2)
    check("48 refreshes that keep parts of old copies stay over the bound on the mean deviation, by a factor of %.2f or more" % worst, worst >= 1)
    low, up, lam, q, *_ = seeds(4, 7, 2, {3: 1, 1: 2})
    check("control: the norms for two sizes on whole matrices (%.6f; %.6f), and one size returns 2.710" % (q, stacked(4, 7, 2, {3: 1, 1: 2}, lam)), abs(q / stacked(4, 7, 2, {3: 1, 1: 2}, lam) - 1) < 1e-6 and abs(seeds(17, 25, 5, {16: 1, 15: 1e-9})[1] - 2.710) < 2e-3)
    print("   two sizes on fresh seeds: T of N, h, profile | lower value; the sharing of the upper value on whole matrices | control, weights of the second size lower by 10%")
    good = True
    for c in ((3, 5, 2, {2: 1, 1: 2}), (3, 5, 3, {2: 2, 1: 1}), (3, 5, 2, {2: 1, 0: 3}), (4, 6, 2, {3: 1, 2: 2}), (4, 6, 3, {3: 1, 0: 2}), (4, 7, 2, {3: 1, 1: 2}), (4, 7, 3, {3: 1, 2: 3}), (5, 8, 3, {4: 1, 2: 3})):
        a, b, d = seeds(*c)[0], built(*c), built(*c, off=.9)
        good &= abs(b / a - 1) < 1e-6 and d > 2 * a
        print("   %d of %d, %d, %s | %.5f; %.5f | %s" % (*c, a, b, "over twice this" if d > 2 * a else "%.5f" % d), flush=True)
    check("these sharings meet the lower value within 1e-6, and bent weights miss it", good)

    print("3. profiles at 17 of 25: dealt | fives: least on fresh seeds, tuned, printed | triples: tuned, printed | nines, tuned | fives with single copies dealt; and those of pairs")
    k3, k5, k9, gap, both = KEYS[17, 25, 3], KEYS[17, 25, 5], Key(17, 25, 9), [], []
    for ps in ([{16: 2}], [{16: 3}], [{16: 4}], [{16: 8}], [{16: 1, 8: 3}], [{16: 1, 8: 7}], [{16: 1, 8: 15}], [{16: 1, 12: 3}], [{16: 1, 12: 7}], [{16: 1, 4: 15}], [{16: 1, 0: 15}],
               [{16: 1, 0: 7}, {8: 8}], [{16: 1, 0: 15}, {8: 16}], [{16: 1, 0: 7}, {12: 8}]):
        p = ps[0]
        low, up = (p[16] * x for x in solve(17, 25, 5)[:2]) if len(p) == 1 else seeds(17, 25, 5, p)[:2] if len(ps) == 1 else (float("nan"),) * 2
        both.append(up / low - 1)
        t5 = tuned(k5, *ps)
        gap.append(t5 / low)
        print("   %s: %.2f | %.2f, %.2f, %.2f | %.2f, %.2f | %.2f | %.2f; %.2f" % (" or ".join(map(str, ps)), dealt(17, 25, *ps), low, t5, printed(k5, *ps), tuned(k3, *ps), printed(k3, *ps), tuned(k9, *ps),
              tuned(k5, *ps, shared=1), tuned(k5, *ps, shared=2)), flush=True)
    check("on fresh seeds the lower and the upper value agree within 1e-6 on the %d single profiles" % np.isfinite(both).sum(), -1e-9 < np.nanmin(both) and np.nanmax(both) < 1e-6)
    check("tuned keys on fives lie %.1f%% to %.1f%% over the least value on fresh seeds" % (100 * np.nanmin(gap) - 100, 100 * np.nanmax(gap) - 100), np.nanmin(gap) >= 1)
    v5 = k5.variance(17)
    for r in (12, 8, 4):
        more = lambda f, w: brentq(lambda E: f({16: 1, r: E}) - w * v5, 1e-6, 2000, xtol=.02)
        print("   epochs at r = %d beside one at 16, for rests of 1.5, 2 and 3 times %.3f: %s" % (r, v5, "; ".join("%s %s" % (n, ", ".join("%.1f" % more(f, w) for w in (1.5, 2, 3))) for n, f in
              (("printed", lambda p: printed(k5, p)), ("tuned", lambda p: tuned(k5, p, turns=80)), ("singles dealt", lambda p: tuned(k5, p, shared=1, turns=80)), ("dealt", lambda p: dealt(17, 25, p))))), flush=True)
    print("   tuned variances on fives for one epoch at 16 and seven at 8:", ", ".join("%.4g" % a for a in tuned(k5, {16: 1, 8: 7}, show=True)[1]))
    x = tuned(k5, {16: 1, 8: 7}, show=True, single=400)
    print("   with a single copy of variance 400 at most: %.2f on" % x[0], ", ".join("%.4g" % a for a in x[1]))
    print("   epochs that rests of %.3f bear by the bound, at r = 16, 12, 8: %s; by the fixed set: %s" % (v5, ", ".join("%.2f" % ((sqrt(v5) - 1 / 17) ** 2 / G(17, 25, r)) for r in (16, 12, 8)), ", ".join("%.1f" % (v5 / old(17, r)) for r in (16, 12, 8))))

    print("4. releases. Factor on sigma^2 / (tau T rho^2) for an error rho^2 from noise, with sets picked by the reader and at random; log2 of releases on row 143's second and first part")
    unit = [log2(s * s / (60 * 17 * x * x)) for s, x in ((25500, .45), (105000, .7))]
    for r in (16, 15, 12, 8):
        mu, sets = weights(17, 25, r)
        a, b = sum(abs(mu[t]) * sets[t] * sqrt(t) for t in mu) ** 2, sum(sets.values()) * sum(mu[t] ** 2 * sets[t] * t for t in mu)
        print("   r = %d: %.3g, %.3g; %.1f, %.1f and %.1f, %.1f; share of the weight on the fewest honest signers %.2f" % (r, a, b, unit[0] + log2(a), unit[0] + log2(b), unit[1] + log2(a), unit[1] + log2(b), mu[min(mu)] * sets[min(mu)]))
    print("   the unit: 2^%.1f and 2^%.1f. Precision on the printed fives after 2^-6, 2^-3, 1, 2^3, 2^6 units and with no cap:" % tuple(unit))
    for r in (16, 12, 8, 0):
        print("   r = %d: %s, %.3f; pi = %.3f" % (r, ", ".join("%.3f" % capped(k5, r, 2.0 ** x) for x in (-6, -3, 0, 3, 6)), capped(k5, r, None), pi(k5, r)))
    check("under a cap the precision is near 1 / (1 / pi + (T - r) / units)", all(abs(capped(k5, r, 2.0 ** x) * (1 / pi(k5, r) + (17 - r) / 2.0 ** x) - 1) < .1 for r in (16, 12, 8) for x in (-6, -3, 0, 3, 6)))
    print("   epochs for each unit of ln(1/p) at r = 16 and 8, b = 0.0203: %s; on row 143, b = 0.0063: %s; the fixed set: %s" % tuple(", ".join("%.1f" % (2 / (289 * g(r) * b * b)) for r in (16, 8)) for g, b in
          ((lambda r: G(17, 25, r), .0203), (lambda r: G(17, 25, r), sqrt(60 * (1792 * .7 ** 2 / 105000 ** 2 + 1792 * .45 ** 2 / 25500 ** 2 + 256 * .45 ** 2 / 50000 ** 2))), (lambda r: old(17, r), .0203))))
    check("control: the fixed set gives the printed 341 at eight read", abs(2 / (289 * old(17, 8) * .0203 ** 2) - 341) < 1)

    print("5. whole keys: pi; the least and largest true precision over coalitions, for r = 0, 1, ..")
    near = []
    for c in ((5, 8, 2), (5, 8, 3), (5, 8, 4), (7, 10, 2), (7, 10, 3), (7, 10, 4)):
        k = KEYS.get(c) or Key(*c)
        views, out = table(k), []
        for r in range(c[0]):
            xs = [least(views, lambda y: float(k.alpha[len(y[0])]), lambda y: bool(set(y[1]) & set(J))) for J in combinations(range(c[1]), r)]
            near += [(r, min(xs) / pi(k, r)), (r, max(xs) / pi(k, r))]
            out.append("%.3f; %.3f, %.3f" % (pi(k, r), min(xs), max(xs)))
        print("   %d of %d, h = %d: %s" % (*c, " | ".join(out)), flush=True)
    check("the true precision lies at most %.2f%% under pi, and %.2f%% from three reads on, so pi is at most %.2f%% over it" % (*(100 - 100 * min(x for r, x in near if r >= a) for a in (0, 3)), 100 / min(x for _, x in near) - 100), max(x for _, x in near) < 1 + 1e-6)
    print("6. leavers at 7 of 10 on triples, beside f lasting readers: seeds kept, renewed on the groups of the leaver, all renewed, for 1, 2, .. leavers")
    k, same = KEYS[7, 10, 3], True
    for f in (5, 3, 1):
        x = [[leavers(k, f, L, mode) for mode in ("kept", "groups", "all")] for L in range(1, 8 - f)]
        same &= all(a == b or abs(a - b) < 1e-6 for a, b, _ in x) and x[-1][1] == float("inf") and x[-1][2] < 3
        print("   f = %d: %s" % (f, " | ".join("%.3f, %.3f, %.3f" % tuple(y) for y in x)), flush=True)
    check("new seeds on the groups of a leaver change nothing, and the key shows at T reads in all", same)
    print("   17 of 25 on fives, eight lasting readers, a renewal after each k leavers: budget for each leaver, k = 1 .. 8:", ", ".join("%.3f" % (pi(k5, 8 + x) / x) for x in range(1, 9)))
    print("7. one more absent party on old copies. Variance of a rest; of its old part with one more absent; class for N + 1; class for T - 1")
    for c in ((17, 25, 3), (17, 25, 5), (13, 19, 3)):
        k = KEYS[c]
        print("   %d of %d, h = %d: %.3f; %.3f; %.3f; %.3f" % (*c, k.variance(k.t), wider(k), Key(c[0], c[1] + 1, c[2]).variance(c[0]), Key(c[0] - 1, c[1], c[2]).variance(c[0] - 1)))
    good = True
    for c in ((4, 7, 2), (5, 8, 3)):
        k = Key(*c)
        (a, om), b, d = lower(k, 40.), lower(k, None)[0], lower(k, 40., True)[0]
        good &= a <= pi(k, k.t - 2) + om / 40 + 1e-9 and min(b, d) > 1.2
        print("   %d of %d, h = %d, then sets of T - 1: %.3f, at most %.3f | no new copy: %s; the weights of the new class: %s" % (*c, a, pi(k, k.t - 2) + om / 40, *("%.1f" % y if y < 20 else "over 20" for y in (b, d))))
    check("old weights with one new copy keep the key, and each control passes the budget", good)
    f16, f26 = Key(16, 25, 5).variance(16), Key(17, 26, 5).variance(17)
    print("   from 17 to 16 of 25 on fives, 15 read over the life of the seeds, w = 1: mixed %.2f; a renewal %.2f" % (mixed(k5, 1, f16, False), f16 / (1 - pi(k5, 15))))
    w = brentq(lambda w: mixed(k5, w, f26, True) - w * v5, 1.1, 3, xtol=.002)
    print("   from 25 to 26 places at T = 17, equal rests before and after: mixed %.2f, a renewal %.2f, a spare place %.2f times %.3f" % (w, 1 + f26 / v5, f26 / v5, v5))
    costs, counts = ((Path(__file__).resolve().parents[1] / "moulin" / x).read_text() for x in ("costs.out", "counts.out"))
    whole = float(re.search(r"17 of 25, set small.*?batch of 32 ([\d.]+)", costs, re.S)[1]) / 32  # MB that a party sends for an attempt, and for the signs of its nonce
    signs = int(re.search(r"\(([\d,]+) for the nonce", counts)[1].replace(",", "")) * int(re.search(r"a sign takes (\d+) bits", costs)[1]) / 8e6
    print("8. single copies drawn jointly: %d values, %.1f nonces of unaided Moulin, %.0f MB for their signs alone and %.0f MB as whole attempts in batches of 32; with pairs %d vectors, %.0f and %.0f MB"
          % (25 * 3840, 25 * 3840 / 2816, 25 * 3840 / 2816 * signs, 25 * 3840 / 2816 * whole, 325, 325 * 3840 / 2816 * signs, 325 * 3840 / 2816 * whole))
    level = lambda v: 2.219 * sqrt(v / v5)  # the level of row 143 grows as the root of the variance
    print("   attempts of the joint test with singles dealt over those on seeds:", ", ".join("%s %.2f" % (p, np.exp(level(tuned(k5, p, shared=1)) - level(tuned(k5, p)))) for p in ({16: 2}, {16: 4}, {16: 1, 8: 7}, {16: 1, 8: 15})))
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
