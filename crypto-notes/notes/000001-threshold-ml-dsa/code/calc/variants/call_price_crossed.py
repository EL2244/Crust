"""Crossed terms that no coalition sees, the best chain, and a Gaussian test with crossed terms.

Run:  python3 call_price_crossed.py              prints the figures and checks each against the text
      python3 call_price_crossed.py --controls   changes a premise of each figure; each check must then fail
The last part finds the gain of a Gaussian target from invariant forms alone, so that it reaches 17 of 25. It is exact on the vectors that permutations fix, and it takes the
other eigenvalues to second order. From T = 5 on these come T - 1 times or more, which gives a range, and whole matrices check the count on small groups.
"""
import itertools
import sys
from fractions import Fraction
from math import comb, exp, log, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.linalg import null_space
from scipy.optimize import brentq, linprog, minimize, minimize_scalar
from scipy.special import log_ndtr

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.03 * printed, f"{x:.3g}")


def about(name, x, printed, tol=.01):
    check(name, abs(x / printed - 1) < tol, f"{x:.4g}")


def C(n, k): return comb(n, k) if 0 <= k <= n else 0
def johnson(T, N):
    k = T - 1; nU = comb(N, k); kk = min(k, N - k)
    d = [comb(N, m) - (comb(N, m - 1) if m else 0) for m in range(kk + 1)]
    E = lambda i, m: sum((-1)**j * comb(m, j) * comb(k - m, i - j) * comb(N - k - m, i - j) for j in range(i + 1))
    P = np.array([[float(Fraction(d[m] * E(i, m), nU * comb(k, i) * comb(N - k, i))) for i in range(kk + 1)] for m in range(kk + 1)])
    return nU, np.array(d, float), P
def table(T, N, gam):  # products of the means of psi over outsiders, by |A|, |A'|, |A cap A'|
    o = N - T; M = min(T, o + 1); G = np.zeros((M + 1,) * 3)
    for a in range(1, M + 1):
        for b in range(1, M + 1):
            for c in range(max(0, a + b - T), min(a, b) + 1):
                G[a, b, c] = sum(comb(a - 1, t) * comb(o - a + 1, b - 1 - t) / comb(o, b - 1) * gam[a + b - c - t - 1]
                                 for t in range(min(a, b)) if comb(o - a + 1, b - 1 - t))
    return G
def best_sharing(T, N):
    nU, d, P = johnson(T, N); o = N - T; M = min(T, o + 1); nr = []
    for p in P:
        G = table(T, N, p)
        nr.append(max(0, sum(comb(T - 1, a - 1) * comb(a - 1, c - 1) * comb(T - a, b - c) * comb(o, a - 1) * comb(o, b - 1) * G[a, b, c] / (a * b)
                             for a in range(1, M + 1) for b in range(1, M + 1) for c in range(max(1, a + b - T), min(a, b) + 1))))
    nr = np.array(nr); g = np.sqrt(nr / d)
    return np.sum(np.sqrt(d * nr))**2 / nU, g * nU / np.sum(g * d)
def gtab(T, N, g): return table(T, N, g @ johnson(T, N)[2])
def upto(T, G, a0):  # the shortest part if only coalitions with |A| <= a0 count, and its weights on the means of psi
    idx = [(a, i) for a in range(1, a0 + 1) for i in (1, 0) if C(T - 1, a - i)]
    cnt = np.array([C(T - 1, a - i) for a, i in idx], float); r = cnt * np.array([i / a for a, i in idx])
    M = np.array([[n * sum(C(a - i, c) * C(T - 1 - a + i, b - j - c) * G[a, b, c + i * j] for c in range(min(a - i, b - j) + 1)) for b, j in idx] for (a, i), n in zip(idx, cnt)])
    x = np.linalg.solve(M, r); sol = dict(zip(idx, x)); sol.setdefault((T, 0), 0.0)
    return r @ x, sol


class Chains:  # the best maximal chain, by a recursion over the partitions of T
    def __init__(s, T, N):
        s.T, s.N = T, N; s.nU, s.d, P = johnson(T, N); s.M = min(T, N - T + 1); s.tabs = np.array([table(T, N, p) for p in P]); s.mem = {}
    def step(s, p, i, j):
        k = (p, None if i is None else (p[i], p[j]))
        if k not in s.mem:
            cl = [(b, a) for b, n in enumerate(p) for a in range(1, min(n, s.M) + 1)]; cnt = np.array([C(p[b], a) for b, a in cl], float)
            val = np.ones(len(cl)) / sqrt(p[0]) if i is None else np.array([(b == i) / p[i] - (b == j) / p[j] for b, a in cl]) / sqrt(1 / p[i] + 1 / p[j])
            Ms = np.array([[n * (sum(C(a, c) * C(p[b] - a, a2 - c) * s.tabs[:, a, a2, c] for c in range(max(0, a + a2 - p[b]), min(a, a2) + 1)) if b == b2 else n2 * s.tabs[:, a, a2, 0])
                            for (b2, a2), n2 in zip(cl, cnt)] for (b, a), n in zip(cl, cnt)]).transpose(2, 0, 1)
            s.mem[k] = Ms, cnt * val
        return s.mem[k]
    def best(s, g):
        memo = {}
        def val(Ms, r):
            X = np.tensordot(g, Ms, 1); D = 1 / np.sqrt(np.diag(X)); x = D * np.linalg.solve(D[:, None] * X * D[None, :], D * r)
            return r @ x, -np.einsum('i,mij,j->m', x, Ms, x)
        def f(p):
            if p not in memo:
                if len(p) == 1: memo[p] = val(*s.step(p, None, None))
                else:
                    out = {}
                    for i, j in itertools.combinations(range(len(p)), 2):
                        if (p[i], p[j]) not in out:
                            v, gr = val(*s.step(p, i, j)); w, gw = f(tuple(sorted([x for k, x in enumerate(p) if k not in (i, j)] + [p[i] + p[j]])))
                            out[p[i], p[j]] = (v + w, gr + gw)
                    memo[p] = max(out.values(), key=lambda t: t[0])
            return memo[p]
        v, gr = f((1,) * s.T); return v / s.T, gr / s.T
    def least(s):  # lower value from cutting planes (the map is convex), upper value from a point
        w = best_sharing(s.T, s.N)[1] * s.d / s.nU; cuts = []; up = 9e9; k = len(w); rad = .3
        for it in range(80):
            v, gr = s.best(s.nU * w / s.d); cuts.append((v, gr * s.nU / s.d, w))
            if v < up: up, ctr = v, w
            else: rad *= .85
            A = np.array([np.r_[c[1], -1] for c in cuts]); b = np.array([c[1] @ c[2] - c[0] for c in cuts])
            lp = lambda bd: linprog(np.r_[np.zeros(k), 1], A_ub=A, b_ub=b, A_eq=[np.r_[np.ones(k), 0]], b_eq=[1], bounds=bd + [(None, None)])
            lo = lp([(0, 1)] * k).fun; w = lp([(c * (1 - rad), c * (1 + rad)) for c in ctr]).x[:k]
            if up - lo < 2e-3: break
        return lo, up


class Orb:  # invariant functions of ((A, i), (B, j)) with 2 <= |A|, |B| <= hi
    def __init__(s, T, hi):
        s.T = T; s.st = []; s.w = []
        for a in range(2, hi + 1):
            for b in range(2, hi + 1):
                for c in range(max(0, a + b - T), min(a, b) + 1):
                    reg = {(1, 1): c, (1, 0): a - c, (0, 1): b - c, (0, 0): T - a - b + c}
                    for (ri, ni), (rj, nj), eq in itertools.product(reg.items(), reg.items(), (0, 1)):
                        m = (ni if ri == rj else 0) if eq else ni * (nj - (ri == rj))
                        if m > 0: s.st.append((a, b, c, ri, rj, eq)); s.w.append(C(T, a) * C(a, c) * C(T - a, b - c) * m)
        s.ix = {x: k for k, x in enumerate(s.st)}; s.w = np.array(s.w, float); s.n = len(s.st)
        s.tr = np.array([s.ix[(b, a, c, rj[::-1], ri[::-1], eq)] for a, b, c, ri, rj, eq in s.st])
    def left(s, K, X):  # h -> sum_B K[|A|, |B|, |A cap B|] h[(B, i), (A', j)], on the columns of X
        out = np.zeros_like(X); blocks = {}
        for k, (a, b, c, ri, rj, eq) in enumerate(s.st): blocks.setdefault((b, ri[1], rj[1], eq), []).append(k)
        if not hasattr(s, 'L'):
            s.L = []
            for (b, ii, jj, eq), ks in blocks.items():
                pin = ii + (0 if eq else jj); a2 = b - pin; z2 = s.T - b - ((1 if eq else 2) - pin); P = []
                for k in ks:
                    a, _, c, ri, rj, _e = s.st[k]; mi, mj = ri[0], (0 if eq else rj[0]); P.append((a, c - mi * ii - mj * jj, a - c - mi * (1 - ii) - mj * (1 - jj), mi, mj))
                s.L.append((ks, np.array([[sum(C(x, t) * C(a2 - x, x_ - t) * C(y, u) * C(z2 - y, y_ - u) * K[a, a_, t + u + mi * mi_ + mj * mj_]
                                               for t in range(max(0, x_ - a2 + x), min(x, x_) + 1) for u in range(max(0, y_ - z2 + y), min(y, y_) + 1))
                                           for a_, x_, y_, mi_, mj_ in P] for a, x, y, mi, mj in P])))
        for ks, L in s.L: out[ks] = L @ X[ks]
        return out
    def hidden(s, both=True):  # h vanishes on V_A x V_A and on V_B x V_B
        T = s.T; cols = []; g = {}
        for k, x in enumerate(s.st): g.setdefault(x[:3], []).append(k)
        for (a, b, c), ks in g.items():
            A = list(range(a)); B = list(range(a - c, a - c + b)); reg = [(int(i in A), int(i in B)) for i in range(T)]
            PA, PB = np.eye(T), np.eye(T); PA[np.ix_(A, A)] = 1 / a; PB[np.ix_(B, B)] = 1 / b; rows = []
            for k in ks:
                E = np.array([[float(reg[i] == s.st[k][3] and reg[j] == s.st[k][4] and (i == j) == bool(s.st[k][5])) for j in range(T)] for i in range(T)])
                rows.append(np.concatenate([(PA @ E @ PA).ravel(), (PB @ E @ PB).ravel()]))
            for v in null_space(np.array(rows).T, rcond=1e-10).T:
                col = np.zeros(s.n); col[ks] = v; cols.append(col)
        return np.array(cols).T
def inverse(T, M, G):  # in the algebra of invariant matrices on the sets A
    out = np.zeros_like(G)
    for a in range(1, M + 1):
        idx = [(b, t) for b in range(1, M + 1) for t in range(max(0, a + b - T), min(a, b) + 1)]; D = np.sqrt([C(a, t) * C(T - a, b - t) for b, t in idx])
        A = np.array([[sum(C(tc, u) * C(a - tc, t - u) * C(c - tc, v) * C(T - a - c + tc, b - t - v) * G[b, c, u + v] for u in range(min(tc, t) + 1) for v in range(min(c - tc, b - t) + 1))
                       for b, t in idx] for c, tc in idx])
        for (b, t), v in zip(idx, np.linalg.solve(D[:, None] * A / D[None, :], D * np.array([float(x == (a, a)) for x in idx])) / D): out[a, b, t] = v
    return out
def share(T, N):  # the squared norm of the unseen part of the square of the late shift, scaled to length 1
    F, g = best_sharing(T, N); G = gtab(T, N, g); M = min(T, N - T + 1); Gi = inverse(T, M, G); F, sol = upto(T, G, M); F1 = upto(T, G, 1)[0]
    O = Orb(T, M); B = O.hidden(); Q = B.T @ (O.w[:, None] * O.left(Gi, O.left(Gi, B)[O.tr])[O.tr]); Q = (Q + Q.T) / 2
    r = B.T @ (O.w * np.array([sol[a, ri[0]] * sol[b, rj[1]] for a, b, c, ri, rj, eq in O.st])); d = 1 / np.sqrt(np.diag(Q))
    return F, F1, r @ (d * np.linalg.lstsq(d[:, None] * Q * d[None, :], d * r, rcond=1e-13)[0]) / (T * (F - F1))**2


def gaussian(T, N, b, eps):  # the cut on whole parts, and the cut under the best covariance I - tau with tau unseen
    M = min(T, N - T + 1); sets = [A for a in range(1, M + 1) for A in itertools.combinations(range(T), a)]; late = sets[T:]
    O = Orb(T, M); B = O.hidden(); B = (B + B[O.tr]) / 2; u, sv, _ = np.linalg.svd(B, full_matrices=False); B = u[:, sv > 1e-9 * sv[0]]
    ix = np.array([[[[O.ix[len(A), len(A2), len(set(A) & set(A2)), (int(i in A), int(i in A2)), (int(j in A), int(j in A2)), int(i == j)] for j in range(T)] for A2 in late] for i in range(T)] for A in late])
    G = gtab(T, N, best_sharing(T, N)[1]); F, sol = upto(T, G, M); F1 = upto(T, G, 1)[0]
    w, v = np.linalg.eigh(np.linalg.inv(np.array([[G[len(A), len(A2), len(set(A) & set(A2))] for A2 in sets] for A in sets]))[T:, T:]); R = v * np.sqrt(w)
    X = (np.linalg.inv(R) @ np.array([[sol[len(A), int(i in A)] for i in range(T)] for A in late])).T.ravel(); X /= np.linalg.norm(X); n = len(X)
    taus = np.array([np.einsum('xm,xiyj,yn->imjn', R, h[ix], R, optimize=True).reshape(n, n) for h in B.T]); taus /= np.linalg.norm(taus, axis=(1, 2))[:, None, None]
    psi, worst = np.linalg.inv(R).T, 0
    for A, p in zip(late, psi):   # each form is unseen: it vanishes on V_A (x) psi against V_A (x) all
        P = np.eye(T); P[np.ix_(A, A)] = 1 / len(A)
        worst = max(worst, np.abs(np.einsum('ai,kimjn,m,jb->kabn', P if not CONTROLS else np.eye(T), taus.reshape(-1, T, len(late), T, len(late)), p, P if not CONTROLS else np.eye(T), optimize=True)).max())
    check(f"{T} of {N}: the forms in use are unseen", worst < 1e-9, "yes" if worst < 1e-9 else "no")
    c1, cl = b * sqrt(F1 / F), b * sqrt(1 - F1 / F); th = 8.9 / c1; q = 1 + th; be = th * cl
    def f(c):
        w, v = np.linalg.eigh(np.eye(n) - np.tensordot(c, taus, 1) / q); p = 1 + q * (1 / w - 1)
        if w.min() <= 0 or p.min() <= 1e-3: return 1e6, 0 * c
        a = v.T @ X; z = v @ (a / p / w)
        return -q / 2 * np.log(w).sum() - np.log(p).sum() / 2 + be * be / 2 * np.sum(a * a / p), -np.tensordot(taus, (v * (q / 2 / (p * w * w) - q / 2 / w)) @ v.T + be * be / 2 * q * np.outer(z, z), 2) / q
    tau = np.tensordot(minimize(f, np.zeros(len(taus)), jac=True, method='L-BFGS-B').x, taus, 1) / q
    def e1(z):
        k = (c1 * c1 / 2 - z) / c1
        return np.clip(np.exp(z + log_ndtr(c1 - k)) - 2 * np.exp(z / 2 - c1 * c1 / 8 + log_ndtr(c1 / 2 - k)) + np.exp(log_ndtr(-k)), 0, None)
    out = []
    for t in (0 * tau, tau):
        w, v = np.linalg.eigh(np.eye(n) - t); a = v.T @ X; lam = 1 / w - 1; prec = 1 + th * lam
        nz = np.random.default_rng(1).standard_normal((100000, n)) @ v; x = (th - 1) * cl * a / prec + nz / np.sqrt(prec)
        Z = cl * x @ a + cl * cl / 2 - (x * x) @ lam / 2 - np.log(w).sum() / 2; lw = np.exp((-((x + cl * a)**2).sum(1) + (nz * nz).sum(1) - np.log(prec).sum()) / 2)
        out.append(exp(-brentq(lambda lg: log(np.mean(e1(lg + Z) * lw) + 1e-300) - log(eps) - lg, -12, -1)))
    return out


def level(moment, eps):  # ln g at which the mean of (sqrt(gR) - 1)_+^2 is eps g, by inversion of ln E R^s, and the order s that decides it
    def error(lg):
        f = lambda s: s * lg + moment(s) - np.log(2 * s * (s - .5) * (s - 1))
        s = minimize_scalar(lambda s: f(s + 0j).real, bounds=(1.5, 60), method='bounded', options={'xatol': 1e-9}).x; top = f(s + 0j).real
        return top + log(quad(lambda y: np.exp(f(s + 1j * y) - top).real, 0, 40, limit=400, epsabs=1e-12)[0] / np.pi), s
    lg = brentq(lambda lg: error(lg)[0] - log(eps) - lg, -8, -1, xtol=1e-12)
    return lg, error(lg)[1]
def invariant(T, N, b, eps, whole=False):
    """The share of attempts that the best invariant unseen tau saves on the cut: to second order off the fixed vectors, at the two ends of its range, and on whole matrices."""
    F, g = best_sharing(T, N); G = gtab(T, N, g); M = min(T, N - T + 1); Gi = inverse(T, M, G); F, sol = upto(T, G, M); F1 = upto(T, G, 1)[0]
    O = Orb(T, M); B = O.hidden(); B = (B + B[O.tr]) / 2; Q = B.T @ (O.w[:, None] * O.left(Gi, O.left(Gi, B)[O.tr])[O.tr])
    keep = np.diag(Q) > 1e-18 * np.diag(Q).max(); B, Q = B[:, keep], Q[np.ix_(keep, keep)]; d = 1 / np.sqrt(np.diag(Q))
    w, v = np.linalg.eigh(d[:, None] * (Q + Q.T) / 2 * d[None, :]); B = B @ (d[:, None] * v[:, w > 1e-11 * w.max()] / np.sqrt(w[w > 1e-11 * w.max()]))   # unseen forms, orthonormal
    idx = [(a, i) for a in range(1, M + 1) for i in (1, 0) if C(T - 1, a - i)]; late = idx[2:]; k = len(late)
    P = T * np.array([[C(T - 1, a - i) * sum(C(a - i, c) * C(T - 1 - a + i, a2 - j - c) * G[a, a2, c + i * j] for c in range(min(a - i, a2 - j) + 1)) for a2, j in idx] for a, i in idx])
    P = P[2:, 2:] - P[2:, :2] @ np.linalg.solve(P[:2, :2], P[:2, 2:]); d = 1 / np.sqrt(np.diag(P)); w, v = np.linalg.eigh(d[:, None] * P * d[None, :])
    R = d[:, None] * v / np.sqrt(w); x = np.linalg.solve(R, np.array([sol[c] for c in late])); x /= np.linalg.norm(x)   # fixed vectors off the first level, orthonormal
    S = np.zeros((k, k, O.n))
    for n, (a, a2, c, ri, rj, eq) in enumerate(O.st): S[late.index((a, ri[0])), late.index((a2, rj[1])), n] = O.w[n]
    u, sv, vt = np.linalg.svd(np.einsum('ai,abn,bj->ijn', R, S @ B, R, optimize=True).reshape(k * k, -1), full_matrices=False)
    L, B = u[:, sv > 1e-7] * sv[sv > 1e-7], B @ vt[sv > 1e-7].T   # the shortest forms for each action on the fixed vectors
    c1, cl = b * b * F1 / F, b * b * (1 - F1 / F); one = lambda t, s: -(s - 1) / 2 * np.log(1 - t) - np.log(1 + (s - 1) * t) / 2
    moment = lambda t, a, rest: lambda s: s * (s - 1) / 2 * (c1 + cl * np.sum(a * a / (1 + (s - 1) * t))) + one(t, s).sum() + rest(s)
    def fixed(y):
        t, v = np.linalg.eigh((L @ y).reshape(k, k)); return t, v, y @ y - t @ t
    cut, s = level(lambda s: s * (s - 1) * b * b / 2, eps); y = np.zeros(L.shape[1])
    for _ in range(4):
        def f(z):
            t, v, r = fixed(z / (s - 1)); A = 1 + (s - 1) * t
            if A.min() <= 1e-3 or t.max() >= .9: return 1e6, 0 * z
            p = v @ (v.T @ x / A); slope = -s * (s - 1)**2 * cl / 2 * np.outer(p, p) + (s - 1) / 2 * (v * (1 / (1 - t) - 1 / A - s * t)) @ v.T
            return moment(t, v.T @ x, lambda s: s * (s - 1) * r / 4)(s), (L.T @ slope.ravel() + s * z / 2) / (s - 1)
        y = minimize(f, y * (s - 1), jac=True, method='L-BFGS-B', options={'ftol': 1e-15, 'gtol': 1e-10}).x / (s - 1)
        t, v, r = fixed(y); lg, s = level(moment(t, v.T @ x, lambda s: s * (s - 1) * r / 4), eps)
    out = [lg] + [level(moment(t, v.T @ x, lambda s: (T - 1) * one(e * sqrt(r / (T - 1)), s)), eps)[0] for e in (-1, 1)]
    if whole:
        sets = [A for a in range(1, M + 1) for A in itertools.combinations(range(T), a)]; A2 = sets[T:]; h = B @ y
        tau = np.array([[[[h[O.ix[len(A), len(Z), len(set(A) & set(Z)), (int(i in A), int(i in Z)), (int(j in A), int(j in Z)), int(i == j)]] for j in range(T)] for Z in A2] for i in range(T)] for A in A2])
        w, v = np.linalg.eigh(np.linalg.inv(np.array([[G[len(A), len(Z), len(set(A) & set(Z))] for Z in sets] for A in sets]))[T:, T:]); R = v * np.sqrt(w)
        X = (np.linalg.inv(R) @ np.array([[sol[len(A), int(i in A)] for i in range(T)] for A in A2])).T.ravel()
        t, v = np.linalg.eigh(np.einsum('xm,xiyj,yn->imjn', R, tau, R, optimize=True).reshape(len(X), len(X)) * (2 if CONTROLS else 1))
        out.append(level(moment(t, v.T @ X / np.linalg.norm(X), lambda s: 0), eps)[0])
    return [100 * (1 - exp(cut - z)) for z in out]


print("A crossed term at n = 6, on random vectors at 3 of 5")
rng = np.random.default_rng(2); T, N, n = 3, 5, 6
Js = list(itertools.combinations(range(N), T - 1)); psi = rng.standard_normal((10, 10)); dual = np.linalg.inv(psi).T; Cm = rng.standard_normal((n, n)); E = rng.standard_normal((n, 10))
J1, J2 = Js.index((2, 3)), Js.index((0, 4))             # they miss the signers {0, 1} and {1, 2}
al1, al2 = np.array([1., -1, 0]), np.array([0., 1, -1] if not CONTROLS else [0., 1, 1]); z = rng.standard_normal((T, n)); worst = 0
for k, J in enumerate(Js):
    A = [h for h in range(T) if h not in J]; P = np.eye(T); P[np.ix_(A, A)] = 1 / len(A)
    def seen(E):   # the mean of the ordered product over the part of z off V_A
        x, y = Cm @ E @ dual[J2], Cm @ E @ dual[J1]
        return (al1 @ P @ z @ x) * (al2 @ P @ z @ y) - (al1 @ P @ al2) * (x @ y)
    worst = max(worst, abs(seen(E + np.outer(rng.standard_normal(n), psi[k])) - seen(E)))
check("no coalition's mean moves with the hidden values along its vector", worst < 1e-9, "under 1e-9" if worst < 1e-9 else "moves")

OFF = 1 if CONTROLS else 0
print("The best chain")
for (T, N), (f, c, l) in (((3, 5), (1.358, 1.349, 1.322)), ((7, 10), (1.671, 1.630, 1.552)), ((13, 19), (2.047, 1.951, 1.797)), ((17, 25), (2.210, 2.083, 1.893))):
    ch = Chains(T, N + OFF); F, g = best_sharing(T, N + OFF); lo, up = ch.least()
    about(f"{T} of {N}: least factor", F, f, .001); about(f"{T} of {N}: best chain on the best sharing", ch.best(g)[0], c, .001)
    check(f"{T} of {N}: least value of the best chain, about {l}", abs(lo / l - 1) < .002 and abs(up / l - 1) < .002, f"{lo:.3f} to {up:.3f}")
print("The unseen share of the square")
shares = {}
for (T, N), a in (((3, 5), .0018), ((7, 10), .0016), ((13, 19), .0011), ((17, 25), .0008)):
    F, F1, shares[T] = share(T, N + 2 * OFF if T < 10 else N - 4 * OFF); about(f"{T} of {N}", shares[T], a, .05)
print("Attempts at b = 0.513 and error 2^-64")
for T, N in ((3, 5), (5, 7), (7, 10)):
    a0, a1 = gaussian(T, N, .513, 2.0 ** (-40 if CONTROLS else -64))
    about(f"{T} of {N}: the cut, printed 83", a0, 82.8, .002); check(f"{T} of {N}: crossed terms gain 0.2%", abs(a1 - 82.63) < .05, f"{a1:.1f}")
print("The gain at b = 0.513 from invariant forms, in percent of the attempts: to second order (its range)")
gains = {}
for (T, N), a in (((3, 5), .20), ((5, 7), .18), ((7, 10), .18), ((13, 19), .12), ((17, 25), .09)):
    x = invariant(T, N, .513, 2.0 ** (-40 if CONTROLS else -64), T < 10); gains[T] = x[3] if T < 10 else x[0]
    if T < 10: check(f"{T} of {N}: whole matrices give {a:.2f}, within 4% of the second order", round(x[3], 2) == a and abs(x[0] / x[3] - 1) < .04, f"{x[3]:.3f} against {x[0]:.3f}")
    if T > 3: check(f"{T} of {N}: the range holds {a:.2f}", x[1] < gains[T] < x[2] and round(gains[T], 2) == a, f"{x[0]:.3f} ({x[1]:.3f} to {x[2]:.3f})")
shares[5] = share(5, 7 + 2 * OFF)[2]; ratio = [gains[T] / 100 / shares[T] for T in gains]
check("at this b and these five sizes the gain is 1.06 to 1.18 times the unseen share", (round(min(ratio), 2), round(max(ratio), 2)) == (1.06, 1.18), ", ".join(f"{x:.2f}" for x in ratio))

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
