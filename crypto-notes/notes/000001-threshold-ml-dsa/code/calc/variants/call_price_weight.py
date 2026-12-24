"""A lower bound for any joint test on an invariant sharing, from a weight that each coalition sees in part (the limit of a flat shift).

Run:  python3 call_price_weight.py              prints the figures and checks each against the text
      python3 call_price_weight.py --controls   changes a premise of each figure; each check must then fail
"""
import itertools
import sys
from fractions import Fraction
from math import comb, exp, log, sqrt

import numpy as np
from scipy.optimize import brentq, linprog
from scipy.special import log_ndtr, ndtri_exp

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.04 * printed, f"{x:.3g}")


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
lQ = lambda x: log_ndtr(-x)
ETA = 1e-4


def tens(T, a):  # invariant tensors K[i, j, l] whose first two slots are constant on A = {0 .. a - 1}
    x = np.array([1.0] * a + [0.0] * (T - a)); R = [x, 1 - x]; I = np.eye(T); out = []
    for x in R:
        out.append(np.einsum('i,ij,il->ijl', x, I, I))
        for y in R:
            out += [np.einsum('i,ij,l->ijl', x, I, y), np.einsum('i,il,j->ijl', x, I, y), np.einsum('j,jl,i->ijl', x, I, y)]
            out += [np.einsum('i,j,l->ijl', x, y, z) for z in R]
    P = np.eye(T); P[:a, :a] = 1 / a
    u, s, vt = np.linalg.svd(np.array([np.einsum('ip,jq,pql->ijl', P, P, t).ravel() for t in out]), full_matrices=False)
    return vt[s > 1e-9 * s[0]].reshape(-1, T, T, T)
def tilde(al, be, ga, u): return exp((al * u * u + 2 * be * u + be * be) / (2 * (1 - al)) + ga) / sqrt(1 - al)   # mean of exp(al y^2/2 + be y + ga), y ~ N(u, 1)


class Late:
    """phi_A: the mean of psi_J over J with S - J = A, off the first level.  w_l: the late part of signer l, with sum |w_l|^2 = 1.
    Terms: (u x phi_A) and K[i, j, l] (e_i x phi_A)(e_j x w_l), in Wick order, times exp(m0 L0 + sigma P_A Ls)."""
    def __init__(s, T, N, g, am, sig):
        s.T, s.am, s.sig = T, am, sig; G = s.G = gtab(T, N, g); M = s.M = min(T, N - T + 1); s.F, s.sol = upto(T, G, M); s.F1 = upto(T, G, 1)[0]
        s.lam = G[1, 1, 1] - G[1, 1, 0]; e = G[1, 1, 0] / (s.lam * (s.lam + T * G[1, 1, 0])); GL = s.GL = np.zeros_like(G); sm = lambda a: a * G[a, 1, 1] + (T - a) * G[a, 1, 0]
        for a, b in itertools.product(range(2, M + 1), repeat=2):
            for c in range(max(0, a + b - T), min(a, b) + 1):
                dot = c * G[a, 1, 1] * G[b, 1, 1] + (a - c) * G[a, 1, 1] * G[b, 1, 0] + (b - c) * G[a, 1, 0] * G[b, 1, 1] + (T - a - b + c) * G[a, 1, 0] * G[b, 1, 0]
                GL[a, b, c] = G[a, b, c] - dot / s.lam + e * sm(a) * sm(b)
        s.first = {a: a * abs(G[a, 1, 1] / s.lam - e * sm(a)) + (T - a) * abs(G[a, 1, 0] / s.lam - e * sm(a)) for a in range(2, M + 1)}
        s.nrm = sqrt(T * (s.F - s.F1)); mu = s.mu = lambda b, i: s.sol[b, i] / s.nrm; R = range(2, M + 1)
        s.wp = {(a, i): sum(mu(b, j) * C(a - i, c) * C(T - 1 - a + i, b - j - c) * GL[a, b, c + i * j] for b in R for j in (1, 0) for c in range(min(a - i, b - j) + 1)) for a in R for i in (1, 0)}
        same = sum(C(T - 1, a - i) * mu(a, i) * s.wp[a, i] for a in R for i in (1, 0)); diff = sum(C(T - 2, a - i - j) * mu(a, i) * s.wp[a, j] for a in R for i in (1, 0) for j in (1, 0))
        s.Gw = np.full((T, T), diff) + (same - diff) * np.eye(T); s.sh0 = s.Gw.sum() / T; s.E = np.ones((T, T)) / T; s.sc = 1 / sqrt(1 - s.sh0)
        s.D = (np.eye(T) - s.E) * s.sc; s.D0 = s.E / sqrt(s.sh0); s.K = {a: tens(T, a) for a in range(2, am + 1)}; s.idx = {}; n = 0
        for a in range(2, am + 1): s.idx[a] = (n, 2 + len(s.K[a])); n += (2 + len(s.K[a])) * len(sig)
        s.n = n
    def data(s, a, A):
        T = s.T; p = np.argsort(np.array(A + [i for i in range(T) if i not in A])); x = np.zeros(T); x[A] = 1; P = np.eye(T); P[np.ix_(A, A)] = 1 / a
        return np.array([x, 1 - x]), s.K[a][:, p][:, :, p][:, :, :, p], (P - s.E) * s.sc, np.where(x > 0, s.wp[a, 1], s.wp[a, 0])
    def parts(s, U, K, f, Y):  # a term read at the point Y: its value, and its slope on phi_A and on the w_l
        yp, yw = Y @ f, Y @ s.Gw; a = np.einsum('kijl,jl->ki', K, yw)
        return np.r_[U @ yp, a @ yp], np.r_[U, a], np.r_[np.zeros((2, s.T, s.T)), np.einsum('kijl,i->kjl', K, yp)]
    def single(s, m0, b0, form):  # means of the base term and of each term against exp(b0 y0) V(ys)
        al, be, ga = form; kap = al / (1 - al); out = []
        for a in range(2, s.am + 1):
            U, K, P, f = s.data(a, list(range(a))); cX = s.parts(U, K, f, s.D)[0]
            for sg in s.sig:
                u = sg * np.sum((P @ s.Gw) * s.D); c = s.parts(U, K, f, (kap * u + be / (1 - al)) * s.D + b0 * s.D0)[0]; c[2:] += kap * cX[2:]
                out.append(C(s.T, a) * tilde(al, be, ga, u) * c)
        e = exp(b0 * m0 + b0 * b0 / 2); return e * tilde(al, be, ga, 0), e * np.concatenate(out)
    def double(s, m0, b0, form, alone=None, scale=1.0):  # the same for products of two terms; alone: one set, with a unit vector for phi_A
        al, be, ga = form; kap = al / (1 - al); T, D = s.T, s.D; sig = [x * scale for x in s.sig]; m0 *= scale
        Q = np.zeros((s.n, s.n)); e0 = exp(m0 * m0 + 2 * b0 * m0 + b0 * b0 / 2); S0 = (m0 + b0) * s.D0
        for a in range(2, s.am + 1):
            U, K, P, f = s.data(a, list(range(a))); o, k = s.idx[a]; ua = np.sum((P @ s.Gw) * D); f = f * (alone != 'first'); U, K = U * scale, K * scale**2
            cX, aX, bX = s.parts(U, K, f, D)
            for b in ([a] if alone else range(a, s.am + 1)):
                o2, k2 = s.idx[b]
                for c in ([a] if alone else range(max(0, a + b - T), a + 1)):
                    U2, K2, P2, f2 = s.data(b, list(range(a - c, a - c + b))); cnt, g = C(T, a) * C(a, c) * C(T - a, b - c), s.GL[a, b, c]; ub = np.sum((P2 @ s.Gw) * D)
                    if alone: cnt, g, f2 = 1, 1.0, f
                    U2, K2 = U2 * scale, K2 * scale**2
                    ip = lambda a1, b1, a2, b2: g * a1 @ a2.T + a1 @ (b2 @ f).T + (b1 @ f2) @ a2.T + (b1 @ s.Gw).reshape(len(a1), -1) @ b2.reshape(len(a2), -1).T
                    dX = lambda a1, b1, f: a1 @ (D @ f) + np.einsum('kjl,jl->k', b1, D @ s.Gw)
                    cX2, aX2, bX2 = s.parts(U2, K2, f2, D)
                    tq = g * (K @ s.Gw).reshape(len(K), -1) @ K2.reshape(len(K2), -1).T + np.einsum('kij,qji->kq', K @ f2, K2 @ f)
                    tq += kap * ip(aX[2:], bX[2:], aX2[2:], bX2[2:]) + 2 * kap * kap * np.outer(cX[2:], cX2[2:]); pp = np.sum((P @ s.Gw) * P2)
                    for (x, sg), (y, sg2) in itertools.product(enumerate(sig), repeat=2):
                        u = sg * ua + sg2 * ub; sh = (kap * u + be / (1 - al)) * D + S0
                        c1, a1, b1 = s.parts(U, K, f, sg2 * P2 + sh); c2, a2, b2 = s.parts(U2, K2, f2, sg * P + sh); c1[2:] += kap * cX[2:]; c2[2:] += kap * cX2[2:]
                        X = np.outer(c1, c2) + ip(a1, b1, a2, b2) + kap * np.outer(dX(a1, b1, f), dX(a2, b2, f2)); X[2:, 2:] += tq
                        Q[o + x * k:o + (x + 1) * k, o2 + y * k2:o2 + (y + 1) * k2] += cnt * exp(sg * sg2 * pp) * tilde(al, be, ga, u) * X
                if b > a: Q[o2:o2 + k2 * len(sig), o:o + k * len(sig)] = Q[o:o + k * len(sig), o2:o2 + k2 * len(sig)].T
        if alone: return e0 * (Q + Q.T) / 2
        d0, d = s.single(m0, b0 + m0, form); fix = e0 / exp((b0 + m0) * m0 + (b0 + m0)**2 / 2)
        return fix * d0, fix * d, e0 * (Q + Q.T) / 2


def majorant(chi, K, t, u0, wid):  # E[exp(-chi Y) | Y > k] <= H0 + H1 nu^t + H2 nu for nu = Q(k)/Q(K) <= ETA/Q(K), at the worse ends of a grid
    k = np.linspace(-ndtri_exp(log(ETA)), K + 14, 6001); u = lQ(k) - lQ(K); m = np.exp(chi * chi / 2 + lQ(k + chi) - lQ(k))
    A = np.c_[np.ones(len(k) - 1), np.exp(t * (u[1:] - u0)), np.exp(u[1:] - u[0])] / m[:-1, None]; x = np.linspace(-2, 2, 9); w = np.exp(-x * x / 2)
    H = linprog([1, w @ np.exp(t * wid * x) / w.sum(), w @ np.exp(u0 + wid * x - u[0]) / w.sum() + 1e-9], A_ub=-A, b_ub=-np.ones(len(A)), bounds=[(0, None)] * 3).x
    H /= min(1, (A @ H).min())
    return max(H[0], m[-1]), H[1] * exp(-t * u0), H[2] * exp(-u[0])
def bound(L, b0, eps, K, m0, ms, v, t):
    T = L.T; b = T * b0 * sqrt(L.F); th = 1 - L.F1 / L.F; c1, c0, cs = b * sqrt(1 - th), b * sqrt(th * L.sh0), b * sqrt(th * (1 - L.sh0))
    H0, H1, H2 = majorant(c1, K, t, (m0 * m0 + ms * ms) / 2, sqrt(m0 * m0 + ms * ms))
    form = lambda p: (p * m0 - c0, (p * (1 - 1 / v), p * ms / v - cs, p * (-log(v) / 2 - ms * ms / (2 * v) - m0 * m0 / 2)))   # mu^p exp(-c0 y0 - cs ys)
    const = 0; lin = 0; Q = 0
    for H, x in ((H0, 0.0), (H1, t)):
        cc = (1 + x)**2 / 4; b_, f = form(1 + x); s0, s1 = L.single(m0, *form(x)); d0, d1, QQ = L.double(m0, *form(x - 1))
        const += H * ((cc - x) * tilde(*f, 0) * exp(b_ * b_ / 2) + (1 + x - 2 * cc) * s0 + cc * d0); lin = lin + H * ((1 + x - 2 * cc) * s1 + 2 * cc * d1); Q = Q + H * cc * QQ
    d0, d1, QQ = L.double(m0, *form(0)); H3 = H2 + exp(c1 * c1 / 2 + lQ(K)) / (4 * ETA); const += H3 * d0; lin = lin + 2 * H3 * d1; Q = Q + H3 * QQ
    dd = 1 / np.sqrt(np.diag(Q)); x = -dd * np.linalg.solve(dd[:, None] * Q * dd[None, :] + 1e-9 * np.eye(L.n), dd * lin / 2)
    I = exp(-b * b / 2) * (const + lin @ x + x @ Q @ x)
    sp = 1.1; sc = sqrt(2 * sp - 1); Ql, Qf = (L.double(m0, 0, (0, 0, 0), a, sc) for a in ('late', 'first')); tot = 0
    for a in range(2, L.M + 1):
        if a <= L.am:
            o, k = L.idx[a]; sl = slice(o, o + k * len(L.sig)); tot += C(T, a) * (sqrt(x[sl] @ Ql[sl, sl] @ x[sl]) + L.first[a] * sqrt(x[sl] @ Qf[sl, sl] @ x[sl]))
        tot += C(T, a) * (1 + L.first[a]) * abs(a * L.mu(a, 1) + (T - a) * L.mu(a, 0)) / sqrt(T * L.sh0) * m0 * sc * sqrt(1 + (m0 * sc)**2) * exp((m0 * sc)**2 / 2)
    x1 = exp(-lQ(K) / 2) * (1 + sqrt(ETA)) * sqrt(T * eps / L.lam); x2 = 2 * sqrt(eps / I) * exp((sp / (sp - 1) - 1) * b * b / 4) * tot
    return max(0, 1 - x1) * max(0, 1 - x1 - x2) / I, x2
def one(T, b, lam, eps, drop=False):  # one level; drop: without the factor exp(-b^2/2), as the printed bounds
    K = np.arange(4, 10, .01); x = (1 + np.exp(-lQ(K) / 2)) * sqrt(T * eps / lam)
    return np.max(np.clip(1 - x, 0, 1)**2 / np.exp(lQ(K + b) - lQ(K) + drop * b * b / 2))
def cut(b, eps):  # attempts of the cut on whole parts, from the closed form of its error
    err = lambda lg: exp(lg + lQ((k := (b * b / 2 - lg) / b) - b)) - 2 * exp(lg / 2 - b * b / 8 + lQ(k - b / 2)) + exp(lQ(k)) - eps * exp(lg)
    return exp(-brentq(err, -9.6 * b - 1, -3 * b))


print("The closed forms against sampling, at 4 of 6")
T, N = 4, 6; L = Late(T, N, best_sharing(T, N)[1], 3, [0, .4]); sets = [list(A) for a in (2, 3) for A in itertools.combinations(range(T), a)]
w, v = np.linalg.eigh(np.array([[L.GL[len(A), len(B), len(set(A) & set(B))] for B in sets] for A in sets])); phi = v * np.sqrt(w)
W = np.array([[L.mu(len(A), int(l in A)) for A in sets] for l in range(T)]) @ phi; rng = np.random.default_rng(3); x = rng.standard_normal((400000, T, len(sets))); co = rng.standard_normal(L.n) / 6
m0, b_, form = .3, -.2, (-.3, .1, 0); xw = x @ W.T; lin = lambda X: np.einsum('njl,jl->n', xw, X); nu = np.exp(m0 * lin(L.D0) - m0 * m0 / 2)
for A, p in zip(sets, phi):
    U, K, P, f = L.data(len(A), A); o, k = L.idx[len(A)]
    for i, sg in enumerate(L.sig):
        X = m0 * L.D0 + sg * P; c = co[o + i * k:o + (i + 1) * k]; a1 = x @ p - X @ f; a2 = xw - X @ L.Gw; Kc = np.tensordot(c[2:], K, 1)
        nu += (a1 @ (c[:2] @ U) + np.einsum('ijl,ni,njl->n', Kc, a1, a2, optimize=True) - (0 if CONTROLS else np.einsum('iil,l->', Kc, f))) * np.exp(lin(X) - np.sum((X @ L.Gw) * X) / 2)
V = np.exp(b_ * lin(L.D0) + form[0] * lin(L.D)**2 / 2 + form[1] * lin(L.D)); d0, d1, Q = L.double(m0, b_, form); s0, s1 = L.single(m0, b_, form)
about("the weight has mean 1", nu.mean(), 1, .01); about("first moment", (nu * V).mean(), s0 + s1 @ co, .01); about("second moment", (nu * nu * V).mean(), d0 + 2 * d1 @ co + co @ Q @ co, .02)

T, N, b0, EPS = 17, 25, .02028, 2.0 ** (-52 if CONTROLS else -64); F, g = best_sharing(T, N); nU, d, _ = johnson(T, N)
L = Late(T, N, g, 7, [0, .5, 1, 1.5, 2, 2.5]); th = 1 - L.F1 / L.F
print("17 of 25, the best sharing")
off = 0
for a in range(2, L.am + 1):   # each term of the weight reads the responses only on V_A
    U, K_, P, f = L.data(a, list(range(a))); P = P / L.sc + L.E if not CONTROLS else np.eye(T) - L.E
    off = max(off, np.abs(U @ P - U).max(), np.abs(np.einsum('ip,jq,kpql->kijl', P, P, K_, optimize=True) - K_).max())
check("the terms of the weight lie in the view of their coalitions", off < 1e-9, "yes" if off < 1e-9 else "no")
about("control: T = N = 17 with the factor dropped, printed 15.1 at ML-DSA's sizes", one(T, T * b0, 1, EPS, True), 15.1, .02)
about("control: the root of F put in, the same, printed 59", one(T, T * b0 * sqrt(F), 1, EPS, True), 59.2, .02)
G1 = gtab(T, N + CONTROLS, best_sharing(T, N + CONTROLS)[1])[1, 1]   # products of the first level: two signers, one signer
about("lambda, the least eigenvalue of the first level at unit diagonal", np.linalg.eigvalsh(np.where(np.eye(T), 1, G1[0] / G1[1]))[0], .484, .002)
for sc, pr in ((1, (49.9, 57, 65, 68, 62, 54.9, 82.5)), (.86, (28, 31.5, 35, 36.6, 34, 31, 43.1))):
    for name, f, lam, a in (("first level", L.F1, L.lam, pr[0]), ("best chain 2.083 put in", 2.083, L.lam, pr[1]), ("root put in", F, L.lam, pr[2]), ("root put in, independent parts", F, 1, pr[3])):
        about(f"{name}, {sc} b0", one(T, T * b0 * sc * sqrt(f), lam, EPS), a, .015)
    K = 7.95 if not CONTROLS else 6.85; a, x2 = bound(L, b0 * sc, EPS, K, K * sqrt(th * L.sh0), .75 * K * sqrt(th * (1 - L.sh0)), 1.3, .075 * sc)
    about(f"the same with the factor dropped, {sc} b0", a * exp(-(T * b0 * sc)**2 * F / 2), pr[5], .015)
    at_least(f"any test, {sc} b0", a, pr[4]); check(f"late error under 1e-5, {sc} b0", x2 < 1e-5, "yes" if x2 < 1e-5 else "no")
    about(f"the cut on whole parts, {sc} b0, b = {T * b0 * sc * sqrt(F):.4f}", cut(T * b0 * sc * sqrt(F), EPS), pr[6], .001)
print("17 of 25, other invariant Gram matrices")
ws = g * d / nU; wm = np.array([44, 113, 124, 127, 138, 108, 115, 81, 84, 65]) / 999
for name, w in (("0.6 of the way to the least best chain", .4 * ws + .6 * wm), ("least of a rough form of the bound", np.array([43, 166, 121, 102, 92, 86, 84, 85, 92, 130]) / 1001)):
    L = Late(T, N, w * nU / d, 8, [0, .6, 1.2, 1.8, 2.4]); K = 7.98 if not CONTROLS else 6.85
    at_least(f"{name}, factor {L.F:.2f}", bound(L, b0, EPS, K, 1.05 * K * sqrt((1 - L.F1 / L.F) * L.sh0), 1.8, 1.3, .08)[0], 60)

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
