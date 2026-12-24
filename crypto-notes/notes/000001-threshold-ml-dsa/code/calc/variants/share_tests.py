#!/usr/bin/env python3
"""Figures for tests on shares of a hidden nonce (no further random secret; boxes).
Run: python3 share_tests.py"""
import math, itertools, random
import numpy as np

N, TAU = 256, 49
S1, S2 = 124000.0, 24500.0

def log2_eta(chi0, r1, r2, blocks=(5, 6)):
    """min over t of exp(t chi0^2) prod (1 + 2 t theta tau^2)^(-n / 2 tau), for every challenge; t keeps all deviations above 2"""
    a1, a2 = 2 * (r1 / S1) ** 2 * TAU ** 2, 2 * (r2 / S2) ** 2 * TAU ** 2
    top = min((S1 ** 2 / 4 - 1) / a1, (S2 ** 2 / 4 - 1) / a2 if blocks[1] else math.inf)
    f = lambda e: math.exp(e) * chi0 ** 2 - N / (2 * TAU) * (blocks[0] * math.log1p(a1 * math.exp(e)) + blocks[1] * math.log1p(a2 * math.exp(e)))
    lo, hi = -5.0, math.log(top)
    for _ in range(80):
        m1, m2 = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        if f(m1) < f(m2): hi = m2
        else: lo = m1
    return min(0.0, f(lo)) / math.log(2)

def least_error(h, p, r1, r2, blocks=(5, 6)):
    """largest eps' that Theorem 1 excludes, over chi0"""
    b = math.sqrt(TAU * N * (blocks[0] * (r1 / S1) ** 2 + blocks[1] * (r2 / S2) ** 2))
    best = 0.0
    for f in np.arange(0.05, 1.0, 0.01):
        chi0 = f * b
        eta = 2.0 ** log2_eta(chi0, r1, r2, blocks)
        if eta >= p: continue
        left = 0.53 * chi0 * (1 - eta / p)
        e = 1e-3
        for _ in range(60):
            e = left / (8 * chi0 + 4 + 8 * h * (1 + math.log(1 / (2 * e * p))))
        best = max(best, e)
    return b, best

def largest_pass(h, eps1, r1, r2, blocks=(5, 6)):
    """log2 of a pass rate that Theorem 1 excludes at error eps1, as small as we can find"""
    best = 0.0
    for k in np.arange(6, 26, 0.02):
        chi0 = 2.0 ** -k
        le = log2_eta(chi0, r1, r2, blocks)
        for gap in np.arange(0.1, 8, 0.1):                # p = 2^gap eta
            lp = le + gap
            if lp < best and 0.53 * chi0 * (1 - 2.0 ** -gap) > eps1 * (8 * chi0 + 4 + 8 * h * (1 - math.log(2 * eps1) - lp * math.log(2))):
                best = lp
    return best

down = lambda x: math.floor(10 * math.log2(x)) / 10
print("Theorem 1: least error in total variation at p = 1/2 and 2^-10; pass rate forced at eps = 2^-64")
rho = math.sqrt(20 / 3)
for name, r1, r2, bl in (("stock key, w open", rho, rho, (5, 6)), ("hard pair (1.41, 6.3), w open", 6.3, 1.41, (5, 6)),
                         ("stock key, first block only", rho, rho, (5, 0)), ("deviation 0.83, first block only", 0.83, 16, (5, 0))):
    for h in (2, 9, 17, 85, 1000):
        b, e1 = least_error(h, 0.5, r1, r2, bl); _, e2 = least_error(h, 2.0 ** -10, r1, r2, bl)
        print(f"  {name}: b {b:.4f}, h {h}: eps' >= 2^{down(e1)}, 2^{down(e2)}; p < 2^{math.ceil(largest_pass(h, 2.0 ** -32 * (1 + 2.0 ** -33), r1, r2, bl))}")
# the constant 0.53
c4 = max((x - 2) / x ** 4 for x in np.arange(2, 6, 1e-5))
print(f"  constant: 1/sqrt(3) - 3 max (x - 2)/x^4 = {1 / math.sqrt(3) - 3 * c4:.4f}")

# The inequality of the proof on small instances: two secrets, F = weight(X) Omega(P) / |F|^f.
def chi(t): return 0.0 if t <= 0 else t * (1 + math.log(1 / t))
def instance(P, pts, f, W, secrets, weights):
    """secrets[a] is a distribution on shared values; returns left and right side for C = first f points"""
    T = len(pts); views = []
    for a in (0, 1):
        J = {}
        for x0, pr in secrets[a].items():
            for co in itertools.product(range(P), repeat=f):
                u = tuple((x0 + sum(b * pow(x, k + 1, P) for k, b in enumerate(co))) % P for x in pts)
                w = weights[a] * pr / P ** f
                for i in range(T): w *= W[i][u[i]]
                J[u] = J.get(u, 0.0) + w
        views.append(J)
    def marg(J, idx):
        m = {}
        for u, w in J.items():
            k = tuple(u[i] for i in idx); m[k] = m.get(k, 0.0) + w
        return m
    def l1(idx):
        m0, m1 = marg(views[0], idx), marg(views[1], idx)
        return sum(abs(m0.get(k, 0) - m1.get(k, 0)) for k in set(m0) | set(m1)), sum(min(m0.get(k, 0), m1.get(k, 0)) for k in set(m0) | set(m1))
    C = list(range(f)); tC, mu = l1(C)
    left = abs(math.log(weights[1] / weights[0])) * mu
    right = tC + sum(2 * chi(tC / 2) + 2 * chi(l1([i])[0] / 2) for i in range(f, T))
    return left, right, sum(views[0].values())
rnd = random.Random(1); worst = 0.0; runs = 0
for P, T, f in ((5, 2, 1), (5, 3, 1), (7, 4, 1), (7, 5, 2), (7, 3, 2)):
    for _ in range(400):
        kind = rnd.random()
        W = [[(rnd.random() ** rnd.choice((0.02, 0.2, 1, 3)) if rnd.random() > 0.2 * (kind < 0.5) else 0.0) for _ in range(P)] for _ in range(T)]
        r = math.exp(rnd.uniform(-1, 1)); wt = (min(1, 1 / r), min(1, r))
        l, rr, p = instance(P, list(range(1, T + 1)), f, W, ({0: 1.0}, {rnd.randrange(1, P): 1.0}), wt)
        runs += 1
        if rr > 0: worst = max(worst, l / rr)
print(f"inequality of the proof on {runs} random small instances: largest left/right = {worst:.3f} (must be at most 1)")
# Control: a further random secret. Shared value v = theta + E mod P, E geometric; points 1, -1 and 2 with arcs.
P, lam = 31, 0.08
E = {e: math.exp(-lam * e) for e in range(P)}; z = sum(E.values()); E = {e: w / z for e, w in E.items()}
def arcs_ok(A, pts, bad):
    for i, j in itertools.combinations(range(len(pts)), 2):
        inv = pow(pts[j] - pts[i], -1, P)
        for u in A[i]:
            for v in A[j]:
                if (u * pts[j] - v * pts[i]) * inv % P in bad: return False
    return True
pts = [1, P - 1, 2]; found = None
for L in range(8, 1, -1):
    for s1 in range(P):
        for s2 in range(P):
            A = [set(range(L)), {(s1 + k) % P for k in range(L)}, {(s2 + k) % P for k in range(L)}]
            if arcs_ok(A, pts, {0}):
                W = [[1.0 if u in a else 0.0 for u in range(P)] for a in A]
                sec = ({e: w for e, w in E.items()}, {(e + 1) % P: w for e, w in E.items()})
                l, rr, p = instance(P, pts, 1, W, sec, (1.0, math.exp(-lam)))
                if p > 0 and (found is None or p > found[2]): found = (l, rr, p, L)
    if found: break
print(f"control, a shared geometric noise: left {found[0]:.5f}, right {found[1]:.1e}, pass {found[2]:.4f} (the inequality fails, as it should)")

# Boxes
print("Theorem 3: radius and bounds for the box of the standard")
G1 = 2 ** 19
def radius(M, rim):
    """largest r with |b| + r |rr - b| <= 1 for all frequencies; inner interval of M points, rims of 'rim' points"""
    x = np.concatenate([np.arange(1e-4, 40, 1e-4)])        # x = M phi / 2
    phi = 2 * x / M
    b = np.sin(x) / (M * np.sin(phi / 2))
    rr = np.cos((M + rim) * phi / 2) * np.sin(rim * phi / 2) / (rim * np.sin(phi / 2))
    near = np.min((1 - np.abs(b)) / np.abs(rr - b))
    far = (1 - math.pi / 80) / (1 + math.pi / 80)           # |b| <= pi / (2 x) beyond x = 40
    return min(near, far)
for M, rim in ((2 * G1 - 392, 1), (2 * G1 - 40, 20), (2 * G1 - 80, 40), (100, 20)):
    print(f"  inner {M}, rim {rim}: radius {radius(M, rim):.5f}")
print(f"  exact: log2 of 1.499^-1280 = {-1280 * math.log2(1.499):.1f}")
m = np.array([1.0])
for _ in range(TAU): m = np.convolve(m, np.ones(9) / 9)
cdf = np.cumsum(m); off = 4 * TAU
def log2_few(n0, d0):
    """chance that fewer than n0 places have |delta| <= d0: |c s1|^2 >= (1281 - n0)(d0 + 1)^2, for every challenge"""
    need = (1281 - n0) * (d0 + 1) ** 2; top = 20 / 3 * TAU ** 2; k = 5 * N / (2 * TAU); ratio = need / (2 * k * top)
    return 0.0 if ratio <= 1 else k * (math.log(ratio) + 1 - ratio) / math.log(2)
for le in (-64, -56, -48):
    best = (1.0,)
    for d0 in range(30, 120, 2):
        for rim in (5, 10, 15, 20, 30, 40):
            if d0 + rim > off: continue
            varpi = cdf[off - d0 - rim]
            for n0 in range(100, 1250, 50):
                few = 2.0 ** log2_few(n0, d0); t0 = rim / G1
                for k in range(2, 12):
                    main = 0.499 ** -k / math.comb(n0, k)
                    amp = 1 + sum(math.comb(k, j) / (math.comb(n0, j) * t0 ** j * (1 - t0) ** (n0 - j)) for j in range(1, k + 1))
                    loss = 4 * 2.0 ** le / varpi * amp
                    if loss < 1:
                        p = (few + main) / (1 - loss)
                        if p < best[0]: best = (p, d0, rim, n0, k, few, main, loss, varpi)
    print(f"  eps = 2^{le}: p <= 2^{math.ceil(10 * math.log2(best[0])) / 10} at d0 {best[1]}, rim {best[2]}, n0 {best[3]}, k {best[4]} (few 2^{math.log2(best[5]):.1f}, main 2^{math.log2(best[6]):.1f}, loss {best[7]:.3f}, varpi 2^{math.log2(best[8]):.1f})")
