"""Numbers of the bound on short sharings with few vectors for each party, and of the simple class on few seeds.

Run:  python3 call_price_vectors.py              prints the figures and checks each against the text
      python3 call_price_vectors.py --controls   changes a premise of most figures, and else the figure or its target; each check must then fail
"""
import itertools
import sys
import warnings
from fractions import Fraction as Fr
from math import comb, log

import numpy as np
from scipy.optimize import brentq, linprog, minimize, nnls

warnings.filterwarnings("ignore")
CONTROLS = "--controls" in sys.argv
UP = 1 if CONTROLS else 0
failed, count = [], 0
C = lambda n, k: comb(n, k) if 0 <= k <= n else 0
eb = lambda n, k, u, r: sum((-1) ** s * C(r, s) * C(k - r, u - s) * C(n - k - r, u - s) for s in range(u + 1))
EPS = np.geomspace(1e-6, 1e3, 600)


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def excess(N, m, d, i, pi, c):
    """ln of the right side over the left side of Lemma 2, at the best epsilon; with that epsilon."""
    q = m + i
    gain = (1 - c / q) * np.log(EPS) + c / q * np.log(EPS + q) - np.log(N * d + EPS * (N * d - m + 2))
    return sum(log((N - t) / (N - t - c)) for t in range(N - q)) + log(pi) + gain.max(), EPS[gain.argmax()]


def kernel(m, i, l):
    """Entries by distance of the projector on level l of the m-subsets of a set of m + i."""
    q = m + i
    return [Fr((C(q, l) - C(q, l - 1)) * eb(q, m, u, l), C(q, m) * C(m, u) * C(i, u)) for u in range(min(m, i) + 1)]


class Program:
    def __init__(s, T, N, most):
        s.T, s.N, s.m = T, N, N - T + 1
        m, k, n = s.m, s.m - 1, N - 1
        s.R, s.J = min(k, n - k) + 1, min(m, N - m) + 1
        s.d1 = [C(n, r) - C(n, r - 1) for r in range(s.R)]
        s.d0 = [C(N, j) - C(N, j - 1) for j in range(s.J)]
        s.exact = [sum(Fr(eb(n, k, u, r), 1 + u) for u in range(k + 1)) * s.d1[r] / C(n, k) for r in range(s.R)]
        s.A = np.array([float(x) for x in s.exact])
        s.al = np.array([(m - r) / (N - 2 * r) for r in range(s.R)])
        s.W = []
        for i in range(min(most, T - 2, m) + 1):
            kap, sc = kernel(m, i, i), Fr(C(N, m), C(N, m + i) * C(m + i, m))
            lift = lambda nn, kk, r: float(sc * sum(x * C(N - m - u, i - u) * eb(nn, kk, u, r) for u, x in enumerate(kap)))
            s.W.append((np.array([lift(N, m, j) for j in range(s.J)]), np.array([lift(n, k, r) for r in range(s.R)])))

    def caps(s, g):
        """B with y <= B gamma for all gamma, tight at g."""
        B = np.zeros((s.R, s.J))
        for r in range(s.R):
            if r + 1 < s.J and s.al[r] < 1 - 1e-12:
                a, b = s.al[r] * s.d0[r] / g[r], (1 - s.al[r]) * s.d0[r + 1] / g[r + 1]
                B[r, r], B[r, r + 1] = s.N * s.d1[r] * a / g[r] / (a + b) ** 2, s.N * s.d1[r] * b / g[r + 1] / (a + b) ** 2
            else:
                B[r, r] = s.N * s.d1[r] / s.al[r] / s.d0[r]
        return B

    def cut(s, d, i, g, y):
        """The tangent alpha.y <= beta.gamma of Lemma 2 at (g, y), and the excess there."""
        N, m, (w, w1) = s.N, s.m, s.W[i]
        q, pi = m + i, g @ w
        c = min(max(y @ w1 / pi, 1e-6), q + .9)
        ex, e = excess(N, m, d, i, pi, c)
        slope = sum(1 / (N - t - c) for t in range(N - q)) + log((e + q) / e) / q
        return slope * w1, (slope * c - ex - 1) * w + pi, ex

    def solve(s, d):
        """A lower value from multipliers, and the value of the program."""
        n0 = s.J
        cons = [{"type": "eq", "fun": lambda z: 1 - np.exp(z[:n0]).sum()},
                {"type": "ineq", "fun": lambda z: np.log(s.caps(np.exp(z[:n0])) @ np.exp(z[:n0])) - z[n0:]}]
        if d:
            cons.append({"type": "ineq", "fun": lambda z: np.array([-s.cut(d, i, np.exp(z[:n0]), np.exp(z[n0:]))[2] for i in range(len(s.W))])})
        g = np.ones(n0) / n0
        z = np.r_[np.log(g), np.log(s.caps(g) @ g / 4)]
        for _ in range(2):
            res = minimize(lambda z: s.m * np.sum(s.A ** 2 / np.exp(z[n0:])), z, method="SLSQP", constraints=cons, options=dict(maxiter=400, ftol=1e-11))
            z = res.x
        g, y = np.exp(z[:n0]), np.exp(z[n0:])
        s.best = g
        cs = [c for c in (s.cut(d, i, g, y) for i in range(len(s.W))) if c[2] > -1e-3] if d else []
        left = np.c_[np.eye(s.R), np.array([c[0] for c in cs]).reshape(-1, s.R).T]
        right = np.r_[s.caps(g), np.array([c[1] for c in cs]).reshape(-1, n0)].T
        x = nnls(np.r_[np.c_[left, np.zeros(s.R)], np.c_[right, -np.ones(n0)]], np.r_[s.A ** 2 / y ** 2, np.zeros(n0)])[0][:-1]
        return s.m * (s.A @ np.sqrt(left @ x)) ** 2 / (right @ x).max(), res.fun


def levels(n, k):
    sets = list(itertools.combinations(range(n), k))
    dist = np.array([[k - len(set(a) & set(b)) for b in sets] for a in sets])
    return sets, [np.array([float(Fr((C(n, r) - C(n, r - 1)) * eb(n, k, u, r), C(n, k) * C(k, u) * C(n - k, u))) if u <= n - k else 0. for u in range(k + 1)])[dist] for r in range(min(k, n - k) + 1)]


def whole(T, N, a, bases, d):
    """All steps on whole matrices: mean factor, worst defect of the identities, least room in the caps and in Lemma 2, dimension."""
    m, prog = N - T + 1, Program(T, N, 2)
    proj = lambda B: B @ np.linalg.pinv(B, rcond=1e-10)
    Pi = [proj(B) for B in bases]
    xs, E0 = levels(N, m)
    psi = []
    for x in xs:
        r = a - proj(np.hstack([bases[j] for j in range(N) if j not in x])) @ a
        psi.append(r / (r @ r))
    psi = np.array(psi)
    scale = np.linalg.norm(psi, axis=1).max()
    psi, a = psi / scale, a * scale
    pad = np.c_[psi, np.sqrt(np.maximum(0, 1 - (psi ** 2).sum(1)))]
    os_, E1 = levels(N - 1, m - 1)
    F, tr, y = 0, np.zeros(len(E1)), np.zeros(len(E1))
    for h in range(N):
        name = [p for p in range(N) if p != h]
        V = np.array([Pi[h] @ np.linalg.pinv(sum(Pi[j] for j in range(N) if j not in {name[p] for p in o}), rcond=1e-10) @ a for o in os_])
        Ph = np.array([Pi[h] @ psi[xs.index(tuple(sorted([name[p] for p in o] + [h])))] for o in os_])
        F += (V ** 2).sum() / (N * len(os_))
        for r, E in enumerate(E1):
            tr[r] += np.trace(E @ V @ Ph.T)
            y[r] += np.trace(Ph.T @ E @ Ph) / len(xs)
    gam = np.array([np.trace(E @ pad @ pad.T) for E in E0]) / len(xs)
    room = min((prog.caps(g) @ gam - y).min() for g in (np.maximum(gam, 1e-9), np.ones(len(gam))))
    ex = max(excess(N, m, d, i, gam @ w, y @ w1 / (gam @ w))[0] for i, (w, w1) in enumerate(prog.W))
    return F, np.abs(tr / (N * len(os_)) - prog.A).max(), room, ex, np.linalg.matrix_rank(np.hstack(bases), tol=1e-8)


def simple(T, N, n, form, once=False):
    """The simple class on n seeds beside pair keys. form: largest (the largest group in each set), each (for each member, with all sizes t). once: one holder stores a seed."""
    m = N - T + 1
    sizes, idx, rows = list(range(3, m + 1)), [(z, g) for z in range(3, m + 1) for g in range(3, z + 1)], []
    for c, (z, g) in enumerate(idx):
        nn, k = N - z, m - z
        for t in ([k] if form == "largest" else range(k, nn + 1)):
            w = lambda e: 1 if e == 0 else C(t, e) / C(nn, e) / (t - k + 1)
            meet = (lambda j: C(z, j)) if form == "largest" else (lambda j: C(z - 1, j - 1))
            rows.append(np.r_[[-sum(meet(j) * C(nn, s - j) * w(s - j) for j in range(g, min(s, z) + 1) if s - j <= k) for s in sizes], np.eye(len(idx))[c]])
    rows.append(np.r_[[C(N - 1, s - 1) / (s if once else 1) for s in sizes], np.zeros(len(idx))])
    gain = np.r_[np.zeros(len(sizes)), [(g - 1) ** -.5 - g ** -.5 for _, g in idx]]
    res = linprog(-gain, A_ub=np.array(rows), b_ub=np.r_[np.zeros(len(rows) - 1), n], bounds=(0, 1))
    return (1 + (m - 1) / 2 ** .5 + res.fun) ** 2 / m


def rows(T, N, most, cells):
    prog = Program(T + UP, N, most)
    for d, v in cells:
        low, up = prog.solve(d)
        check(f"{T} of {N}, " + (f"d = {d}" if d else ("control, " if N < 100 else "") + "no limit on d") + f": {v}", v <= low + .005 * (N == 5) < v + .01 and up < 1.001 * low, f"{low:.4f} to {up:.4f}")


check("shares of the trace are (N - 2r)/mT", all(x == Fr(N - 2 * r + UP, (N - T + 1) * T) for T, N in ((3, 5), (7, 10), (17, 25), (9, 25), (67, 100)) for r, x in enumerate(Program(T, N, 0).exact)), "exact at five sizes")
rows(3, 5, 0, [(0, 1.36)])
rows(7, 10, 2, [(0, 1.67), (1, 2.00), (2, 1.68)])
rows(17, 25, 3, [(0, 2.21), (1, 3.45), (2, 2.79), (4, 2.46), (8, 2.34), (16, 2.27), (32, 2.23), (64, 2.21), (100, 2.21)])
rows(67, 100, 2, [(0, 2.94), (1, 9.00), (100, 4.45), (4000, 3.77), (10 ** 5, 3.47), (10 ** 7, 3.21)])

rng = np.random.default_rng(1)
worst, tight = [], []
for T, N in ((3, 5), (4, 6), (3, 6), (4, 7)):
    m = N - T + 1
    xs = list(itertools.combinations(range(N), m))
    mix = np.eye(len(xs)) + .2 * rng.normal(size=(len(xs), len(xs)))
    cases = [("pieces", mix.sum(1), [mix[:, [k for k, x in enumerate(xs) if h in x]] for h in range(N)], C(N - 1, m - 1))]
    cov = rng.normal(size=(T, T)) + 2 * np.eye(T)
    ang = np.pi * (np.arange(N + 1) + .1 * rng.normal(size=N + 1)) / (N + 1)
    pts = cov @ np.array([np.cos(ang) ** (T - 1 - e) * np.sin(ang) ** e for e in range(T)])
    cases.append(("points", pts[:, 0], [pts[:, [h + 1]] for h in range(N)], 1))
    mono = [(e, f) for e in range(T) for f in range(T - e)]
    cov = rng.normal(size=(len(mono), len(mono))) * .3 + np.eye(len(mono))
    value = lambda p: cov @ np.array([p[0] ** e * p[1] ** f for e, f in mono])
    lines = [(np.cos(t), np.sin(t)) for t in 2 * np.pi * (np.arange(N) + .2 * rng.normal(size=N)) / N]
    cases.append(("lines", value((0, 0)), [np.array([value((u - s * v, v + s * u)) for s in np.linspace(-1, 1, T)]).T for u, v in lines], T))
    prog = Program(T, N, 0)
    least = prog.solve(0)[0]
    root = sum((g * len(xs) / dj) ** -.5 * E for g, dj, E in zip(prog.best, prog.d0, levels(N, m)[1]))
    cases.append(("best", root.sum(1), [root[:, [k for k, x in enumerate(xs) if h in x]] for h in range(N)], C(N - 1, m - 1)))
    for name, a, bases, d in cases:
        d = 1 if CONTROLS else d  # the control claims one vector for each party
        F, defect, room, ex, dim = whole(T, N, a, bases, d)
        if name == "best":
            tight.append(max(abs(F / least - 1), abs(room), (N * d - m + 1 < dim) * 1.))
        worst.append((F / Program(T, N, 2).solve(d)[0], defect, room, ex, N * d - m + 1 - dim))
w = np.array(worst)
check("whole matrices, 16 sharings: the factor lies over the bound", w[:, 0].min() >= 1 - 1e-4, f"least ratio {w[:, 0].min():.2f}")
check("whole matrices: identities, caps and dimension", w[:, 1].max() < 1e-6 and w[:, 2].min() > -1e-6 and w[:, 4].min() >= 0, "within 1e-6" if max(w[:, 1].max(), -w[:, 2].min()) < 1e-6 and w[:, 4].min() >= 0 else "off")
check("whole matrices: Lemma 2 holds", w[:, 3].max() <= 0, f"largest excess {w[:, 3].max():.2f}")
check("whole matrices: the best sharing meets the program and its caps", max(tight) < 1e-3, "within 1e-3" if max(tight) < 1e-3 else "off")
xs = list(itertools.combinations(range(6), 3))
ex = whole(4, 6, np.ones(20), [np.eye(20)[:, [k for k, x in enumerate(xs) if h in x]] for h in range(6)], 10 - UP)[3]
check("independent pieces meet Lemma 2", -1e-4 < ex <= 1e-9, "within 1e-4" if abs(ex) < 1e-4 else "off")

v = simple(17 + UP, 25, 276, "largest")
check("control, simple class at 276 seeds as printed: 3.14", abs(v - 3.137) < .002, f"{v:.3f}")
for n, p in ((0, 4.92), (24, 4.05), (276, 3.27), (2024, 2.85), (10626, 2.65), (42504, 2.56), (735471, 2.45)):
    v = simple(17 + UP, 25, n, "each")
    check(f"simple class, {n} seeds: {p}", p <= v < p + .01, f"{v:.3f}")
v = simple(17 + UP, 25, 276, "each", True)
check("simple class, 276 stored strings, each set stored once: 2.88", 2.88 <= v < 2.89, f"{v:.3f}")


def first(T, N, d):
    """The lower value m / c from the proof of Theorem 3 (i) at the best finite epsilon: Lemma 2 at i = 0, with no new coordinate."""
    m, e = N - T + 1, np.geomspace(1e-3, 1e3, 20001)
    over = lambda c: sum(log((N - t) / (N - t - c)) for t in range(N - m)) + ((1 - c / m) * np.log(e) + c / m * np.log(e + m) - np.log(N * d + e * (N * d - m + 1))).max()
    return m / brentq(over, .01, m)


v = [first(17 + UP, 25, d) for d in (1, 2)]
check("17 of 25, d = 1 and 2, from the proof of (i) at a finite epsilon: 3.50 and 2.80", 3.5 <= v[0] < 3.51 and 2.8 <= v[1] < 2.81, f"{v[0]:.4f}, {v[1]:.4f}")
prog = Program(17 + UP, 25, 9)
prog.solve(0)
g = prog.best
y, ends = prog.caps(g) @ g, []
for i, (w, w1) in enumerate(prog.W):  # at the least point with no limit on d: the d that Lemma 2 asks, the d that counting asks, and the same at pi = 1
    pi = g @ w
    c = y @ w1 / pi
    counted = c * np.prod([(25 - t) / (25 - t - c) for t in range(25 - prog.m - i)]) / 25
    asked = lambda d: excess(25, prog.m, d, i, pi, c)[0]
    ends.append((brentq(asked, 1, 1e5) if asked(1) > 0 else 1, pi * counted, counted, pi, c, i))
d, by_count, here, pi, c, i = max(ends)
check("Lemma 2 binds up to d = 66, and from there on the program gives its value with no limit on d", int(d) == 66, f"{d:.1f} at i = {i}")
check("there pi is 0.23, and counting asks 2.7 times the vectors", round(pi, 2) == .23 and round(by_count / d, 1) == 2.7, f"{pi:.3f}, {by_count:.0f} for {d:.1f}, and {here:.0f} at pi = 1")
d, by_count, v, pi, c, i = max(ends, key=lambda x: x[2])
check("with both losses gone the method ends near 840 vectors", abs(v / 840 - 1) < .01, f"{v:.0f} at i = {i}, where c = {c:.2f}, pi = {pi:.3f}, and counting asks {by_count:.0f} for {d:.1f}")

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
