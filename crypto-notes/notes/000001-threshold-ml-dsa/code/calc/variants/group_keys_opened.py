"""What public vectors gain: rests from seeds of groups of at most h parties that may subtract opened sums of degree at most e.

Run: python3 group_keys_opened.py   (proofs/glaze-group-keys.md, Table 6)
A draw has a group H and a label W. An opened sum adds the draws of one kind over H >= P and W >= R, with |P| + |R| <= e, and any combination of such
sums that shows nothing of the hidden direction may be opened. Kinds with no holder stand for a dealer's noise. All is reduced to orbits of the stabiliser of (S, i).
"""
from itertools import product
from math import comb, sqrt
import numpy as np
from scipy.linalg import null_space, orth

from group_keys_bound import solve

C = lambda n, k: comb(n, k) if 0 <= k <= n else 0


def factor(T, N, kinds, e, turns=5000, against=()):
    k, m, s = N - T, N - T + 1, T - 1
    orb, kind = [], []
    for a, (g, w) in enumerate(kinds):
        for hi, wi in ((0, 0), (1, 0), (0, 1)):
            for hs in range(g - hi + 1):
                for ws in range(w - wi + 1):
                    o = (hi, hs, g - hi - hs, wi, ws, w - wi - ws)
                    n = C(s, hs) * C(s - hs, ws) * C(k, o[2]) * C(k - o[2], o[5])
                    if n and min(o) >= 0:
                        orb.append((o, n)), kind.append(a)
    kind, root = np.array(kind), np.sqrt([float(n) for _, n in orb])
    xs = [(xi, xS, m - xi - xS) for xi in (0, 1) for xS in range(min(s, m - xi) + 1) if 0 <= m - xi - xS <= k]
    psi = np.array([[(o[0] + o[3] <= xi) * C(xS, o[1]) * C(xS - o[1], o[4]) * C(xy, o[2]) * C(xy - o[2], o[5]) for o, _ in orb] for xi, xS, xy in xs], float) / root
    for a, (g, w) in enumerate(kinds):
        if a in against:  # a label that must miss the honest set
            for c in np.flatnonzero(kind == a):
                o = orb[c][0]
                psi[:, c] = [C(1 - xi, o[3]) * C(s - xS, o[4]) * C(k - xy, o[5]) / root[c] for xi, xS, xy in xs]
    goal = np.array([xi / (xi + xS) for xi, xS, _ in xs])
    A = np.array([C(s, w) if a in against else C(m, g) * C(m - g, w) for a, (g, w) in enumerate(kinds)], float)
    own = np.array([o[0] == 1 for o, _ in orb])
    rows = np.array([xi == 1 for xi, _, _ in xs])
    U = np.zeros((int((~own).sum()), 0))
    if e >= 0:
        cols = []
        for a in range(len(kinds)):
            mine, part = kind == a, []
            table = np.array([o for o, _ in orb])[mine]
            for p in product((0, 1), range(e + 1), range(e + 1), (0, 1), range(e + 1), range(e + 1)):
                if sum(p) <= e:
                    v = np.prod([[float(C(x, y)) for x in table[:, c]] for c, y in enumerate(p)], axis=0) * root[mine]
                    if v.any():
                        part.append(v / np.linalg.norm(v))
            basis = orth(np.array(part).T, 1e-11)
            full = np.zeros((len(orb), basis.shape[1]))
            full[mine] = basis
            cols.append(full)
        B = np.hstack(cols)
        row = psi @ B
        U = (B @ null_space(row / np.linalg.norm(row, axis=1)[:, None], 1e-11))[~own]
        U = orth(U, 1e-9) if U.size and np.abs(U).max() > 1e-12 else U[:, :0]
    Po, K, g = psi[rows][:, own], psi[rows][:, ~own] @ U, goal[rows]
    ko, kn = kind[own], kind[~own]
    Ms = [Po[:, ko == a] @ Po[:, ko == a].T / A[a] for a in range(len(kinds))]
    Gs = [U[kn == a].T @ U[kn == a] * A[a] for a in range(len(kinds))]
    eta = np.ones(len(kinds)) / len(kinds)
    low, up = 0, float("inf")
    for _ in range(turns):
        M = sum(x * y for x, y in zip(eta, Ms))
        if U.shape[1]:
            H = sum(y / x for x, y in zip(eta, Gs))
            HK = np.linalg.solve(H, K.T)
            M = M + K @ HK
        d = np.sqrt(np.diag(M))
        lam = np.linalg.solve(M / np.outer(d, d), g / d) / d
        zeta = HK @ lam if U.shape[1] else np.zeros(0)
        part = np.array([sqrt(max(eta[a] ** 2 * lam @ Ms[a] @ lam + zeta @ Gs[a] @ zeta, 0)) for a in range(len(kinds))])
        F = g @ lam
        low, up = max(low, F * F / ((part / eta) ** 2).max()), min(up, F)      # a certified lower value, and the best upper value
        if up - low < 2e-6 * up:
            break
        eta = np.maximum(part / part.sum(), 1e-9)
    return up, up / low - 1


if __name__ == "__main__":
    print("1. Control: pieces alone at 7 of 25 with a dealer's noisy sums of all degrees up to e; printed 4,946, then 62, 8.6, 3.2, 2.28, 2.12")
    every = [factor(7, 25, [(19, 0)] + [(0, w) for w in range(e + 1)], e, against=range(1, e + 2))[0] for e in (-1, 1, 2, 3, 4, 5)]
    alone = [factor(7, 25, [(19, 0), (0, e)], e, against=(1,))[0] for e in (1, 2, 3, 4, 5)]
    ok = all(abs(x / y - 1) < 0.01 for x, y in zip(every, (4946, 62, 8.6, 3.2, 2.28, 2.12))) and all(x > 1.1 * y for x, y in zip(alone[1:], every[2:]))
    print("  ", ", ".join("%.4g" % x for x in every))
    print("   sums of degree e only, which miss the printed figures:", ", ".join("%.4g" % x for x in alone))
    print("2. T of N, h | no opened sums; degree 0; 1; 2; 3 | with a dealer's noise, degree 0; 1; 2; 3")
    for T, N, hs in ((7, 10, (1, 2, 3, 4)), (13, 19, (1, 2, 3, 7)), (17, 25, (1, 2, 3, 4, 5, 9))):
        m = N - T + 1
        for h in hs:
            kinds = [(g, 0) for g in range(1, h)] + [(h, w) for w in range(m - h + 1)]
            a = [factor(T, N, kinds, e) for e in (-1, 0, 1, 2, 3)]
            b = [factor(T, N, kinds + [(0, w) for w in range(e + 1)] * 2, e, against=range(len(kinds) + e + 1, len(kinds) + 2 * e + 2)) for e in (0, 1, 2, 3)]
            # with no opened sums the factor is that of group_keys_bound.py, and a dealer's noise changes no entry
            ok = ok and abs(a[0][0] / solve(T, N, h)[1] - 1) < 1e-5 and all(abs(x[0] / y[0] - 1) < 1e-5 for x, y in zip(a[1:], b)) and max(x[1] for x in a + b) < 3e-6
            print("  %d of %d, %d | %s | %s | gap %.0e" % (T, N, h, "; ".join("%.3f" % x[0] for x in a), "; ".join("%.3f" % x[0] for x in b), max(x[1] for x in a + b)), flush=True)
    print("3. 17 of 25, sums of all degrees up to 9, h = 1, 2 and 9:", ", ".join(
        "%.2f" % factor(17, 25, [(g, 0) for g in range(1, h)] + [(h, w) for w in range(10 - h)], 9)[0] for h in (1, 2, 9)))
    print("all checks and controls hold" if ok else "FAILED")
