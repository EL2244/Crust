"""Numbers on dealt short sharings with few vectors for each party: blocks whose parts also carry terms of low degree.

Run:  python3 call_price_sharings.py              prints the figures and checks each against the text
      python3 call_price_sharings.py --controls   changes a premise of each figure; each check must then fail
      python3 call_price_sharings.py --slow       adds two rows on five cells and three largest parts (some minutes more; output in _call_price_sharings_slow.txt)

The parties are cut into cells, the leaves of a binary tree. x is the set of m = N - T + 1 parties outside a coalition,
and O the set of m - 1 absent parties. The products p_h(O, x) of a part with the vectors psi_x split, under the
permutations inside cells that fix h, into one matrix for each irreducible part, with rows for the types of O and
columns for the types of x less h. A party holds one vector for each dimension of the span of its features.
"""
import itertools
import re
import sys
from math import comb, exp, lgamma, sqrt
from pathlib import Path

import numpy as np
import scipy.linalg as sl

CONTROLS, SLOW = "--controls" in sys.argv, "--slow" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def dimj(n, j):
    return comb(n, j) - (comb(n, j - 1) if j else 0)


def types(ns, total):
    return [t for t in itertools.product(*[range(n + 1) for n in ns]) if sum(t) == total]


def fits(ns, j, t):
    return all(a <= min(x, n - x) for n, a, x in zip(ns, j, t))


def leaves(t):
    return [t] if isinstance(t, int) else leaves(t[0]) + leaves(t[1])


def path(t, q):
    if isinstance(t, int):
        return []
    a, b = t if q in leaves(t[0]) else t[::-1]
    return [(leaves(a), leaves(b))] + path(a, q)


def features(tree, deg, q, j, top, counts=False):
    """Families (label, degree in the counts of cells, cells whose counts enter) that reach the part j for a party of cell q.
    With counts a party reads its own cell in full beside the count in each other cell."""
    P, d, out = path(tree, q), sum(j), []
    n = lambda t, c: sum(t[k] for k in c)
    if all(x == 0 for k, x in enumerate(j) if k != q) and d <= top:
        out.append((lambda t: t if counts else (t[q],) + tuple(n(t, b) for a, b in P), 0, []))
    for lv, (a, b) in enumerate(P):
        node = sorted(a + b)
        if any(x for k, x in enumerate(j) if k not in node):
            continue
        first = a if min(a) < min(b) else b
        cells = a[:-1] + b[:-1]
        for e in range(d, 10):
            def label(t, e=e, lv=lv, a=a, node=node, first=first):
                if deg(node, n(t, node) + 1, n(t, first) + (q in first)) != e:
                    return None
                return (n(t, a),) + tuple(n(t, y) for x, y in P[:lv + 1])
            out.append((label, min(e - d, 6) if cells else 0, cells))
    return out


class Sharing:
    def __init__(s, ns, T, tree, deg, top=99, counts=False):
        s.ns, s.T, s.K = ns, T, len(ns)
        m = sum(ns) - T + 1
        s.xs, s.os = types(ns, m), types(ns, m - 1)
        xi = {x: i for i, x in enumerate(s.xs)}
        size = lambda t: float(np.prod([float(comb(n, a)) for n, a in zip(ns, t)]))
        s.cx, s.co = np.array([size(x) for x in s.xs]), np.array([size(o) for o in s.os])
        s.B, s.held = {}, np.zeros(s.K, int)
        for q in range(s.K):
            nq = [n - (k == q) for k, n in enumerate(ns)]
            for j in itertools.product(*[range(n // 2 + 1) for n in nq]):
                cols = [t for t in s.os if t[q] <= nq[q] and fits(nq, j, t)]
                if not cols:
                    continue
                c = np.array([exp(sum(lgamma(n - 2 * a + 1) - lgamma(x - a + 1) - lgamma(n - a - x + 1) for n, a, x in zip(nq, j, t)) / 2) for t in cols])
                V = []
                for label, d, cells in features(tree, deg, q, j, top, counts):
                    L = [label(t) for t in cols]
                    for l in set(L) - {None}:
                        on = np.array([a == l for a in L], float)
                        F = [np.array([t[k] for t in cols], float) for k in cells]
                        for mo in itertools.product(range(d + 1), repeat=len(cells)):
                            v = c * on * np.prod([(f - f[on > 0].mean()) ** e for f, e in zip(F, mo)] + [on], axis=0)
                            if sum(mo) <= d and np.linalg.norm(v) > 1e-9 * np.linalg.norm(c * on):
                                V.append(v / np.linalg.norm(v))
                if not V:
                    continue
                _, sv, vt = np.linalg.svd(np.array(V), full_matrices=False)
                n, a = ns[q], j[q]
                up = tuple(x + (k == q) for k, x in enumerate(j))
                dim = int(np.prod([dimj(x, y) for x, y in zip(nq, j)]))
                U = vt[sv > 1e-9 * sv[0]].T
                s.held[q] += dim * U.shape[1]
                # Clebsch-Gordan numbers for adding h to x (b) and leaving it out of O (a)
                s.B[q, j] = dict(U=U, dim=dim, x=[xi[tuple(y + (k == q) for k, y in enumerate(t))] for t in cols], up=up if up[q] <= n // 2 else None,
                                 b0=np.array([sqrt((t[q] - a + 1) / (n - 2 * a)) for t in cols]), b1=np.array([-sqrt((n - 1 - a - t[q]) / (n - 2 * a)) for t in cols]),
                                 a={t: (sqrt((n - a - t[q]) / (n - 2 * a)), sqrt((t[q] - a) / (n - 2 * a))) for t in cols})
        irr = {k[1] for k in s.B} | {b['up'] for b in s.B.values() if b['up']}
        s.dim = {j: float(np.prod([dimj(a, b) for a, b in zip(ns, j)])) for j in irr}
        s.jx = {j: [i for i, x in enumerate(s.xs) if fits(ns, j, x)] for j in irr}
        for (q, j), b in s.B.items():
            # E0, E1: the features as vectors in the parts j and j + e_q of the space of all x
            b['E'] = []
            for jj, w in ((j, b['b0']), (b['up'], b['b1'])):
                if jj and s.jx[jj]:
                    pos = {i: a for a, i in enumerate(s.jx[jj])}
                    E = np.zeros((len(pos), b['U'].shape[1]))
                    for r, i in enumerate(b['x']):
                        if i in pos:
                            E[pos[i]] = w[r] * b['U'][r]
                    b['E'].append((jj, E))
        s.pre, s.res = [], 0
        zero = (0,) * s.K
        for o in s.os:
            keys = [k for k, b in s.B.items() if o in b['a']]
            cut = np.cumsum([0] + [s.B[k]['U'].shape[1] for k in keys])
            rows = {zero: np.zeros((len(s.xs), cut[-1]))}
            for k, lo, hi in zip(keys, cut, cut[1:]):
                for (jj, E), a in zip(s.B[k]['E'], s.B[k]['a'][o]):
                    if a > 0:
                        rows.setdefault(jj, np.zeros((len(E), cut[-1])))[:, lo:hi] += s.ns[k[0]] * sqrt(s.B[k]['dim'] / s.dim[jj]) * a * E
            A = np.vstack(list(rows.values()))
            r = np.zeros(len(A))
            r[:len(s.xs)] = np.sqrt(s.cx)
            nrm = np.linalg.norm(A, axis=1)
            nrm[nrm == 0] = 1
            A, r = A / nrm[:, None], r / nrm
            w, v = np.linalg.eigh(A.T @ A)
            keep = w > 1e-11 * w[-1]
            solve = lambda y: v[:, keep] @ ((v[:, keep].T @ (A.T @ y)).T / w[keep]).T
            z = solve(r)
            z = z + solve(r - A @ z)
            N = v[:, ~keep] - solve(A @ v[:, ~keep])
            s.res = max(s.res, np.linalg.norm(A @ z - r) / np.linalg.norm(r), np.abs(A @ N).max(initial=0))
            s.pre.append((keys, cut, z, N))

    def factor(s, rounds, largest=False, eps=1e-4):
        """An upper value: the largest mean (or largest single) variance of parts times the largest diagonal of a Gram matrix."""
        t = np.array([[n - a for n, a in zip(s.ns, o)] for o in s.os], float)
        W = t / t.sum() if not largest else (t > 0) / (t > 0).sum()
        lam, diag, best = s.cx / s.cx.sum(), np.ones(len(s.xs)), np.inf
        Gi = {j: np.eye(len(ix)) for j, ix in s.jx.items()}
        for it in range(rounds):
            H = {k: s.ns[k[0]] * sum(E.T @ Gi[jj] @ E for jj, E in b['E']) for k, b in s.B.items()}
            P, Z = np.zeros(t.shape), []
            for i, (keys, cut, z, N) in enumerate(s.pre):
                f = W[i] / np.maximum(t[i], 1)
                if N.shape[1]:
                    HN = np.vstack([f[k[0]] / f.max() * H[k] @ N[lo:hi] for k, lo, hi in zip(keys, cut, cut[1:])])
                    G = N.T @ HN
                    d = np.sqrt(np.diag(G))
                    z = z - N @ (sl.solve(G / np.outer(d, d) + 1e-12 * np.eye(len(d)), HN.T @ z / d, assume_a='sym') / d)
                for k, lo, hi in zip(keys, cut, cut[1:]):
                    P[i, k[0]] += z[lo:hi] @ H[k] @ z[lo:hi] / t[i, k[0]]
                Z.append(z)
            each = P if largest else np.outer((P * t).sum(1) / s.T, np.ones(s.K))
            best = min(best, each.max() * diag.max())
            W = np.maximum(W * (each / each.max()) ** (.7 if largest else 1), 1e-7 * t)
            W /= W.sum()
            if it:
                lam = np.maximum(lam * (diag / diag.max()) ** (.7 if largest else 1), 1e-10)
                lam /= lam.sum()
            C = {k: 0 for k in s.B}
            for i, ((keys, cut, _, _), z) in enumerate(zip(s.pre, Z)):
                for k, lo, hi in zip(keys, cut, cut[1:]):
                    C[k] = C[k] + W[i, k[0]] / t[i, k[0]] * s.ns[k[0]] * np.outer(z[lo:hi], z[lo:hi])
            D = {j: np.zeros((len(ix), len(ix))) for j, ix in s.jx.items()}
            for k, b in s.B.items():
                for jj, E in b['E']:
                    D[jj] += E @ np.atleast_2d(C[k] + np.zeros((E.shape[1],) * 2)) @ E.T / s.dim[jj]
            diag = np.zeros(len(s.xs))
            for j, ix in s.jx.items():
                e = np.sqrt(lam / s.cx)[ix]
                w, v = np.linalg.eigh(e[:, None] * D[j] * e[None, :])
                r = np.sqrt(np.maximum(w, 0)) + eps / s.cx.sum()
                Gi[j] = (v / r) @ v.T * np.outer(e, e)
                diag[ix] += s.dim[j] * (v * v) @ r / e ** 2 / s.cx[ix]
        return best


def orth(A, cut):
    """A basis of the span of the columns. The faster driver of LAPACK does not converge on all processors."""
    u, s, _ = sl.svd(A, full_matrices=False, lapack_driver="gesvd")
    return u[:, s > cut * s[0]]


def whole(ns, T, tree, deg, rounds=40):
    """The same class on whole matrices, then the sharing itself: vectors, views, distances and ranks."""
    N = sum(ns)
    X = [frozenset(c) for c in itertools.combinations(range(N), N - T + 1)]
    ends = np.cumsum((0,) + ns)
    cell = [frozenset(range(a, b)) for a, b in zip(ends, ends[1:])]
    part = lambda c: frozenset().union(*[cell[k] for k in c])
    U = []
    for h in range(N):
        q = [k for k in range(len(ns)) if h in cell[k]][0]
        P, F = path(tree, q), {}
        for i, x in enumerate(X):
            if h not in x:
                continue
            F.setdefault((x & cell[q], tuple(len(x & part(b)) for a, b in P)), []).append(i)
            for lv, (a, b) in enumerate(P):
                node, first = sorted(a + b), a if min(a) < min(b) else b
                label = (lv, len(x & part(a))) + tuple(len(x & part(y)) for _, y in P[:lv + 1])
                for r in range(deg(node, len(x & part(node)), len(x & part(first))) + 1):
                    for W in itertools.combinations(sorted(x & part(node) - {h}), r):
                        F.setdefault((label, W), []).append(i)
        M = np.zeros((len(F), len(X)))
        for r, on in enumerate(F.values()):
            M[r, on] = 1
        _, sv, vt = np.linalg.svd(M, full_matrices=False)
        U.append(vt[sv > 1e-9].T)
    pre = []
    for S in itertools.combinations(range(N), T):
        A = np.hstack([U[h] for h in S])
        pre.append((S, np.linalg.lstsq(A, np.ones(len(X)), rcond=None)[0], sl.null_space(A, rcond=1e-10)))
    G = Gi = np.eye(len(X))
    mu, lam, best = np.ones(len(pre)) / len(pre), np.ones(len(X)) / len(X), (np.inf,)
    for it in range(rounds):
        P = []
        for S, z, Nn in pre:
            Hb = sl.block_diag(*[U[h].T @ Gi @ U[h] for h in S])
            z = z - Nn @ np.linalg.solve(Nn.T @ Hb @ Nn, Nn.T @ Hb @ z)
            cut = np.cumsum([0] + [U[h].shape[1] for h in S])
            P.append(np.array([U[h] @ z[lo:hi] for h, lo, hi in zip(S, cut, cut[1:])]))
        each, d = np.array([np.sum(p @ Gi * p) / T for p in P]), np.diag(G)
        if each.max() * d.max() < best[0]:
            best = (each.max() * d.max(), G, P)
        mu = np.maximum(mu * each / each.max(), 1e-9)
        lam = np.maximum(lam * d / d.max(), 1e-9)
        mu, lam = mu / mu.sum(), lam / lam.sum()
        r = np.sqrt(lam)
        w, v = np.linalg.eigh(r[:, None] * sum(a * p.T @ p for a, p in zip(mu, P)) * r[None, :])
        w = np.sqrt(np.maximum(w, 0)) + 1e-6
        G, Gi = (v * w) @ v.T / np.outer(r, r), (v / w) @ v.T * np.outer(r, r)
    w, v = np.linalg.eigh(best[1])
    R = (v / np.sqrt(w)) @ v.T
    key, held, top, gap = R @ np.ones(len(X)), [[] for _ in range(N)], 0, 0
    for (S, _, _), p in zip(pre, best[2]):
        V = p @ R
        top, gap = max(top, np.sum(V * V) / T), max(gap, np.abs(V.sum(0) - key).max())
        for h, y in zip(S, V):
            held[h].append(y)
    span = [orth(np.array(y).T, 1e-8) for y in held]
    low = np.inf
    for x in X:
        Q = orth(np.hstack([span[h] for h in range(N) if h not in x]), 1e-9)
        low = min(low, np.sum((key - Q @ (Q.T @ key)) ** 2))
    return top / low, max(y.shape[1] for y in span), gap


UP = 1 if CONTROLS else 0
ALL = 9
TWO, THREE, FOUR, FIVE = (0, 1), (0, (1, 2)), ((0, 1), (2, 3)), ((0, 1), (2, (3, 4)))


def row(name, ns, tree, deg, F, vectors, rounds, largest=None, counts=False):
    s = Sharing(ns, 17 + UP, tree, deg, counts=counts)
    x = s.factor(rounds)
    check(f"{name}: mean factor at most {F}", s.res < 1e-10 and F - .03 < x <= F, f"{x:.2f}")
    check(f"{name}: {vectors} vectors", s.held.max() == vectors, str(s.held.max()))
    if largest:
        x = s.factor(150, True)
        check(f"{name}: largest part at most {largest}", largest - .03 < x <= largest, f"{x:.2f}")


x = Sharing((25,), 17 + UP, 0, None).factor(3)
check("control, one block: 2.21 as printed", abs(x - 2.21) < .005, f"{x:.2f}")
row("control, blocks of 12 and 13 as printed (4.40; 4.45)", (12, 13), TWO, lambda n, k, a: 0, 4.41, 3797, 60, 4.46)
s = Sharing((12, 13), 17, TWO, lambda n, k, a: 2, top=99 if CONTROLS else 5)
check("control, with the top degree inside a block cut off the parts miss the key", s.res > 1e-3, "yes" if s.res > 1e-3 else "no")
for name, ns, tree, deg, F, d in (("5, 5; degree 0, as printed", (5, 5), TWO, lambda n, k, a: 0, 2.48, 15), ("5, 5; degree 1", (5, 5), TWO, lambda n, k, a: 1, 2.12, 27),
                                  ("4 | 3, 3; degrees by type", (4, 3, 3), THREE, lambda n, k, a: int(a in (1, 2)) if len(n) == 3 else ALL if k <= 2 else k - 3, 2.33, 26)):
    x, r, gap = whole(ns, 7 + UP, tree, deg)
    y = Sharing(ns, 7, tree, deg)
    z = y.factor(60)
    check(f"7 of 10 on {name}: whole vectors give {F} on {d}, as the program", gap < 1e-9 and abs(x - F) < .01 and abs(z - x) < .015 and r == d == y.held.max(), f"{x:.2f}, {r}; {z:.2f}, {y.held.max()}")
row("12, 13; degree 1", (12, 13), TWO, lambda n, k, a: 1, 3.92, 3885, 150, 3.98)
row("12, 13; degree 2", (12, 13), TWO, lambda n, k, a: 2, 3.57, 5110, 150, 3.63)
row("12, 13; degree 3 at two types", (12, 13), TWO, lambda n, k, a: 3 if a in (4, 5) else 2, 3.44, 7794, 150)
row("12, 13; degree 3 at five types", (12, 13), TWO, lambda n, k, a: 3 if 2 <= a <= 6 else 2, 3.28, 11666, 150)
row("12, 13; degree 4 at four types", (12, 13), TWO, lambda n, k, a: 4 if 3 <= a <= 6 else 3, 2.99, 37509, 150)
row("12 | 6, 7; degree 2", (12, 6, 7), THREE, lambda n, k, a: 2 if len(n) == 3 else ALL if k <= 6 else 3 if k == 7 else 2, 3.64, 3814, 150, 3.68 if SLOW else None)
row("12 | 6, 7; degree 1", (12, 6, 7), THREE, lambda n, k, a: 1 if len(n) == 3 else ALL if k <= 5 else 3 if k == 6 else 2, 4.09, 2077, 100)
row("11 | 7, 7; degree 1", (11, 7, 7), THREE, lambda n, k, a: 1 if len(n) == 3 else ALL if k <= 4 else 2 if k <= 6 else 1, 4.45, 1233, 80, 4.59 if SLOW else None)
row("6, 6 | 6, 7; degree 1, deep inside", (6, 6, 6, 7), FOUR, lambda n, k, a: 1 if len(n) == 4 else ALL if k <= 6 - n[0] // 2 else 2, 4.24, 1732, 60)
row("6, 6 | 6, 7; degree 1", (6, 6, 6, 7), FOUR, lambda n, k, a: 1, 5.25, 609, 40)
row("6, 6 | 6, 7; degree 1 inside at some types", (6, 6, 6, 7), FOUR, lambda n, k, a: 0 if len(n) == 4 else int(n[0] == 0 or k in (4, 5)), 6.00, 411, 40, 6.09 if SLOW else None)
row("the printed sharing on 6, 6 | 6, 7, in the mean", (6, 6, 6, 7), FOUR, lambda n, k, a: 0, 6.61, 376, 60)
row("the printed sharing on 5, 7 | 5, 8, in the mean", (5, 7, 5, 8), FOUR, lambda n, k, a: 0, 6.55, 666, 60)
row("the printed sharing on 8, 8, 9 with all counts, in the mean", (8, 8, 9), THREE, lambda n, k, a: 0, 5.26, 1280, 150, 5.43, True)
B0 = float(re.search(r"wide nonces \| ([\d.]+)", (Path(__file__).resolve().parent.parent / "bounds" / "wide-nonce-shift.out").read_text())[1])
tries = lambda F: exp(8 * (17 + UP) * B0 * sqrt(F))  # the estimate of glaze-variants.md at wide nonces, with b0 from bounds/wide-nonce-shift.out
check("control, the estimate with the root of F gives the printed 34 at 2.21", abs(tries(2.21) - 34) < 1, f"{tries(2.21):.0f}")
for F, a, kb in ((4.24, 132, 99), (3.92, 109, 82), (3.64, 92, 69), (3.77, 100, 75)):
    check(f"the same estimate at {F}: about {a} attempts and {kb} kB at 750 B", abs(tries(F) - a) < 1.5 and abs(.75 * tries(F) - kb) < 1.5, f"{tries(F):.0f}, {.75 * tries(F):.0f}")
if SLOW:
    row("6, 6 | 6, (3, 4); degree 0", (6, 6, 6, 3, 4), FIVE, lambda n, k, a: 0, 7.04, 207, 40)
    row("6, 6 | 6, (3, 4); degree 1 inside", (6, 6, 6, 3, 4), FIVE, lambda n, k, a: int(len(n) < 5), 5.87, 425, 40)
print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
