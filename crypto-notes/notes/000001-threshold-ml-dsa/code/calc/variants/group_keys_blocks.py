"""Dealt vectors: sharings in which a part reads the signers of its own block and some counts of signers in the other blocks.

Run: python3 group_keys_blocks.py   (about four minutes; proofs/glaze-group-keys.md, Table 7)
The program is that of two blocks with free shares between the blocks. Values are upper values of the largest part (a sharing attains them) and lower values
for the last shares. Control: two blocks of 12 and 13 must return 4.45, blocks of 5 and 5 at 7 of 10 must return 2.57, and three blocks the 5.42 of block_keys_three.py.
"""
from itertools import product
from math import comb
import numpy as np


def components(n, k):
    sizes = list(range(n + 1))
    space = lambda j: [(a, b, j - a - b) for a in range(k) for b in (0, 1) if 0 <= j - a - b <= n - k]
    count = lambda t: comb(k - 1, t[0]) * comb(n - k, t[2])
    def raising(j):
        low, high = space(j), space(j + 1)
        out = np.zeros((len(high), len(low)))
        for r, (a, b, c) in enumerate(high):
            for t, times in (((a - 1, b, c), a), ((a, b - 1, c), b), ((a, b, c - 1), c)):
                if times:
                    out[r, low.index(t)] += times * np.sqrt(count((a, b, c)) / count(t))
        return out
    up, out = [raising(j) for j in range(n)], {}
    for m in range(n // 2 + 1):
        if not space(m):
            continue
        basis = np.eye(1)
        if m:
            _, s, vt = np.linalg.svd(up[m - 1].T)
            basis = vt[int((s > 1e-9 * max(1, s.max())).sum()):].T
        if not basis.shape[1]:
            continue
        out[m] = np.zeros((n + 1, basis.shape[1]))
        for j in range(m, n - m + 1):
            if j > m:
                basis = up[j - 1] @ basis
                basis = basis / np.sqrt((basis ** 2).sum(0))
            if k > j:
                out[m][j] = basis.T @ [(t[1] == 0) * np.sqrt(float(count(t))) / (k - t[0]) for t in space(j)]
    return out


def optimum(n, T, halves=None, turns=400, learn=True):
    B = len(n)
    grid = lambda s: [x for x in product(*[range(a + 1) for a in n]) if sum(x) == s]
    types, levels = np.array(grid(T - 1)), grid(T)
    orbit = np.array([[comb(n[b], f[b]) for b in range(B)] for f in types], float)
    whole = orbit.prod(1)
    # a task: classes whose shares sum to a given vector over the types
    tasks = {}
    for L in levels:
        for part in halves or [tuple(range(B))]:
            key = (part, tuple(L[b] for b in part))
            goal = (types[:, list(part)].sum(1) < sum(key[1])).astype(float)
            tasks[key] = ([(b, L[b]) for b in part if L[b]], goal)
    comp = {(b, k): components(n[b], k) for b in range(B) for k in range(1, n[b] + 1)}
    X = {}
    for (b, k), c in comp.items():
        for m, x in c.items():
            y = x[types[:, b]] * np.sqrt(whole / orbit[:, b])[:, None]
            X[b, k, m] = y @ y.T
    irreps = [(0, 0)] + [(b, m) for b in range(B) for m in range(1, n[b] // 2 + 1)]
    dim = {r: comb(n[r[0]], r[1]) - comb(n[r[0]], r[1] - 1) if r[1] else 1 for r in irreps}
    cls = [(t, b, k) for t, (cs, _) in tasks.items() for b, k in cs]
    xi = {}
    for t, (cs, goal) in tasks.items():
        free = np.array([types[:, b] < k for b, k in cs], float)
        for (b, k), row in zip(cs, free * goal / np.maximum(free.sum(0), 1)):
            xi[t, b, k] = row
    mu, lam, best = np.ones(len(cls)) / len(cls), np.ones(len(types)) / len(types), (1e9, 0)
    for turn in range(turns):
        inv, diag, total = {}, np.zeros(len(types)), 0
        for r in irreps:
            P = sum(u * X[b, k, r[1]] * np.outer(xi[t, b, k], xi[t, b, k]) for u, (t, b, k) in zip(mu, cls) if (b == r[0] or not r[1]) and (b, k, r[1]) in X)
            d = np.sqrt(dim[r] * lam / whole)
            w, v = np.linalg.eigh(np.outer(d, d) * P)
            w = np.clip(w, 0, None)
            root = np.sqrt(w + 1e-9 * w.max())
            total += np.sqrt(w).sum()
            inv[r] = np.outer(d, d) * ((v / root) @ v.T)
            diag += ((v * root) * v).sum(1) / lam
        form = {(b, k): sum(inv[(b, m) if m else (0, 0)] * X[b, k, m] for m in range(n[b] // 2 + 1) if (b, k, m) in X) for b, k in comp}
        q = np.array([xi[c] @ form[c[1:]] @ xi[c] for c in cls])
        best = min(best, (q.max() * diag.max(), total ** 2))
        weight = dict(zip(cls, mu))
        for t, (cs, goal) in tasks.items() if learn else ():  # the shares of one task, by one linear system
            free = [np.flatnonzero(types[:, b] < k) for b, k in cs]
            S, parts = np.zeros((len(types), len(types))), []
            for (b, k), fr in zip(cs, free):
                G = form[b, k][np.ix_(fr, fr)] * (weight[t, b, k] + 1e-6 / len(cls))
                Gi = np.linalg.inv(G + 1e-10 * np.trace(G) / max(1, len(fr)) * np.eye(len(fr))) if len(fr) else G
                S[np.ix_(fr, fr)] += Gi
                parts.append(Gi)
            live = np.flatnonzero(np.diag(S) > 0)
            y = np.zeros(len(types))
            y[live] = np.linalg.solve(S[np.ix_(live, live)], goal[live])
            for (b, k), fr, Gi in zip(cs, free, parts):
                new = np.zeros(len(types))
                new[fr] = Gi @ y[fr]
                xi[t, b, k] = new
        mu = mu * (q / (mu @ q)) ** 0.7
        mu /= mu.sum()
        lam = lam * (diag / (lam @ diag)) ** 0.7
        lam /= lam.sum()
    parts = max(sum(comb(n[b0] - 1, k - 1) for t, b, k in cls if b == b0) for b0 in range(B))
    return best, parts


if __name__ == "__main__":
    found = []
    for n, T, halves, turns in (((5, 5), 7, None, 300), ((12, 13), 17, None, 400), ((8, 8, 9), 17, None, 300), ((5, 7, 5, 8), 17, [(0, 1), (2, 3)], 300),
                                ((6, 6, 6, 7), 17, [(0, 1), (2, 3)], 500), ((6, 6, 6, 7), 17, None, 120)):
        (up, low), parts = optimum(n, T, halves, turns)
        found.append(up)
        print(n, T, "counts read:", halves or "all", "| upper %.2f, lower at these shares %.2f | parts at a party, at most %d" % (up, low, parts), flush=True)
    even = optimum((8, 8, 9), 17, None, 300, False)[0][0]
    print("control, blocks of 8, 8 and 9 with even shares between the blocks: %.2f" % even)
    ok = all(abs(x - y) < 0.006 for x, y in zip(found, (2.57, 4.45, 5.42))) and even > 5.5
    print("all checks and controls hold" if ok else "FAILED")
