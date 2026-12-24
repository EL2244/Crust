"""The least factor of rests drawn from seeds with at most h holders: certificate, construction and closed form.

Run: python3 group_keys_bound.py
Lower value: weights lam(t) on pairs (honest set x, signer set S), t = |x & S|, and the norms of the matrices lam(t) sqrt|H & S| on x >= H.
Upper value: draws on the eigenspaces of each group, by the same program. Closed form: the simple key. Controls on whole matrices at small sizes.
"""
from itertools import combinations
from math import comb, sqrt
import numpy as np

C = lambda n, k: comb(n, k) if 0 <= k <= n else 0


def blocks(T, N, h, f=None):
    """For each size g <= h and eigenspace e, the matrix Q with lam^T Q lam = squared norm of the group's matrix on that eigenspace.
    lam is scaled by the count of sets S at each t, so that the sum over pairs is C(N, X) sum(lam)."""
    f = T - 1 if f is None else f
    k, X = N - T, N - f
    ts = [t for t in range(max(1, T - f), min(X, T) + 1) if X - t <= k]
    count = np.array([C(X, t) * C(f, T - t) for t in ts], float)
    out = {}
    for g in range(1, h + 1):
        n, a = N - g, X - g
        for e in range(min(a, n - a) + 1):
            Q = np.zeros((len(ts), len(ts)))
            for j in range(max(1, g - k), min(g, T) + 1):
                b = k - g + j  # absent parties outside H
                if e > min(b, n - b):
                    continue
                # singular value on eigenspace e of the indicator of |x' & y'| = s: invert the binomial basis
                W = min(a, b)
                sig = [sqrt(C(n - w - e, a - w) * C(a - e, w - e) * C(n - w - e, b - w) * C(b - e, w - e)) for w in range(W + 1)]
                ind = lambda s: sum((-1) ** (w - s) * C(w, s) * sig[w] for w in range(s, W + 1))
                v = np.array([ind(X - t - g + j) if 0 <= X - t - g + j <= W and t >= j else 0.0 for t in ts]) / count
                Q += C(g, j) * j * np.outer(v, v)
            if Q.any():
                out[g, e] = Q
    scale = T * C(N, T) / C(N, X)
    return ts, count, out, scale


def solve(T, N, h, f=None, turns=20000):
    ts, count, Q, scale = blocks(T, N, h, f)
    keys, M, one = list(Q), np.array(list(Q.values())), np.ones(len(ts))
    eta = np.ones(len(M)) / len(M)
    for _ in range(turns):
        A = np.tensordot(eta, M, 1)
        d = np.sqrt(np.diag(A))
        lam = np.linalg.solve(A / np.outer(d, d), one / d) / d
        up, q = one @ lam, np.einsum("i,kij,j->k", lam, M, lam)
        low = up * up / q.max()
        if up - low < 1e-7 * up:
            break
        eta = eta * np.sqrt(q)
        eta /= eta.sum()
    return low / scale, up / scale, lam / count, dict(zip(keys, eta))


closed = lambda m, h: sum(min(z, h) ** -0.5 for z in range(1, m + 1)) ** 2 / m


def whole_norm(T, N, g, lam, ts, f):
    """The norm of the matrix of one group, on whole matrices."""
    H, X = set(range(g)), N - f
    xs = [H | set(c) for c in combinations(range(g, N), X - g)]
    Ss = [set(s) for s in combinations(range(N), T) if H & set(s)]
    w = dict(zip(ts, lam))
    return np.linalg.norm(np.array([[w[len(x & s)] * sqrt(len(H & s)) for s in Ss] for x in xs]), 2)


def windows(Z, h):
    Z = sorted(Z)
    return [tuple(Z)] if len(Z) <= h else [tuple(sorted(Z[(r + s) % len(Z)] for s in range(h))) for r in range(len(Z))]


def simple_key(T, N, h, drop=None, off=0.0):
    """The simple key on whole matrices: the largest variance of a rest over the least variance of the key given a coalition's draws and all differences."""
    m = N - T + 1
    root = sum(min(z, h) ** -0.5 for z in range(1, m + 1))
    place, var = {}, []
    for z in range(1, m + 1):
        for Z in combinations(range(N), z):
            ws = windows(Z, h)
            for r, H in enumerate(ws):
                place[Z, r] = (len(var), H)
                var.append(len(ws) * C(m, z) * root * sqrt(min(z, h)))
    sd = np.sqrt(var)
    def rest(i, y):
        v = np.zeros(len(var))
        for d in range(len(y) + 1):
            if d + 1 == drop:
                continue
            for W in combinations(y, d):
                Z = tuple(sorted(W + (i,)))
                mine = [place[Z, r][0] for r, H in enumerate(windows(Z, h)) if i in H]
                v[mine] = (1 + off * (d == m - 1)) / ((d + 1) * C(m, d + 1) * len(mine))
        return v * sd
    key = sum(rest(i, ()) for i in range(N))
    looks, most = [], 0
    for y in combinations(range(N), N - T):
        rs = [rest(i, y) for i in range(N) if i not in y]
        most = max(most, max(r @ r for r in rs))
        looks.append(key - sum(rs))
    looks, least = np.array(looks), 1e9
    for x in combinations(range(N), m):
        hid = [p for p, H in place.values() if set(H) <= set(x)]
        L, a = looks[:, hid], key[hid]
        r = a - L.T @ np.linalg.lstsq(L.T, a, rcond=1e-10)[0]
        least = min(least, r @ r)
    return most, least


def best_key(T, N, h, off=1.0):
    """The key of the upper value on whole matrices."""
    m, (_, _, lam, eta) = N - T + 1, solve(T, N, h)
    Ss, cols, at = list(combinations(range(N), T)), [], 0
    rests = {(S, i): [] for S in Ss for i in S}
    owner = []
    for g in range(1, h + 1):
        for H in combinations(range(N), g):
            xs = [set(H) | set(c) for c in combinations([p for p in range(N) if p not in H], m - g)]
            adj = np.array([[len(a & b) == m - 1 for b in xs] for a in xs], float)
            w, v = np.linalg.eigh(adj)
            levels = sorted(set(np.round(w, 6)), reverse=True)
            root = np.zeros_like(adj)
            for e, value in enumerate(levels):
                basis = v[:, np.round(w, 6) == value]
                root += sqrt(eta.get((g, e), 0) * C(N, m) / (C(N, g) * basis.shape[1])) * basis @ basis.T
            for S in Ss:
                c = root @ np.array([lam[len(x & set(S)) - 1] * (off if len(x & set(S)) == 1 else 1) for x in xs])
                for i in S:
                    rests[S, i].append(c if i in H else 0 * c)
            owner += [H] * len(xs)
    rests = {p: np.concatenate(r) for p, r in rests.items()}
    total = {S: sum(rests[S, i] for i in S) for S in Ss}
    key, looks, least = total[Ss[0]], np.array([total[S] - total[Ss[0]] for S in Ss]), 1e9
    for x in combinations(range(N), m):
        hid = [p for p, H in enumerate(owner) if set(H) <= set(x)]
        L, a = looks[:, hid], key[hid]
        r = a - L.T @ np.linalg.lstsq(L.T, a, rcond=1e-10)[0]
        least = min(least, r @ r)
    return max(r @ r for r in rests.values()) / least


if __name__ == "__main__":
    ok = True
    print("1. T of N | h: lower value; upper value; closed form")
    for T, N in ((3, 5), (7, 10), (13, 19), (17, 25), (23, 34), (13, 25)):
        m = N - T + 1
        row = []
        for h in range(1, m + 1):
            low, up, _, _ = solve(T, N, h)
            ok = ok and m / h - 1e-9 <= low <= up <= closed(m, h) + 1e-9 and up - low < 1e-4 * up
            row.append("%d: %.3f; %.3f; %.3f" % (h, low, up, closed(m, h)))
        print("  %d of %d | %s" % (T, N, " | ".join(row)))
    print("2. m = 9, T grows: h = 2, 3, 4, 9; closed forms %s" % ", ".join("%.3f" % closed(9, h) for h in (2, 3, 4, 9)))
    last = [0] * 4
    for T in (2, 5, 17, 60, 300, 3000):
        now = [solve(T, T + 8, h)[0] for h in (2, 3, 4, 9)]
        ok = ok and all(a <= b + 1e-6 for a, b in zip(last, now))
        last = now
        print("  T = %d: %s" % (T, ", ".join("%.3f" % x for x in now)))
    ok = ok and all(abs(a / closed(9, h) - 1) < 2e-3 for a, h in zip(last, (2, 3, 4, 9)))
    print("3. Whole matrices: T of N, f, h | largest norm by eigenspaces; on whole matrices | control, the norm of a group of h + 1")
    for T, N, f, h in ((3, 5, 2, 1), (3, 6, 2, 2), (4, 8, 3, 2), (5, 9, 4, 3), (5, 9, 2, 2)):
        _, _, lam, _ = solve(T, N, h, f)
        ts, count, Q, _ = blocks(T, N, h, f)
        by = sqrt(max((lam * count) @ q @ (lam * count) for q in Q.values()))
        whole, over = max(whole_norm(T, N, g, lam, ts, f) for g in range(1, h + 1)), whole_norm(T, N, h + 1, lam, ts, f)
        ok = ok and abs(by / whole - 1) < 1e-8 and over > 1.05 * whole
        print("  %d of %d, %d, %d | %.6f; %.6f | %.6f" % (T, N, f, h, by, whole, over))
    print("4. The simple key on whole matrices: T of N, h | largest rest; least hidden variance; ratio; closed form | controls: top copies left out; top weight lower by 10%")
    for T, N, h in ((3, 5, 1), (3, 5, 2), (3, 6, 2), (4, 8, 2), (4, 8, 3), (5, 8, 4)):
        m = N - T + 1
        (most, least), (_, cut), (_, bent) = simple_key(T, N, h), simple_key(T, N, h, drop=m), simple_key(T, N, h, off=-0.1)
        ok = ok and least >= 1 - 1e-9 and abs(most - closed(m, h)) < 1e-9 and most / least >= solve(T, N, h)[0] - 1e-6 and cut < 0.5 and bent < 1 - 1e-3
        print("  %d of %d, %d | %.4f; %.4f; %.4f; %.4f | %.2g; %.3f" % (T, N, h, most, least, most / least, closed(m, h), cut, bent))
    print("5. The key of the upper value on whole matrices: T of N, h | its factor; the program | control, one weight lower by 10%")
    for T, N, h in ((3, 5, 2), (3, 5, 3), (4, 7, 2), (4, 7, 3)):
        a, b, c = best_key(T, N, h), solve(T, N, h)[1], best_key(T, N, h, 0.9)
        ok = ok and abs(a / b - 1) < 1e-5 and c > 1.005 * b
        print("  %d of %d, %d | %.4f; %.4f | %.4f" % (T, N, h, a, b, c))
    print("all checks and controls hold" if ok else "FAILED")
