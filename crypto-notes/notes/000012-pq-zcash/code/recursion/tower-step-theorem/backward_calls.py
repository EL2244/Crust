# backward calls: exact compressed run against the look-up run, V cells, N values; T random queries, then C backward
# calls at distinct y; distance^2 / (nu C)
import numpy as np

rng = np.random.default_rng(1)


def run(N, V, T, C, mode):
    d = N + 1
    phi = np.r_[np.ones(N) / np.sqrt(N), 0]
    a = phi.copy()
    a[N] = -1
    S = np.eye(d) - np.outer(a, a)

    def ap(M, psi, u):
        return np.moveaxis(np.tensordot(M, psi, axes=(1, u)), 0, u)

    W = V * 2  # register: point, one answer bit
    psi = np.zeros((d,) * V + (V, 2), complex)
    psi[(N,) * V] = mode[0]
    for t in range(T):
        out = np.zeros_like(psi)
        for u in range(V):
            x = ap(S, psi[..., u, :], u)
            sel = mode[1][t][u]
            x = np.moveaxis(x, u, 0).copy()
            x[sel] = x[sel][..., ::-1]
            out[..., u, :] = ap(S, np.moveaxis(x, 0, u), u)
        psi = (out.reshape(-1, W) @ mode[2][t]).reshape(out.shape)

    def call(br, y, exact):
        res = {}
        for h, (p, rec) in br.items():
            free = [u for u in range(V) if u not in rec]
            if exact:
                for u in free:
                    p = ap(S, p, u)
            rest = p
            for u in range(V):
                m = np.zeros(d)
                m[y] = 1
                hit = ap(np.diag(m), rest, u)
                rest = rest - hit
                if np.linalg.norm(hit) > 1e-9:
                    q = hit
                    if exact:
                        for w in free:
                            if w != u:
                                q = ap(S, q, w)
                    elif u in free:
                        q = ap(S, q, u)
                    # the value stays in the cell: recorded, never compressed again
                    res[h + (u,)] = (q, rec | {u})
            if exact:
                for w in free:
                    rest = ap(S, rest, w)
            res[h + (-1,)] = (rest, rec)
        return res

    A = {(): (psi, frozenset())}
    B = {(): (psi, frozenset())}
    o = []
    for y in range(C):
        A = call(A, y, 1)
        B = call(B, y, 0)
        o.append(sum(np.linalg.norm(A.get(k, (0,))[0] - B.get(k, (0,))[0]) ** 2 for k in set(A) | set(B)))
    return o


for N, V, T, C in ((48, 2, 0, 6), (48, 2, 1, 6), (48, 2, 3, 6), (24, 3, 2, 4)):
    best = np.zeros(C)
    for _ in range(6 if T else 1):
        v = rng.normal(size=(V, 2)) + 0j
        v /= np.linalg.norm(v)
        sel = [[rng.choice(C, size=rng.integers(1, C + 1), replace=False) for u in range(V)] for t in range(T)]
        U = [np.linalg.qr(rng.normal(size=(2 * V, 2 * V)))[0] for t in range(T)]
        best = np.maximum(best, run(N, V, T, C, (v, sel, U)))
    print(N, V, T, 'dist^2/(nu c):', np.round(best / (V / N) / np.arange(1, C + 1), 2), 'bound', 32 * (T + 1))
