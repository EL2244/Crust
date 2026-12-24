# exact small runs of the compressed picture. A cell is cut to span{special values, uniform rest, bot}; exact while O
# reads only the label.
import numpy as np, itertools

rng = np.random.default_rng(7)


class W:
    def __init__(s, N, k, V):  # V cells, k special values
        s.N, s.k, s.V = N, k, V
        s.d = k + 2
        a = np.r_[np.full(k, N**-0.5), np.sqrt(1 - k / N), -1.0]
        s.S = np.eye(s.d) - np.outer(a, a)
        s.bot = k + 1
        s.idx = np.indices((s.d,) * V)

    def ap(s, M, x, u):
        return np.moveaxis(np.tensordot(M, x, axes=(1, u)), 0, u)

    def start(s, v):
        x = np.zeros((s.d,) * s.V + v.shape)
        x[(s.bot,) * s.V] = v
        return x


def dist(A, B):
    return np.sqrt(sum(np.sum((A.get(h, (0,))[0] - B.get(h, (0,))[0]) ** 2) for h in set(A) | set(B)))


# ---- pinching on walks and measuring them. cells 0..n-1: nodes (special 0 = listed root), node u names special nm[u];
# the others: columns
def walkL(w, n, nm, listed, u):  # projector L(x,Z') on the basis, and the walk's inputs
    I = w.idx
    top = np.full(I[0].shape, -1)
    for j in reversed(range(n)):
        top = np.where(I[j] == 0, j, top)
    name = np.where(top >= 0, np.array(nm)[np.maximum(top, 0)], -1)
    low = np.full(top.shape, -1)
    for j in reversed(range(n, w.V)):
        low = np.where((name >= 0) & (I[j] == name), j, low)
    if u is None:
        return top, low
    if not listed:
        return np.zeros(top.shape, bool)
    return I[u] == 0 if u < n else (name >= 0) & (I[u] == name)


def run(w, n, nm, v, prog, pinch, meas):
    R = {(): (w.start(v), frozenset())}
    listed = False
    for op in prog:
        Q = {}
        for h, (x, rec) in R.items():
            if h and h[-1] == 'ab':
                Q[h] = (x, rec)
                continue
            if op[0] == 'u':
                Q[h] = (x @ op[1], rec)
            elif op[0] == 'q':
                y = np.zeros_like(x)
                for u in range(w.V):
                    O = np.where(np.isin(w.idx[u], op[1][u]), -1.0, 1.0)
                    z = x[..., u]
                    if u in rec:
                        y[..., u] = O * z
                        continue
                    U = lambda t: w.ap(w.S, O * w.ap(w.S, t, u), u)
                    if pinch:
                        L = walkL(w, n, nm, listed, u)
                        y[..., u] = L * O * z + ~L * U(~L * z)
                    else:
                        y[..., u] = U(z)
                y[..., w.V :] = x[..., w.V :]
                Q[h] = (y, rec)
            elif op[0] == 'c':
                u = op[1]
                if u in rec:
                    Q[h] = (x, rec)
                    continue
                if pinch:
                    L = walkL(w, n, nm, listed, u)[..., None]
                    y = L * x + ~L * w.ap(w.S, ~L * x, u)
                else:
                    y = w.ap(w.S, x, u)
                for b in range(w.d):
                    z = (w.idx[u] == b)[..., None] * y
                    if np.sum(z * z) > 1e-26:
                        Q[h + ((u, b),) + (('ab',) if b == w.bot else ())] = (z, rec | {u})
            elif op[0] == 'm':
                if not meas:
                    Q[h] = (x, rec)
                    continue
                t, l = walkL(w, n, nm, 1, None)
                for a in range(-1, n):
                    for b in [-1] + list(range(n, w.V)):
                        z = ((t == a) & (l == b))[..., None] * x
                        if np.sum(z * z) > 1e-26:
                            Q[h + (('m', a, b),)] = (z, rec)
        if op[0] == 'm':
            listed = True
        R = Q
    return R


def law(R):  # A's view: visible history and the density matrix of its register
    o = {}
    for h, (x, _) in R.items():
        k = tuple(e for e in h if e[0] != 'm')
        y = x.reshape(-1, x.shape[-1])
        o[k] = o.get(k, 0) + y.T @ y
    return o


def tv(a, b):
    return (
        sum(
            np.abs(np.linalg.eigvalsh(a.get(k, 0) - b.get(k, 0) + np.zeros_like(next(iter(a.values()))))).sum()
            for k in set(a) | set(b)
        )
        / 2
    )


def pb(N, T0, T1, C, tr):
    n, V, nm = 2, 5, [0, 1]
    w = W(N, 2, V)
    P = V + 1
    best = [0, 0, 0, 0]
    for it in range(tr):
        v = np.ones(P) / np.sqrt(P) if it % 2 == 0 else rng.normal(size=P)
        v /= np.linalg.norm(v)
        D = 2 * np.outer(v, v) - np.eye(P)
        un = lambda: D if it % 4 < 2 else np.linalg.qr(rng.normal(size=(P, P)))[0]
        sel = lambda: [[0] if u < n else ([0, 1] if it % 3 else [int(rng.integers(2))]) for u in range(V)]
        pr = []
        for _ in range(T0):
            pr += [('q', sel()), ('u', un())]
        pr += [('m',)]
        cs = list(rng.permutation(V)[:C])
        for t in range(max(T1, C)):
            if t < T1:
                pr += [('q', sel()), ('u', un())]
            if t < C:
                pr += [('c', int(cs[t])), ('m',)]
        Nn, Np, M, Mp = (run(w, n, nm, v, pr, a, b) for a, b in ((0, 0), (1, 0), (0, 1), (1, 1)))
        r = [dist(Nn, Np), dist(M, Mp), tv(law(Nn), law(M)), tv(law(Np), law(Mp))]
        best = np.maximum(best, r)
    b = 4 * T1 + 2.9 * np.sqrt((T0 + T1 + 1) * C)
    print(
        'pinch N',
        N,
        'T',
        T0,
        T1,
        'C',
        C,
        '|N-N^|, |M-M^| in sqrt v: %.2f %.2f bound %.1f; TV(N,M) %.2e (4Dl_v %.2e); TV pinched %.1e'
        % (best[0] * N**0.5, best[1] * N**0.5, b, best[2], 4 * b / N**0.5, best[3]),
        flush=True,
    )


# ---- look-up run with backward calls and backward queries, hill-climbed
def lookup(w, v, prog, exact):
    R = {(): (w.start(v), frozenset())}

    def SS(x, rec, skip=None):
        for u in range(w.V):
            if u not in rec and u != skip:
                x = w.ap(w.S, x, u)
        return x

    def lab(y):
        t = np.full(w.idx[0].shape, -1)
        for j in reversed(range(w.V)):
            t = np.where(w.idx[j] == y, j, t)
        return t

    for op in prog:
        Q = {}
        for h, (x, rec) in R.items():
            if h and h[-1] == 'ab':
                Q[h] = (x, rec)
                continue
            if op[0] == 'u':
                Q[h] = (x @ op[1], rec)
            elif op[0] == 'q':
                y = x.copy()
                for u in range(w.V):
                    O = np.where(np.isin(w.idx[u], op[1][u]), -1.0, 1.0)
                    z = x[..., u]
                    y[..., u] = O * z if u in rec else w.ap(w.S, O * w.ap(w.S, z, u), u)
                for j in range(w.k):
                    O = np.where(lab(j) >= 0, -1.0, 1.0)
                    z = x[..., w.V + j]
                    y[..., w.V + j] = SS(O * SS(z, rec), rec) if exact else O * z
                Q[h] = (y, rec)
            else:
                t = lab(op[1])
                y = SS(x, rec) if exact else x
                for j in range(-1, w.V):
                    z = (t == j)[..., None] * y
                    if np.sum(z * z) < 1e-26:
                        continue
                    if exact:
                        z = SS(z, rec)
                    if j < 0 or j in rec:
                        Q[h + ((j,),)] = (z, rec)
                        continue
                    z = w.ap(w.S, z, j)
                    for b in range(w.d):
                        q = (w.idx[j] == b)[..., None] * z
                        if np.sum(q * q) > 1e-26:
                            Q[h + ((j, b),) + (('ab',) if b == w.bot else ())] = (q, rec | {j})
        R = Q
    return R


def lookup_test(N, V, k, T, C, tr, rep):
    w = W(N, k, V)
    P = V + k
    best = 0
    cur = None
    for it in range(tr):
        if cur is None or it % 10 == 0 and it < tr // 2:
            v = rng.normal(size=P)
            Us = [rng.normal(size=(P, P)) for _ in range(T)]
        else:
            v = cur[0] + 0.2 * rng.normal(size=P)
            Us = [U + 0.2 * rng.normal(size=(P, P)) for U in cur[1]]
        pr = []
        for t in range(max(T, C)):
            if t < T:
                pr += [('q', [list(range(k))] * V), ('u', np.linalg.qr(Us[t])[0])]
            if t < C:
                pr += [('b', 0 if rep else t % k)]
        x = v / np.linalg.norm(v)
        d = dist(lookup(w, x, pr, 1), lookup(w, x, pr, 0))
        if d > best:
            best, cur = d, (v, Us)
    print(
        'look-up N',
        N,
        'V',
        V,
        'T',
        T,
        'C',
        C,
        'same y' if rep else 'y in turn',
        'dist/sqrt nu %.2f' % (best / np.sqrt(V / N)),
        'bound %.1f' % (32**0.5 * min(T + C, T + np.sqrt((T + 1) * C))),
        flush=True,
    )


if __name__ == '__main__':
    for a in ((4096, 0, 1, 0, 4), (4096, 0, 4, 0, 8), (4096, 2, 4, 0, 8), (4096, 2, 0, 3, 8), (4096, 3, 3, 3, 8)):
        pb(*a)
    for a in (
        (4096, 3, 3, 0, 3, 1, 0),
        (4096, 3, 3, 1, 0, 30, 0),
        (4096, 3, 3, 3, 0, 30, 0),
        (4096, 3, 3, 2, 3, 30, 0),
        (4096, 3, 2, 4, 4, 30, 1),
        (4096, 3, 2, 2, 8, 20, 0),
    ):
        lookup_test(*a)
