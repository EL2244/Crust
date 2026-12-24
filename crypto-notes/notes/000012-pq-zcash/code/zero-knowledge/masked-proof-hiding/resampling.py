# Resampling on a tiny oracle: exact trace distance of the two worlds (all of O shown at the end) for random and
# structured algorithms.
import numpy as np, itertools

rs = np.random.default_rng(0)


def haar(n):
    q, r = np.linalg.qr(rs.normal(size=(n, n)) + 1j * rs.normal(size=(n, n)))
    return q


def dist(nx, T, N, kind):
    d = 2 * nx
    fs = list(itertools.product((0, 1), repeat=nx))

    def O(f):
        M = np.zeros((d, d))
        for x in range(nx):
            for y in (0, 1):
                M[2 * x + (y ^ f[x]), 2 * x + y] = 1
        return M

    Os = {f: O(f) for f in fs}
    if kind == 'phase':
        s = np.zeros(d)
        s[0::2] = 1
        s[1::2] = -1
        s = s / np.linalg.norm(s)
        Us = [np.eye(d)] * T
    elif kind == 'std':
        s = np.zeros(d)
        s[0::2] = 1
        s = s / np.linalg.norm(s)
        Us = [np.eye(d)] * T
    else:
        s = haar(d)[:, 0]
        Us = [haar(d) for _ in range(T)]
    st = {}
    for f in fs:
        v = s.astype(complex)
        for U in Us:
            v = U @ (Os[f] @ v)
        st[f] = np.outer(v, v.conj())
    tot = 0
    for xs in itertools.product(range(nx), repeat=N):
        S = sorted(set(xs))
        for f in fs:
            m = 0
            for b in itertools.product((0, 1), repeat=len(S)):
                g = list(f)
                for x, y in zip(S, b):
                    g[x] = y
                m = m + st[tuple(g)] / 2 ** len(S)
            tot += np.abs(np.linalg.eigvalsh(st[f] - m)).sum() / 2
    return tot / len(fs) / nx**N


for nx, T, N in ((8, 1, 1), (8, 1, 2), (8, 1, 3), (8, 2, 1), (9, 2, 2)):
    print(
        nx,
        T,
        N,
        [round(float(dist(nx, T, N, k)), 4) for k in ('phase', 'std', 'rand')],
        'bound',
        round((2 * N * T / nx) ** 0.5, 4),
    )
