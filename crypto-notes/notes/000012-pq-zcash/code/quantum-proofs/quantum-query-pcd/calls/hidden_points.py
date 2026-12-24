# Hidden points: two runs whose functions differ at one point. F_7, m = 3, d = 5; control: the picture that ignores
# called points.
# usage: seed
import numpy as np, itertools, random, sys

p = 7
m = 3
C = list(itertools.product((0, 1), repeat=m))
random.seed(int(sys.argv[1]))
inv = lambda a: pow(int(a) % p, p - 2, p)


def null(A):  # left null space basis: x with xA=0
    A = np.array(A) % p
    n = A.shape[0]
    M = np.hstack([A, np.eye(n, dtype=int)])
    r = 0
    for c in range(A.shape[1]):
        k = [i for i in range(r, n) if M[i, c]]
        if not k:
            continue
        M[[r, k[0]]] = M[[k[0], r]]
        M[r] = M[r] * inv(M[r, c]) % p
        for i in range(n):
            if i != r and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
    return M[r:, A.shape[1] :], M[:r, : A.shape[1]]


def pt():
    while True:
        z = tuple(random.choice([0, 1, random.randrange(2, p)]) for _ in range(m))
        if any(x > 1 for x in z):
            return z


P = []
while len(P) < 4:
    z = pt()
    if z not in P:
        P.append(z)
bas = lambda x, k: [(1 - x) % p, x % p] + [x * (1 - x) * x**i % p for i in range(k)]


def vals(k):
    return np.array(
        [
            [np.prod([bas(z[i], k)[e[i]] for i in range(m)]) % p for z in P]
            for e in itertools.product(range(k + 2), repeat=m)
            if max(e) > 1
        ]
    )


assert len(null(vals(4))[1]) == 4
E = np.array([[np.prod([bas(z[i], 0)[w[i]] for i in range(m)]) % p for z in P] for w in C])
S = null(vals(3))[1]
Y = list(itertools.product(range(p), repeat=4))
cache = {}


def pic(Q, free=False):
    key = (Q, free)
    if key in cache:
        return cache[key]
    N = null(E[:, list(Q)])[0] if Q else np.eye(8, dtype=int)
    R = [w for w in range(8) if not N[:, w].any()]
    Qe = () if free else Q
    qQ = {
        w: (np.ones(4, dtype=int) if not Qe or w in R else next(v * inv(v[w]) % p for v in N if v[w]) @ E % p)
        for w in range(8)
    }
    SQ = (null(S[:, list(Qe)])[0] @ S % p) if Qe else S
    B = np.zeros((len(Y), 8), bool)
    D = np.zeros((len(Y), 8), int)
    for j, y in enumerate(Y):
        y = np.array(y)
        M = (E * y) @ SQ.T % p
        rows = []
        for w in range(8):
            v = M[w].copy()
            q = np.eye(8, dtype=int)[w]
            for u, qu, c in rows:
                if v[c]:
                    f = v[c]
                    v = (v - f * u) % p
                    q = (q - f * qu) % p
            nz = np.nonzero(v)[0]
            if len(nz):
                c = nz[0]
                f = inv(v[c])
                rows.append((v * f % p, q * f % p, c))
                B[j, w] = True
                qz = np.ones(4, dtype=int)
            else:
                qz = q @ E % p
            if w in R and not free:
                qz = np.ones(4, dtype=int)
            D[j, w] = (y * E[w] * (qz * qQ[w] - 1)).sum() % p
    cache[key] = (R, B, D)
    return cache[key]


om = np.exp(2j * np.pi * np.arange(p) / p)
sh = (p,) * 4


def add(a, i, y, H):
    return np.roll(a.reshape((-1,) + sh), y, axis=1 + i).reshape(a.shape) * om[y * (E[:, i] @ H) % p]


def call(a, Q, i, v, H, fr):
    a = a * om[-(pic(Q, fr)[2] @ H) % p]
    b = sum(add(a, i, y, H) * om[-y * v % p] for y in range(p)) / p
    return b * om[pic(tuple(sorted(Q + (i,))), fr)[2] @ H % p]


reg = [(i, y) for i in (1, 2, 3) for y in (1, 3)]


def query(a, Q, H, fr):
    D = pic(Q, fr)[2] @ H
    a = a * om[-D % p]
    return np.vstack([add(a[k : k + 1], i, y, H) for k, (i, y) in enumerate(reg)]) * om[D % p]


n2 = lambda a: float((abs(a) ** 2).sum())
rs = np.random.RandomState(int(sys.argv[1]))
for fr in (False, True):
    H0 = rs.randint(p, size=8)
    d0 = qe = run = om2 = end = tot = 0
    U = np.linalg.qr(rs.randn(6, 6) + 1j * rs.randn(6, 6))[0]
    for x in range(8):
        H1 = H0.copy()
        H1[x] = (H1[x] + 1 + rs.randint(p - 1)) % p
        s = np.zeros((6, len(Y)), complex)
        s[:, 0] = 1 / np.sqrt(6)
        if x in pic((0,))[0]:
            continue
        for v0 in range(p):
            a0, a1 = call(s, (), 0, v0, H0, fr), call(s, (), 0, v0, H1, fr)
            d0 += n2(a0 - a1) / 8
            Q = (0,)
            a0, a1 = U @ query(a0, Q, H0, fr), U @ query(a1, Q, H1, fr)
            F = ~pic(Q, fr)[1][:, x]
            e = a1 - a0 * F
            qe += n2(e) / 8
            st = [(a0, a1, e, Q, v0)]
            for step in range(2):
                nx = []
                for a0, a1, e, Q, v in st:
                    rest = [i for i in (1, 2, 3) if i not in Q]
                    i = rest[v % len(rest)]
                    Q2 = tuple(sorted(Q + (i,)))
                    if x in pic(Q2)[0]:
                        F = ~pic(Q, fr)[1][:, x]
                        run += n2(a1 - a0 * F - e) / 8
                        end += n2(a0 * ~F) / 8
                        tot += n2(a1 - a0) / 8
                        continue
                    om2 += n2(a0 * (pic(Q, fr)[1][:, x] & ~pic(Q2, fr)[1][:, x])) / 8
                    for w in range(p):
                        nx.append(
                            (call(a0, Q, i, w, H0, fr), call(a1, Q, i, w, H1, fr), call(e, Q, i, w, H1, fr), Q2, w)
                        )
                st = nx
            for a0, a1, e, Q, v in st:
                F = ~pic(Q, fr)[1][:, x]
                run += n2(a1 - a0 * F - e) / 8
                end += n2(a0 * ~F) / 8
                tot += n2(a1 - a0) / 8
    print(
        P,
        'control picture' if fr else 'recorded picture',
        't=0 dist^2 %.4f | query err^2 %.4f (<=4/8) | run err^2 %.5f vs sum Omega %.5f | Omega+end %.4f (<=1/8) | total^2 %.3f'
        % (d0, qe, run, om2, om2 + end, tot),
    )
