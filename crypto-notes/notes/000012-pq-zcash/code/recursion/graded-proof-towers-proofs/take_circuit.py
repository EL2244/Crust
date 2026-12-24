# the circuit Take of an index table, gate by gate on basis states (all gates are permutations); counts and exactness
import random

random.seed(1)


class M:
    def __init__(s):
        s.g = []
        s.n = 0

    def reg(s, k):
        s.n += k
        return list(range(s.n - k, s.n))

    def X(s, a):
        s.g.append((0, a))

    def C(s, a, b):
        s.g.append((1, a, b))

    def T(s, a, b, c):
        s.g.append((2, a, b, c))

    def F(s, a, b, c):
        s.g.append((3, a, b, c))

    def undo(s, i, j):
        s.g += s.g[i:j][::-1]


def run(g, v):
    for x in g:
        if x[0] == 0:
            v[x[1]] ^= 1
        elif x[0] == 1:
            v[x[2]] ^= v[x[1]]
        elif x[0] == 2:
            v[x[3]] ^= v[x[1]] & v[x[2]]
        elif v[x[1]]:
            v[x[2]], v[x[3]] = v[x[3]], v[x[2]]


def take(B, K, L):
    m = M()
    W = 1 + K + L
    S = [m.reg(W) for i in range(B)]
    t = m.reg(W)
    sg = m.reg(K)
    a, h, one, u, e = m.reg(5)
    c = m.reg(B)
    cp = m.reg(K + 1)
    an = m.reg(K)
    m.X(one)
    [m.X(x) for x in sg]

    def cmp():
        for i in range(B):
            p = len(m.g)
            cy = one
            for j in range(K):
                x, y = S[i][1 + j], sg[j]
                m.C(x, y)
                m.C(x, cy)
                m.T(cy, y, x)
                cy = x
            q = len(m.g)
            m.X(cy)
            m.T(cy, S[i][0], c[i])
            m.X(cy)
            m.undo(p, q)

    cmp()
    p = len(m.g)
    d = [one] + c
    for i in range(B):
        m.C(d[i + 1], d[i])
        for j in range(K + 1):
            m.T(d[i], S[i][j], cp[j])
    q = len(m.g)
    for j in range(K):
        m.C(sg[j], cp[1 + j])
    y = a
    for j in range(K):
        m.T(y, cp[j], an[j])
        y = an[j]
    r = len(m.g)
    m.T(y, cp[K], h)
    m.undo(q, r)
    m.undo(p, q)
    for i in range(B)[::-1]:
        m.X(c[i])
        m.T(h, c[i], u)
        [m.F(u, x, z) for x, z in zip(t, S[i])]
        m.T(h, c[i], u)
        m.X(c[i])
    cmp()
    [m.X(x) for x in sg]
    m.X(one)
    m.C(t[0], h)
    [m.T(t[0], sg[j], t[1 + j]) for j in range(K)]
    return m, S, t, sg, a


bits = lambda x, n: [x >> i & 1 for i in range(n)]
for B, K, L in ((3, 3, 2), (4, 4, 3), (5, 6, 4), (12, 161, 304)):
    m, S, t, sg, a = take(B, K, L)
    W = 1 + K + L
    bad = n = 0
    for it in range(4000 if K < 9 else 40):
        ks = sorted({random.getrandbits(K) for i in range(random.randint(0, B))})
        P = {k: random.getrandbits(L) for k in ks}
        s = random.choice(ks) if ks and it % 2 else random.getrandbits(K)
        A = it % 7 > 0

        def st(P, T):
            v = [0] * m.n
            v[a] = int(A)
            for r, k in zip(S, sorted(P)):
                for x, b in zip(r, [1] + bits(k, K) + bits(P[k], L)):
                    v[x] = b
            for x, b in zip(sg, bits(s, K)):
                v[x] = b
            if T is not None:
                for x, b in zip(t, [1] + [0] * K + bits(T, L)):
                    v[x] = b
            return v

        v = st(P, None)
        w = st({k: x for k, x in P.items() if k != s}, P[s]) if A and s in P else v[:]
        u = v[:]
        run(m.g, u)
        bad += u != w
        run(m.g[::-1], u)
        bad += u != v
        n += A and s in P
    print(
        (B, K, L),
        'gates',
        len(m.g),
        'formula without the two swaps',
        B * (W + 14 * K + 14) + 7 * K + 4,
        'wrong',
        bad,
        'taken',
        n,
    )
