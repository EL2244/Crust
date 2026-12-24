# The committed switch (Theorem 1), end to end, from a prime lattice modulus Q down to q=2^64.
# The payload mu is arbitrary, and two programs share (z,yh). Algebra only, no security.
import numpy as np, random, itertools

random.seed(3)
rng = np.random.default_rng(3)
U = np.uint64
ob = lambda a: np.array(a, dtype=object)
Q = 2**521 - 1
bb, n, m, d = 32, 17, 2, 2
v = m * n
t = 2 * v
q = 2**64
L = 16
g = ob([1 << (bb * j) for j in range(n)])
dg = lambda C: ob([[(int(x) % Q >> (bb * j)) % 2**bb for x in C] for j in range(n)])
W = ob([[random.randrange(Q) for _ in range(m)] for _ in range(t)])
R = ob(rng.integers(-2, 3, size=(m, t * n)).tolist())
Z = W.dot(R)
for i in range(t):
    Z[i, i * n : (i + 1) * n] -= g
Vm = np.stack([dg(W[i]).T.ravel() for i in range(t)], 1)
V = [Vm[:, :v], Vm[:, v:]]
I = ob(np.eye(n, dtype=int).tolist())
vec = lambda X, Y: np.concatenate([X, Y], 1).T.ravel()
pad = lambda X: np.concatenate([X, ob(np.zeros((n, v - X.shape[1]), dtype=int).tolist())], 1)
As = list(itertools.product((0, 1), repeat=d))
P = {a: V[a[0]].dot(V[a[1]]) for a in As}


def tree(leaf):
    nd = {a: leaf(a) for a in As}
    for j in range(d - 1, -1, -1):
        for p in itertools.product((0, 1), repeat=j):
            nd[p] = np.concatenate([h * I for h in R.dot(vec(nd[p + (0,)], nd[p + (1,)]))], 1)

    def op(z, a):
        y = ob([0] * v)
        for j, b in enumerate(a):
            y = (y.dot(V[b]) + z[b * v : (b + 1) * v].dot(vec(nd[a[:j] + (0,)], nd[a[:j] + (1,)]))) % Q
        return y

    return g.dot(nd[()]) % Q, op


def lit(i, b):
    C, op = tree(lambda a: pad(I * int(a[i] == b)))
    return C, lambda z, a: (int(a[i] == b), op(z, a)[:n])


def mul(F, H):
    Mf, Mg = dg(F[0]), dg(H[0])
    C, op = tree(lambda a: pad(Mf.dot(P[a])[:, :n].dot(Mg.dot(P[a])[:, :n])))

    def ev(z, a):
        (x, y), (u, w) = F[1](z, a), H[1](z, a)
        return x * u, (op(z, a)[:n] + y.dot(Mg.dot(P[a])[:, :n]) + x * w) % Q

    return C, ev


G = np.array([[1 << (4 * j) for j in range(L)]], dtype=U)
Gi = lambda X: np.concatenate([np.stack([(r >> U(4 * j)) & U(15) for j in range(L)]) for r in X])
rnd = lambda x: ((int(x) % Q * q + Q // 2) // Q) % q
Pi = {a: Gi(np.array([[rnd(int(x) << j) for x in row[:L]] for row in P[a] for j in range(521)], dtype=U)) for a in As}
B = ob([random.randrange(Q) for _ in range(L)])
Fs = {al: mul(lit(0, al[0]), lit(1, al[1])) for al in As}


def commit(fn):
    C = rng.integers(0, q, size=(1, v * 521 * L), dtype=U)
    X = {a: C @ Pi[a] for a in As}
    Y = {a: Gi(fn(X[a])) for a in As}
    D = {a: pad(dg(B.dot(Y[a].astype(object)))) for a in As}
    o = [(Fs[al], D[al]) + tree(lambda a: dg(Fs[al][0]).dot(P[a])[:, :n].dot(D[al])) for al in As]
    return (
        C,
        X,
        Y,
        sum(x[2] for x in o) % Q,
        lambda z, a: sum(op(z, a) + F[1](z, a)[1].dot(Dm) for F, Dm, _, op in o) % Q,
        D,
    )


Bo = rng.integers(0, q, size=(1, L), dtype=U)
cs = [commit(lambda X: Bo @ Gi(X + G)), commit(lambda X: X + Bo @ Gi(G - X))]
print(
    'key equation exact',
    sum(all((c[4](Z, a) - c[3].dot(P[a]) + g.dot(c[5][a])) % Q == 0) for c in cs for a in As),
    'of 8',
)
bt = lambda eta: np.kron(np.array([(int(y) >> j) & 1 for y in eta for j in range(521)], dtype=U), G[0])
er = []
bad = []
for _ in range(2):
    s, mu = rng.integers(0, q, size=1, dtype=U), rng.integers(0, q, size=L, dtype=U)
    r = random.randrange(Q)
    z = (r * Z + 2) % Q
    # aligned extreme noise, wide B_y
    yh = (r * B + ob([(int(x) * Q + q // 2) // q + 2**300 for x in mu])) % Q
    for i, (C, X, Y, M, zH, D) in enumerate(cs):
        for a in As:
            big = np.array([rnd(x) for x in zH(z, a)[:L] + yh.dot(Y[a].astype(object))], dtype=U)
            f = lambda M_: int(
                np.abs(((s @ C + bt(r * M_ % Q) + U(2)) @ Pi[a] - big - s @ X[a] + mu @ Y[a]).astype(np.int64)).max()
            ).bit_length()
            er.append(f(M))
            bad.append(f(cs[1 - i][3]))
print(
    'Eval err bits max',
    max(er),
    'on',
    len(er),
    '| bound',
    (3 * 15 * cs[0][0].shape[1]).bit_length(),
    '| wrong M min',
    min(bad),
)
# The service supplies the program commitment M, and then 0 in its place. Rule: s, r and the noise depend on M (through
# pp)
C, M = cs[0][0], cs[0][3]
for rule in (0, 1):
    w = 0
    for _ in range(5):
        co = [
            (rng.integers(0, q, size=1, dtype=U), random.randrange(Q), rng.integers(0, 5, size=C.shape[1], dtype=U))
            for _ in range(2)
        ]
        (s, r, e1), (s2, r2, e2) = co[0], co[rule]
        dd = ((s @ C + e1 + bt(r * M % Q)) - (s2 @ C + e2))[::L]
        w += sum((int(dd[j]) & 1) << j for j in range(521)) * pow(int(M[0]), -1, Q) % Q == r
    print('two M, r recovered', 'with rule' if rule else 'without rule', w, 'of 5')
