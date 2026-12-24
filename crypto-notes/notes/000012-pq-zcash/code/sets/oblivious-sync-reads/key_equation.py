# Key equation with homomorphic commitment: identity mod Q and integer norm of H. K=1, tiny shape, no security
import numpy as np, random

random.seed(2)
ob = lambda a: np.array(a, dtype=object)
bb, n, m = 8, 2, 2
Q = 1 << (bb * n)
w = m * n
t = 2 * w
g = ob([1 << (bb * j) for j in range(n)])
dig = lambda x: [(int(x) % Q >> (bb * j)) & 255 for j in range(n)]
W = ob([[random.randrange(Q) for _ in range(m)] for _ in range(t)])
R = ob([[random.randint(-1, 1) for _ in range(t * n)] for _ in range(m)])
Z = W.dot(R)
for i in range(t):
    Z[i, i * n : (i + 1) * n] -= g
Vm = ob([sum((dig(x) for x in W[i]), []) for i in range(t)]).T
V = [Vm[:, :w], Vm[:, w:]]
I = ob(np.eye(n, dtype=int).tolist())


def vec(X0, X1):
    Y = np.concatenate([X0, X1], 1)
    return np.swapaxes(Y, 0, 1).reshape((t * n,) + Y.shape[2:])


def L(X0, X1):
    h = np.tensordot(R, vec(X0, X1), 1)
    X = np.zeros((n, w) + h.shape[1:], dtype=object)
    for c in range(m):
        for j in range(n):
            X[j, c * n + j] = h[c]
    return X


def opn(node, a):  # node(prefix)->short X ; returns H (t,tn,n) with g X_root P_a - g X_leaf E = <Z,H>
    H = np.zeros((t, t * n, w), dtype=object)
    for j, b in enumerate(a):
        x = vec(node(a[:j] + (0,)), node(a[:j] + (1,)))
        H = np.tensordot(H, V[b], 1)
        for i in range(w):
            H[b * w + i, :, i] += x
    return H[:, :, :n]


def test(d, dep):  # bound: (d+2)(depth+5) log(w*base)
    B = np.zeros((n, w, n, w, n, w), dtype=object)
    for i in range(n):
        for j in range(n):
            for k in range(n):
                B[i, k, i, j, j, k] = 1
    Bs = {d: B}
    for j in range(d - 1, -1, -1):
        f = lambda b: np.swapaxes(np.tensordot(np.swapaxes(np.tensordot(Bs[j + 1], V[b].T, 1), 3, 5), V[b].T, 1), 3, 5)
        Bs[j] = L(f(0), f(1))
    one = {d: np.concatenate([I, 0 * ob(np.zeros((n, w - n), dtype=int).tolist())], 1)}
    for j in range(d - 1, -1, -1):
        one[j] = L(one[j + 1], one[j + 1])

    def P(p):
        X = ob(np.eye(w, dtype=int).tolist())
        for b in p:
            X = X.dot(V[b])
        return X

    def inp(i):
        up = {i: L(0 * one[i + 1], one[i + 1])}
        for j in range(i - 1, -1, -1):
            up[j] = L(up[j + 1], up[j + 1])
        nd = lambda p: up[len(p)] if len(p) <= i else p[i] * one[len(p)]
        return g.dot(nd(())) % Q, lambda a: (a[i], opn(nd, a))

    c1 = (g.dot(one[0]) % Q, lambda a: (1, opn(lambda p: one[len(p)], a)))

    def nand(F, Gg):
        Mf, Mg = (ob([dig(x) for x in C[0]]).T for C in (F, Gg))
        nd = lambda p: np.tensordot(np.tensordot(Bs[len(p)], Mg.dot(P(p)), 2), Mf.dot(P(p)), 2)

        def ev(a):
            (x, Hf), (y, Hg) = F[1](a), Gg[1](a)
            return 1 - x * y, c1[1](a)[1] - (opn(nd, a) + np.tensordot(Hf, Mg.dot(P(a))[:, :n], 1) + x * Hg)

        return (c1[0] - g.dot(nd(()))) % Q, ev

    lay = [inp(random.randrange(d)) for _ in range(2**dep)]
    while len(lay) > 1:
        lay = [nand(lay[i], lay[i + 1]) for i in range(0, len(lay), 2)]
    C, ev = lay[0]
    ok = 0
    mx = 0
    ones = 0
    for _ in range(12):
        a = tuple(random.randint(0, 1) for _ in range(d))
        v, H = ev(a)
        ones += v
        ok += all((C.dot(P(a))[:n] - v * g - np.tensordot(Z, H, 2)) % Q == 0)
        mx = max(mx, max(abs(x) for x in H.ravel()).bit_length())
    print(
        'd',
        d,
        'depth',
        dep,
        'identity',
        ok,
        '/12 ones',
        ones,
        'log|H|',
        mx,
        'bound',
        (d + 2) * (dep + 5) * 10,
        flush=True,
    )


if __name__ == '__main__':
    for d, dep in ((4, 1), (8, 2), (16, 2), (16, 3), (40, 3)):
        test(d, dep)
