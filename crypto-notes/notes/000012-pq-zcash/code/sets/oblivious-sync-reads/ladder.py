# Laddered key equation (independent secret per rung): sum_b z^(b) H^(b) = r_len C P_a - f r_0 g. noise tracked over Z
from key_equation import *

np.random.seed(2)
WR = W.dot(R)
IG = WR - Z


def test(d, dep):
    ln = d * (2 ** (dep + 1) - 1)
    r = [random.randrange(Q) for _ in range(ln + 1)]
    # (signal, noise)
    z = [
        np.stack([(r[b + 1] * WR - r[b] * IG) % Q, ob(np.random.randint(-2, 3, size=Z.shape).tolist())])
        for b in range(ln)
    ]

    def opn(node, a, off):
        c = np.zeros((2, w), dtype=object)
        for j, b in enumerate(a):
            c = c.dot(V[b]) + z[off + d - 1 - j][:, b * w : (b + 1) * w].dot(
                vec(node(a[:j] + (0,)), node(a[:j] + (1,)))
            )
        return c[:, :n]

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
        return g.dot(nd(())) % Q, d, lambda a, o: (a[i], opn(nd, a, o))

    def mul(F, Gg):
        Mf, Mg = (ob([dig(x) for x in C[0]]).T for C in (F, Gg))
        nd = lambda p: np.tensordot(np.tensordot(Bs[len(p)], Mg.dot(P(p)), 2), Mf.dot(P(p)), 2)

        def ev(a, o):
            (x, cf), (y, cg) = F[2](a, o + Gg[1]), Gg[2](a, o)
            return x * y, opn(nd, a, o + F[1] + Gg[1]) + cf.dot(Mg.dot(P(a))[:, :n]) + x * cg

        return g.dot(nd(())) % Q, F[1] + Gg[1] + d, ev

    c1 = {d: (g.dot(one[0]) % Q, d, lambda a, o: (1, opn(lambda p: one[len(p)], a, o)))}
    for x in range(3 * d, ln + 1, 2 * d):
        c1[x] = mul(c1[d], c1[x - 2 * d])

    def nand(F, Gg):
        M = mul(F, Gg)
        o1 = c1[M[1]]
        return (o1[0] - M[0]) % Q, M[1], lambda a, o: (lambda u, v: (1 - u[0], v[1] - u[1]))(M[2](a, o), o1[2](a, o))

    lay = [inp(random.randrange(d)) for _ in range(2**dep)]
    while len(lay) > 1:
        lay = [nand(lay[i], lay[i + 1]) for i in range(0, len(lay), 2)]
    C, l_, ev = lay[0]
    ok = mx = ones = 0
    for _ in range(10):
        a = tuple(random.randint(0, 1) for _ in range(d))
        v, c = ev(a, 0)
        ones += v
        ok += all((r[ln] * C.dot(P(a))[:n] - v * r[0] * g - c[0]) % Q == 0)
        mx = max(mx, max(abs(x) for x in c[1]).bit_length())
    print(
        'd',
        d,
        'depth',
        dep,
        'rungs',
        ln,
        'identity',
        ok,
        '/10 ones',
        ones,
        'noise bits',
        mx,
        'bound',
        (d + 2) * (dep + 5) * 10,
        flush=True,
    )


for d, dep in ((4, 1), (8, 2), (8, 3)):
    test(d, dep)
