# keys as prefixes: the map iota on records, block by block (brute force), and its cell bound
import random, numpy as np

random.seed(3)
rng = np.random.default_rng(3)


def run(r, c, ka, U, tr, mx):
    n = 1 << r + c
    inn = lambda v: v & ((1 << c) - 1)
    out = lambda v: v >> c
    st = dict(call=0, node=0, child=0, off=0, sh=0)
    for _ in range(tr):
        ks = random.sample(range(1 << ka), U)
        al = [(i, p) for i in range(U) for p in range(1 << r - ka) if random.random() < 0.7] or [(0, 0)]
        first = {(ks[i] << r - ka | p) << c: (i, p) for i, p in al}
        frow = {w: x for x, w in first.items()}

        def io(D):
            R = {x for x in D if x in first}
            while True:
                Z = [inn(D[x]) for x in R]
                N = {x for x in D if x not in R and inn(x) in Z}
                if not N:
                    break
                R |= N
            if 0 in Z or len(set(Z)) < len(Z):
                return None
            by = {inn(D[x]): x for x in R}
            wd = lambda x: (first[x],) if x in first else wd(by[inn(x)]) + (out(x) ^ out(D[by[inn(x)]]),)
            return {x: y for x, y in D.items() if x not in R}, {wd(x): D[x] for x in R}

        row = lambda w, H: frow[w[0]] if len(w) == 1 else H[w[:-1]] ^ (w[-1] << c)

        def st_(Dh, H):  # iota^*
            if any(len(w) > 1 and w[:-1] not in H for w in H):
                return None
            P = list(Dh.items()) + [(row(w, H), v) for w, v in H.items()]
            D = dict(P)
            if len(D) < len(P) or len(set(D.values())) < len(P):
                return None
            return D if io(D) == (Dh, H) else None

        H = {}
        for _ in range(random.randint(0, mx)):
            H[
                (
                    random.choice(list(H)) + (random.randrange(1 << r),)
                    if H and random.random() < 0.6
                    else (random.choice(al),)
                )
            ] = random.randrange(n)
        Dh = dict(zip(random.sample(range(n), m := random.randint(0, mx)), random.sample(range(n), m)))
        Z = {inn(v) for v in H.values()}
        t = len(H) + len(Dh) + 1
        bd = ((t + 1) / 2**c + t / n) * n

        def blk(rest, ext, vals, real):
            C = st_(*rest)
            im = {v: st_(*ext(v)) for v in vals}
            if C is None:
                assert all(d is None for d in im.values())
                st['off'] += 1
                return 0
            rv, add = real(C)
            com = [v for v in vals if im[v] is not None]
            assert all(im[v] == add(v) for v in com) and set(com) <= set(rv)
            l = max(len(vals), len(rv)) - len(com)
            assert l <= bd
            st['sh'] = max(st['sh'], l / bd)
            return 1

        x = random.randrange(n)
        if x not in first and inn(x) not in Z:
            Ch = {a: b for a, b in Dh.items() if a != x}
            st['call'] += blk(
                (Ch, H),
                lambda v: ({**Ch, x: v}, H),
                [v for v in range(n) if v not in Ch.values()],
                lambda C: ([v for v in range(n) if v not in C.values()], lambda v: {**C, x: v}),
            )
        if x not in H.values():
            Ch = {a: b for a, b in Dh.items() if b != x}
            st['call'] += blk(
                (Ch, H),
                lambda v: ({**Ch, v: x}, H),
                [v for v in range(n) if v not in Ch],
                lambda C: ([v for v in range(n) if v not in C], lambda v: {**C, v: x}),
            )
        for w in H:
            H0 = {a: b for a, b in H.items() if a != w}
            if any(a[:-1] == w for a in H):
                D = st_(Dh, H)
                if D:
                    assert inn(H[w]) in {inn(a) for a in D if a != row(w, H)}
                    st['child'] += 1
            else:
                st['node'] += blk(
                    (Dh, H0),
                    lambda v: (Dh, {**H0, w: v}),
                    list(range(n)),
                    lambda C: (
                        [v for v in range(n) if v not in C.values()] if row(w, H0) not in C else 1 / 0,
                        lambda v: {**C, row(w, H0): v},
                    ),
                )
    print(r, c, ka, U, st)


run(3, 4, 2, 2, 1500, 3)
run(2, 5, 2, 3, 1500, 4)
run(4, 3, 3, 2, 1500, 3)
w = 0
for _ in range(5000):
    m, a, b = rng.integers(1, 30), rng.integers(0, 8), rng.integers(0, 8)
    if a + b == 0:
        continue
    K = lambda d: np.eye(d + 1) - np.outer(z := np.r_[1, -np.ones(d) / d**0.5], z)
    J = np.zeros((m + a + 1, m + b + 1))
    J[np.arange(m + 1), np.arange(m + 1)] = 1
    w = max(w, np.linalg.norm(K(m + a) @ J - J @ K(m + b), 2) / 4 / max(a / (m + a), b / (m + b)) ** 0.5)
print('cell ratio %.3f' % w)
