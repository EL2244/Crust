# planting of opened columns, classical toy with short digests: after both tests, with node and step values off L_1,
# planting moves the walk of no older cell; without test 1 or without L_1 it does
import random


def run(seed, test=1, offL=1, M=6):
    # two shapes: 1 or 2 blocks a column; binary tree, two columns, one top
    R = random.Random(seed)
    ells = (1, 2)

    def cls(x):
        return x[0]

    def names(x):
        c, w = x
        # top in w1 (shape 0) or w2 (shape 1)
        if c[0] == 's':
            return ([(('s', c[1] - 1), w[0])] if c[1] else []) + [(('n',), w[1]), (('n',), w[2])]
        if c[0] == 'n':
            return [(('b', l - 1, a), w[a]) for l in ells for a in (0, 1)]
        return [(('b', c[1] - 1, c[2]), w[0])] if c[1] else []

    def L1(x, Z):
        return {v for u, v in Z.items() if u[0] == x[0]} | {v for u in list(Z) + [x] for c, v in names(u) if c == x[0]}

    def walk(x, Z):
        out = []
        st = [x]
        while st:
            for c, v in names(st.pop()):
                m = sorted(u for u in Z if u[0] == c and Z[u] == v)
                out.append((c, v, m[:1]))
                st += m[:1]
        return out

    r = lambda: R.randrange(M)
    Z = {}

    def call(x, off=1):
        if x not in Z:
            ok = [v for v in range(M) if not off or v not in L1(x, Z)]
            if not ok:
                raise KeyError
            Z[x] = R.choice(ok)
        return Z[x]

    for _ in range(R.randint(1, 5)):
        old = lambda: R.choice(list(Z.values()) + [r()])
        call(
            R.choice(
                [
                    (('s', R.randrange(2)), (old(), old(), old())),
                    (('n',), (old(), old())),
                    (('b', R.randrange(2), R.randrange(2)), (old(), r())),
                ]
            )
        )
    older = list(Z)
    sh = R.randrange(2)
    l = ells[sh]
    dg = {(j, a): r() for j in range(l) for a in (0, 1)}
    if test and any(
        v in {y for u, y in Z.items() if u[0] == ('b',) + k} | {y for u in Z for c, y in names(u) if c == ('b',) + k}
        for k, v in dg.items()
    ):
        return None
    top = call((('n',), (dg[l - 1, 0], dg[l - 1, 1])), offL)
    s0 = call((('s', 0), (sh, r(), r())), offL)
    call((('s', 1), (s0, top, r()) if sh == 0 else (s0, r(), top)), offL)
    pl = [(('b', j, 0), (dg[j - 1, 0] if j else r(), r())) for j in range(l)]
    if any(x in Z for x in pl):
        return None
    w = [walk(x, Z) for x in older]
    for j, x in enumerate(pl):
        Z[x] = dg[j, 0]
    return w != [walk(x, Z) for x in older]


for t, o in ((1, 1), (0, 1), (1, 0)):
    res = []
    for s in range(30000):
        try:
            res.append(run(s, t, o))
        except KeyError:
            pass
    res = [x for x in res if x is not None]
    print('test', t, 'off L1', o, 'runs', len(res), 'older walks moved', sum(res))
