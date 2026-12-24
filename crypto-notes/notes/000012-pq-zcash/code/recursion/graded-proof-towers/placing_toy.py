# Placing of cells and the frame property of readers on the batch and leaf tables, digests from a set of 2^n values;
# random and greedy callers
from mode_tables import *

random.seed(1)


def world(nm, n):
    S = [rb(32) for i in range(1 << n)]
    if nm == 'B':
        m = B(rb(32), 8, [2, 1], [3, 2], {1: 1})
        S[0] = m.iv
        ky = lambda a, b: m.fd[:24] + bytes(u ^ v for u, v in zip(m.fd[24:], P('<2I', a, b)))

        def gen(v):
            k, b = random.choice([(6, 0), (6, 0), (1, 1), (1, 0), (2, 0), (5, 0), (4, 0), (4, 1), (4, 2)])
            l = random.randrange(2)
            h = random.randint(1, m.dp[l])
            cv = (
                m.fd
                if (k, b) == (1, 1)
                else (
                    ky(l + 256 * h, random.randrange(1 << m.dp[l] - h))
                    if k == 5
                    else ky(l, random.randrange(1 << m.dp[l])) if (k, b) == (4, 0) else v()
                )
            )
            return (
                TB << 16 | k | b << 8,
                cv + v() + (rb(16) + P('<4I', 0, random.randrange(3), 0, 0) if k == 2 else v()),
            )

        return m, S, gen, 1, lambda x: m.kind(x) == (2, 0)
    if nm == 'K':
        c = [rb(32), S[1]]
        m = K({c[0]: (4, 5, 1, 2), c[1]: (8, 4, 1, 3)})

        def gen(v):
            k = random.choice([1, 1, 2, 3])
            j = random.randrange(3)
            return (
                0x9F << 56 | k << 32 | (1 if k == 3 else j) << 40 | random.randrange(2 if k != 2 else 6),
                (random.choice(c) if k == 1 and j == 0 else v()) + v() + v() + v() + (bytes(32) if k == 3 else v()),
            )

        return m, S, gen, 0, lambda x: m.kind(x) == 1


def game(nm, n, c, greedy, brk):
    m, S, gen, tau, coin = world(nm, n)
    E = {}
    pl = {}
    par = {}
    dg = {}
    un = set()
    nms = set()
    at = {}
    wk = {}
    pool = S[:2]
    v = lambda: random.choice(pool if random.random() < 0.8 else S)
    worst = 0

    def where(x):
        p = m.fixed(x)
        l = m.link(x)
        return (p, None) if p is not None else (m.nxt(x, pl[dg[l]]), dg[l]) if l in dg else (None, None)

    bar = lambda x, p: {
        d
        for d in S
        if (m.cls(x), d) in dg
        or brk != 1
        and (m.cls(x), d) in un
        or brk != 2
        and (p, d) in nms
        or brk != 3
        and nm == 'B'
        and d == m.iv
        and m.cls(x) == (6, 0)
    }

    def walk(x):
        o = []
        st = [x]
        while st and len(o) < 999:
            y = st.pop()
            o.append(y)
            st += [par[y]] * (par[y] is not None) + [at[t] for t in m.true(y, pl[y]) if t in at]
        return o

    for j in range(c):
        C_ = [
            x for x in (gen(v) for i in range(8 if greedy and j > c // 2 else 1)) if x not in E and m.cls(x) is not None
        ]
        if not C_:
            continue
        x = max(C_, key=lambda x: len(bar(x, where(x)[0])) if where(x)[0] is not None else -1)
        p, q = where(x)
        d = random.choice(S)
        pool += [W(x, i) for i in range(len(x[1]) // 32) if W(x, i) in S] + [d, d]
        if p is None:
            E[x] = d
            if m.link(x):
                un.add(m.link(x))
        else:
            b = bar(x, p)
            worst = max(worst, len(b) - len(E) - tau)
            if d in b:
                return 1, 0, worst, 0
            E[x] = d
            pl[x] = p
            par[x] = q
            wk[x] = walk(x)
            dg[m.cls(x), d] = x
            at[p, d] = x
            nms |= set(m.true(x, p))
    bad = sum(walk(x) != wk[x] for x in pl)
    VP = {x: {m.fixed(x)} - {None} for x in E}
    for r in range(5):
        for x in E:
            for y in E:
                if m.link(x) == (m.cls(y), E[y]):
                    VP[x] |= {m.nxt(x, p) for p in VP[y]}
    return 0, bad + sum(bool(VP[x]) and VP[x] != {pl.get(x)} for x in E), worst, max(map(len, wk.values()), default=0)


def ftest(nm, n, c):  # frame property: static readers, least matches, unclean records allowed
    m, S, gen, tau, coin = world(nm, n)
    pool = S[:2]
    v = lambda: random.choice(pool)
    E = {}
    for j in range(c):
        x = gen(v)
        if m.cls(x) is not None:
            E[x] = random.choice(S)
            pool.append(E[x])

    def rd(z, Z):
        o = []

        def look(c, w, f):
            if len(o) > 60:
                return None
            y = min((y for y in Z if (m.cls(y), Z[y]) == (c, w)), default=None)
            o.append((c, w, y))
            return y

        try:
            m.read(z, look)
        except AssertionError:
            pass
        return o

    bad = ch = 0
    for x in E:
        Z = dict(E)
        del Z[x]
        e = (m.cls(x), E[x])
        L1 = any(e == (m.cls(y), Z[y]) for y in Z) or any(e in m.names(y) for y in E)
        for z in filter(coin, E):
            a, b = rd(z, Z), rd(z, E)
            i, j = (e in [t[:2] for t in o] for o in (a, b))
            bad += i != j or not i and a != b or i and not L1
            ch += a != b
    return bad, ch


for nm in 'BK':
    # rules: 1 links, 2 names, 3 targets (the leaf has none)
    for n, c, g, brk in ((9, 24, 0, 0), (9, 24, 1, 0), (7, 30, 0, 0), (7, 30, 0, 1), (7, 30, 0, 2)) + (
        (5, 14, 0, 3),
    ) * (nm == 'B'):
        r = [game(nm, n, c, g, brk) for i in range(500)]
        print(
            nm,
            'n',
            n,
            'c',
            c,
            'greedy',
            g,
            'rule off',
            brk,
            'hit rate %.3f bound %.3f' % (sum(x[0] for x in r) / len(r), (c * c / 2 + c) / 2**n),
            'violations',
            sum(x[1] for x in r),
            'barred - (j-1+tau) max',
            max(x[2] for x in r),
            'longest walk',
            max(x[3] for x in r),
        )
    r = [ftest(nm, 4, 22) for i in range(150)]
    print(nm, 'frame violations', sum(x[0] for x in r), 'walks changed', sum(x[1] for x in r))
