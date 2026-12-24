"""A's menus and random moves against the recursive design.  Usage and commands: driver.py."""

from driver import *


def env(w):
    h = w.P.rs(w)[0]
    return h, ep(w.P.height(w.L)), w.P.F0, 50 + w.step


XV = lambda w: getattr(w.P, "XV", 0)


def m_shape(w):
    h, e, f, i = env(w)
    wide = w.nu == 2
    U = [SL(H(0), 1), SL(H(2), 0), OP(AD(0), 1)] + wide * [OP(H(0), 1)] + wide * bool(w.inband) * [SL(H(0), 1) + (1,)]
    pub = [(0, f, h, 0, 3), (-1 - f - XV(w), f, h, i, 3)] + wide * (
        [(0, f + 1, h, 0, 3), (1, f, h, 0, 3), (0, 0, h, i, 3)] + [(0, f, r, 0, 3) for r in w.P.rs(w)[1:]]
    )
    M = pairs(w, (A_, B_, Y_), [(1, 0), (0, 1), (1, 1), (2, 0)] + wide * [(0, 2), (0, 0)], U, pub, flip=wide)
    M += [m for m in (('pay', (0, (IN(A_),)) + pub[0], (1, (IN(A_),)) + pub[0]),) if w.allowed(m)]
    return (
        [[m] for m in M]
        + blocks(w)
        + redos(w, (f, f + 1, f + 2))
        + [[('addr', 0, 1)], [('addr', 0, 2)]] * (len(w.addrs) == 3)
    )


def m_three(w):  # n = 3: more than one group
    h, e, f, i = env(w)
    U = [SL(H(0), 1), OP(AD(0), 1)]
    M = pairs(
        w,
        (A_, B_, R_),
        [(3, 0), (2, 1), (1, 2), (0, 3)] if w.nu == 2 else [(1, 0)],
        U,
        [(-3 - f - XV(w), f, h, i, 3)],
        flip=w.nu == 2,
    )
    return [[m] for m in M] + blocks(w) + redos(w, (f,)) + [[('tick',)]] + w.P.adv(w)


def m_link(w):
    h, e, f, i = env(w)
    M = [
        [m]
        for m in pairs(
            w, (A_, Y_, R_), [(1, 0), (0, 1)], [SL(H(0), 1)], [(-1 - f - XV(w), f, r, i, 0) for r in w.P.rs(w)[:2]]
        )
    ]
    M += [x + [('block', (len(w.pool),))] for x in M[:8]] + [
        [m] for m in asks(w, (A_, Y_), [(e - 1,), (e,)])
    ] * getattr(w.P, 'sync', 0)
    q = len(w.reqs)
    M += [[('hear', q - 1, x)] for x in {q - 1, 0} if q and 'D' in w.level]
    return waits(w) + [[('tick',), ('tick',)]] + blocks(w) + redos(w, (f, f + 1)) + M


def m_sender(w):
    h, e, f, i = env(w)
    n, o, c, na = len(w.pool), len(w.opens), len(w.owncoins), len(w.addrs)
    age = getattr(w.P, 'AGE', [])
    M = []
    ov = [()] + ([((l, c - 1),) for l in w.P.LABELS] + [tuple((l, c - 1) for l in w.P.LABELS)] if c else [])
    for a in sorted({0, na - 1}) * ('N' in w.level):
        for x in ov:
            M.append([('own', (), H(a), 2, x), ('block', (n,)), ('give', a, O(o))] + age)
        M.append([('own', (), H(0), 2, ()), ('block', (n,)), ('give', a, O(o))] + age)
        if o:
            M.append([('give', a, O(o - 1))])
    for m in pairs(w, (A_,), [(1, 0)], [], [(0, f, h, 0, 0)]):
        M += [[m], [m, ('block', (n,))]]
    M += [
        [m, ('block', (n,))] + age
        for m in pairs(w, (A_, Y_), [(1, 1)], [OP(AD(0), 1), SL(H(0), 1), OP(H(0), 1)], [(0, f, h, 0, 0)])[:9]
    ]
    return (
        M
        + [[('tick',)], [('tick',), ('tick',)]]
        + [[m] for m in (('addr', 0, 1), ('addr', 0, 0)) if na == 3 and w.allowed(m)]
        + w.P.adv(w)
    )


def m_steal(w):
    h, e, f, i = env(w)
    n, o, k = len(w.pool), len(w.opens), len(w.picked)
    M = []
    N_ = 'N' in w.level
    for m in pairs(w, (A_, Y_), [(1, 0), (0, 1)], [SL(H(0), 1)], [(-1 - f - XV(w), f, h, i, 0)]):
        M += [[m]] + [[m, ('pick', -1, p)] for p in w.P.PATHS]
    for m in pairs(w, (A_, Y_), [(1, 1)], [OP(H(0), 1)], [(0, f, h, 0, 0)]):
        M += [[m, ('pick', -1, p)] for p in w.P.OPATH]
    if k:
        for l in w.P.LABELS:
            M.append([('own', (), H(0), 1, ((l, K(k - 1)),)), ('block', (n,))] + N_ * [('give', 0, O(o))])
        if k > 1 and 'U' in w.level:
            M.append([('maul', 'up', n - 1, K(k - 1), K(k - 2)), ('block', (n,))])
        if N_:
            M += [[('give', a, K(k - 1))] for a in (0, 2)]
    if o and N_:
        M.append([('give', 0, O(0))])
    return M + [[('tick',)]] + blocks(w) + w.P.adv(w)


def m_quiet(w):
    h, e, f, i = env(w)
    M = []
    V = w.vers
    rs = w.P.rs(w)[:2]
    for d in (0, 1):
        u = min([u for u in range(2, w.nu) if u not in w.plan[d]] + [w.nu])
        P = list(
            plans(
                w,
                d,
                (A_, Y_),
                [(1, 0), (0, 1)],
                [SL(H(0), 1)] + [SL(('q', 0), 1)] * bool(w.qowner[d]),
                [(-1 - f - XV(w), f, r, 40 + u, 0) for r in rs],
                False,
            )
        )
        P += [(0, (IN(y), OP(AD(0), 1)), 0, f, h, 0, 0) for y in (A_, R_)]
        M += (
            [('qpay', d, u, q) for q in P] * (u < 4)
            + [('qredo', d, u, h, x) for u in w.plan[d] if u > 1 for x in (f, f + 1)]
            + [('qaddr', d, 2 * d)] * (not w.qowner[d])
        )
    two = [u for u in range(2, w.nu) if u in V[0] and u in V[1]]
    last = lambda d, u: (u, len(V[d][u]) - 1)
    for u in two:
        for k0, k1 in itertools.product(range(len(V[0][u])), range(len(V[1][u]))):
            M += [('build', x, ((u, k0),), ((u, k1),)) for x in ('block', 'merge', 'none')]
        M.append(('redo', u, h, f))
    if len(two) > 1:
        M += [
            ('build', x, (last(0, two[0]), last(0, two[1])), (last(1, two[1]), last(1, two[0])))
            for x in ('merge', 'block')
        ]
    M = [
        [m] + [('mine', len(w.built))] * x
        for m in M
        if w.allowed(m)
        for x in ((0, 1) if m[:2] == ('build', 'block') else (0,))
    ]
    return M + [[m] for m in pairs(w, (A_, Y_), [(1, 0)], [], [(0, f, h, 0, 0)])] + waits(w) + blocks(w)[-1:]


# ---- random moves
# adapt the engine's random move to the plug-in's ids, fees, heights, paths
def adapt(w, R, ms):
    h, e, f0, i = env(w)
    out = []
    P = w.P
    rs = P.rs(w)
    for m in ms:
        if m[0] in ('pay', 'qpay'):
            u = m[2] if m[0] == 'qpay' else w.nu
            other = [w.plan[d][u] for d in (0, 1) if u in w.plan[d]] + [x[3] for x in out if x[0] == 'qpay']
            q = m[-1]
            info = other[0][5] if other else R.choice([i, i, i, 5]) if q[2] < 0 or R.random() < 0.3 else 0
            v = other[0][2] if other else q[2] - (f0 + XV(w)) * (q[2] < 0)
            r = R.choice([q[4], h, R.choice(rs)])
            if other and R.random() < 0.6:
                r = other[0][4]
            f = other[0][3] if other and R.random() < 0.7 else max(q[3], 0) + f0 * (R.random() < 0.95)
            memo = other[0][6] if other else 3 if w.inband else q[6]

            def g(d, q):
                sl = q[1]
                pay = q[0]
                I = [w.K[d][x][0] for x in ins(q) if x in w.K[d]]
                if I and R.random() < 0.85:  # mostly one owner, who pays
                    pay = I[0]
                    sl = tuple(x if x[0] != 'in' or w.K[d][x[1]][0] == pay else SL(H(0), 1) for x in sl)
                return (pay, sl, v, f, r, info, memo)

            m = ('pay', g(0, m[1]), g(1, m[2])) if m[0] == 'pay' else m[:3] + (g(m[1], q),)
        live = [u for u in w.vers[0] if u in w.vers[1] and u not in w.landed][-3:]
        if m[0] in ('redo', 'qredo'):
            u = R.choice(live) if live and R.random() < 0.7 else m[-3]
            m = m[:-3] + (
                u,
                R.choice([h, h, R.choice(rs), m[-2]] + [V[u][0][0] for V in w.vers if u in V]),
                f0 + R.randrange(2),
            )
        if m[0] == 'build' and live and (R.random() < 0.8 or not m[2]):
            U = R.sample(live[-2:], R.randint(1, min(2, len(live))))
            own = [x for x in m[2] if isinstance(x, int)][: R.random() < 0.3]
            m = m[:2] + tuple(
                tuple(R.sample(y, len(y)))
                for y in ([(u, max(0, len(w.vers[d][u]) - 1 - (R.random() < 0.3))) for u in U] + own for d in (0, 1))
            )
        if m[0] == 'own':
            c, k = len(w.owncoins), len(w.picked)
            m = (
                m[:3]
                + (
                    max(m[3], R.randrange(3)),
                    tuple(
                        (l, R.choice([c - 1 if c else H(0), K(k - 1) if k else H(0)]))
                        for l in P.LABELS
                        if R.random() < 0.25
                    ),
                )
                + m[5:]
            )
        if m[0] == 'pick':
            up = (
                [(w.view.index(t), P.PATHS) for t in w.pool[-3:] if t in w.view]
                + [(w.view.index(t), P.OPATH) for t in w.opens[-1:] if t in w.view]
                + [(m[1], P.PATHS + [m[2]])]
            )
            j, ps = R.choice(up)
            k = len(w.picked)
            m = ('pick', j, R.choice(ps))
            if R.random() < 0.6:
                return [m] + R.choice(
                    [
                        [('give', R.randrange(len(w.addrs)), K(k))],
                        [('own', (), R.choice([H(0), AD(0)]), 1, ((R.choice(P.LABELS), K(k)),))]
                        + R.choice([[], [('tick',)]])
                        + [('block', (len(w.pool),)), ('give', 0, O(len(w.opens)))],
                    ]
                )
        if m[0] == 'tick' and R.random() < 0.6:
            m = ('wait', R.choice([1, 1, 2] + list(getattr(P, 'WAITS', ()))))
        if m[0] == 'addr' and R.random() < 0.6:
            m = ('addr', m[1], m[1])
        out.append(m)
    return out


# retries side by side, unseen halves made apart, then shown
def focus(w, R):
    h, e, f0, i = env(w)
    rs = w.P.rs(w)
    x = R.random()
    na = len(w.addrs)
    memo = 3 if w.inband else 0
    n = R.choice([1, 1, 2, 2, 3])
    mix = R.random() < 0.12
    new = [u for u in w.vers[0] if u in w.vers[1] and u not in w.landed][-1:]
    if new and R.random() < 0.2:
        u = new[0]
        d = R.randrange(2)
        k = [len(w.vers[z][u]) - 1 for z in (0, 1)]
        r, f = w.vers[d][u][-1]
        k[d] += 1
        return [
            ('qredo', d, u, R.choice([r, h]), f),
            ('build', R.choice(['merge', 'block']), ((u, k[0]),), ((u, k[1]),)),
        ]

    def side(d, n, pub, op=(), I=None):
        if not w.on('Pn'):
            n = max(R.choice([1, 2, 3]), len(op), len(I or ()))
        K_ = w.K[d]
        p = R.choice([0, 0, 1])
        I = (
            I
            if I is not None
            else R.sample(
                *(lambda l: (l, R.randint(0, min(len(l), n - len(op)))))(
                    [y for y in K_ if (K_[y][0] == p or mix) and not K_[y][3]][-5:]
                )
            )
        )
        sl = list(map(IN, I)) + list(op)
        sl += [SL(H(R.randrange(na)), R.randrange(2)) for _ in range(n - len(sl))]
        R.shuffle(sl)
        return (K_[I[0]][0] if I and not mix else p, tuple(sl)) + pub

    pub = R.choice(
        [
            (0, f0, h, 0, memo),
            (-n - f0 - XV(w), f0 + R.randrange(2), R.choice([h, h, R.choice(rs)]), R.choice([i, i + 1]), memo),
        ]
    )
    half = [(d, u) for d in (0, 1) for u in w.plan[1 - d] if u not in w.plan[d]]
    old = [y for u, y in w.sess.items() if u not in w.landed and ins(y[0]) and ins(y[1])][-2:]
    if half and x < 0.6:
        d, u = half[-1]
        o = w.plan[1 - d][u]
        q = side(
            d,
            len(o[1]),
            (o[2], R.choice([o[3], o[3], f0]), R.choice([h, h, o[4]])) + o[5:],
            [y for y in o[1] if y[0] == 'op' and 'N' in w.level],
        )
        k = len(w.vers[1 - d][u]) - 1
        X = [((u, 0),), ((u, k),)][:: 1 - 2 * d]
        return [('qpay', d, u, q)] + R.choice(
            [[('build', y, *X)] for y in ('block', 'merge', 'none')]
            + [[('redo', u, h, f0)], [('build', 'block', *X), ('mine', len(w.built))], []]
        )
    if old and x < 0.75:
        y = R.choice(old)
        k = R.randint(1, min(n, len(ins(y[0])), len(ins(y[1]))))
        return [('pay',) + tuple(side(d, n, pub, (), R.sample(ins(y[d]), k)) for d in (0, 1))]
    op = [OP(R.choice([AD(0), H(0)]), 1)] * (n > 1 and R.random() < 0.3 and 'N' in w.level)
    if x < 0.85:
        return [('pay', side(0, n, pub, op), side(1, n, pub, op))] + R.choice(
            [[], [('block', (len(w.pool),))], [('block', (len(w.pool),))] + getattr(w.P, 'AGE', [])]
        )
    d = R.randrange(2)
    return [('qpay', d, w.nu, side(d, n, pub, op))] + R.choice(
        [[], [('wait', 1)], [('wait', 2)], [('tick',)], [('qredo', d, w.nu, h, f0 + 1)]]
    )


def rmove(w, R):
    if R.random() < 0.35:
        return focus(w, R)
    if R.random() < 0.1:
        x = w.P.radv(w, R)
        return x or [('wait', 1)]
    ms = adapt(w, R, moves.rmove(w, R))
    return (
        [('wait', 1)]
        if ms[0][0] in ('ask', 'qask', 'wake', 'qwake')
        and not getattr(w.P, 'sync', 0)
        and R.random() < (0.8 if ms[0][0][-1] == 'k' else 0.4)
        else ms
    )


def s2plan(w, R):
    used = {h for y in w.plan[w.b].values() for h in ins(y)}
    x = R.choice([0, 0, 1, 2])
    f = R.choice([0, w.P.F0, w.P.F0])
    mix = R.random() < 0.2
    I = [h for h, z in w.K[w.b].items() if (z[0] == x or mix) and h not in used]
    I = R.sample(I, min(len(I), R.randrange(4)))
    U = tuple(SL(H(R.randrange(len(w.addrs))), R.randrange(2)) for _ in range(R.randint(not I, 3 - len(I))))
    v = R.choice([0, 0, 1, -1, -3])
    return (
        x,
        tuple(map(IN, I)) + U,
        v,
        f,
        w.P.rs(w)[0] if os.environ.get('S2R') else w.P.height(w.L),
        900 + w.step if v < 0 else 0,
        3,
    )


# fmt: off
use(
    {'shape': m_shape, 'three': m_three, 'link': m_link, 'sender': m_sender, 'steal': m_steal, 'quiet': m_quiet},
    [
        ('deep', 2), ('shape', 1), ('three', 1), ('link', 2), ('sender', 2), ('steal', 2), ('deep', 3), ('quiet', 3),
        ('deep', 4), ('link', 3), ('three', 2), ('sender', 3), ('steal', 3), ('quiet', 4), ('link', 4), ('shape', 2),
    ],
    rmove,
    s2plan,
    40,
)
# fmt: on
if __name__ == '__main__':
    main()
