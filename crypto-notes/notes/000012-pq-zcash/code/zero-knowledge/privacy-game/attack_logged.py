"""A's menus and random moves against the logged design.  Usage and commands: driver.py."""

from driver import *


def env(w):
    h = w.P.height(w.L)
    return h, ep(h), w.P.F0, 50 + w.step


def m_shape(w):
    h, e, f, i = env(w)
    wide = w.nu == 2
    U = [SL(H(0), 1), SL(H(2), 0), OP(AD(0), 1)] + wide * [OP(H(0), 1)] + wide * bool(w.inband) * [SL(H(0), 1) + (1,)]
    pub = [(0, f, h, 0, 1), (-3 - f, f, h, i, 2)] + wide * (
        [(0, f + 1, h, 0, 1), (0, f - 1, h, 0, 1), (1, f, h, i, 1), (0, 0, h, i, 1)]
        + [(0, f, r, 0, 1) for r in w.P.rs(w)[1:]]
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
        [(-4 - f, f, h, i, 2 if w.nu == 2 else 1)],
        flip=w.nu == 2,
    )
    return [[m] for m in M] + blocks(w) + redos(w, (f,)) + [[('tick',)]] + w.P.adv(w)


def m_link(w):
    h, e, f, i = env(w)
    M = [
        [m] for m in pairs(w, (A_, Y_), [(1, 0), (0, 1)], [SL(H(0), 1)], [(-2 - f, f, r, i, 1) for r in w.P.rs(w)[:2]])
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
            M.append([('own', (), H(a), 4, x), ('block', (n,)), ('give', a, O(o))] + age)
        M.append([('own', (), H(0), 4, ()), ('block', (n,)), ('give', a, O(o))] + age)
        if o:
            M.append([('give', a, O(o - 1))])
    for m in pairs(w, (A_,), [(1, 0)], [], [(0, f, h, 0, 1)]):
        M += [[m], [m, ('block', (n,))]]
    M += [
        [m, ('block', (n,))] + age
        for m in pairs(w, (A_, Y_), [(1, 1)], [OP(AD(0), 1), SL(H(0), 1), OP(H(0), 1)], [(0, f, h, 0, 1)])[:9]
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
    for m in pairs(w, (A_, Y_), [(1, 0), (0, 1)], [SL(H(0), 1)], [(-2 - f, f, h, i, 1)]):
        M += [[m]] + [[m, ('pick', -1, p)] for p in w.P.PATHS]
    for m in pairs(w, (A_, Y_), [(1, 1)], [OP(H(0), 1)], [(0, f, h, 0, 1)]):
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
                [(-2 - f, f, r, 40 + u, 1) for r in rs]
                + [(-2 - f, 0, h, 40 + u, 1), (-2 - f, f, w.P.rs(w)[3], 40 + u, 1)],
                False,
            )
        )
        P += [(0, (IN(y), OP(AD(0), 1)), 0, f, h, 0, 1) for y in (A_, R_)]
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
    return (
        M
        + [[m] for m in pairs(w, (A_, Y_), [(1, 0)], [], [(0, f, h, 0, 1)])]
        + waits(w)
        + blocks(w)[-1:]
        + [[('own', (), AD(0), 1, (), 0, 42), ('block', (len(w.pool),))]]
    )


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
            v = other[0][2] if other else q[2] - f0 * (q[2] < 0)
            r = R.choice([q[4], h, R.choice(rs)])
            if other and R.random() < 0.6:
                r = other[0][4]
            f = other[0][3] if other and R.random() < 0.7 else max(q[3], 0) + f0 * (R.random() < 0.95)
            memo = (
                other[0][6]
                if other
                else (
                    R.choice([max(1, *[len(outs(y)) for y in m[-2:] if isinstance(y, tuple)])] * 3 + [2, 3])
                    if w.inband
                    else q[6]
                )
            )
            if not other and R.random() < 0.8:  # mostly funded above the cap
                low = min(
                    sum(w.K[d][x][1] for x in ins(y) if x in w.K[d]) - sum(z[2] for z in outs(y))
                    for d, y in ([(0, m[1]), (1, m[2])] if m[0] == 'pay' else [(m[1], q)])
                )
                v = min(v, low - 3 - R.randrange(2))
                info = info or (i if v else 0)
            if R.random() < 0.1:
                f = R.choice([1, 1, 0, 4])

            def g(d, q):
                sl = q[1]
                pay = q[0]
                I = [w.K[d][x][0] for x in ins(q) if x in w.K[d]]
                if I and R.random() < 0.85:  # mostly one owner, who pays
                    pay = I[0]
                    sl = tuple(x if x[0] != 'in' or w.K[d][x[1]][0] == pay else SL(H(0), 1) for x in sl)
                return (pay, sl, v, f, r, info, memo)

            m = ('pay', g(0, m[1]), g(1, m[2])) if m[0] == 'pay' else m[:3] + (g(m[1], q),)
        if m[0] in ('redo', 'qredo'):
            m = m[:-2] + (R.choice([h, h, R.choice(rs), m[-2]]), R.choice([1, 2, 2, 2, 3, 3, 4]))
        if m[0] == 'own':
            c, k = len(w.owncoins), len(w.picked)
            m = (
                m[:3]
                + (
                    R.randrange(5),
                    tuple(
                        (l, R.choice([c - 1 if c else H(0), K(k - 1) if k else H(0)]))
                        for l in P.LABELS
                        if R.random() < 0.25
                    ),
                )
                + m[5:]
            )
        if m[0] == 'pick':
            m = ('pick', m[1], R.choice(P.PATHS + P.OPATH + [()]))
        if m[0] == 'tick' and R.random() < 0.6:
            m = ('wait', R.choice([1, 1, 2] + list(getattr(P, 'WAITS', ()))))
        if m[0] == 'addr' and R.random() < 0.6:
            m = ('addr', m[1], m[1])
        out.append(m)
    return out


# aimed moves: live re-proofs, paired Builds that can land, clean gifts
def tmove(w, R):
    h = w.P.height(w.L)
    n = len(w.pool)
    x = R.randrange(11)
    r, f = max(0, h - R.choice([0, 0, 0, 1, 1, R.randrange(2 * w.P.Ed)])), R.choice([2, 2, 2, 3, 3, 1, 1, 0])
    op = [u for u in w.plan[0] if u in w.plan[1] and u not in w.landed][-3:]
    last = lambda d, u, k=0: (u, len(w.vers[d][u]) - 1 + k)
    c, o = len(w.owncoins), len(w.opens)
    if x == 6:
        return [('wait', R.randint(2, w.P.Ed))]
    if x == 7 and o:
        return [('give', R.choice([0, R.randrange(len(w.addrs))]), O(o - 1))]
    # recent or once-used notes, one against another
    if x > 6:
        pick = lambda d: R.choice(
            R.choice([list(w.K[d])[-3:], [y for q in w.plan[d].values() for y in ins(q)] or list(w.K[d]), list(w.K[d])])
        )
        a = pick(0)
        b = R.choice([a, pick(1), pick(1)])
        z = (SL(H(0), 0),) * R.choice([0, 0, 1, 2])
        pub = R.choice([(0, f, r, 0, 2), (-3, f, r, 50 + w.step, 2)])
        return [('pay', (w.K[0][a][0], (IN(a),) + z) + pub, (w.K[1][b][0], (IN(b),) + z) + pub)] + R.choice(
            [[], [], [('block', (n,))], [('x', 'blank', n), ('block', (n + 1,))]]
        )
    if x == 0 or not op:
        a = R.choice([0, R.randrange(len(w.addrs))])
        return [
            (
                'own',
                (),
                H(a),
                R.randint(1, 5),
                ((R.choice(w.P.LABELS[:1] + w.P.LABELS), c - 1),) * (c > 0 and R.random() < 0.5),
            ),
            ('block', (n,)),
            ('give', a, O(o)),
        ]
    u = R.choice(op)
    kind = R.choice(['block', 'block', 'merge', 'none'])
    mine = [('mine', len(w.built))] * (kind == 'block' and R.random() < 0.5)
    if x < 3:
        return [('redo', u, r, f)] + [('block', (n,))] * (R.random() < 0.25)
    if x == 3 and R.random() < 0.4:
        d = R.randrange(2)
        return [
            ('qredo', d, u) + w.vers[d][u][-1],
            ('build', kind, (last(0, u, d == 0),), (last(1, u, d == 1),)),
        ] + mine
    if x == 3:
        return (
            [('qredo', 0, u, r, f)]
            + [('wait', 1)] * R.randrange(2)
            + [('qredo', 1, u, r, f), ('build', kind, (last(0, u, 1),), (last(1, u, 1),))]
            + mine
        )
    U = R.sample(op, R.randint(1, min(2, len(op))))
    own = [n - 1] * (R.random() < 0.3 and w.pool[-1] is not None)
    return [
        ('build', kind) + tuple(tuple(R.sample([last(d, z) for z in U] + own, len(U + own))) for d in (0, 1))
    ] + mine


def rmove(w, R):
    if w.P.resend and R.random() < 0.15:
        return [('wake', R.randrange(3), R.randrange(3))]
    if R.random() < 0.45:
        return tmove(w, R)
    if R.random() < 0.1:
        x = w.P.radv(w, R)
        return x or [('wait', 1)]
    ms = adapt(w, R, moves.rmove(w, R))
    if (
        ms[0][0] in ('ask', 'qask', 'wake', 'qwake')
        and R.random() < 0.9
        or ms[0][0] in ('tick', 'wait')
        and R.random() < 0.6
    ):
        return rmove(w, R)
    if ms[0][0] in ('redo', 'qredo') and R.random() < 0.7:
        ms = [ms[0][:-3] + (w.nu - 1 - R.choice([0, 0, 1]),) + ms[0][-2:]] + [('block', (len(w.pool),))] * (
            ms[0][0] == 'redo' and R.random() < 0.3
        )
    if ms[0][0] == 'pay' and R.random() < 0.4:
        ms = ms[:1]
    return ms


def s2plan(w, R):
    used = {h for y in w.plan[w.b].values() for h in ins(y)}
    x = R.choice([0, 0, 1, 2])
    f = R.choice([0, w.P.F0, w.P.F0])
    mix = R.random() < 0.2
    I = [h for h, z in w.K[w.b].items() if (z[0] == x or mix) and h not in used]
    I = R.sample(I, min(len(I), R.randrange(4)))
    U = tuple(SL(H(R.randrange(len(w.addrs))), R.randrange(2)) for _ in range(R.randint(not I, 3 - len(I))))
    v = R.choice([0, 0, 1, -1, -3, -6])
    return (x, tuple(map(IN, I)) + U, v, f, w.P.height(w.L), 900 + w.step if v < 0 else 0, 3)


# few moves, deep: twins, repeats, drops, long waits
def m_twin(w):
    h, e, f, i = env(w)
    n, o, c = len(w.pool), len(w.opens), len(w.owncoins)
    age = w.P.AGE
    M = [
        [('own', (), H(0), 4, x), ('block', (n,)), ('give', 0, O(o))] + age
        for x in ([(('rcm', c - 1),), (('ec', c - 1),)][: 1 + w.P.W] if c else [()])
    ] * (c < 2) + [[('give', 0, O(o - 1))]] * (0 < o)
    P = pairs(w, (A_, R_) if not c else (A_,), [(1, 0)], [], [(0, f, h, 0, 1)])
    M += (
        [[m] for m in P]
        + [[m, ('x', 'blank', n), ('block', (n + 1,))] for m in P[:1]]
        + [[m] for m in pairs(w, (A_, R_, Y_), [(1, 2)], [SL(H(0), 0)], [(0, f, h, 0, 2)])[: 3 + 6 * (w.nu > 2)]]
        * (not c and w.nu < 4)
    )
    return M + [[('wait', w.P.Ed)], [('wait', 2)]] + blocks(w)[-2:-1] + redos(w, (f + 1,))[-1:]


# few moves, deep: unseen halves, times, fees, a spent coin, Wake
def m_half(w):
    h, e, f, i = env(w)
    M = []
    V = w.vers
    r0 = h - (w.P.tipdeep or 0)
    for d in (0, 1):
        if 2 not in w.plan[d]:
            M += [
                ('qpay', d, 2, (d * (y == Y_), (IN(y) if y else SL(H(0), 0), OP(AD(0), 1)), -4, x, r, 42, 2))
                for y in ((A_,), (None, Y_))[d]
                for x, r in ((f, r0), (1, r0), (f, 4))[: 2 + (r0 != 4)]
            ]
        else:
            M.append(('qredo', d, 2, r0, f))
    if 2 in V[0] and 2 in V[1]:
        M += [
            ('build', x, ((2, a),), ((2, b),))
            for x in ('block', 'merge', 'none')
            for a in {0, len(V[0][2]) - 1}
            for b in {0, len(V[1][2]) - 1}
        ] + [('redo', 2, r0, f), ('redo', 2, r0, f + 1)]
    if w.nu == 3:
        M += [('pay', (0, (IN(A_),), 0, f, r0, 0, 1), (0, (IN(y),), 0, f, r0, 0, 1)) for y in (A_, R_)]
    M = [
        [m] + [('mine', len(w.built))] * (m[:2] == ('build', 'block'))
        for m in M + [('wake', 0, 0), ('wake', 0, 1)] * w.P.resend
        if w.allowed(m)
    ]
    return (
        M
        + [[('wait', 1)], [('wait', 3)]]
        + blocks(w)[-1:]
        + [[('own', (), AD(0), 1, (), 0, 42), ('block', (len(w.pool),))]] * (not w.owncoins)
    )


# fmt: off
use(
    {
        'shape': m_shape,
        'three': m_three,
        'link': m_link,
        'sender': m_sender,
        'steal': m_steal,
        'quiet': m_quiet,
        'twin': m_twin,
        'half': m_half,
    },
    [
        ('twin', 2), ('shape', 1), ('three', 1), ('link', 2), ('sender', 2), ('steal', 2), ('twin', 4), ('quiet', 3),
        ('link', 3), ('three', 2), ('sender', 3), ('steal', 3), ('quiet', 4), ('link', 4), ('shape', 2),
    ],
    rmove,
    s2plan,
    60,
)
# fmt: on
if __name__ == '__main__':
    main()
