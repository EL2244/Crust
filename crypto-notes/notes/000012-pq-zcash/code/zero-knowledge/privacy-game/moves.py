"""Names, plans and query moves shared by the plug-ins and the search engine."""

import itertools
import sym
from game import ep, ins

H, AD, K, O = (lambda i: ('h', i)), (lambda i: ('a', i)), (lambda i: ('k', i)), (lambda i: ('o', i))
IN, SL, OP = (lambda h: ('in', h)), (lambda a, v: ('sl', a, v)), (lambda a, v: ('op', a, v))


def both(q):
    return ('pay', q, q)


# The opening of each plug-in is equal on both sides.  Wallet 0 has addresses h0, h1; wallet 1 has h2.  a0, a1 are the adversary's.
# Notes: A (h0), B (h1) and R (the rest of wallet 0) come from payment 0, Y (h2) from payment 1 in a later epoch.
A_, B_, R_, Y_ = (0, 1), (0, 2), (0, 0), (1, 1)
NAME = {A_: 'A', B_: 'B', R_: 'R', Y_: 'Y'}


def rows(w, d, keep):
    new = [h for h in w.K[d] if h[0] != 'g' and h[0] >= 2]
    return [h for h in w.K[d] if h in keep or h[0] == 'g'] + new[-1:]


def plans(w, d, keep, shapes, os_, pub, flip):
    for ni, no in shapes:
        for I in itertools.combinations_with_replacement(rows(w, d, keep), ni):
            for U in itertools.combinations_with_replacement(os_, no):
                sl = tuple(map(IN, I)) + U
                for x in sorted({w.K[d][h][0] for h in I[:1]} or {0}):
                    for pb in pub:
                        yield (x, sl) + pb
                        if flip and d and sl != sl[::-1]:
                            yield (x, sl[::-1]) + pb


def pairs(w, *a, flip=False):
    P = [[q for q in plans(w, d, *a, flip) if w.well(d, q, q[4], q[3])] for d in (0, 1)]
    key = lambda q: q[2:]
    by = {}
    for y in P[1]:
        by.setdefault(key(y), []).append(y)
    return [m for m in (('pay', x, y) for x in P[0] for y in by.get(key(x), ())) if w.allowed(m)]


def asks(w, keep, rngs):
    Q = [[(h, r) for h in rows(w, d, keep) + [('d', 0, 0)] for r in rngs] for d in (0, 1)]
    return [m for m in (('ask', x, y) for x in Q[0] for y in Q[1]) if w.allowed(m)]


def forget(top):
    for k in sym.TAB[top:]:
        del sym.IDX[k]
    del sym.TAB[top:]


def rmove(w, R):  # one random move over the whole query space
    h = w.P.height(w.L)
    e = ep(h)
    na, n, o, k = len(w.addrs), len(w.pool), len(w.opens), len(w.picked)
    late = lambda m, a=0.7: m - 1 - min(m - 1, int(R.expovariate(a)))
    seen = lambda: R.choice(
        [K(late(k))] * 3 * (k > 0) + [O(late(o))] * (o > 0) + [H(R.randrange(na)), ('u', late(n)), R.randrange(3)]
    )
    x = R.choice(
        'pay pay pay pay pay pay pay pay block block redo redo ask ask hear tick own gift give pick maul addr quiet quiet quiet quiet quiet quiet quiet late late late wake mine'.split()
    )
    if x == 'late':  # build versions that exist on both sides
        two = [u for u in w.vers[0] if u in w.vers[1]]
        U = [two[late(len(two))] for _ in range(R.choice([1, 1, 2, 3]))]
        X = [[(u, late(len(w.vers[d][u]))) for u in U] for d in (0, 1)]
        own = [late(n) for _ in range(R.choice([0, 0, 1]))]
        if any(w.pool[j] is None for j in own):
            own = []
        kind = R.choice(['block', 'block', 'merge', 'none'])
        return [('build', kind) + tuple(tuple(R.sample(y + own, len(y + own))) for y in X)] + [
            ('mine', len(w.built))
        ] * (R.random() < 0.6 and kind == 'block')
    if x == 'quiet':
        m = rmove(w, R)[0]
        d = R.randrange(2)
        rf = (
            lambda q: q[:3] + (R.choice([q[3], q[3], 0, 1]), R.choice([q[4], h, R.randint(3 * ep(q[4]), q[4])])) + q[5:]
        )
        if m[0] == 'pay':
            half = [u for u in w.plan[1 - d] if u not in w.plan[d]]
            if half and R.random() < 0.7:
                o = w.plan[1 - d][half[-1]]
                q = m[1 + d]
                return [
                    (
                        'qpay',
                        d,
                        half[-1],
                        rf(
                            (
                                q[0],
                                (
                                    tuple(y for y in o[1] if y[0] == 'op')
                                    + tuple(y for y in q[1] if y[0] != 'op')
                                    + (SL(H(0), 0),) * 3
                                )[: len(o[1])],
                            )
                            + o[2:]
                        ),
                    )
                ]
            return R.choice(
                [[('qpay', d, w.nu, rf(m[1 + d]))], [('qpay', 0, w.nu, rf(m[1])), ('qpay', 1, w.nu, rf(m[2]))]]
            )
        if m[0] == 'redo':
            return [('qredo', d) + m[1:]]
        if m[0] == 'ask':
            return [('qask', d) + m[1 + d]]
        if m[0] == 'wake':
            return [('qwake', d, m[1])]
        return [('qaddr', d, R.randrange(4))] if len(w.qowner[d]) < 2 and m[0] == 'addr' else [m]
    if x == 'pay':
        c = R.choice([0, 1, 1, 1, 2, 2, 2, 3])
        op = [
            OP(R.choice([AD(0), AD(1), H(R.randrange(na)), H(0), seen()]), R.randrange(2))
            for _ in range(R.choice([0, 0, 1, 2]))
        ][:c]
        pub = (
            R.randint(-3, 1),
            R.randrange(2),
            R.choice([h, h, h, R.randint(max(0, h - 5), h)]),
            R.choice([0, 0, 0, 5, 6]),
            R.choice([0, 1, 3, seen()]),
        )
        q = []
        for d in (0, 1):
            x_ = R.choice([0, 0, 1, 2])
            live = [y for y, z in w.K[d].items() if (z[0] == x_ or c > 1) and not z[3]]
            I = R.sample(live, min(len(live), R.randint(0, c - len(op))))
            sl = (
                op
                + list(map(IN, I))
                + [
                    SL(R.choice([H(R.randrange(na))] * 2 + [('q', j) for j in range(len(w.qowner[d]))]), R.randrange(3))
                    + (R.randrange(2),)
                    for _ in range(c - len(op) - len(I))
                ]
            )
            R.shuffle(sl)
            q.append((x_, tuple(sl)) + pub)
        # spend again what an earlier payment spent, side by side
        if R.random() < 0.25 and w.nu > 2:
            y = list(w.sess.values())[late(len(w.sess))]
            q = [(y[d][0], tuple(R.sample(y[d][1], max(0, len(y[d][1]) - (c > 1))))) + pub for d in (0, 1)]
        return [('pay', q[0], q[1])] + [('block', (n,))] * (R.random() < 0.5)
    if x == 'block':
        p = lambda: late(n, 0.6)
        return [
            (
                'block',
                R.choice(
                    [
                        (p(),),
                        (p(),),
                        (p(), p()),
                        ((p(), p()),),
                        ((p(), (p(), p())),),
                        ((p(),), p()),
                        (),
                        (('/', (n - 1, n - 2), p()),),
                        ((p(), ('/', (n - 1, n - 2, n - 3), (p(), p()))),),
                    ]
                ),
            )
        ]
    if x == 'redo':
        return [('redo', late(w.nu, 0.4), R.choice([h, h, R.randint(0, h)]), R.randrange(3))]
    if x == 'ask':
        a = R.randint(max(0, e - 3), e + 1)
        r = tuple(range(a, a + R.randint(1, 3)))
        q = [R.choice(list(w.K[d]) + [('d', 0, 0), ('d', 0, 1), ('d', 1, 0)]) for d in (0, 1)]
        if R.random() < 0.3 and w.asks:
            q = R.choice(w.asks)[1:]
        if R.random() < 0.3:
            y = list(w.sess.values())[late(len(w.sess))]
            q = [R.choice(ins(y[d]) or [q[d]]) for d in (0, 1)]
        return [('ask', (q[0], r), (q[1], r))]
    if x == 'hear' and w.reqs:
        q = len(w.reqs)
        j = late(q)
        return [
            ('hear', R.choice([j, j, j, ('u', late(w.nu))]), R.choice([j, j, R.randrange(q), K(k - 1) if k else H(0)]))
        ]
    if x in ('own', 'gift'):
        c = len(w.owncoins)
        a = R.choice([0, R.randrange(na)])
        ov = tuple(
            (l, R.choice([late(c) if c else H(0), K(late(k)) if k else H(0)])) for l in w.P.LABELS if R.random() < 0.3
        )
        if x == 'gift':
            return [('own', (), H(a), R.randrange(3), ov), ('block', (n,)), ('give', a, O(o))]
        return [
            (
                'own',
                R.choice([(), (late(o),) if o else ()]),
                R.choice([H(a), AD(0)]),
                R.randrange(2),
                ov,
                R.choice([0, 0, seen()]),
            )
        ]
    if x == 'give':
        return [('give', R.choice([0, R.randrange(na)]), O(late(o)) if o and R.random() < 0.6 else seen())]
    if x == 'pick':
        return [('pick', late(len(w.view), 0.3), R.choice(w.P.PATHS + w.P.OPATH + [(0, 0, 1), (0, 0), (1,), ()]))]
    if x == 'maul' and k:
        y = R.choice(['up', 'op'] if o else ['up'])
        return [('maul', y, late(n if y == 'up' else o), seen(), seen())]
    if x == 'wake':
        return [('wake', R.randrange(4), R.randrange(4))]
    if x == 'mine' and w.built:
        return [('mine', late(len(w.built)))]
    if x == 'addr' and na < 6:
        return [('addr', R.randrange(3), R.randrange(3))]
    return [('tick',)]


def fmt(m):
    r = lambda x: (
        NAME.get(x) or ('decoy' if x[0] == 'd' else ''.join(map(str, x)) if isinstance(x[0], str) else 'n%d.%d' % x)
        if isinstance(x, tuple)
        else str(x)
    )
    sl = lambda x: (
        'in ' + r(x[1])
        if x[0] == 'in'
        else '%s %s:%s' % ({'sl': 'sealed', 'op': 'open'}[x[0]], r(x[1]), x[2]) + ' text1' * (x[3:] == (1,))
    )
    pl = lambda q: 'w%d [%s]' % (q[0], ', '.join(map(sl, q[1])))
    pb = lambda q: 'r%d' % q[4] + ''.join(
        ' %s=%s' % (n, r(q[j])) for n, j in (('v', 2), ('f', 3), ('info', 5), ('memo', 6)) if q[j]
    )
    if m[0] == 'pay':
        return 'Pay(%s; %s | %s%s)' % (
            pb(m[1]),
            pl(m[1]),
            (pb(m[2]) + '; ') * (m[1][2:] != m[2][2:]),
            pl(m[2]) if m[1] != m[2] else 'same',
        )
    if m[0] == 'ask':
        return 'Ask(%s; %s | %s%s)' % (
            list(m[1][1]),
            r(m[1][0]),
            '%s; ' % list(m[2][1]) * (m[1][1] != m[2][1]),
            r(m[2][0]),
        )
    if m[0] == 'qpay':
        return 'unseen side %d Pay(u%d; %s; %s)' % (m[1], m[2], pb(m[3]), pl(m[3]))
    if m[0] == 'qredo':
        return 'unseen side %d Redo(u%d; r%d f=%d)' % m[1:]
    if m[0] == 'qask':
        return 'unseen side %d Ask(%s; %s)' % (m[1], list(m[3]), r(m[2]))
    if m[0] == 'qaddr':
        return 'unseen side %d Addr(w%d)' % m[1:]
    if m[0] == 'qwake':
        return 'unseen side %d Wake(w%d)' % m[1:]
    if m[0] == 'build':
        return 'Build(%s; ' % m[1] + '%s | %s)' % tuple(
            ' '.join('u%d.%d' % x if isinstance(x, tuple) else 'string %d' % x for x in l) for l in m[2:]
        )
    if m[0] == 'own':
        return 'own(pay %s:%d%s%s)' % (
            r(m[2]),
            m[3],
            ' spending o%d' % m[1][0] if m[1] else '',
            ''.join(' %s:=%s' % (l, 'own#%d' % x if isinstance(x, int) else r(x)) for l, x in m[4]),
        )
    if m[0] == 'redo':
        return 'Redo(u%d; r%d f=%d)' % m[1:]
    if m[0] in ('give', 'hear'):
        return '%s(%s%s, %s)' % (
            m[0].title(),
            'h' if m[0] == 'give' else 's',
            m[1],
            r(m[2]) if isinstance(m[2], tuple) else 'answer to s%d' % m[2],
        )
    return {'tick': 'next epoch'}.get(m[0]) or m[0].title() + repr(m[1:]).replace(' ', '').replace("'", '').replace(
        ',)', ')'
    )
