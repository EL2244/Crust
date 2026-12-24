# Assembly of a payment's release object from the application relations (terms for hashes)
sn = lambda a, b: ('sn', a, b)


def full(ws):
    ws = list(ws)
    while len(ws) > 1:
        ws = [sn(ws[i], ws[i + 1]) if i + 1 < len(ws) else ws[i] for i in range(0, len(ws), 2)]
    return ws[0]


def join(ws, keep):  # keep[level][i]=1 keeps the left word
    ws = list(ws)
    l = 0
    while len(ws) > 1:
        ws = [
            (ws[i] if keep[l][i // 2] else sn(ws[i], ws[i + 1])) if i + 1 < len(ws) else ws[i]
            for i in range(0, len(ws), 2)
        ]
        l += 1
    return ws[0]


RANK = {'pay': 1, 'null': 0, 'sgx': 0, 'mg': 2, 'rl': 2}
Pp = set(RANK)


class O:
    def __init__(s, i, y, a):
        s.i, s.y, s.a = i, y, a


steps = 0


def opn(o, a, slot, rank):
    assert o.i in slot and RANK[o.i] <= rank and o.a in (a, 0)
    return o.y


def pick(x, u, e):  # x is u or lies within e steps below u
    return x == u or (
        e > 0 and isinstance(u, tuple) and u[0] == 'sn' and (pick(x, u[1], e - 1) or pick(x, u[2], e - 1))
    )


def rows(st, places):
    n, m = st
    for p in places:
        if p is not None:
            assert p not in m and n >= 1
            n, m = n - 1, m | {p}
    return n, m


ok = lambda s: ('ok', s[0], s[1])


def mk(i, y, a):
    global steps
    steps += 1
    return O(i, y, a)


def null(t, p, q):
    return mk('null', ok(rows((t, frozenset()), [p, q])), 0)


def sgx(c, p):
    x = opn(c, 0, {'null', 'sgx'}, 0)
    return mk('sgx', ok(rows(x[1:], [p])), 0)


def mg(c, d, a):
    return mk('mg', sn(opn(c, a, Pp, 2), opn(d, a, Pp, 2)), a)


def rl(c, a, x, u, t, p, us, keep, fs):
    y = opn(c, a, Pp, 2)
    assert pick(u, y, 5) and len(us) == 16 and join(us, keep) == u
    if x is not None:
        assert pick(x, y, 5)
        st = x[1:]
    else:
        st = (t, frozenset())
    n, _ = rows(st, [p])
    new = []
    for w, f in zip(us, fs):
        if f is not None:
            assert n == 0
            new.append(sn(w, f))
        else:
            new.append(w)
    return mk('rl', join(new, keep), a)


def keepfor(k):
    return [[1 if (2 * i + 1) * 2**l >= k else 0 for i in range(8 >> l)] for l in range(4)]


def mgall(os, a):
    while len(os) > 1:
        os = [mg(os[i], os[i + 1], a) if i + 1 < len(os) else os[i] for i in range(0, len(os), 2)]
    return os[0]


def build(c, t, a='a'):
    okc = None
    if t >= 2:
        okc = null(t, 0, 1 if t >= 3 else None)
        for p in range(2, t - 1):
            okc = sgx(okc, p)
    gs = []
    for g in range(0, c, 16):
        js = list(range(g, min(c, g + 16)))
        o = mgall([mk('pay', ('D', j), a) for j in js], a)
        u = o.y
        if okc:
            o = mg(o, okc, a)
        gs.append(
            rl(
                o,
                a,
                okc.y if okc else None,
                u,
                t,
                t - 1,
                [('D', j) for j in js] + [0] * (16 - len(js)),
                keepfor(len(js)),
                [('f', j) for j in js] + [None] * (16 - len(js)),
            )
        )
    o = mgall(gs, a)
    if o.i != 'rl':
        o = rl(o, a, None, o.y, t, None, [o.y] + [0] * 15, keepfor(1), [None] * 16)
    return o


bad = 0
n = 0
for c in range(1, 1025):
    for t in ([1, 2, 3, 16] if c > 40 else range(1, 17)):
        steps = 0
        o = build(c, t)
        n += 1
        w = [x for j in range(c) for x in (('D', j), ('f', j))]
        if o.i != 'rl' or o.y != full(w):
            bad += 1
        if c <= 16:
            assert steps == 2 * c + (max(2, t - 1) if t > 1 else 0), (c, t, steps)
        else:
            assert steps <= 3 * c + t
print('cases', n, 'bad', bad)
