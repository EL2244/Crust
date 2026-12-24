# Two bundles, pieces of both, idle and free dead lines shuffled into lists; controls: no test on places, and a piece
# counted unfinished iff group C-1 is not in its list.
from head_model import *

n2 = note(a, 50)
ch.leaves = [[leaf(a, n1), leaf(vic, nv), leaf(a, n2)]] * 40
cnt = Counter()
ex = {}
for it in range(30000):
    N = R.choice((3, 4, 5))
    C = R.choice((2, 4, 5, 6, 9))
    kind = R.choice(('mint', 'theft', 'honest'))
    st = R.getstate()
    s0 = R.randrange(M)
    R.setstate(st)
    gb = R.choice((0, R.randrange(C)))
    ins = [[None, None] for _ in range(C)]
    outs = [[0, 0] for _ in range(C)]
    free = {}
    ac_ = a
    seat = True
    ins[0][0] = n1
    outs[0][0] = 9
    if kind == 'mint':
        outs[gb][1] = 777
        free = {gb: ((s0 + 777) % M, 1, 0)}
    if kind == 'theft':
        ac_ = th
        seat = False
        ins[0][0] = nv
        outs[0][0] = 999
        free = {gb: (s0, 0, 0)}
    R.setstate(st)
    b = mk(ch, ac_, ins, outs, 0, l, seat=seat, free=free)
    P = [x[0] for x in b['body']]
    C2 = R.choice((1, 2, 6))
    b2 = mk(ch, a, [[n2, None]] + [[None, None]] * (C2 - 1), [[49, 0]] + [[0, 0]] * (C2 - 1), 0, l)
    ps = []
    for k, bb in ((1, b), (2, b2)):
        c = bb['C']
        g = 0
        while g < c:
            t = c if c <= N and R.random() < 0.9 else min(c, g + R.randint(1, N - 1))
            ps.append([(row(bb, j), (k, j)) for j in range(g, t)])
            g = t
    for _ in range(R.choice((0, 0, 1, 2))):
        s = R.randrange(C)
        ps.append(
            R.choice(
                (
                    dring(ch, b, [P[s]['Bp']], l),
                    dring(ch, b, [rb()], l, C=2, Bp0=P[C - 1]['B']),
                    dring(ch, b, [P[s]['Bp']], l, C=C, g0=(s - 1) % C, Bp0=P[s - 2]['B']),
                )
            )
        )
    R.shuffle(ps)
    Ls = []
    for p in ps:
        st_ = p[0][0][0]['g'] > 0
        cand = [x for x in Ls if len(x) + len(p) <= N]
        if cand and R.random() < 0.6:
            x = R.choice(cand)
            if st_ and R.random() < 0.8:
                x[:0] = p
            else:
                x += p
        else:
            Ls.append(list(p))
    blk = dict(b=[b, b2], L=[LL(h, x, N - len(x)) for x in Ls if any(r[1] for r in x)])
    for nm_, fx in (
        ('unplaced', LOOSE + ('deadpart', 'pieces')),
        ('placed, unfinished by list', FREE + ('pieces',)),
        ('all tests', FREE + ('last', 'pieces')),
    ):
        ok = not isinstance(V(ch, blk, N, fx), str)
        cnt[kind, nm_, ok] += 1
        if ok and kind != 'honest':
            ex.setdefault(
                (kind, nm_),
                (
                    N,
                    C,
                    gb,
                    [
                        [
                            (
                                'i'
                                if r.get('idle')
                                else (str(c[0]) if c else 'd') + ':' + str(r['g']) + '/' + str(r['C'])
                            )
                            for r, c in zip(L['x']['rows'], L['live'])
                        ]
                        for L in blk['L']
                    ],
                ),
            )
for k in ('honest', 'mint', 'theft'):
    print(
        k,
        {
            n: '%d/%d' % (cnt[k, n, True], cnt[k, n, True] + cnt[k, n, False])
            for n in ('unplaced', 'placed, unfinished by list', 'all tests')
        },
    )
for k, v in ex.items():
    print(k, v)
