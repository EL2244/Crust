# honest runs, tampering, and attacks on our model; mu names the rules that are removed or weakened, and () is the
# protocol
from model import *
import itertools as it, model

rn = random.Random(11)
rb = lambda: rn.randbytes(32)
TIP = 90
sg = lambda x: (x + (1 << 63)) % M - (1 << 63)


def runs(m, k):
    b = [0] + sorted(rn.sample(range(1, m), k - 1)) + [m]
    return [(b[j], b[j + 1] - 1) for j in range(k)]


def deal(ch, g, run, mode, As=None, net=None, mu=(), pub=0):
    k = len(run)
    m = run[-1][1] + 1
    if net is None:
        net = [rn.randrange(-(10**9), 10**9) for _ in range(k - 1)]
        net.append(-sum(net))
    if As is None:
        As = []
        for a, b in run:
            t = rn.randint(1, min(15, 2 * (b - a + 1)))
            As.append(acct(rn, t, rn.randint(t, 15)))
    pl = [
        mkplan(
            rn,
            ch,
            As[p],
            b - a + 1,
            net[p],
            p == 0,
            m,
            [(rn.randrange(999), addr(acct(rn), rb()), None)],
            pub=pub * (p == 0),
        )
        for p, (a, b) in enumerate(run)
    ]
    lay = layout(g, run, mode, net)
    S, rho = sess(rn, As, pl, lay, mu)
    return S, rho, net, As, pl, lay


# [honest] honest runs, replay, re-anchor, tampers
ok = n = rep = neg = nok = 0
miss = {}
for g in range(4):
    for m in range(1, 11):
        for mode in ('open', 'blind'):
            for _ in range(8):
                ch = chain(g)
                while 1:
                    try:
                        S, rho, net, As, pl, lay = deal(
                            ch, g, runs(m, rn.randint(1, m)), mode, pub=rn.randrange(-99, 99)
                        )
                        break
                    except No:
                        pass
                tx, Ds, ap, ms = run(S, rho, rn, ch, TIP, b'v')
                n += 1
                ok += valid(tx, ch, TIP + 1)
                t2 = run(S, rho, rn, ch, TIP, b'v')[0]
                t3 = run(S, rho, rn, ch, TIP + 8, b'v', aprs=ap)[0]
                t4 = run(S, rho, rn, ch, TIP, b'w', aprs=ap)[0]
                rep += (
                    t2['L'] == tx['L']
                    and t2['s'] == tx['s']
                    and valid(t3, ch, TIP + 9)
                    and t3['c'] == tx['c']
                    and all(t['s'] != tx['s'] and all(t['L'][e] != tx['L'][e] for e in tx['L']) for t in (t3, t4))
                )

                def T(nm, f):
                    global neg, nok
                    t = copy.deepcopy(tx)
                    f(t)
                    b = fails(lambda: valid(t, ch, TIP + 1))
                    neg += 1
                    nok += b
                    if not b:
                        miss[nm] = 1

                T('pub', lambda t: t.update(pub=t['pub'] + 1))
                T('row', lambda t: t['w'][0]['act'][0].update(row=None))
                T('h', lambda t: t.update(h=120))
                if m > 1:
                    e = rn.choice(edges(m, g))
                    a, b = e[1], (e[1] + e[0]) % m

                    def sh(t, ends):
                        o = t['w'][a]['op'][e]
                        o = (o[0], (o[1] + 1) % M) + o[2:]
                        t['L'][e] = H('lk' if e[0] == 1 else 'ch', *o)
                        for x in ends:
                            t['w'][x]['op'][e] = o

                    T('e1', lambda t: sh(t, [a]))
                    T('e2', lambda t: sh(t, [a, b]))
                    T('mix', lambda t: t['w'].update({0: t4['w'][0]}))
                    T('swap', lambda t: t['c'].reverse())
print(
    f'[honest] accepted {ok}/{n}; replay equal, new h or ver changes s and every link {rep}/{n}; tampers refused {nok}/{neg} {miss}'
)
# [wrap] wrap link carrying an open state: nk holder spends with no signature
for mu in ((), ('wrap',)):
    ch = chain(1)
    A = acct(rn)
    m = 3
    sc = (0, 4000, 176, 30)
    st = (1, sc, A['pol'], 0, 0)
    c = []
    w = {}
    L = {}
    u = 7
    for i in range(m):
        ns = [coin(rn, ch, A, 50) for _ in (0, 1)]
        f = [nf(A['nk'], A['pol'], x) for x in ns]
        o = [(50, rb(), rb()) for _ in f]
        c.append((f, [H('cm', o[j][0], f[j], o[j][1], o[j][2]) for j in (0, 1)], 0, 0))
        L[1, i] = H('lk', i, u, st)
        w[i] = dict(
            act=[dict(t=1, lv=A['lv'], nk=A['nk'], n=ns[j], o=o[j], sc=sc, sw=0, row=None) for j in (0, 1)],
            op={(1, i): (i, u, st), (1, (i - 1) % m): ((i - 1) % m, u, st)},
        )
    print('[wrap] unsigned cycle accepted', mu, valid(dict(c=c, L=L, w=w, h=80, s=0, pub=0), ch, 91, mu))


# [shape] transactions that create value unless counts and types are tested; the last is an honest control
def minted(g, m, vals, coins=(), pub=0, more=()):
    r2 = random.Random(1)
    ch = chain(g)
    A = acct(r2)
    sc = (0, 2 * m - 1, 176, 2 * m * B)
    ns = [coin(r2, ch, A, v) for v in coins] + [dummy(A, a, 0) for a in range(len(coins), 2 * m)]
    f = [nf(A['nk'], A['pol'], x) for x in ns]
    o = [(v, a, a) for a, v in enumerate(vals)]
    c = [(f[a : a + 2] + list(more), [H('cm', o[b][0], f[b], b, b) for b in (a, a + 1)], 0, 0) for a in range(0, 2 * m, 2)]
    row = (0, A['ak'][0], sign(A['sd'][0], H('msg', sigh([dig(x) for x in c], pub), sc), b''))
    act = lambda a: dict(t=1, lv=A['lv'], nk=A['nk'], n=ns[a], o=o[a], sc=sc, sw=a == 0, row=None if a else row)
    u = 0
    op = {}
    for e in edges(m, g):
        u = (u - vals[2 * e[1]] - vals[2 * e[1] + 1]) % M
        op[e] = (0, u, CL if e[1] == m - 1 else (1, sc, A['pol'], 0, 1))
    w = {
        i: dict(act=[act(2 * i), act(2 * i + 1)], op={e: op[e] for e in ((1, i), (1, (i - 1) % m)) if e in op})
        for i in range(m)
    }
    return dict(c=c, L={e: H('lk', *op[e]) for e in op}, w=w, h=80, s=0, pub=pub), ch


empty = dict(c=[([H(1), H(2)], [H(3), H(4)], 0, 0)], L={}, w={0: dict(act=[], op={})}, h=80, s=0, pub=0)
for nm, test, (tx, ch) in (
    ('no cells, 10^9 paid out', 'cells', (dict(c=[], L={}, w={}, h=80, s=0, pub=10**9), chain(0))),
    ('a cell whose witness has no action', 'acts', (empty, chain(0))),
    ('4,097 cells whose outputs sum to 2^64', 'cells', minted(1, 4097, [V - 1] * 8192 + [8192, 0])),
    ('an output value that is not an integer', 'ints', minted(0, 1, [10, 200.0], [10])),
    ('a public value that is not an integer', 'ints', minted(0, 1, [10, 0], [10], pub=200.0)),
    ("a third nullifier, which can be anyone's", 'fields', minted(0, 1, [10, 0], [10], more=[H('victim')])),
    ('control', '-', minted(0, 1, [10, 0], [10])),
):
    print('[shape]', nm, 'accepted', valid(tx, ch, 91), ', without the test', valid(tx, ch, 91, (test,)))


# [mixed] mix sessions of two balanced, fully pressed deals; ring; party 2 corrupt (insider)
def hsum(S, ap, rho, Ds, mu, c=2):
    *_, k, z, fl = opn(S[c], {}, rho, Ds, mu + ('nogate',))
    t = sum(unsiv(k(q, 'z', q), mask(S[q], ap[q], rho, Ds, mu)[c]) for q in range(len(S)) if q != c)
    for e, f in fl.items():
        t += -f if own(S[c]['lay'], e[1]) == c else f
    return sg(t)


for mu in ((), ('nogate',)):
    w = o = ctl = 0
    for _ in range(200):
        ch = chain(1)
        run_ = runs(rn.randint(3, 6), 3)
        S1, r1, n1, As, _, lay = deal(ch, 1, run_, 'blind')
        d = rn.randrange(1, 10**9)
        S2, r2, n2, *_ = deal(ch, 1, run_, 'blind', As, [n1[0] + d, n1[1] - d, n1[2]])
        _, D1, a1, m1 = run(S1, r1, rn, ch, TIP)
        _, D2, a2, _ = run(S2, r2, rn, ch, TIP)
        ctl += hsum(S1, a1, r1, D1, ()) == n1[0] + n1[1]
        S = [S2[0], S1[1], S1[2]]
        rho = [r2[0], r1[1], r1[2]]
        ap = [a2[0], a1[1], a1[2]]
        w += not fails(lambda: hsum(S, ap, rho, [draft(s, rho) for s in S], mu) == n1[0] + n1[1] + d)
        o += any(not fails(lambda: hsum(S, ap, r, [D2[0], D1[1], D1[2]], mu) or 1) for r in (r1, r2, rho))
    print(
        '[mixed]',
        mu,
        'insider reads the edit from a mixed roster',
        w,
        '/200; from mixed old drafts',
        o,
        '/200; control (pressed deal gives honest sum)',
        ctl,
    )
# [sum test] unbalanced draft; Release as a test of the sum
g0 = g1 = cl = 0
for _ in range(100):
    ch = chain(1)
    S, rho, net, *_ = deal(ch, 1, runs(3, 3), 'blind', net=[rn.randrange(10**9), rn.randrange(10**9), 0])
    Ds = [draft(s, rho) for s in S]
    ap = [press(s, rho, Ds, rn) for s in S]
    *_, k, z, fl = opn(S[2], ap[2], rho, Ds)
    m1 = mask(S[1], ap[1], rho, Ds)
    ask = lambda a, x: not fails(
        lambda: release(S[0], a, rho, Ds, {1: m1[0], 2: siv(k(0, 'z', 2), (z - x) % M)}, 80, b'', ch, TIP)
    )
    g0 += ask({}, net[0] + net[1])
    g1 += ask(ap[0], net[0] + net[1]) and not ask(ap[0], net[0] + net[1] + 1)
    z1 = opn(S[1], ap[1], rho, Ds)[6]
    cl += any(pickle.dumps(z1) in c for c in m1.values())
print(
    '[sum test] Release tests the honest sum: unpressed',
    g0,
    '/100; pressed',
    g1,
    '/100 (allowed leakage); z in clear on the wire',
    cl,
    '/100',
)
# [layout] layout picker
for mu in ((), ('nostrict',)):
    w = 0
    for _ in range(100):

        def f():
            ch = chain(3)
            S, rho, net, _, _, lay = deal(ch, 3, [(0, 0), (1, 3), (4, 4), (5, 7)], 'blind', mu=mu)
            Ds = [draft(s, rho) for s in S]
            r = 1
            for p in (0, 2):
                ms = mask(S[p], press(S[p], rho, Ds, rn), rho, Ds)
                t = None
                for c in (1, 3):
                    *_, k, z, fl = opn(S[c], {}, rho, Ds, ('nogate',))
                    t = unsiv(k(p, 'z', p), ms[c]) if t is None else t
                    e = cross(lay)[frozenset((p, c))]
                    t += fl[e] if own(lay, e[1]) == p else -fl[e]
                r &= sg(t) == net[p]
            return r

        w += not fails(f)
    print('[layout]', mu, 'reads each honest net at m=8:', w, '/100')
for g in range(4):
    o = {}
    for m in range(2, 13):
        for k in range(2, min(m, 8) + 1):
            for c in it.combinations(range(1, m), k - 1):
                b = (0,) + c + (m,)
                l = layout(g, [(b[j], b[j + 1] - 1) for j in range(k)], 'blind')
                if len(cross(l)) == k * (k - 1) // 2:
                    o[k] = max(o.get(k, 0), m)
    print(
        '[strict] g',
        g,
        'parties -> largest m allowed (m<=12):',
        o,
        'edges',
        [len(edges(m, g)) for m in (1, 2, 3, 4, 5, 7, 16)],
    )
# [rebuild] one party rebuilds, the others replay their session and press again
for mode in ('open', 'blind'):
    for mu in ((), ('nosid',)):
        w = 0
        for _ in range(100):
            ch = chain(1)
            S, rho, net, As, pl, lay = deal(ch, 1, runs(4, rn.randint(2, 3)), mode)
            t1 = run(S, rho, rn, ch, TIP, mu=mu)[0]
            s, a = hello(As[-1], rb(), pl[-1], lay, len(S) - 1, rb())
            t2 = run(S[:-1] + [s], rho[:-1] + [a], rn, ch, TIP, mu=mu)[0]
            assert valid(t2, ch, 91)
            fl = lambda t: {x for c in t['c'] for x in c[1] + [c[2], c[3]]}
            real = {nf(A['nk'], A['pol'], x) for A, P in zip(As, pl) for x in P['ins']}
            E = lambda t: {x for c in t['c'] for x in c[0]}
            w += bool(fl(t1) & fl(t2)) or E(t1) & E(t2) != real
        print('[rebuild]', mode, mu, 'two txids share more than real nf:', w, '/100')
# replayed (h, ver), new presses: partial link change
for mu in ((), ('freshown',), ('freeq',)):
    w = 0
    for _ in range(200):
        ch = chain(1)
        As = [acct(rn), acct(rn, 3, 5)]
        S, rho, *_ = deal(ch, 1, [(0, 0), (1, 3)], rn.choice(['open', 'blind']), As)
        t1, Ds, ap, _ = run(S, rho, rn, ch, TIP, b'v', mu=mu)
        a2 = [ap[0], press(S[1], rho, Ds, rn, quo=sorted(rn.sample(range(5), 3)) if rn.random() < 0.5 else None)]

        def f():
            t = run(S, rho, rn, ch, TIP, b'v', mu=mu, aprs=a2)[0]
            c = sum(t['L'][e] != t1['L'][e] for e in t['L'])
            return 0 < c < len(t['L'])

        w += not fails(f)
    print('[replay]', mu, 'partial change', w, '/200')
# [co-payer] co-payer pockets
ch = chain(0)
As = [acct(rn), acct(rn)]
Bd = addr(acct(rn), 1)
U = lambda s: s['rest'] <= 2 * B or (s['rest'] == 500 and (code(Bd, None), 900) in s['seen'])
for nm, pay, claim in (
    ('no output', [], None),
    ('pays own address, claims B', [(900, addr(As[0], 2), None)], ('pay', 900, Bd, None)),
    ('pays B 500, claims 900', [(500, Bd, None)], ('pay', 900, Bd, None)),
    ('honest pooled', [(900, Bd, None)], ('pay', 900, Bd, None)),
):
    pl = [mkplan(rn, ch, As[0], 1, -500, 1, 2, pay), mkplan(rn, ch, As[1], 1, 500, 0, 2)]
    S, rho = sess(rn, As, pl, layout(0, [(0, 0), (1, 1)], 'open', [-500, 500]))
    _, cs, ops, *_ = build(S[0], rho)
    print(
        '[co-payer]',
        nm,
        'executes:',
        not fails(
            lambda: valid(
                run(S, rho, rn, ch, TIP, users=[None, U], seen={1: [(1, cs[0], claim, ops[1]['mu'])] if claim else []})[
                    0
                ],
                ch,
                91,
            )
        ),
    )


# [tokens] tokens: lying host, every pair of strategies, both orders; user compares banner and code only
def pay(ch, A, adr, rid, tok, h, D, user, mu=(), ins=None, v=70, extra=(), two=0, m=2):
    ps = ([(v, adr, rid)] if adr else []) + list(extra)
    if two:
        pl = [mkplan(rn, ch, A, 1, 0, 1, 2, ps, [], 1), mkplan(rn, ch, A, 1, 0, 0, 2, [], tok, 1)]
        run_ = [(0, 0), (1, 1)]
    else:
        pl = [mkplan(rn, ch, A, m, 0, 1, m, ps, tok, 1, ins=ins)]
        run_ = [(0, m - 1)]
    S, rho = sess(rn, [A] * len(pl), pl, layout(ch['g'], run_, 'open', [0] * len(pl), D, h))
    return run(S, rho, rn, ch, h + 10, users=[user, None][: len(pl)], mu=mu)[0]


for mu in ((), ('freecode',), ('plaincode',)):
    cnt = pr = dbl = can = 0
    A, A2 = acct(rn), acct(rn)
    Bd = addr(acct(rn), 1)
    rid = (1400, 7)
    r2 = (1400, 8)
    r3 = (2600, 7)
    oc = model.code
    if 'plaincode' in mu:
        model.code = lambda a, r: H('show', a)
    U = lambda s: s['ban'] == A['pol'] and model.code(Bd, rid) in [c for c, _ in s['named']]
    St = [
        (a, r, t, h, D, x, tw)
        for a in (0, 1)
        for r in (rid, r2, r3, None)
        for t in (rid, r2, r3, None)
        for h, D in ((160, 256), (1200, 1400), (1600, 1700), (80, 176))
        for x in (0, 1, 2)
        for tw in (0, 1)
    ]
    base = chain(0)
    P = []
    for a, r, t, h, D, x, tw in St:
        cnt += 1
        try:
            P.append(
                (
                    h,
                    pay(
                        base,
                        (A, A2)[a],
                        Bd,
                        r,
                        [(Bd, t)] if t else [],
                        h,
                        D,
                        U,
                        mu,
                        v=70 + x,
                        extra=[[], [(5, addr(A, 9), None)], [(70, Bd, r)]][x] if not tw else [],
                        two=tw,
                    ),
                )
            )
        except No:
            pass
    C = pay(base, A, None, None, [(Bd, rid)], 160, 256, lambda s: s['cancel'] == [model.code(Bd, rid)])
    for (h1, t1), (h2, t2) in it.permutations(P, 2):
        if h1 <= h2:
            c = dict(base, nf=set(), txs=[])
            pr += 1
            dbl += mine(t1, c, h1 + 11) and mine(t2, c, h2 + 11)
    for h, t in P:
        c = dict(base, nf=set(), txs=[])
        assert mine(C, c, 171)
        can += mine(t, c, max(h, 160) + 11)
    model.code = oc
    print(
        '[tokens]',
        mu,
        'strategies',
        cnt,
        'pressed',
        len(P),
        'pairs',
        pr,
        'paid twice',
        dbl,
        '; pays after a cancel',
        can,
    )
E = lambda t: {x for c in t['c'] for x in c[0]}
ch = chain(0)
x = coin(rn, ch, A, 10**7)
dead = pay(ch, A, Bd, rid, [(Bd, rid)], 160, 256, None, ins=[x], m=1)
t3 = pay(ch, A, addr(A2, 1), None, [], 160, 256, None, ins=[x], m=1)
for nm, r in (('new request', r2), ('true retry', rid)):
    t2 = pay(ch, A, Bd, r, [(Bd, r)], 160, 256, None, m=1)
    print('[retry]', nm, 'dead tx links both:', bool(E(dead) & E(t2)) and bool(E(dead) & E(t3)))
for mu in ((), ('anyzero',)):
    print(
        '[zero input]',
        mu,
        'token entered as a plain dummy, nothing on screen:',
        not fails(
            lambda: pay(ch, A, None, None, [], 160, 256, lambda s: not s['cancel'], mu, ins=[x, token(A, Bd, rid)], m=1)
        ),
    )
for mu in ((), ('nowindow',)):
    print(
        '[window]',
        mu,
        'repeated request pressed after its height:',
        not fails(lambda: pay(ch, A, Bd, rid, [(Bd, rid)], 1600, 1700, None, mu, m=1)),
    )
good = 0
for _ in range(200):
    ch = chain(0)
    R_ = [(400, i) for i in range(4)]
    for r in R_:
        if rn.random() < 0.5:
            a = rn.choice((A, A2))
            mine(pay(ch, a, rn.choice((Bd, None)), r, [(Bd, r)], 160, 256, None, m=1), ch, 171)
    mineA = {
        f
        for t in ch['txs']
        for i, c in enumerate(t['c'])
        if outp(A, ('own', t['w'][i]['act'][0]['o'][0]), c[0][0], c[2], 0)[1] == c[1][0]
        for f in c[0]
    }
    good += all(
        (nf(A['nk'], A['pol'], token(A, Bd, r)) in mineA) == (nf(A['nk'], A['pol'], token(A, Bd, r)) in ch['nf'])
        for r in R_
    )
print('[scan] token status from own cells of the scan equals the chain, no query:', good, '/200')
# [pos] cells of the repeated real nf in two versions, m=2, two inputs
for nm in ('solo', 'joint'):
    w = 0
    for _ in range(1500):
        ch = chain(0)
        As = [acct(rn), acct(rn)]
        if nm == 'solo':
            As = As[:1]
            pl = [mkplan(rn, ch, As[0], 2, 0, 1, 2, nin=2)]
            lay = layout(0, [(0, 1)], 'open', [0])
        else:
            pl = [mkplan(rn, ch, As[p], 1, 0, p == 0, 2, nin=1) for p in (0, 1)]
            lay = layout(0, [(0, 0), (1, 1)], 'open', [0, 0])
        c = []
        for _ in (0, 1):
            S, rho = sess(rn, As, pl, lay)
            c.append([set(x[0]) for s in S for x in build(s, rho)[1]])
        w += all(len(c[0][i] & c[1][i]) == 1 for i in (0, 1))
    print('[pos]', nm, 'one repeated nf in each cell, same cell', w, '/1500')
# [stale draft] p replays its old roster and draft against q's new draft; both press; does a version assemble?
for mode in ('open', 'blind'):
    w = 0
    for _ in range(100):
        ch = chain(1)
        S, rho, net, As, pl, lay = deal(ch, 1, runs(4, 2), mode)
        s, a = hello(As[1], rb(), pl[1], lay, 1, rb())
        R_ = [rho, [rho[0], a]]
        S2 = [S[0], s]
        Ds = [draft(S2[p], R_[p]) for p in (0, 1)]

        def f():
            ap = [press(S2[p], R_[p], Ds, rn) for p in (0, 1)]
            ms = [mask(S2[p], ap[p], R_[p], Ds) if mode == 'blind' else {} for p in (0, 1)]
            return valid(
                finish(
                    [release(S2[p], ap[p], R_[p], Ds, {1 - p: ms[1 - p].get(p)}, 80, b'', ch, TIP) for p in (0, 1)],
                    Ds,
                    80,
                ),
                ch,
                91,
            )

        w += not fails(f)
    print('[stale draft]', mode, 'version from a replayed draft', w, '/100')
