"""Malicious host drives two stateless devices. python3 fuzz.py N [checks to delete...]"""

import sys, itertools
from attacks import *

ST = Counter()


def inv(s):
    L = s.L
    o = owed(L)
    assert supply(L) == s.s0 and L.st.burn >= 0, 'supply'
    assert all(L.st.pool[a] == o[a] for a in set(o) | set(L.st.pool)), 'pool'
    for D in (s.V, s.U):
        assert not stolen(L, D), 'stolen'
        assert not overloss(L, D), 'overloss'


class F:
    def __init__(f, seed):
        f.r = r = random.Random(seed)
        f.s = s = W(
            lambda s: [
                Out(D.addr(i % 3, i % 3), v, a)
                for D in (s.V, s.U, s.A)
                for i, (v, a) in enumerate([(5000, 0)] * 3 + [(300, Y), (300, 9)])
            ]
        )
        R.seed(seed)
        f.D = [s.V, s.V, s.U, s.A]
        f.old = []
        f.plans = {}
        f.covs = []
        f.outs = []
        f.th = []
        f.melts = []
        f.rec = []
        f.kids = []
        f.fm = 0

    def c(f, p):
        return f.r.random() < p

    def pk(f, D):
        r = f.r
        x = r.random()
        if x < 0.55:
            return D.addr(r.randrange(3), r.randrange(3))
        if x < 0.6:
            return mkpk(rb(), D.ak)
        return r.choice(f.D + [f.s.A]).addr(r.randrange(2))

    def split(f, v):
        return (
            [v] if v < 2 or f.c(0.5) else (lambda x: [x, v - x])(f.r.choice([v // 2, min(v, 1000), f.r.randrange(v)]))
        )

    def out(f, D, v, a, dep=0):
        if f.c(0.15):
            k = [o for o in f.outs if (o.v, o.a) == (v, a)]
            if k:
                return f.r.choice(k)
        if v and dep < 2 and f.c(0.2):
            k = [m for m, x in f.covs if x == (a, v)]
            m = f.r.choice(k) if k and f.c(0.6) else f.plan(D, v, a, dep)
            o = Out(mkpk(D.nk(1), D.ak if f.c(0.9) else f.s.ak, mkcov(m)), v, a)
        else:
            o = Out(f.pk(D), v, a)
        f.outs.append(o)
        return o

    def plan(f, D, v, a, dep):
        s = f.s
        ins = [hole(v, a)] + [dummy()] * f.c(0.5)
        tv = v
        kw = {}
        if f.c(0.15):
            e = f.r.randrange(5)
            tv += 1000 * (a == 0)
            if e == 0:
                ins.append(s.an[0])
            if e == 1:
                kw['pub'] = {0: -1000}
            if e == 2:
                kw['ports'] = [Port(1, {0: 1000})]
            if e == 3:
                ins.append(hole(1000))
        l = f.split(tv) if a == 0 else [0] + f.split(tv)
        b = int(l[0] >= 400 and f.c(0.5))
        T_ = s.one(
            ins,
            [Out(D.addr() if f.c(0.9) else s.a, l[0])] + [f.out(D, x, a, dep + 1) for x in l[1:]],
            [s.ak if f.c(0.93) else D.ak],
            base=b,
            k=f.r.randrange(4),
            melt=f.c(0.3),
            **kw,
        )
        m = T_[0].stmts()[0].m
        f.plans[m] = (T_[0], T_[1][0])
        f.covs.append((m, (a, v)))
        return m

    def approve(f, t, ws):
        m = len(ws)
        for D in (f.s.V, f.s.U):
            for lead in range(m + 2):
                o = [i for i in range(m) if i != lead]
                for k in range(len(o) + 1):
                    for sub in itertools.combinations(o, k):
                        if lead < m and not any(D.owns(x[0]) for x in ws[lead].rows) or f.c(0.08):
                            continue
                        for fo in [()] + ([(f.r.choice(D.aks + D.t),)] if f.c(0.2) else []):
                            for pl in (f.plans, {}):
                                try:
                                    D.approve(
                                        t,
                                        lead,
                                        {i: ws[i] for i in sub + ((lead,) if lead < m and f.c(0.95) else ())},
                                        pl,
                                        fo,
                                    )
                                    ST['approved'] += 1
                                    break
                                except Reject as e:
                                    del WHERE[1:]
                                    ST['dev ' + str(e)] += 1

    def build(f, parent=None):
        s, r, L = f.s, f.r, f.s.L
        m = r.choice([1, 1, 2, 2, 3])
        mode = r.choice(['own', 'port', 'bus', 'bus', 'pub'])
        melt = f.fm or f.c(0.35)
        D0 = r.choice(f.D)
        own = [D0 if f.c(0.6) else r.choice(f.D) for _ in range(m)]
        al = notes(L)
        ins = []
        use = set()
        tin = []
        X = not melt and f.c(0.35) or f.c(0.03)
        for i, D in enumerate(own):
            k = [n for n in al if n.id not in use and n.val()[1] > 0 and (D.owns(n.ak) or f.c(0.03))]
            x = r.sample(k, min(len(k), r.choice([0, 1, 1, 2])))
            use |= {n.id for n in x}
            if parent and i == 0:
                p, w = r.choice(list(zip(parent[0].parts, parent[1])))
                j = r.randrange(len(w.outs))
                e = direct(parent[0], p, w, j)
                own[0] = next((d for d in f.D if d.owns(e.ak)), D)
                x = [n for n in al if own[0].owns(n.ak)][: f.c(0.6)]
                use |= {n.id for n in x}
                x += [e]
            ins.append(x + [dummy()] * (not [y for y in x if y.kind == 'R'] or f.c(0.3)))
        if X:
            tin = [
                (k, *v, r.randrange(m + 1) if f.c(0.4) else 0)
                for k, v in r.sample(sorted(L.st.utxo.items(), key=repr), min(len(L.st.utxo), r.choice([0, 1, 1, 2])))
            ]
        pub = [Counter() for _ in own]
        pub[r.randrange(m)][0] -= sum(x[1] for x in tin)
        have = [tot(x for x in l if x.kind != 'D') for l in ins]
        for h, p in zip(have, pub):
            h[0] -= p[0]
        outs = [[] for _ in own]
        tout = []
        mints = []
        mv = [Counter() for _ in own]
        for i, h in enumerate(have):
            for a, v in h.items():
                for x in f.split(v):
                    if X and a == 0 and f.c(0.3):
                        pub[i][0] += x
                        D = r.choice([own[i], s.A])
                        py = r.randrange(m + 1) if f.c(0.3) else i
                        if f.c(0.5):
                            tout.append((x, r.choice(D.t), py))
                        else:
                            mints.append(
                                (
                                    (
                                        D.mint()
                                        if f.c(0.8)
                                        else (lambda o: mod(o, v=0, rcm=D.mint().rcm) if f.c(0.5) else o)(
                                            f.out(D, x, 0)
                                        )
                                    ).cm(),
                                    x,
                                    py,
                                )
                            )
                    else:
                        j = i if mode == 'own' or (mode == 'pub' and a == 9) else r.randrange(m)
                        outs[j].append(f.out(own[j], x, a))
                        mv[i][a] += x
                        mv[j][a] -= x
        ports = [[] for _ in own]
        code = r.choice([2, 2, 4, 3] if f.c(0.8) else [1])
        rho = bus.zero_share(CODES[code], m, r) if mode == 'bus' else [None] * m
        for i in range(m):
            for a, x in mv[i].items():
                if mode == 'pub':
                    pub[i][a] += x
                if mode == 'port' and i and x:
                    q = Port(-1, {a: x})
                    ports[i].append(q)
                    ports[0].append(mod(q, sign=1))
        lead = [i for i in range(m)]
        if mode == 'bus' and code > 1:
            for i in range(1, m):
                if (own[i] is own[0] or f.c(0.1)) and f.c(0.6):
                    lead[i] = 0
        ak = [list(dict.fromkeys([x.ak for x in l if x.ak])) or [r.choice(own[i].aks)] for i, l in enumerate(ins)]
        for i in range(1, m):
            if lead[i] == 0:
                ak[0] += [a for a in ak[i] if a not in ak[0]]
        l = []
        for i in range(m):
            rw = [
                (a, -1, 0) if lead[i] != i else (a, sum(a in ak[j] for j in range(m) if j != i and lead[j] == i), i)
                for a in ak[i]
            ]
            if f.c(0.05) and rw[0][1] == 2:
                rw[0] = (rw[0][0], 1, i)
                rw.append(rw[0])
            o = sorted(outs[i], key=lambda o: (o.a != 0, bool(KEYS[o.pk][2])))
            if not o or o[0].a or f.c(0.3):
                o = [Out(own[i].addr(), 0)] + o
            kw = {}
            th = r.choice(f.th) if f.th and f.c(0.2) else rb()
            f.th.append(th)
            if f.c(0.2) and all(own[i].owns(a) for a in ak[i]):
                kw = dict(exp=True, kappas=[own[i].kappa(a) for a, t, _ in rw if t >= 0])
            if parent and f.c(0.5):
                kw['expiry'] = 999
            l.append(
                s.P(
                    ins[i],
                    o,
                    rw,
                    rho=rho[i],
                    code=code if rho[i] is not None or (code > 1 and f.c(0.15)) else 0,
                    ports=ports[i],
                    pub={a: x for a, x in pub[i].items() if x},
                    base=int(o[0].v >= 1200) * r.choice([0, 1, 3]),
                    k=r.randrange(4),
                    melt=melt,
                    solo=mode != 'bus' and f.c(0.25),
                    theta=th,
                    **kw,
                )
            )
        t = s.T(*l, tin=tin, tout=tout, mints=mints, needs=parent[0].ids()[2] if parent and X else b'')
        f.approve(*t)
        f.old.append(t)
        return t

    def fresh(f, x):
        t, ws = copy.deepcopy(x)
        L = f.s.L
        for p, w, q in zip(t.parts, ws, t.stmts()):
            for l, i in enumerate(w.ins):
                if i.cov:
                    k = [
                        n
                        for n in notes(L)
                        if n.cv and POL[n.cv][1] == q.m and n.id not in [getattr(y, 'id', 0) for y in w.ins[:l]]
                    ]
                    if not k:
                        raise Reject('nocov')
                    w.ins[l] = mod(f.r.choice(k), cov=True)
            if f.c(0.2):
                setlevel(p, w, f.r.randint(0, w.k))
            reanchor(L, p, w, max(1, L.h - f.c(0.2)))
        g = f.s.pr(t, ws)
        return t, (cover(L, t, g) if f.c(0.5) else g)

    def mine(f, bs, g):
        s = f.s
        while g and f.c(0.4):
            k = f.r.randint(1, len(g))
            g = [merge(g[:k], (f.r.choice(f.D).mint().cm(), f.r.choice([3, 99])) if f.c(0.6) else None)] + g[k:]
        b = Block(bs, g)
        v = s.L.apply(b, True)
        x = f.r.randint(0, v)
        b.claim = v - x
        b.cbmints = [(Out(s.a, 0).cm(), x)] * (x > 0)
        s.L.apply(b)
        ST['blocks'] += 1
        for y in bs:
            if isinstance(y, Melted):
                ST['melts'] += 1
                ST['drops'] += len(y.dropped)
                ST['nested drops'] += sum(o[0] == 'U' or any(z[0] == 'u' for z in p) for p, o in y.dropped)
            for t in getattr(y, 'live', [y]):
                ST['tx'] += 1
                ST['multi'] += len(t.parts) > 1
                ST['X'] += t.hasX()
                for p, q in zip(t.parts, t.stmts()):
                    for n, v in dict(
                        open=p.open,
                        phi=p.sum == PHI,
                        exp=p.exp,
                        covered=p.exp and p.sig is None,
                        solo=p.solo,
                        direct=p.nd,
                        ports=p.ports,
                        cov=q.m in f.plans,
                        meltdirect=p.nd and t is not y,
                        asset=any(CMO[c].a for c in p.cms),
                        rerun=s.L.st.exe[q.m] > 1,
                    ).items():
                        ST[n] += bool(v)

    def go(f, l, melt=False):
        x = [f.fresh(y) for y in l]
        bs = [t for t, _ in x]
        g = [z for _, y in x for z in y]
        if melt:
            f.rec.append((bs, g))
        else:
            f.mine(bs, g)

    def variant(f, x):  # keep parts without key pins, refund them from other inputs; rewrap solo parts
        t, ws = copy.deepcopy(x)
        L = f.s.L
        al = notes(L)
        t.tin = [f.r.choice([(k, *v, y[3]) for k, v in L.st.utxo.items() if v == y[1:3]] or [y]) for y in t.tin]
        for p, w in zip(t.parts, ws):
            if any(i.kind == 'R' and not i.cov for i in w.ins):
                w.ins = [
                    (
                        f.r.choice([n for n in al if (n.ak, n.val()) == (i.ak, i.val())] or [i])
                        if i.kind == 'R' and not i.cov
                        else i
                    )
                    for i in w.ins
                ]
                setlevel(p, w, 0)
                setouts(p, w)
        if f.c(0.2):
            z = list(zip(t.parts, ws))[::-1]
            t.parts = [a for a, _ in z]
            ws = [b for _, b in z]
        if f.c(0.2):
            t.tout = [(v, 'a0', y) for v, _, y in t.tout]
        if f.c(0.85):
            f.approve(t, ws)
        return t, ws

    def step(f):
        a = f.r.random()
        r = f.r
        s = f.s
        ml = lambda *l: all(p.melt for t, _ in l for p in t.parts) and f.c(0.7) or f.c(0.03)
        pl = [(t, [w]) for t, w in f.plans.values()]
        if a < 0.06:  # burst: several groups, nested melts, random drops
            f.fm = 1
            f.rec = []
            m = []
            for _ in range(5):
                try:
                    x = f.build()
                    f.go([x] + ([f.build(x)] if f.c(0.4) else []), True)
                    b, g = f.rec[-1]
                    m = [Melter(s.L, [b] + m, g)] if f.c(0.6) else m + [Melter(s.L, [b], g)]
                except (Reject, IndexError):
                    del WHERE[1:]
            f.fm = 0
            m[0]
            f.melts.append(Melter(s.L, m, []))
            a = 0.8
        if a < 0.3:
            x = f.build()
            ST['tok'] += any(t < 0 for w in x[1] for _, t, _ in w.rows)
            f.go([x], ml(x))
        elif a < 0.42:
            x = r.choice(pl) if pl and f.c(0.4) else f.build()
            y = f.build(x)
            f.kids.append((x, y))
            f.go([x, y], ml(x, y))
        elif a < 0.54 and pl:
            x = r.choice(pl)
            f.go([x], ml(x))
        elif a < 0.64 and f.kids:
            x, y = r.choice(f.kids)
            f.go([f.variant(x) if f.c(0.7) else x, y] + [y] * f.c(0.1))
        elif a < 0.70 and f.old:
            x = r.choice(f.old)
            f.go([f.variant(x) if f.c(0.6) else x])
        elif a < 0.78 and f.rec:
            k = r.sample(f.rec[-3:], r.randint(1, min(3, len(f.rec))))
            f.melts.append(Melter(s.L, [b for b, _ in k] + f.melts[-1:] * f.c(0.6), [z for _, g in k for z in g]))
        elif a < 0.88 and f.melts:
            m = r.choice(f.melts[-2:])
            n = len(m.nodes())
            for _ in range(6):
                try:
                    return f.mine([m.drop([i for i in range(n) if f.c(0.35)])], [m.g])
                except Reject:
                    del WHERE[1:]
        elif a < 0.91 and s.L.h > 3:
            s.L.reorg(r.randint(1, 2))
            ST['reorg'] += 1
        else:
            s.L.empty(r.choice([1, 1, 9]))


def fuzz(seed, n=60):
    f = F(seed)
    s = f.s
    for _ in range(n):
        try:
            f.step()
        except (Reject, IndexError) as e:
            del WHERE[1:]
            ST['rej ' + str(e)] += 1
        inv(s)
    for D in (s.V, s.U):  # every recoverable note (covenant notes too) is spendable by its key
        for n in notes(s.L, D):
            t, w = s.one([n], [Out(D.addr(), 0), Out(D.addr(), n.val()[1], n.val()[0])], [n.ak])
            D.approve(t, 0, {0: w[0]})
            s.run(t, w)
            ST['swept'] += 1
    inv(s)


def job(a):
    off, seeds = a
    OFF.clear()
    OFF.update(off)
    ST.clear()
    hit = []
    for i in seeds:
        try:
            fuzz(i)
        except AssertionError as e:
            hit.append((i, str(e)))
        except Reject as e:
            hit.append((i, 'sweep ' + str(e)))
        except Exception as e:
            if not off:
                raise
        finally:
            del WHERE[1:]
        if hit and off:
            break
    return off, hit, Counter(ST)


if __name__ == '__main__':
    from multiprocessing import Pool

    N = int(sys.argv[1])
    P = Pool()
    if len(sys.argv) == 2:
        t = Counter()
        h = []
        for _, x, c in P.imap_unordered(job, [((), [i]) for i in range(N)]):
            t += c
            h += x
        print(N, 'schedules; violations', sorted(h))
        print(dict(sorted(t.items())))
        sys.exit(bool(h))
    else:
        c = sorted({v[0][0] for v in ATT.values()}) if sys.argv[2] == 'all' else sys.argv[2:]
        for o, x, _ in P.imap(job, [((k,), range(N)) for k in c]):
            print(o[0], x, flush=True)
