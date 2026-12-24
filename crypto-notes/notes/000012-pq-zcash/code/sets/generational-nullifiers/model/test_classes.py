"""Double-spend searches (abstract schedules and the concrete ledger), negative cases, simulation, mutants."""

from common import *


def abstract(HJ, G, DL, EP, T, ret=0, drop=None, off=None):
    "all (c,h1,t1,j,h2,t2,k): count accepted double spends and honest spends without witness"
    J = len(HJ)
    off = off or [0] * J
    p = lambda j, h: (h + off[j]) // HJ[j] if j < J else 0
    e = lambda j, q: (q + 1) * HJ[j] - off[j] if j < J else 10**9
    n = bad = stuck = 0
    for c in range(0, 2 * HJ[-1], EP):
        sp = [
            (h, t, k)
            for h in range(c, T)
            for t in range(h + 1, h + G + 1)
            for k in range(J + 1)
            if p(k, h) <= p(k, c) + 1
        ]
        for h, t, k in sp:
            stuck += any(e(j, q) + G + DL > h for j in range(k) for q in (p(j, c), p(j, c) + 1) if q <= p(j, h) - 2)
        for h1, t1, j in sp:
            q = p(j, h1)
            keep = e(j, q + 1) + G + ret
            intab = t1 <= e(j, q) + G + DL and q - p(j, c) != drop
            for h2, t2, k in sp:
                if t2 >= t1:
                    n += 1
                    bad += not (t2 < keep or (j < k and q <= p(j, h2) - 2 and intab))
    return n, bad, stuck


def concrete(HJ, G, DL, EP, T, cs, genesis, fl=0):
    "every first spend mined, then every second spend tried at every later height; returns (attempts to prove one, submissions of proved ones)"
    setup(HJ, G, DL, EP)
    n = sub = 0

    def allv(w):
        o = []
        for k in range(len(HJ) + 1):
            try:
                o.append(w.pay(w, 0, rb(), vbal=-3, cls=k))
            except Bad:
                pass
        return o

    for h0 in cs:
        L = Ledger()
        while L.h < h0:
            L.block()
        w = Wallet(L, rb(), Key(rb()), L.e(), fl=fl)
        if not genesis:
            fund(L, w)
        pre = []
        while L.h < T:
            v = allv(w)
            assert v
            pre = [t for t in pre if t[0].h >= L.h - G - 1] + v
            for t1 in pre:
                if t1[0].h < L.h + 1 - G:
                    continue
                w2 = copy.deepcopy(w)
                M = w2.L
                M.block([t1])
                old = list(pre)
                while M.h < T + 2 * HJ[0] + G:
                    old = [t for t in old if t[0].h >= M.h - G - 1] + allv(w2)
                    n += len(HJ) + 1
                    for t in old:
                        rejects('double spend', lambda: M.check_block([t]))
                        sub += 1
                    M.block()
            L.block()
    return n, sub


def resealed(mut):
    "apply mut, then recompute the successor and the recovery record, so that only the check under test can reject"

    def m(x, w):
        pt = xor(x.rec, recpad(w.rho2, x.scm))
        mut(x, w)
        x.scm = Hst(w.id, w.nxt2, pt[:32], recun(pt)[1], newbl(w.rho2, x), w.ctr + 1, w.fl2)
        x.rec = xor(pt, recpad(w.rho2, x.scm))

    return m


def neg():
    setup([2, 4], 1, 1, 2)
    L = Ledger()
    a, b = W(L), W(L)
    fund(L, a)
    fund(L, b)
    o = copy.copy(a)
    t = a.pay(b, 5, rb())
    L.block([t])
    a.sync()
    rejects('replay', lambda: L.check_block([t]))
    rejects('respend in window', lambda: L.check_block([o.pay(b, 1, rb(), cls=2)]))
    late = a.pay(b, 1, rb())
    for _ in range(9):
        L.block()
    ck = lambda w, **k: L.check_block([w.pay(b, 1, rb(), **k)])
    ck(a)
    rejects('old anchor', lambda: L.check_block([late]))
    rejects('class too low', lambda: ck(o, cls=0))
    rejects('respend', lambda: ck(o))
    rejects('slot omitted', lambda: ck(o, mut=lambda x, w: w.slots.__setitem__(slice(0, 2), [None, None])))

    def m(x, w):
        nf, lk = gkeys(w.mk, w.id, w.ctr)
        for i, (j, p, _) in enumerate(gneed(o.birth() * 2, x.h, 1)):
            w.slots[i] = L.slot(L.tab[0, 3], tkey(lab(lk, 0, 3), nf))

    rejects('other table', lambda: ck(o, mut=m))
    L.block([b.pay(b, 1, rb())])
    b.sync()
    rejects('free label', lambda: ck(b, mut=resealed(lambda x, w: setattr(x, 'label', bytes([x.label[0] ^ 1])))))

    def m(x, w):
        x.nf = rb()
        x.sighash = sighash([x])
        b.sign(x, x.sighash)
        w.sig = x._sig

    rejects('free nf', lambda: ck(b, mut=resealed(m)))

    def m(x, w):
        x.cls = 1
        x.label = lab(gkeys(w.mk, w.id, w.ctr)[1], 1, w.sched[1][0])

    rejects('class without its slots', lambda: ck(b, mut=resealed(m)))

    def m(x, w):
        pt = xor(x.rec, recpad(w.rho2, x.scm))
        w.nxt2 = rb()
        x.scm = Hst(w.id, w.nxt2, pt[:32], recun(pt)[1], newbl(w.rho2, x), w.ctr + 1, 0)
        x.rec = xor(pt, recpad(w.rho2, x.scm))

    rejects('swapped successor', lambda: ck(b, mut=m))
    t = b.pay(a, 1, rb())
    sp, pa = L.pack([t], [agg1([t], L.anchors)])
    L.check_block(sp, pa)
    rejects('twice in block', lambda: L.check_block(sp + [b.pay(a, 2, rb(), cls=2)], pa))
    sp[0][0].cls = 1
    rejects('class changed after strip', lambda: L.check_block(sp, pa))


def dup():
    for V.ctr in (False, True):
        setup([2, 4], 1, 1, 2)
        L = Ledger()
        w = W(L, cyc=lambda j: j % 3)
        for _ in range(6):
            g = w.draft([(Z, Z, 1)], vbal=-9)
            sh = sighash([g])
            w.sign(g, sh)
            L.block([[w.prove(g, sh, 1)]])
            w.sync()
            L.block()
        print('counter in nf', V.ctr, 'duplicate txids', L.dup_txid)


def sim(HJ, G, DL, EP, n, phi=[]):
    setup(HJ, G, DL, EP)
    P.PHI = phi
    P.SUR = [0, 2, 5, 9]
    L = Ledger()
    ws = [W(L, fl=i % 5 // 4) for i in range(12)]
    pool = []
    st = Counter()
    mx = Counter()
    for _ in range(n):
        for i, w in enumerate(ws):
            w.sync()
            if rnd.random() < 0.6 / (1 + i) ** 1.5:
                cl = w.claimable()[: rnd.randrange(3)]
                if w.bal > 20 and rnd.random() < 0.3:
                    pool.append(w.pay(w, 0, rb(), claims=cl))
                    st['to self'] += 1
                # conflicts allowed
                pool.append(
                    w.pay(
                        rnd.choice(ws),
                        rnd.randrange(w.bal + 50),
                        rb(),
                        vbal=-61,
                        d=dict(fl=rnd.choice([0, 0, 0, 0, 1, 2])),
                        claims=cl,
                    )
                )
        take = []
        rnd.shuffle(pool)
        for t in pool:
            try:
                if rnd.random() < 0.6:
                    L.check_block(take + [t])
                    take.append(t)
            except Bad as e:
                st[str(e)] += 1
        pool = [t for t in pool if t[0].h > L.h - G - 3]
        sp, ag = L.pack(take, [agg1(pool + take, L.anchors)]) if take else ([], [])
        L.block(sp, ag)
        for t in take:
            st['class', t[0].cls] += 1
        for k in range(len(HJ) + 1):
            mx[k] = max(mx[k], sum(len(v) for q, v in L.ret.items() if q[0] == k))
    for w in ws:
        w.sync()
        b, c = [Wallet(L, w.vk, w.dev, w.beta, fl=w.fl0) for _ in (0, 1)]
        b.restore_head()
        c.sync()
        assert all((z.j, z.bal, z.croot, z.fl, z.bl) == (w.j, w.bal, w.croot, w.fl, w.bl) for z in (b, c))
    print('simulation', HJ, dict(st), 'max retained', dict(mx), 'burned', L.burned)


def irregular(n):
    "random nested irregular boundaries (covers a late cut of the top class), floors, restricted lookup, running slots"
    tot = bad = stuck = nof = 0
    for _ in range(n):
        G, DL = rnd.choice([(1, 1), (2, 0), (2, 1)])
        T = 30
        b = [0]
        while b[-1] < T + 9:
            b.append(b[-1] + G + DL + rnd.randrange(3))
        Bs = [b]
        for _ in range(2):
            Bs.append([0] + [x for x in Bs[-1][1:] if rnd.random() < 0.5])
        Bs.append([0])
        p = lambda j, h: bisect.bisect_right(Bs[j], h) - 1
        st = lambda j, q: Bs[j][q] if q < len(Bs[j]) else 10**9
        A = lambda j, h: st(j, max(p(j, h) - 1, 0))
        for c in range(0, 12):
            for fl in range(4):
                sp = []
                for h in range(c, T):
                    for k in range(4):
                        if c < A(k, h):
                            continue
                        rd = set()
                        for j in range(fl, k):
                            cur = c
                            for _ in (0, 1):
                                if cur < A(j, h):
                                    q = p(j, cur)
                                    rd.add((j, q))
                                    cur = st(j, q + 1)
                                    stuck += cur + G + DL > h
                        sp += [(h, t, k, rd) for t in range(h + 1, h + G + 1)]
                for h1, t1, j, _ in sp:
                    q = p(j, h1)
                    for h2, t2, k, rd in sp:
                        if t2 >= t1 and k >= fl:
                            x = not (
                                (t2 < st(j, q + 2) + G and h1 >= A(k, h2))
                                or ((j, q) in rd and t1 <= st(j, q + 1) + G + DL)
                            )
                            if j >= fl:
                                tot += 1
                                bad += x
                            else:
                                nof += x
    print('irregular: cases', tot, 'double spends', bad, 'stuck', stuck, '| without k>=fl', nof)


if __name__ == '__main__':
    for a in [
        ([2, 4], 1, 1, 2, 20),
        ([2, 4, 8], 2, 0, 1, 36),
        ([3, 6, 18], 2, 1, 3, 66),
        ([4, 12], 2, 2, 2, 44),
        ([4, 4, 8], 4, 0, 4, 32),
    ]:
        r = abstract(*a)
        print('abstract', a, '(cases,double spends,stuck)', r)
        assert r[1:] == (0, 0)
    A = ([4, 12], 2, 2, 2, 44)
    print(
        'mutants: retention-1',
        abstract(*A, ret=-1),
        'drop P(c)',
        abstract(*A, drop=0),
        'drop P(c)+1',
        abstract(*A, drop=1),
        'G+Delta>H0',
        abstract([4, 12], 3, 2, 2, 44),
        'table built early',
        abstract([4, 12], 3, -2, 2, 44),
        'not nested 4,6',
        abstract([4, 6], 2, 2, 2, 30),
        'not nested 4,4+2',
        abstract([4, 4], 2, 2, 2, 30, off=[0, 2]),
        'not epoch aligned',
        abstract([4, 12], 2, 2, 3, 44),
    )
    neg()
    dup()
    print(
        'concrete',
        concrete([2, 4], 1, 1, 2, 12, range(0, 5), False),
        concrete([2, 4], 2, 0, 1, 11, range(0, 4), True),
        concrete([3, 6], 2, 1, 3, 16, [1, 4], False),
        concrete([2, 4], 1, 1, 2, 13, range(0, 4), False, 1),
    )
    sim([3, 9, 27], 2, 1, 3, 250)
    sim([4, 8], 2, 2, 2, 150, [0.4, 0.15])
    for k, v in sorted(NEG.items()):
        print('  rejected', k, v)
    # fmt: off
    mutants([
        'age', 'slot flag', 'slot period', 'nf', 'label', 'class', 'anchor age', 'retained nf', 'nf twice in block',
        'key not in a gap', 'sig',
    ], neg)
    # fmt: on
    rnd.seed(1)
    irregular(17)
