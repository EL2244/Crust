"""Each binding of the relation against the attack it stops; negative cases for claims, balance, signatures and aggregates."""

from common import *


def both(name, sw, f):
    "the attack must fail as specified and succeed once the binding sw is removed"
    for on in (True, False):
        setup([4, 8], 3, 1, 2)
        setattr(V, sw, on)
        try:
            f()
            ok = True
        except Bad as e:
            ok = False
            why = str(e)
        setattr(V, sw, True)
        assert ok != on, (name, on)
        if on:
            print(name, 'rejected:', why, '| accepted without', sw)


def mine(L, w, g):
    L.block([[w.prove(g, sighash([g]), 1)]])
    w.sync()


def sg(w, g):
    w.sign(g, sighash([g]))
    return g


def basic():
    setup([8, 16], 6, 1, 2)
    L = Ledger()
    a, b = W(L), W(L)
    fund(L, a)
    fund(L, b)
    L.block([a.pay(b, 100, rb())])
    a.sync()
    n = [c for c in b.claimable() if c[2] == 100][0]
    rejects('same note twice in one tx', lambda: b.pay(a, 1, rb(), claims=[n, n]))
    rejects('claim of another lane', lambda: a.pay(a, 1, rb(), claims=[n]))
    rejects('inflated claim', lambda: b.pay(a, 1, rb(), claims=[(n[0], n[1], 999, n[3])]))
    e0 = (b.cm.copy(), dict(b.leaf))
    L.block([b.pay(a, 1, rb(), claims=[n])])
    b.sync()
    rejects('double claim', lambda: b.pay(a, 1, rb(), claims=[n]))
    c = copy.copy(b)
    c.cm, c.leaf = e0
    rejects('double claim, stale map', lambda: c.pay(a, 1, rb(), claims=[n]))
    c.croot = c.cm.root()
    rejects('double claim, stale root', lambda: c.pay(a, 1, rb(), claims=[n]))
    rejects('overspend', lambda: a.pay(b, a.bal, rb()))
    rejects('fee above max', lambda: a.pay(b, 1, rb(), fee=11))
    rejects('negative fee', lambda: a.pay(b, 1, rb(), fee=-1))

    def m(x, w):
        w.feemax = 99

    rejects('feemax raised', lambda: a.pay(b, 1, rb(), fee=11, mut=m))

    def m(x, w):
        pt = xor(x.rec, recpad(w.rho2, x.scm))
        w.nxt2 = b.nxt(7)
        x.scm = Hst(w.id, w.nxt2, pt[:32], recun(pt)[1], newbl(w.rho2, x), w.ctr + 1, 0)
        x.rec = xor(pt, recpad(w.rho2, x.scm))

    rejects('swapped successor', lambda: a.pay(b, 1, rb(), mut=m))

    def m(x, w):
        x.rec = rb() + rb()[: reclen() - 32]

    rejects('junk rec', lambda: a.pay(b, 1, rb(), mut=m))

    def m(x, w):
        w.mk = rb()

    rejects('fresh mk', lambda: a.pay(b, 1, rb(), mut=m))

    def m(x, w):
        w.gen = True
        w.p0 = 0

    rejects('genesis with balance', lambda: a.pay(b, 1, rb(), mut=m))
    f = Wallet(L, rb(), Key(rb()), L.e() + 1)
    rejects('future birth', lambda: f.pay(a, 0, rb(), vbal=-9))
    t = a.pay(b, 5, rb())
    L.check_block([t])
    rejects('twice in block', lambda: L.check_block([t, a.pay(b, 6, rb())]))
    for k, v in dict(
        fee=2,
        vbal=1,
        scm=rb(),
        memo=rb(),
        label=xor(t[0].label, b'\1' * P.LB),
        outs=[rb()],
        cls=t[0].cls + 1,
        nf=rb(),
        rec=rb(),
    ).items():
        g = NS(**vars(t[0]))
        setattr(g, k, v)
        rejects('mauled ' + k, lambda: L.check_block([[g]]))
    # re-prove at another fee, same signature and txid
    g = a.draft([(rb(), rb(), 3)])
    sh = sighash([g])
    a.sign(g, sh)
    x1 = a.prove(g, sh, 1)
    x2 = a.prove(g, sh, 10)
    L.check_block([[x1]])
    L.check_block([[x2]])
    assert sighash([x1]) == sighash([x2])
    L.block([t])
    a.sync()
    rejects('replayed tx', lambda: L.check_block([t]))
    rejects('replayed signature', lambda: a.pay(b, 5, rb(), mut=lambda x, w: setattr(w, 'sig', t[0]._sig)))
    # two-lane atomic tx
    g1, g2 = a.draft([(rb(), rb(), 3)]), b.draft([(rb(), rb(), 4)])
    sh = sighash([g1, g2])
    a.sign(g1, sh)
    b.sign(g2, sh)
    y = [a.prove(g1, sh, 1), b.prove(g2, sh, 0)]
    L.check_block([y])
    rejects('split tx', lambda: L.check_block([y[:1]]))
    ag = agg1([y], L.anchors)
    sp, pa = L.pack([y], [ag])
    L.check_block(sp, pa)
    rejects('uncovered', lambda: L.check_block(sp))
    rejects('covered by hash only', lambda: L.check_block(sp, [(troot(ag.tree), ag.pi)]))
    sp[0][0].fee += 1
    rejects('stripped fee changed', lambda: L.check_block(sp, pa))
    g = sg(a, a.draft([(rb(), rb(), 1), (rb(), rb(), 2)]))
    x = [a.prove(g, sighash([g]), 1)]
    sp, pa = L.pack([x], [agg1([x], L.anchors)])
    o = b''.join(x[0].outs)
    sp[0][0].outs = [o[:31], o[31:]]
    rejects('stripped outputs cut again', lambda: L.check_block(sp, pa))
    g = sg(a, a.draft([]))
    rejects('no output', lambda: a.prove(g, sighash([g]), 1))
    rejects('empty transaction', lambda: L.check_block([[]]))
    rejects('feemax above the largest value', lambda: a.pay(b, 1, rb(), d=dict(feemax=MAX + 1)))
    z = [NS(**vars(q)) for q in y]
    z[0].pi = t[0].pi
    rejects('aggregate, proof of another segment', lambda: agg1([z], L.anchors))
    rejects('level loop', lambda: aggl(2, [aggl(2, [ag])]))
    rejects('level 4', lambda: aggl(4, [ag]))

    def mm(name, f):
        rejects(name, lambda: L.check_block([a.pay(b, 1, rb(), mut=f)]))

    def f(x, w):
        pt = xor(x.rec, recpad(w.rho2, x.scm))
        x.scm = H('note', rb(), u(MAX))
        x.rec = xor(pt, recpad(w.rho2, x.scm))

    mm('successor is a note', f)
    mm('output value lie', lambda x, w: setattr(w, 'outs', [(w.outs[0][0][::-1], 1)]))

    def f(x, w):
        w.bal += 1
        x.fee += 1
        w.ct = climb('ctn', Hst(w.id, w.nxt, w.croot, w.bal, w.bl, w.ctr, 0), w.p0, w.path)

    mm('invented tree', f)
    h = Wallet(L, rb(), Key(rb()), 0)
    h.id = b.id
    rejects('genesis of foreign id', lambda: h.pay(h, 0, rb(), vbal=-3))
    g = a.draft([(rb(), rb(), 3)], expiry=0)
    a.sign(g, sighash([g]))
    rejects('expired', lambda: L.check_block([[a.prove(g, sighash([g]), 1)]]))


def free_schedule():  # horizons set to 0 inside an aggregate after pruning
    L = Ledger()
    a = W(L)
    fund(L, a)
    o = copy.copy(a)
    L.block([a.pay(a, 1, rb(), cls=0)])
    for _ in range(14):
        L.block()
    t = o.pay(o, 1, rb(), cls=0, sc=[(z[0], 0) + z[2:] for z in sched(L.h)])
    rejects('free schedule, native', lambda: L.check_block([t]))
    L.check_block(*L.pack([t], [agg1([t], L.anchors)]))


def floor_above_top():
    L = Ledger()
    a = W(L)
    fund(L, a)
    L.block([a.pay(a, 1, rb(), d=dict(fl=3))])
    a.sync()
    for k in range(4):
        rejects('floor above every class', lambda: L.check_block([a.pay(a, 1, rb(), cls=k)]))


def below_floor():  # k below the floor: double spend
    L = Ledger()
    a = W(L, fl=1)
    fund(L, a)
    o = copy.copy(a)
    L.block([a.pay(a, 1, rb(), cls=0)])
    for _ in range(11):
        L.block()
    L.check_block([o.pay(o, 1, rb())])


def pad_reuse():  # one draft proved on two forks
    L = Ledger()
    a, b = W(L), W(L)
    a2 = copy.deepcopy(a)
    t, tb = a.pay(a, 0, rb(), vbal=-99), b.pay(b, 0, rb(), vbal=-9)
    L.block([t, tb])
    a2.L.block([tb, t])
    a.sync()
    a2.sync()
    g = sg(a, a.draft([(rb(), rb(), 1)]))
    x, y = a.prove(g, sighash([g]), 1), a2.prove(g, sighash([g]), 1)
    assert a.p0 != a2.p0
    need(recun(xor(x.rec, y.rec))[3][0] == a.p0 ^ a2.p0, 'pads differ')


def transplant():
    L = Ledger()
    L.block()
    L.block()
    L.block()
    a = Wallet(L, rb(), Key(rb()), 0)
    g = sg(a, a.draft([(rb(), rb(), 1)], vbal=-9))
    mine(L, Wallet(L, a.vk, a.dev, 1), g)


def key_reuse():
    L = Ledger()
    a = W(L)
    fund(L, a)
    e = W(L, mkf=lambda j: a.mk(1) if j == 1 else PRF(Z, 'x', j))
    fund(L, e)
    fund(L, e)
    try:
        L.check_block([a.pay(a, 1, rb())])
    except Bad:
        return
    raise Bad('victim still spends')


def misc():
    setup([2, 4], 1, 1, 2)
    L = Ledger()
    a = W(L, fl=1)
    b = W(L)
    fund(L, a)
    fund(L, b)
    ck = lambda w, **k: L.check_block([w.pay(w, 1, rb(), **k)])
    rejects('below floor', lambda: ck(a, cls=0))
    rejects('floor lie', lambda: ck(a, cls=0, mut=lambda x, w: setattr(w, 'fl', 0)))
    rejects('fl2 changed', lambda: ck(a, mut=lambda x, w: setattr(w, 'fl2', 2)))
    P.PHI = []
    ck(b)
    rejects('class above lottery', lambda: ck(b, cls=1))
    P.PHI = [1]
    L.block()
    rejects('class below lottery', lambda: ck(b, cls=0))
    P.PHI = None
    L.block()
    o = copy.copy(b)
    L.block([b.pay(b, 1, rb(), cls=0)])  # recorded in P(c)+1
    for _ in range(9):
        L.block()
    rejects('second slot off', lambda: ck(o, mut=lambda x, w: w.slots.__setitem__(1, None)))
    rejects('first slot twice', lambda: ck(o, mut=lambda x, w: w.slots.__setitem__(1, w.slots[0])))
    rejects(
        'table of other class',
        lambda: ck(o, mut=lambda x, w: w.slots.__setitem__(slice(0, 2), [w.slots[0], w.slots[3]])),
    )

    def m(x, w):
        w.fl = 1
        w.slots[:2] = [None, None]

    rejects('floor raised to skip', lambda: ck(o, mut=m))
    b.sync()
    ck(b)
    rejects('expired', lambda: ck(b, d=dict(expiry=L.h - 1)))
    rejects('expiry lie', lambda: ck(b, d=dict(expiry=L.h - 1), mut=lambda x, w: setattr(w, 'expiry', 999)))
    ev = Key(rb())

    def m(x, w):
        w.sig = ev.sign(b.msg(x, x.sighash))

    rejects('signature under another key', lambda: ck(b, mut=m))
    rejects('host names its own key', lambda: ck(b, mut=lambda x, w: (m(x, w), setattr(w, 'pk', ev.pk))))
    rejects('no signature', lambda: ck(b, mut=lambda x, w: setattr(w, 'sig', None)))
    rejects('signature on another message', lambda: ck(b, mut=lambda x, w: setattr(w, 'sig', b.dev.sign(Z))))
    rejects('burn cap lie', lambda: ck(b, mut=lambda x, w: setattr(w, 'bmax', 100)))
    rejects('fl above J', lambda: ck(b, d=dict(fl=3)))
    P.SUR = [0, 3, 7]
    L.block()
    rejects('burn skipped', lambda: ck(b, sc=[z[:4] + (0,) for z in sched(L.h)]))
    P.SUR = None


def two(L, a):
    b = W(L)
    fund(L, b)
    for _ in (0, 1):
        L.block([b.pay(a, 5, rb())])
        b.sync()


def permuted_claims():  # outsider permutes positions in rec by xor: is the altered statement true?
    L = Ledger()
    a = W(L)
    fund(L, a)
    two(L, a)
    cl = [c for c in a.claimable() if c[2] == 5]
    g = sg(a, a.draft([(rb(), rb(), 1)]))
    sh = sighash([g])
    x = a.prove(g, sh, 1, claims=cl)
    d = cl[0][3] ^ cl[1][3]
    y, w = a.witness(g, sh, 1, claims=cl, srt=1)
    assert y.scm == x.scm and y.rec == xor(x.rec, recpt(Z, 0, 0, 0, [d, d]))
    prove_seg(y, w)


def equal_successor():  # equal scm for proofs of one draft at different anchors
    L = Ledger()
    a = W(L)
    fund(L, a)
    g = sg(a, a.draft([(rb(), rb(), 1)]))
    x = a.prove(g, sighash([g]), 1)
    L.block()
    need(a.prove(g, sighash([g]), 1).scm == x.scm, 'scm differs')


def burn_cap():  # a draft signed for the next counter is mined after the floor is raised
    P.SUR = [0, 5, 40]
    L = Ledger()
    a = W(L)
    fund(L, a)
    r = sg(a, a.draft([(rb(), rb(), 1)], j=a.j + 1, bmax=5))
    L.block([a.pay(a, 1, rb(), d=dict(fl=2))])
    a.sync()
    try:
        mine(L, a, r)
        assert L.burned == 40
    finally:
        P.SUR = None


def lottery_burn():
    setup([4, 8], 3, 1, 2)
    P.SUR = [0, 5, 40]
    P.PHI = [1, 1]
    L = Ledger()
    a = W(L)
    fund(L, a)
    b = W(L)
    L.block([a.pay(b, 9, rb())])
    a.sync()
    assert L.burned == 0
    t = b.pay(b, 1, rb(), claims=b.claimable())
    assert t[0].cls == 2
    rejects('genesis dodges draw', lambda: b.pay(b, 1, rb(), claims=b.claimable()[:1], cls=0))
    L.block([t])
    for _ in range(25):
        L.block()
    b0 = L.burned
    L.block([a.pay(a, 1, rb())])
    assert L.burned > b0
    print('winner young pays 0, winner old pays', L.burned - b0, '; genesis draws from p_1')
    P.SUR = P.PHI = None


def encoding(name, check, f):
    "f must be refused by this check, and must mine a double spend without it; the schedule is that of Section 11"
    setup([4096, 65536, 1048576], 2048, 2048, 4096)
    P.LB = 5
    rejects(name, f)
    assert (name, check) in NEG
    with without(check):
        try:
            f()
        except AssertionError as e:
            assert str(e) == 'DOUBLE SPEND'
            print(name, 'rejected:', check, '| double spend without it')
        else:
            raise AssertionError('no double spend: ' + name)


def forgotten(alter=lambda L, t: ([t], ())):
    "a state spent in class 0, then blocks until validators forget the spend; returns a copy that still holds the state"
    L = Ledger()
    a = W(L)
    fund(L, a)
    o = copy.copy(a)
    L.block(*alter(L, a.pay(a, 5, rb())))
    while L.h < 3 * P.HJ[0] + P.G:
        L.block()
    return L, o


def leaf_cut_again():  # the bytes of the table leaf that holds the key, cut so that the key falls in a gap
    L, o = forgotten()

    def m(x, w):
        *r, _ = w.slots[0]
        T = L.tables[L.tab[r[0], r[1]]]
        j, k = divmod(T.col.index(tkey(lab(gkeys(w.mk, w.id, w.ctr)[1], r[0], r[1]), x.nf)), 3)
        lf = T.col[3 * j : 3 * j + 4]
        w.slots[0] = (*r, ([b''.join(lf[: k + 1]), b'', b''.join(lf[k + 1 :]), b''], j, 1, lpath(T.L, j)))

    L.block([o.pay(o, 1, rb(), mut=m)])


def wide_key():  # the owner signs a 64-byte nxt', and the new state opens under either half
    L = Ledger()
    a, b = W(L), W(L)
    fund(L, a)
    j, ks = a.j + 1, [rb(), rb()]
    n = [H('nxt', a.dev.pk, k) for k in ks]
    nxt = a.nxt
    a.nxt = lambda i: n[0] + n[1] if i == j else nxt(i)
    L.block([a.pay(b, 1, rb())])
    a.sync()
    c, d = copy.copy(a), copy.copy(a)
    c.croot, d.id = n[1] + a.croot, a.id + n[0]
    for w, k, x in zip((c, d), ks, n):
        w.mk, w.nxt = (lambda i, k=k: k), (lambda i, x=x: x)
    L.block([c.pay(b, 1, rb()), d.pay(b, 1, rb())])


def padded_label():  # under an aggregate, a zero byte after the label files the spend under another key
    def alter(L, t):
        sp, pa = L.pack([t], [agg1([t], L.anchors)])
        sp[0][0].label += b'\0'
        return sp, pa

    L, o = forgotten(alter)
    L.block([o.pay(o, 1, rb())])


def index_twice():  # one aggregate cited as segment 1 and as segment -1 leaves segment 0 with no proof
    L, o = forgotten()
    c = W(L)
    fund(L, c)
    t = c.pay(c, 1, rb())
    with without('age'):  # only to fill in which state the segment spends; its token is stripped
        y = o.pay(o, 1, rb(), cls=0)
    pi = agg1([t], L.anchors).pi
    L.block([[strip(y[0])], [strip(t[0])]], [(1, pi), (-1, pi)])


def schedule_read_twice():  # an entry that hashes as the true one but shows the horizon 0 when indexed
    P.SUR = [0, 1, 2, 3]
    L = Ledger()
    a = W(L, fl=1)
    o = copy.copy(a)
    L.block([a.pay(a, 0, rb(), vbal=-10)])
    while L.h < 4 * P.HJ[1] + 5:
        L.block()
    sc = sched(L.h)
    p, A, l, f, s = sc[1]

    def m(x, w):
        w.sched = [sc[0], {p: s, A: 0, l: 0, f: p, s: 0}, *sc[2:]]

    L.block([o.pay(o, 0, rb(), vbal=-10, cls=1, sc=[sc[0], (p, 0, l, f, s), *sc[2:]], mut=m)])


if __name__ == '__main__':
    both('equal successor', 'pad', equal_successor)
    both('permuted claims', 'srt', permuted_claims)
    both('burn cap', 'bmax', burn_cap)
    lottery_burn()
    both('free schedule', 'sched', free_schedule)
    both('floor above top class', 'flJ', floor_above_top)
    both('class below floor', 'floor', below_floor)
    both('pad reuse', 'pad', pad_reuse)
    both('transplant', 'id', transplant)
    both('key reuse', 'id', key_reuse)
    encoding('table leaf cut again', 'width', leaf_cut_again)
    encoding('wide key', 'width', wide_key)
    encoding('padded label', 'label length', padded_label)
    encoding('segment index twice', 'aggregate index', index_twice)
    encoding('schedule read twice', 'form', schedule_read_twice)
    basic()
    misc()
    for k, v in sorted(NEG.items()):
        print('  rejected', k, v)
    # fmt: off
    mutants([
        'floor', 'lottery', 'slot flag', 'slot class', 'slot period', 'expiry', 'sig', 'nxt', 'fl above J', 'anchor',
    ], misc)
    # fmt: on
