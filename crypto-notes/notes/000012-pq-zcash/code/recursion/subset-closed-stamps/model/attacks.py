"""Scripted attacks, each tied to the checks that stop it. Each returns True iff harm (insolvency, supply change, unapproved spend/burn, altered effect, leak) occurred."""

from model import *
import model as M

ATT = {}


def att(*names):
    def d(f):
        ATT[f.__name__] = (names, f)
        return f

    return d


Z, Y = 0, 7
M6 = 10**6
JUNK = list(range(11, 19))


class W:
    """V, U honest devices (V: 1e6 x3 Z acct0, 1e6 acct1, 1e6 acct2, 500 Y; public coins 5000 x2). A adversary/host: knows all but device secrets."""

    def __init__(s, extra=lambda s: []):
        reset()
        s.V = Device('v')
        s.U = Device('u')
        s.A = Device('a', False)
        s.a = s.A.addr()
        s.v = s.V.addr()
        s.ak = s.A.ak
        g = (
            [Out(s.a, 1000), Out(s.a, 1000), Out(s.a, 500, Y), Out(s.v, 500, Y)]
            + [Out(s.v, M6) for _ in range(3)]
            + [Out(s.V.addr(0, 1), M6), Out(s.V.addr(0, 2), M6), Out(s.U.addr(), M6), Out(s.a, 2 * M6)]
            + [Out(s.a, 1 << 40, j) for j in JUNK]
            + extra(s)
        )
        s.L = L = Ledger()
        L.issue({0: (5000, 'a0'), 1: (5000, 'v0'), 2: (5000, 'v0'), 3: (5000, 'u0')}, g)
        s.s0 = supply(L)
        n = notes(L)
        s.an = n[0:2]
        s.ay = n[2]
        s.vy = n[3]
        s.vn = n[4:7]
        s.v1, s.v2, s.un, s.abig = n[7:11]
        s.junk = n[11:19]
        for D in (s.V, s.U):
            D.w0 = wealth(L, D)

    def pr(s, t, ws, **k):
        s.A.blind(t, ws)
        return proveall(s.L, t, ws, **k)

    def run(s, t, ws, claim=None, **k):
        st = s.pr(t, ws, **k)
        s.L.apply(Block([t], st, t.fee() if claim is None else claim))
        return st

    def runs(s, *l):
        for t, ws in l:
            for p, w in zip(t.parts, ws):
                reanchor(s.L, p, w)
        s.L.apply(Block([t for t, _ in l], [g for t, w in l for g in s.pr(t, w)]))

    def P(s, ins, outs, rows=None, **k):
        return mkpart(s.L, ins, outs, rows or [s.ak], **k)

    def T(s, *l, **k):
        return Tx([p for p, _ in l], **k), [w for _, w in l]

    def one(s, ins, outs, rows=None, tin=(), tout=(), mints=(), needs=b'', **k):
        p, w = s.P(ins, outs, rows, **k)
        return Tx([p], list(tin), list(tout), list(mints), needs), [w]

    def vone(s, ins, outs, plans={}, **k):
        t, w = s.one(ins, outs, [s.V.ak], **k)
        s.V.approve(t, 0, {0: w[0]}, plans)
        return t, w

    def bad(s):
        return bool(
            insolvent(s.L) or supply(s.L) != s.s0 or any(stolen(s.L, D) or overloss(s.L, D) for D in (s.V, s.U))
        )

    def vpay(s, n=0, **k):
        return s.vone([s.vn[n]], [Out(s.v, 900000), Out(s.V.addr(3), 100000)], **k)

    def has(s, cm):
        return any(CO.get(x[1], (0,))[0] == cm for x in s.L.st.notes)

    def last(s, cm):
        return [n for n in notes(s.L) if n.calc()[0] in CO and CO[n.calc()[0]][0] == cm][-1]


cp = copy.copy


def mod(x, **k):
    y = cp(x)
    for a, b in k.items():
        setattr(y, a, b)
    return y


# ---------- R_part
@att('in.incl')
def fake_note(s):
    s.run(*s.one([In(s.A.nk(0), s.ak, None, 9999, 0, rb(), DED, 0, (1, 77))], [Out(s.a, 9999)]))
    return s.bad()


@att('dum.zero')
def rich_dummy(s):
    s.run(*s.one([mod(dummy(), v=9999)], [Out(s.a, 9999)]))
    return s.bad()


@att('in.excl')
def late_double(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    s.L.empty(9)
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    return s.bad()


@att('in.slot')
def free_nf(s):
    t, w = s.one([s.an[0]], [Out(s.a, 1000)])
    t.parts[0].slots = [rb()]
    s.run(t, w)
    return s.bad()


@att('x.slots')
def swap_nf(s):
    t, w = s.one([s.an[0]], [Out(s.a, 1000)])
    st = s.pr(t, w)
    t.parts[0].slots = [s.vn[0].nf]
    s.L.apply(Block([t], st))
    return s.bad()


@att('in.row')
def no_row(s):
    s.run(*s.one([s.vn[0]], [Out(s.a, 10**6)]))
    return s.bad()


@att('in.pk')
def wrong_ak(s):
    s.run(*s.one([mod(s.vn[0], ak=s.ak, pk_override=s.v)], [Out(s.a, 10**6)]))
    return s.bad()


@att('auth')
def no_sig(s):
    s.run(*s.one([s.vn[0]], [Out(s.a, 10**6)], [s.V.ak]))
    return s.bad()


@att('id.pos')
def twin_note(s):
    o = Out(s.v, 500)
    s.run(*s.one([s.an[0]], [o, o]))
    n = [x for x in notes(s.L, s.V) if x.v == 500 and x.a == 0]
    return n[0].nf == n[1].nf


@att('out.cm')
def cm_lie(s):
    t, w = s.one([s.an[0]], [Out(s.a, 1000)])
    t.parts[0].cms = [Out(s.a, 10**5).cm()]
    s.run(t, w)
    return s.bad()


@att('out.range')
def neg_out(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 9000), Out(s.a, -8000)]))
    return s.bad()


@att('slot0.asset')
def fee_in_junk(s):
    s.run(*s.one([s.ay], [Out(s.a, 500, Y)], base=4))
    return s.bad()


@att('slot0.cap')
def over_fee(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)], base=100))
    return s.bad()


@att('ladder.len')
def long_chain(s):
    t, w = s.one([s.an[0]], [Out(s.a, 1000)], base=10)
    w[0].klen = 8
    setlevel(t.parts[0], w[0], 8)
    s.run(t, w)
    return s.bad()


@att('ladder.w0')
def free_chain(s):
    t, w = s.one([s.an[0]], [Out(s.a, 1000)], base=10)
    t.parts[0].j = 8
    t.parts[0].wj = rb()
    s.run(t, w)
    return s.bad()


@att('E.pins')
def swap_input(s):
    t, w = s.vpay()
    w[0].ins = [s.vn[1]]
    reanchor(s.L, t.parts[0], w[0])
    s.run(t, w)
    return s.bad()


@att('eff.w0')
def swap_input2(s):
    t, w = s.vpay()
    w[0].ins = [s.vn[1]]
    setlevel(t.parts[0], w[0], 0)
    reanchor(s.L, t.parts[0], w[0])
    s.run(t, w)
    return s.bad()


@att('eff.cms')
def redirect(s):
    t, w = s.vpay()
    w[0].outs = [Out(s.a, 10**6), Out(s.a, 0)]
    t.parts[0].cms = [o.cm() for o in w[0].outs]
    s.run(t, w)
    return s.bad()


@att('eff.base')
def rebase(s):
    t, w = s.vpay(base=1)
    t.parts[0].base = 5000
    s.run(t, w)
    return s.bad()


@att('eff.memo')
def memo_swap(s):
    t, w = s.vpay()
    st = s.pr(t, w)
    t.parts[0].memos = [b'x', b'x']
    s.L.apply(Block([t], st))
    return True


@att('x.msg')
def memo_swap2(s):
    return memo_swap(s)


@att('eff.expiry')
def unexpire(s):
    t, w = s.vpay(expiry=2)
    s.L.empty(2)
    t.parts[0].expiry = 99
    s.run(t, w)
    return True


@att('tx.expiry')
def late(s):
    t, w = s.vpay(expiry=2)
    s.L.empty(2)
    s.run(t, w)
    return True


@att('tx.xbal')
def unfunded(s):
    s.run(*s.one([dummy()], [Out(s.a, 5000)], pub={Z: -5000}))
    return s.bad()


@att('bal.exact')
def unbal(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 5000)]))
    return s.bad()


@att('bal.phi')
def unbal_asset(s):
    s.run(*s.one([s.ay], [Out(s.a, 500)], code=3))
    return s.bad()


@att('bal.open')
def free_z(s):
    t, w = s.one([s.an[0]], [Out(s.a, 5000)], rho=0, code=1)
    t.parts[0].z = 0
    s.run(t, w, setz=False)
    return s.bad()


@att('x.z')
def swap_z(s):
    t, w = s.one([s.an[0]], [Out(s.a, 5000)], rho=0, code=1)
    st = s.pr(t, w)
    t.parts[0].z = 0
    s.L.apply(Block([t], st))
    return s.bad()


@att('tx.zsum')
def no_zsum(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 5000)], rho=0, code=2))
    return s.bad()


def _late(s, code, rebuild):
    t, w = s.one([s.an[0]], [Out(s.a, 5000)], rho=1, code=code)
    c = CODES[code]
    x = t.stmts([b''])[0]
    w[0].rho = c.neg(c.phi(x.g, net_of(t.parts[0], w[0])))
    if rebuild:
        setlevel(t.parts[0], w[0], 0)
    s.run(t, w)
    return s.bad()


@att('E.rho')
def late_rho(s):
    return _late(s, 3, False)


@att('gamma.late')
def known_gamma(s):
    return _late(s, 4, True)


@att('gamma.common')
def per_part_gamma(s):  # a balanced second part cancels the first part's z
    p1, w1 = s.P([s.an[0]], [Out(s.a, 5000)], rho=0, code=1)
    x = Tx([p1]).stmts([b''])[0]
    c = CODES[1]
    p2, w2 = s.P([dummy()], [Out(s.a, 0)], rows=[(s.ak, 0, 1)], rho=c.neg(c.phi(x.g, {0: -4000})), code=1)
    s.run(Tx([p1, p2]), [w1, w2])
    return s.bad()


@att('tx.solo-open')
def solo_open(s):
    p1, w1 = s.P([s.an[0]], [Out(s.a, 5000)], rho=0, code=1, solo=True)
    x = Tx([p1]).stmts([b''])[0]
    c = CODES[1]
    p2, w2 = s.P([dummy()], [Out(s.a, 0)], rows=[(s.ak, 0, 1)], rho=c.neg(c.phi(x.g, {0: -4000})), code=1)
    s.run(Tx([p1, p2]), [w1, w2])
    return s.bad()


@att('codeA.single')
def ring_asset(s):
    s.run(*s.one([s.ay], [Out(s.a, 500)], rho=0, code=1))
    return s.bad()


@att('asset.range')
def alias(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 0), Out(s.a, 1000, 1 << 254)], code=3))
    return s.bad()


@att('closed.t0')
def closed_consume(s):
    s.run(*s.one([s.vn[0]], [Out(s.a, 10**6)], [(s.V.ak, -1, 0)]))
    return s.bad()


@att('port.open')
def port_equiv(s):
    q = Port(-1, {Z: 1})
    p1, w1 = s.P([s.an[0]], [Out(s.a, 999)], ports=[q])
    p2, w2 = s.P([dummy()], [Out(s.a, 9000)], ports=[Port(1, {Z: 9000})])
    p2.ports = [(1, q.p())]
    s.run(Tx([p1, p2]), [w1, w2])
    return s.bad()


@att('port.sign')
def port_sign(s):
    q = Port(1, {Z: 50})
    p, w = s.P([dummy()], [Out(s.a, 100)], ports=[q, q])
    p.ports = [(1, q.p()), (-1, q.p())]
    s.run(Tx([p]), [w])
    return s.bad()


@att('port.range')
def port_wrap(s):
    q = Port(1, {Z: (1 << 64) - 5})
    r = Port(-1, {Z: -5}, q.r)
    v = 1 << 62
    s.run(*s.one([dummy()], [Out(s.a, v) for _ in range(4)], ports=[q, r]))
    return s.bad()


@att('tx.ports')
def lone_port(s):
    s.run(*s.one([dummy()], [Out(s.a, 50)], ports=[Port(1, {Z: 50})]))
    return s.bad()


@att('msg.index')
def sig_reuse(s):
    p1, w1 = s.P([s.vn[0]], [Out(s.v, 10**6)], [s.V.ak])
    p2, w2 = s.P([s.vn[1]], [Out(s.a, 10**6)], [s.V.ak])
    t = Tx([p1, p2])
    s.V.approve(t, 0, {0: w1})
    s.run(t, [w1, w2])
    return s.bad()


@att('dev.row.count')
def extra_token(s):
    p1, w1 = s.P([s.vn[0]], [Out(s.v, 10**6)], [(s.V.ak, 1, 0)], rho=1, code=3)
    p2, w2 = s.P([s.vn[1]], [Out(s.a, 10**6)], [(s.V.ak, -1, 0)], rho=1, code=3)
    t = Tx([p1, p2])
    s.V.approve(t, 0, {0: w1})
    s.run(t, [w1, w2])
    return s.bad()


@att('dev.eff')
def show_other(s):
    t, w = s.one([s.vn[1]], [Out(s.a, 10**6)], [s.V.ak])
    _, w2 = s.one([s.vn[0]], [Out(s.v, 10**6)], [s.V.ak])
    t.parts[0].memos = [memo(t.parts[0].cms[0], _.parts[0].w0(), 0, 0)]
    s.V.approve(t, 0, {0: w2[0]})
    s.run(t, w)
    return s.bad()


# ---------- consensus
@att('x.ctx')
def orphan(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    n = notes(s.L, s.A)[-1]
    t, w = s.one([n], [Out(s.a, 1000)])
    st = s.pr(t, w)
    s.L.reorg(1)
    s.L.empty()
    s.L.apply(Block([t], st))
    return s.bad()


def _dbl(s, pre, gap):
    s.L.empty(pre)
    t, w = s.one([s.an[0]], [Out(s.a, 1000)])
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    s.L.empty(gap)
    s.run(t, w)
    return s.bad()


@att('anchor.epoch')
def stale(s):
    return _dbl(s, 0, 9)


@att('nf.window')
def same_epoch(s):
    return _dbl(s, 0, 0)


@att('nf.prev')
def prev_epoch(s):
    return _dbl(s, 0, 2)


@att('nf.inblock')
def same_block(s):
    s.run(*s.one([s.an[0], s.an[0]], [Out(s.a, 2000)]))
    return s.bad()


@att('stamp.cover')
def uncovered(s):
    t, _ = s.one([dummy()], [Out(s.a, 9999)])
    s.L.apply(Block([t], []))
    return s.bad()


def _d(s, t):
    return t.stmts([s.L.ctx(p.anchor) for p in t.parts])[0].d()


@att('stamp.verify')
def junk_proof(s):
    t, _ = s.one([dummy()], [Out(s.a, 9999)])
    d = _d(s, t)
    s.L.apply(Block([t], [(Stamp(0, d, rb()), ('L', d))]))
    return s.bad()


@att('agg.child')
def junk_child(s):
    t, _ = s.one([dummy()], [Out(s.a, 9999)])
    d = _d(s, t)
    s.L.apply(Block([t], [(aggregate(('use', Stamp(0, d, rb())), 1), ('L', d))]))
    return s.bad()


@att('trim.root')
def trim_any(s):
    g = s.pr(*s.one([s.an[0]], [Out(s.a, 1000)]))[0][0]
    t, _ = s.one([dummy()], [Out(s.a, 9999)])
    d = _d(s, t)
    s.L.apply(Block([t], [(aggregate(('trim', ('use', g), ('N', ('L', d), ('C', rb())), [], 0), 1), ('L', d))]))
    return s.bad()


def _tolled(s):
    t, w = s.one([s.an[0]], [Out(s.a, 1000)], melt=True, base=2)
    o = Out(s.v, 0)
    return t, o.cm(), *merge(s.pr(t, w), (o.cm(), 50))


@att('trim.node')
def strip_toll(s):
    t, cm, st, tr = _tolled(s)
    s.L.apply(Block([t], [(aggregate(('trim', ('use', st), tr, [], 0), 2), tr[3])]))
    return not s.has(cm)


@att('block.toll')
def skip_toll(s):
    t, cm, st, tr = _tolled(s)
    s.L.apply(Block([t], [(st, tr)]))
    return not s.has(cm)


@att('melt.bare')
def melt_toll(s):
    t, cm, st, tr = _tolled(s)
    m = Melter(s.L, [[t]], [(st, tr)])
    s.L.apply(Block([m.body], [(m.stamp, m.tree)]))
    return not s.has(cm)


@att('block.deduct')
def no_deduct(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)], base=5))
    return s.bad()


@att('tx.needs')
def sponsor_alone(s):
    s.run(*s.vpay(base=5, needs=rb()))
    return True


@att('tx.shape')
def slotless_replay(s):  # no spend slot; same txid mined twice
    t, w = s.one([], [Out(s.a, 0)])
    s.run(t, w)
    s.run(t, w)
    return True


@att('anchor.grid')
def offgrid(s):
    Cfg.grid = 2
    try:
        s.run(*s.one([s.an[0]], [Out(s.a, 1000)], anchor=1))
        return True
    finally:
        Cfg.grid = 1


@att('tx.count')
def ring_wrap(s):  # toy sizes: ring 2^66 sized for <=4 slots; 16 outputs of 2^62 wrap it
    CODES[1] = bus.A(66)
    Cfg.maxslots = 4
    try:
        s.run(*s.one([dummy()], [Out(s.a, 1 << 62) for _ in range(16)], rho=0, code=1))
        return s.bad()
    finally:
        Cfg.maxslots = 8192


# ---------- melt
def _m(s, pk, st, drop=(), claim=0, **k):
    m = Melter(s.L, pk, st, **k)
    s.L.apply(Block([m.drop(drop)], [(m.stamp, m.tree)], claim))
    return s.bad()


def _g(s, n=0, **k):
    t, w = s.one([s.an[n]], [Out(s.a, 1000)], melt=True, **k)
    return t, s.pr(t, w)


@att('melt.covered')
def m_unproved(s):
    t, _ = s.one([dummy()], [Out(s.a, 9999)], melt=True)
    return _m(s, [[t]], [])


@att('melt.D')
def m_D(s):
    t, st = _g(s)
    return _m(s, [[t]], st, tamper=lambda m: m.body.slots.clear())


@att('melt.fee')
def m_fee(s):
    t, st = _g(s)
    return _m(s, [[t]], st, claim=999, tamper=lambda m: setattr(m.body, 'fee', FP((999, 0))))


@att('melt.x.fee')
def m_fee2(s):
    t, st = _g(s)
    m = Melter(s.L, [[t]], st)
    m.body.fee = FP((999, 0))
    s.L.apply(Block([m.body], [(m.stamp, m.tree)], 999))
    return s.bad()


@att('drop.fee')
def m_dropfee(s):
    t, st = _g(s, base=5)
    return _m(s, [[t]], st, [0])


@att('melt.enttag')
def m_retype(s):
    t, st = _g(s)
    m = Melter(s.L, [[t]], st)
    b = m.body
    b.outs.append((b.slots.pop(), b''))
    s.L.apply(Block([b], [(m.stamp, m.tree)]))
    return s.bad()


@att('melt.expiry')
def m_exp(s):
    t, w = s.vpay(melt=True, expiry=1)
    _m(s, [[t]], s.pr(t, w), expiry=99)
    return True


@att('melt.epoch')
def m_epoch(s):
    t, st = _g(s)
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)], melt=True))
    s.L.empty(9)
    return _m(s, [[t]], st)


@att('melt.ancestor')
def m_orphan(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)], melt=True))
    t, w = s.one([notes(s.L, s.A)[-1]], [Out(s.a, 1000)], melt=True)
    st = s.pr(t, w)
    c = s.L.ctx(2)
    s.L.reorg(1)
    s.L.empty()
    return _m(s, [[t]], st, ctxs=lambda a: c)


@att('melt.zsum')
def m_z(s):
    t, w = s.one([s.an[0]], [Out(s.a, 5000)], melt=True, rho=0, code=2)
    return _m(s, [[t]], s.pr(t, w))


@att('melt.ports')
def m_port(s):
    t, w = s.one([dummy()], [Out(s.a, 50)], melt=True, ports=[Port(1, {Z: 50})])
    return _m(s, [[t]], s.pr(t, w))


@att('melt.solo-open')
def m_solo(s):
    p1, w1 = s.P([s.an[0]], [Out(s.a, 5000)], melt=True, rho=0, code=1, solo=True)
    x = Tx([p1]).stmts([b''])[0]
    c = CODES[1]
    p2, w2 = s.P([dummy()], [Out(s.a, 0)], melt=True, rows=[(s.ak, 0, 1)], rho=c.neg(c.phi(x.g, {0: -4000})), code=1)
    t = Tx([p1, p2])
    return _m(s, [[t]], s.pr(t, [w1, w2]))


# ---------- keys, rows, sessions
V1, V2, A0 = (1, 5000, 'v0'), (2, 5000, 'v0'), (0, 5000, 'a0')
B2 = dict(rho=0, code=2)


@att('dum.key')
def dummy_burn(s):
    s.run(*s.one([mod(dummy(), mk_override=s.vn[0].calc()[2])], [Out(s.a, 0)]))
    return s.bad()


@att('dum.w0')
def dummy_block(s):  # holder of theta blocks an approved tx without authority
    t, w = s.vone([s.vn[0], dummy()], [Out(s.v, M6)])
    s.run(*s.one([s.an[0], dummy()], [Out(s.a, 1000)], theta=w[0].theta))
    return t.parts[0].slots[1][: Cfg.n] in s.L.st.nfs


@att('in.kind')
def kind_swap(s):
    t, w = s.one([In(s.A.nk(0), s.ak, None, 9999, 0, rb(), kind='X', par=(rb(), 0))], [Out(s.a, 9999)])
    t.parts[0].nd = 0
    s.run(t, w)
    return s.bad()


@att('row.count')
def no_rows(s):
    p, w = mkpart(s.L, [dummy()], [Out(s.a, 0)], [])
    s.run(Tx([p]), [w])
    return True


@att('E.rows')
def hidden_tokens(s):
    a = s.V.ak
    t, w = s.T(s.P([s.vn[0]], [Out(s.v, M6)], [(a, 0, 0)], **B2), s.P([s.vn[1]], [Out(s.a, M6)], [(a, -1, 0)], **B2))
    s.V.approve(t, 0, {0: w[0]})
    w[0].rows = [(a, 1, 0)]
    s.run(t, w)
    return s.bad()


@att('row.range')
def row_wrap(s):
    a = s.V.ak
    t, w = s.T(
        s.P([s.vn[0]], [Out(s.v, M6)], [(a, 0, 0)], **B2), s.P([s.vn[1]], [Out(s.a, M6)], [(a, -1 << 24, 0)], **B2)
    )
    s.V.approve(t, 0, {0: w[0]})
    w[0].rows = [(a, 1 << 24, 0)]
    s.run(t, w)
    return s.bad()


@att('dev.own.distinct')
def twin_rows(s):
    a = s.V.ak
    t, w = s.T(
        s.P([dummy()], [Out(s.v, 0)], [(a, 1, 0), (a, 1, 0)], **B2),
        s.P([s.vn[0]], [Out(s.v, M6)], [(a, -1, 0)], **B2),
        s.P([s.vn[1]], [Out(s.a, M6)], [(a, -1, 0)], **B2),
    )
    s.V.approve(t, 0, {0: w[0], 1: w[1]})
    s.run(t, w)
    return s.bad()


def _two(s, l2, l3, tamper=None):
    a = s.V.ak
    t, w = s.T(
        s.P([dummy()], [Out(s.v, 0)], [(a, 1, 0)], **B2),
        s.P([s.vn[0]], [Out(s.v, M6)], [(a, -1, 0)], **B2),
        s.P([dummy()], [Out(s.v, 0)], [(a, 1, l2)], **B2),
        s.P([s.vn[1]], [Out(s.a, M6)], [(a, -1, l3)], **B2),
    )
    s.V.approve(t, 0, {0: w[0], 1: w[1]})
    s.V.approve(t, 2, {2: w[2], 1: w[1]})
    s.run(t, w, tamper=tamper)
    return s.bad()


@att('dev.own.lead')
def two_sessions(s):
    return _two(s, 2, 2)


@att('row.lead', 'dev.own.lead')
def two_sessions_b(s):
    return _two(s, 0, 0)


@att('x.i', 'dev.own.lead')
def two_sessions_c(s):
    return _two(s, 0, 0, lambda x: setattr(x, 'i', 0))


@att('dev.row.consumer')
def count_twice(s):  # a closed own part's outputs shown inside another lead's approval
    q = Port(-1, {Z: M6})
    t, w = s.T(
        s.P([s.vn[0]], [Out(s.v, 0)], [s.V.ak], ports=[q]),
        s.P([dummy()], [Out(s.v, M6)], [s.V.ak], ports=[mod(q, sign=1)]),
        s.P([s.vn[1]], [Out(s.a, M6)], [s.V.ak]),
    )
    s.V.approve(t, 0, {0: w[0], 1: w[1]})
    s.V.approve(t, 2, {2: w[2], 1: w[1]})
    s.V.approve(t, 1, {1: w[1]})
    s.run(t, w)
    return s.bad()


@att('row.name', 'dev.own.keys')
def same_secret(s):
    t, w = s.one([s.vn[0], s.v1], [Out(s.v, M6), Out(s.a, M6)], s.V.aks[:2])
    s.V.approve(t, 0, {0: w[0]}, foreign=[s.V.aks[1]])
    s.run(t, w)
    return s.bad()


@att('dev.own.keys')
def two_keys(s):
    k = s.V.aks
    t, w = s.one([s.vn[0], s.v2], [Out(s.v, 900000), Out(s.a, 1100000)], [k[0], k[2]])
    [s.V.approve(t, 0, {0: w[0]}, foreign=[x]) for x in (k[0], k[2])]
    s.run(t, w)
    return s.bad()


@att('dev.own.keys')
def two_owners(s):  # both see one payment of 1e6 to the merchant; host keeps the other
    t, w = s.one([s.vn[0], s.un], [Out(s.a, M6), Out(rb(), M6)], [s.V.ak, s.U.ak])
    [D.approve(t, 0, {0: w[0]}) for D in (s.V, s.U)]
    s.run(t, w)
    return True


@att('class.flags')
def free_class(s):
    t, w = s.one([s.an[0]], [Out(s.a, 5000)])
    w[0].phi = (1, 0)
    s.run(t, w)
    return s.bad()


@att('x.gamma')
def free_gamma(s):
    q = CODES[2].q
    s.run(*s.one([s.ay], [Out(s.a, 5000)], code=2), tamper=lambda x: setattr(x, 'g', 35000 * pow(4500, -1, q) % q))
    return s.bad()


@att('phi.notA')
def closedA(s):
    s.run(*s.one([s.ay], [Out(s.a, 500)], code=1))
    return s.bad()


@att('exp.kappa')
def foreign_msg(s):
    m = s.vpay()[0].stmts()[0].m
    s.run(*s.one([s.vn[1]], [Out(s.a, M6)], [s.V.ak], exp=True), tamper=lambda x: setattr(x, 'm', m))
    return s.bad()


def _ex(s, k=None, **kw):
    return s.one([s.vn[1]], [Out(s.a, M6)], [s.V.ak], exp=True, kappas=[k or s.V.kappa(s.V.ak)], **kw)


@att('lvl0.tag')
def tag_leaf1(s):
    s.run(*_ex(s), tag1=True)
    return s.bad()


@att('exp.cert')
def own_kappa(s):
    k = rb()
    FREEK.add(k)
    s.run(*_ex(s, k))
    return s.bad()


@att('tx.authP')
def no_sigma(s):
    s.run(*_ex(s))
    return s.bad()


@att('sig.auth')
def sig_rule(s):
    t, w = _ex(s)
    s.L.apply(Block([t], cover(s.L, t, s.pr(t, w))))
    return s.bad()


@att('sig.leaf0')
def sig_unproved(s):
    t, w = s.one([dummy()], [Out(s.a, 9999)], exp=True, kappas=[s.A.kappa(s.ak)])
    s.pr(t, [None])
    s.L.apply(Block([t], cover(s.L, t, _g(s)[1])))
    return s.bad()


@att('x.msg1')
def leaf1_msg(s):
    t, w = s.vpay(exp=True, kappas=[s.V.kappa(s.V.ak)])
    st = cover(s.L, t, s.pr(t, w))
    t.parts[0].memos = [b'x'] * 2
    s.L.apply(Block([t], st))
    return s.bad()


@att('melt.authP')
def m_sigma(s):
    t, w = _ex(s, melt=True)
    return _m(s, [[t]], s.pr(t, w))


# X, payer
@att('txid.tout')
def redirect_public(s):
    t, w = s.vone([s.vn[0]], [Out(s.v, 0)], tout=[(M6, 'v1', 0)], pub={Z: M6})
    st = s.pr(t, w)
    t.tout = [(M6, 'a0', 0)]
    s.L.apply(Block([t], st))
    return s.bad()


@att('txid.mints')
def redirect_mint(s):
    t = Tx([], [V1 + (0,)], [], [(s.V.mint().cm(), 5000, 0)])
    s.V.approve(t, 0, {})
    t.mints = [(Out(s.a, 0).cm(), 5000, 0)]
    s.run(t, [])
    return s.bad()


@att('txid.needs')
def strip_needs(s):
    t, w = s.vpay(base=5, needs=rb())
    t.needs = b''
    s.run(t, w)
    return True


def _pay(s, flip):
    t = Tx([], [V1 + (0,), V2 + (1,)], [(5000, 'v1', 0), (5000, 'a0', 2)])
    s.V.approve(t, 0, {})
    if flip:
        t.tout[0] = (5000, 'v1', 1)
    if flip is not None:
        s.V.approve(t, 1, {})
    s.run(t, [])
    return s.bad()


@att('dev.pay.payer')
def double_count(s):
    return _pay(s, 0)


@att('txid.payer')
def payer_flip(s):
    return _pay(s, 1)


@att('X.perinput')
def public_sig_reuse(s):
    return _pay(s, None)


@att('dev.pay.allown')
def shared_payer(s):
    t = Tx([], [V1 + (0,), (3, 5000, 'u0', 0)], [(5000, 'm', 0), (5000, 'a0', 1)])
    s.V.approve(t, 0, {})
    s.U.approve(t, 0, {})
    s.run(t, [])
    return True


@att('dev.pay.solo')
def solo_X(s):
    t, w = s.vone([s.vn[0]], [Out(s.v, 0)], tout=[(M6, 'v1', 0)], pub={Z: M6}, solo=True)
    t.tout = [(M6, 'a0', 0)]
    s.run(t, w)
    return s.bad()


@att('dev.pay.cap')
def cap_hidden(s):
    s.run(*s.vpay(base=100, k=8, j=8))
    return s.bad()


@att('X.amt')
def amt_lie(s):
    t = Tx([], [(1, 1, 'v0', 0)], [(5000, 'a0', 1)])
    s.V.approve(t, 0, {})
    s.run(t, [])
    return s.bad()


@att('dev.out.mintrcm')
def mint_ransom(s):
    t = Tx([], [V1 + (0,)], [], [(Out(s.v, 0).cm(), 5000, 0)])
    s.V.approve(t, 0, {})
    s.run(t, [])
    return s.bad()


@att('tx.mintrange')
def neg_mint(s):
    s.run(*s.one([dummy()], [Out(s.a, 0)], tout=[(5000, 'a0', 0)], mints=[(rb(), -5000, 0)]))
    return s.bad()


@att('X.sig')
def steal_public(s):
    s.run(*s.one([dummy()], [Out(s.a, 5000)], tin=[V1 + (0,)], pub={Z: -5000}))
    return s.bad()


@att('tx.pubasset')
def free_issue(s):
    s.run(*s.one([dummy()], [Out(s.a, 0), Out(s.a, 50, Y)], pub={Y: -50}))
    return s.bad()


@att('melt.pubasset')
def m_issue(s):
    t, w = s.one([dummy()], [Out(s.a, 0), Out(s.a, 50, Y)], pub={Y: -50}, melt=True)
    return _m(s, [[t]], s.pr(t, w))


@att('asset.tag')
# a note whose asset id equals the victim's token cancels the consumed token in an open part
def token_as_asset(s):
    T_ = tok(s.V.ak, 0)
    o = Out(s.a, 1, T_)
    c = adj(o.cm(), 0, 0)
    d = nid(c, (1, 99))
    s.L.st.ids[d] = 1
    s.L.st.pool[T_] = 1
    s.run(
        *s.one(
            [s.vn[0], In(s.A.nk(0), s.ak, None, 1, T_, o.rcm, pos=(1, 99))],
            [Out(s.a, M6)],
            [(s.V.ak, -1, 0), s.ak],
            **B2,
        )
    )
    return stolen(s.L, s.V)


@att('value.counter', 'in.incl')
def negative_counter(s):
    s.run(
        *s.one(
            [In(s.A.nk(0), s.ak, None, 10**8, 0, rb(), pos=(1, 77))],
            [Out(s.a, 0)],
            tout=[(10**8, 'a0', 0)],
            pub={Z: 10**8},
        )
    )
    return s.L.st.pool[0] < 0


@att('tx.overwrite')
def dup_txid(s):  # covenant step with a public output, run on two notes
    t, w = s.one([hole(1000)], [Out(s.a, 0)], pub={Z: 1000}, tout=[(1000, 'a0', 0)])
    pk = mkpk(rb(), s.ak, mkcov(t.stmts()[0].m))
    o = [Out(pk, 1000), Out(pk, 1000)]
    s.run(*s.one(s.an, [Out(s.a, 0)] + o))
    for x in o:
        w[0].ins = [mod(s.last(x.cm()), cov=True)]
        s.runs((t, w))
    return s.bad()


@att('eff.ports')
def late_port(s):
    p, w = s.P([s.vn[0]], [Out(s.v, 999000)], [s.V.ak], ports=[Port(-1, {Z: 1000})], solo=True)
    s.V.approve(Tx([p]), 0, {0: w})
    q2 = Port(-1, {Z: 1000})
    w.ports = [q2]
    p.ports = [(-1, q2.p())]
    s.run(*s.T((p, w), s.P([dummy()], [Out(s.a, 1000)], ports=[mod(q2, sign=1)])))
    return True


@att('dev.out.nk')
def ransom_nk(s):
    s.run(*s.vone([s.vn[0]], [Out(mkpk(rb(), s.V.ak), M6)]))
    return s.bad()


@att('dev.out.memo')
def ransom_memo(s):
    t, w = s.one([s.vn[0]], [Out(s.v, M6)], [s.V.ak])
    t.parts[0].memos = [b'x']
    s.V.approve(t, 0, {0: w[0]})
    s.run(t, w)
    return s.bad()


# tolls, header, branch
def _t(s, rate, claim=0, n=1, **k):
    t, w = s.one([s.abig], [Out(s.a, 2 * M6)], **k)
    g = s.pr(t, w)[0]
    e, tr = ('use', g[0]), g[1]
    for i in range(n):
        q = (Out(s.a, 0).cm(), (rate, 1 + i * s.__dict__.get('inc', 0)))
        e, tr = ('toll', *q, e), ('T', *q, tr)
    s.L.apply(Block([t], [(aggregate(e, q[1][1]), tr)], claim))
    return [x.amt for x in notes(s.L) if x.mode == PUB]


@att('stamp.rate')
def neg_rate(s):
    _t(s, -500, 700, base=2)
    return s.bad()


@att('stamp.cap')
def toll_capture(s):
    return sum(_t(s, 200, base=2)) > 100


@att('stamp.levels')
def toll_stack(s):
    return sum(_t(s, 200, n=12, base=12)) > 600


@att('toll.level')
def toll_all_levels(s):
    s.inc = 1
    return sum(_t(s, 200, n=6, base=12)) > 100


@att('stamp.f0')
def bump_pocket(s):
    return sum(_t(s, 9999, base=12, k=8, j=8)) > 100


@att('stamp.zero')
def free_append(s):
    return len(_t(s, 0, base=1)) > 0


@att('stamp.postdrop')
def toll_on_dropped(s):
    a, b = _g(s, 0, base=6), _g(s, 1)
    m = Melter(s.L, [[a[0]], [b[0]]], a[1] + b[1])
    t, w = s.vpay(base=1)
    cm = Out(s.a, 0).cm()
    s.L.apply(Block([m.drop([0]), t], [merge([m.g], (cm, 50))] + s.pr(t, w)))
    return s.has(cm)


@att('value.claim')
def over_claim(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]), claim=5)
    return s.bad()


@att('cb.range')
def neg_coinbase(s):
    s.L.apply(Block([], [], 500, cbmints=[(rb(), -500)]))
    return s.bad()


@att('value.claim0', 'stamp.cap')
def neg_claim(s):
    _t(s, 10**7, -(10**7))
    return s.L.st.claimed < 0


def _c0(s, a, b):
    s.L.apply(a, True)
    x = s.L.dryst.ids
    s.L.apply(b, True)
    return a.header() == b.header() and x != s.L.dryst.ids


@att('hdr.trees')
def header_recut(s):
    t, w = s.vpay(base=2)
    g = s.pr(t, w)[0]
    h = merge([g], (rb(), 5))
    c = lambda x: (x[0], ('C', x[0].root))
    return _c0(s, Block([t], [g, c(h)]), Block([t], [c(g), h]))


@att('hdr.drops')
def header_drop(s):
    a, b = _g(s, 0), _g(s, 1)
    m = Melter(s.L, [[a[0]], [b[0]]], a[1] + b[1])
    return _c0(s, Block([m.drop([])], [m.g]), Block([m.drop([0])], [m.g]))


@att('hdr.wtxid')
def header_level(s):
    t, w = s.vpay(base=2, k=1)
    g = s.pr(t, w)
    q = copy.deepcopy(t)
    setlevel(q.parts[0], w[0], 1)
    return _c0(s, Block([t], g), Block([q], g))


@att('sig.branch')
def fork_replay(s):
    t, w = s.vpay()
    Cfg.branch = 2
    s.run(t, w)
    return True


@att('melt.branch')
def melt_branch(s):
    t, w = s.vpay(melt=True)
    g = s.pr(t, w)
    Cfg.branch = 2
    _m(s, [[t]], g, br=1)
    return True


def _mb(s):
    t, w = s.vpay(melt=True)
    m = Melter(s.L, [[t]], s.pr(t, w))
    Cfg.branch = 2
    return m


@att('block.branch')
def melt_branch_b(s):
    m = _mb(s)
    s.L.apply(Block([m.body], [m.g]))
    return True


@att('melt.x.branch')
def melt_branch_c(s):
    m = _mb(s)
    m.body.branch = 2
    s.L.apply(Block([m.body], [m.g]))
    return True


@att('sub.branch')
def melt_branch_d(s):
    _m(s, [_mb(s)], [])
    return True


# ---------- direct slots
def _pc(s, pk, rows=None, n=1, lie=0, **k):
    P = s.one([s.an[0]], [Out(s.a, 500), Out(pk, 500)], **k)
    e = direct(P[0], P[0].parts[0], P[1][0], 1)
    f = mod(e, v=9000) if lie else e
    C = s.one([dummy()] + [f] * n, [Out(s.a, f.v * n)], rows, **k)
    C[0].parts[0].slots[-1] = e.calc()[1]
    return P, C, s.pr(*P) + s.pr(*C)


def _b(s, x):
    s.L.apply(Block([x[0][0], x[1][0]], x[2]))
    return s.bad()


@att('nf.dir')
def no_parent(s):
    return _b(s, _pc(s, s.a, n=2))


@att('nf.divert')
def keep_parent(s):
    return _b(s, _pc(s, s.a))


@att('dir.id')
def dir_lie(s):
    return _b(s, _pc(s, s.a, lie=1))


@att('in.row')
def dir_steal(s):
    return _b(s, _pc(s, s.v))


def _child(s, P, j=1, dm=1, **k):
    e = direct(P[0], P[0].parts[-1], P[1][-1], j)
    return s.vone([dummy()] * dm + [e], [Out(s.a, e.val()[1])], **k)


@att('dir.parent', 'tx.shape', 'dev.direct')
def twin_outputs(s):
    o = Out(s.v, 100)
    P = s.vone([s.vn[0]], [Out(s.v, M6 - 200), o, o])
    C = _child(s, P, dm=0)
    s.runs(P, C, C)
    return s.bad()


@att('dir.parent', 'dev.direct')
def direct_rearm(s):
    o = Out(s.v, 100)
    P = [s.vone([n], [Out(s.v, M6 - 100), o]) for n in s.vn[:2]]
    C = _child(s, P[0], expiry=99)
    s.runs(P[0], C)
    s.L.empty(9)
    s.runs(P[1], C)
    return s.bad()


def _sh(s):
    th = rb()
    o = [Out(s.v, 0), Out(s.v, 5000)]
    return [s.vone([dummy()], o, tin=[x + (0,)], pub={Z: -5000}, theta=th) for x in (V1, V2)]


@att('dir.msg', 'dev.direct')
def mint_direct(s):
    P = _sh(s)
    C = _child(s, P[0], expiry=99)
    s.runs(P[0], C)
    s.L.empty(9)
    s.runs(P[1], C)
    return s.bad()


@att('dev.direct', 'dir.msg')
def direct_consumer(s):
    a = s.V.ak
    c = s.P([dummy()], [Out(s.v, 0), Out(s.v, M6)], [(a, -1, 0)], **B2)
    P = [s.T(s.P([n], [Out(s.v, 0)], [(a, 1, 0)], **B2), copy.deepcopy(c)) for n in s.vn[:2]]
    for t, w in P:
        s.V.approve(t, 0, dict(enumerate(w)))
    C = _child(s, P[0], expiry=99)
    s.runs(P[0], C)
    s.L.empty(9)
    s.runs(P[1], C)
    return s.bad()


@att('wallet.keep')
def mint_rearm(s):
    P = _sh(s)
    s.runs(P[0])
    s.L.empty(9)
    s.runs(P[1])
    return s.bad()


# ---------- covenants
def plan(s, v=M6, ins=None, outs=None, ak=None, **k):
    T_ = s.one(ins or [hole(v), dummy()], outs or [Out(s.v, v - 1000), Out(s.a, 1000)], **k)
    m = T_[0].stmts()[0].m
    return T_, {m: (T_[0], T_[1][0])}, Out(mkpk(s.V.nk(1), ak or s.V.ak, mkcov(m)), v)


def fund(s, pl, o, n=0, rest=None):
    s.runs(s.vone([s.vn[n]], [Out(s.v, 0), o] + ([Out(rest or s.v, M6 - o.v)] if o.v < M6 else []), pl))
    return mod(s.last(o.cm()), cov=True)


def step(s, T_, n):
    T_[1][0].ins[0] = n
    s.runs(T_)


@att('cov.msg')
def cov_redirect(s):
    T_, pl, o = plan(s)
    s.run(*s.one([fund(s, pl, o)], [Out(s.a, M6)]))
    return s.bad()


@att('cov.inline')
def cov_exposed(s):
    T_, pl, o = plan(s)
    s.run(
        *s.one([fund(s, pl, o)], [Out(s.a, M6)], exp=True, kappas=[s.A.kappa(s.ak)]),
        tamper=lambda x: setattr(x, 'm', list(pl)[0]),
    )
    return s.bad()


@att('dev.plan.ak')
def host_key_path(s):
    T_, pl, o = plan(s, ak=s.ak)
    fund(s, pl, o)
    return s.bad()


@att('dev.out.nocov')
def plan_unopened(s):
    T_, pl, o = plan(s, outs=[Out(s.a, M6)])
    step(s, T_, fund(s, {}, o))
    return s.bad()


@att('dev.plan.msg')
def plan_other(s):
    T_, pl, o = plan(s, outs=[Out(s.a, M6)])
    g = plan(s)[0]
    step(s, T_, fund(s, {list(pl)[0]: (g[0], g[1][0])}, o))
    return s.bad()


@att('dev.plan.eff')
def plan_open_lie(s):
    T_, pl, o = plan(s, outs=[Out(s.a, M6)])
    step(s, T_, fund(s, {list(pl)[0]: (T_[0], mod(T_[1][0], outs=[Out(s.v, M6)]))}, o))
    return s.bad()


# credit above the note; host never runs the step
def _over(s, ins, **k):
    T_, pl, o = plan(s, 1000, ins, [Out(s.v, 2000)], **k)
    fund(s, pl, o, rest=s.a)
    return s.bad()


@att('dev.plan.dummy')
def host_slot(s):
    return _over(s, [hole(1000), s.an[0]])


@att('dev.plan.value')
def plan_value(s):
    return _over(s, [hole(2000)])


@att('dev.plan.pub')
def plan_pub(s):
    return _over(s, [hole(1000)], pub={Z: -1000})


@att('dev.plan.ports')
def plan_port(s):
    return _over(s, [hole(1000)], ports=[Port(1, {Z: 1000})])


@att('dev.plan.balance')
def plan_unbalanced(s):
    return _over(s, [hole(1000)])


@att('dev.plan.X')
def plan_mint(s):
    T_, pl, o = plan(s, 1000, [hole(1000)], [Out(s.v, 1000)], tin=[A0 + (0,)], mints=[(s.V.mint().cm(), 5000, 0)])
    fund(s, pl, o)
    return s.bad()


@att('dev.plan.slot0')
def plan_stuck(s):  # harm: a counted plan cannot run
    T_, pl, o = plan(s, M6 - 100)
    o.v = M6
    t, w = s.one([s.vn[0]], [o], [s.V.ak], base=1, k=1, j=1)
    l = s.V.approve(t, 0, {0: w[0]}, pl)
    s.run(t, w)
    try:
        step(s, T_, mod(s.last(o.cm()), cov=True))
    except Reject:
        return l[0] < M6


@att('dev.own.nocov')
def plan_counted_twice(s):
    T_, pl, o = plan(s, rows=[s.V.ak])
    n = fund(s, pl, o)
    s.V.approve(T_[0], 0, {0: T_[1][0]})
    step(s, T_, n)
    return s.bad()


@att('dev.out.mintcov')
def mint_cov(s):
    T_, pl, o = plan(s, 5000, outs=[Out(s.a, 5000)])
    o.v = 0
    s.V.rc.add(o.rcm)
    t = Tx([], [V1 + (0,)], [], [(o.cm(), 5000, 0)])
    s.V.approve(t, 0, {})
    s.run(t, [])
    step(s, T_, mod(s.last(o.cm()), cov=True))
    return s.bad()


@att('dev.direct')
def direct_covenant(s):
    T_, pl, o = plan(s, outs=[Out(s.v, M6)])
    n = [fund(s, pl, o, i) for i in (0, 1)]
    C = _child(s, T_, 0, expiry=99)
    for x in n:
        T_[1][0].ins[0] = x
        s.runs(T_, C)
        s.L.empty(9)
    return s.bad()


@att('wallet.keep')
def dust_first(s):  # host (hot key, theta) mines dust under the step's w_0, then the step
    T_, pl, o = plan(s, ins=[hole(M6)], outs=[Out(s.v, M6)])
    n = fund(s, pl, o)
    F = s.one([hole(M6)], [Out(s.v, 1), Out(s.a, M6 - 1)], theta=T_[1][0].theta)
    x = Out(mkpk(rb(), s.ak, mkcov(F[0].stmts()[0].m)), M6)
    s.run(*s.one([s.abig], [Out(s.a, M6), x]))
    step(s, F, mod(s.last(x.cm()), cov=True))
    step(s, T_, n)
    return s.bad()


@att('dev.pay.virtual', 'dev.pay.allown')
def virtual_lead(s):
    t, w = s.one(
        [s.vn[0]],
        [Out(s.v, M6 - 5000)],
        [s.V.ak],
        pub={Z: 5000},
        tin=[V1 + (0,)],
        tout=[(5000, 'v1', 0), (5000, 'a0', 1)],
    )
    s.V.approve(t, 0, {0: w[0]}, foreign=['v0'])
    s.V.approve(t, 0, {})
    s.run(t, w)
    return s.bad()


@att('dev.out.mintav')
def junk_mint(s):
    o = mod(s.V.mint(), a=5)
    t = Tx([], [V1 + (0,)], [], [(o.cm(), 5000, 0)])
    s.V.approve(t, 0, {})
    s.run(t, [])
    return s.bad()


@att('wallet.mac', 'wallet.covgift')
def clawback(s):
    T_, pl, o = plan(s, outs=[Out(s.a, M6)])
    s.run(*s.one([s.abig], [Out(s.a, M6), o]))
    step(s, T_, mod(s.last(o.cm()), cov=True))
    return s.bad()


@att('wallet.covgift')
# a MAC on cov alone is reusable: 'pay' the wallet under an approved cov whose step pays the host, then run the step
# again
def mac_replay(s):
    T_, pl, o = plan(s, ins=[hole(M6)], outs=[Out(s.v, 0), Out(s.a, M6)])
    step(s, T_, fund(s, pl, o))
    x = Out(o.pk, M6)
    s.run(*s.one([s.abig], [Out(s.a, M6), x]))
    step(s, T_, mod(s.last(x.cm()), cov=True))
    return s.bad()


@att('melt.f0')
def melt_bump(s):
    t, w = s.vpay(base=12, k=8, j=8, melt=True)
    m = Melter(s.L, [[t]], s.pr(t, w))
    s.L.apply(Block([m.body], [merge([m.g], (Out(s.a, 0).cm(), 9999))]))
    return notes(s.L)[-1].amt > 100


def lll(b):  # integral LLL after Cohen, delta 3/4
    n = len(b)
    dot = lambda x, y: sum(p * q for p, q in zip(x, y))
    d = [1] + [0] * n
    la = [[0] * n for _ in b]
    for k in range(n):
        for j in range(k + 1):
            x = dot(b[k], b[j])
            for i in range(j):
                x = (d[i + 1] * x - la[k][i] * la[j][i]) // d[i]
            if j < k:
                la[k][j] = x
            else:
                d[k + 1] = x

    def red(k, l):
        q = (2 * la[k][l] + d[l + 1]) // (2 * d[l + 1])
        if q:
            b[k] = [x - q * y for x, y in zip(b[k], b[l])]
            la[k][l] -= q * d[l + 1]
            for i in range(l):
                la[k][i] -= q * la[l][i]

    k = 1
    while k < n:
        red(k, k - 1)
        m = la[k][k - 1]
        if 4 * d[k + 1] * d[k - 1] < 3 * d[k] ** 2 - 4 * m * m:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                la[k][j], la[k - 1][j] = la[k - 1][j], la[k][j]
            B = (d[k - 1] * d[k + 1] + m * m) // d[k]
            for i in range(k + 1, n):
                t = la[i][k]
                la[i][k] = (d[k + 1] * la[i][k - 1] - m * t) // d[k]
                la[i][k - 1] = (B * t + m * la[i][k]) // d[k + 1]
            d[k] = B
            k = max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                red(k, l)
            k += 1
    return b


# with both covenant rules of the toy ledger off, 8 input amounts can be chosen after the point gamma; LLL solves that
# small knapsack
def _lat(s, code):
    c = CODES[code]
    h = 1 << 38
    t, w = s.one([hole(h, a) for a in JUNK], [Out(s.a, 1 << 50)] + [Out(s.a, h, a) for a in JUNK], code=code)
    x = t.stmts()[0]
    co = [c.phi(x.g, {a: 1}) for a in JUNK]
    S_ = 1 << 60
    E_ = 1 << 34
    B_ = [[int(i == j) for j in range(8)] + [0, S_ * co[i]] for i in range(8)] + [
        [0] * 8 + [E_, -S_ * c.phi(x.g, {0: 1 << 50})],
        [0] * 9 + [S_ * c.q],
    ]
    r = [r for r in lll(B_) if abs(r[8]) == E_ and r[9] == 0][0]
    d = [int(v) * (1 if r[8] > 0 else -1) for v in r[:8]]
    pk = mkpk(rb(), s.ak, mkcov(x.m))
    o = [Out(pk, h + e, a) for e, a in zip(d, JUNK)]
    s.run(*s.one(s.junk, [Out(s.a, 0)] + o + [Out(s.a, (1 << 40) - y.v, y.a) for y in o]))
    w[0].ins = [mod(s.last(y.cm()), cov=True) for y in o]
    s.runs((t, w))
    return s.bad()


@att('cov.exact', 'cov.pinval')
def short_relation_B(s):
    return _lat(s, 2)


@att('cov.pinval', 'cov.exact')
def short_relation_D(s):
    return _lat(s, 4)


# ---------- drops, nested melts, bound outputs
@att('melt.R')
def m_R(s):
    t, st = _g(s)

    def h(m):
        q = t.parts[0].slots
        m.ls[0] = ('S', rb(), [ent_s(q[0])], FP((0, 0)), (q, [], []))
        m.body.R = mroot(m.ls[0])

    return _m(s, [[t]], st, [0], tamper=h)


@att('drop.path')
def m_dropnf(s):
    t, st = _g(s)
    q = t.parts[0].slots
    return _m(s, [[t]], st, [([], ('S', rb(), [ent_s(q[0])], FP((0, 0))), q, [], [])])


# the adversary's paying part sits in two groups; subtracting it twice strips it from V's swap
def _dd(s, f, nest=0):
    pa = s.P([s.an[0]], [Out(s.v, 1000)], melt=True)
    t1, w1 = s.T(pa)
    t2, w2 = s.T(pa, s.P([s.vn[0]], [Out(s.v, 999000), Out(s.a, 1000)], [s.V.ak], melt=True))
    s.V.approve(t2, 1, {1: w2[1]})
    g = s.pr(t1, w1)
    m = Melter(s.L, [Melter(s.L, [[t1]], g) if nest else [t1], [t2]], g + s.pr(t2, w2))
    s.L.apply(Block([m.drop(f(m.nodes()))], [m.g]))
    return wealth(s.L, s.V)[0] < s.V.w0[0]


@att('drop.distinct')
def m_drop2(s):
    return _dd(s, lambda n: [0, 0])


@att('drop.canon')
def m_drop_alias(s):
    return _dd(s, lambda n: [0, ([(2, n[0][0][0][1])], *n[0][1:])])


@att('drop.prefix')
def m_drop_prefix(s):
    return _dd(s, lambda n: [0, 1], 1)


def _in(s, **k):
    t, st = _g(s, **k)
    return t, Melter(s.L, [[t]], st)


@att('drop.subD')
def m_sub_partial(s):
    t, i = _in(s)
    m = Melter(s.L, [i], [])
    p, o, sl, ou, x = m.nodes()[0]
    s.L.apply(Block([m.drop([(p, o[:2] + ([ent_s(sl[0])],) + o[3:], sl, [], [])])], [m.g]))
    return s.bad()


@att('sub.D')
def m_sub_D(s):
    t, i = _in(s)
    i.body.slots = []
    return _m(s, [i], [])


@att('sub.covered')
def m_sub_fake(s):
    t, i = _in(s)
    i.body.slots = []
    i.y = i.y[:4] + (hD(i.body.ents()), i.y[5])
    return _m(s, [i], [])


@att('sub.epoch')
def m_sub_epoch(s):
    t, i = _in(s)
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    s.L.empty(9)
    return _m(s, [i], [])


@att('sub.expiry')
def m_sub_exp(s):
    t, i = _in(s, expiry=1)
    _m(s, [i], [], expiry=99)
    return True


@att('sub.ancestor')
def m_sub_orphan(s):
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    t, w = s.one([notes(s.L, s.A)[-1]], [Out(s.a, 1000)], melt=True)
    i = Melter(s.L, [[t]], s.pr(t, w))
    s.L.reorg(1)
    s.L.empty()
    return _m(s, [i], [])


@att('melt.pub')
def pub_drop(s):
    a = s.one([s.an[0]], [Out(s.a, 995)], pub={Z: 5}, melt=True)
    b = s.one([dummy()], [Out(s.a, 5)], pub={Z: -5}, melt=True)
    return _m(s, [[a[0]], [b[0]]], s.pr(*a) + s.pr(*b), [0])


@att('melt.X')
def mint_omitted(s):
    t, w = s.vone(
        [s.vn[0]], [Out(s.v, 995000), Out(s.a, 5000)], tin=[A0 + (1,)], mints=[(s.V.mint().cm(), 5000, 0)], melt=True
    )
    return _m(s, [[t]], s.pr(t, w))


@att('melt.X', 'melt.pub')
def pub_mint(s):
    t, w = s.vone([s.vn[0]], [Out(s.v, M6 - 5)], pub={Z: 5}, mints=[(s.V.mint().cm(), 5, 0)], melt=True)
    return _m(s, [[t]], s.pr(t, w))


@att('melt.X')
def m_needs(s):
    t, w = s.vpay(base=5, needs=rb(), melt=True)
    _m(s, [[t]], s.pr(t, w))
    return True


@att('melt.closed')
def port_halves(s):
    q = Port(-1, {Z: 1000})
    a = s.one([s.an[0]], [Out(s.a, 0)], ports=[q], melt=True)
    b = s.one([dummy()], [Out(s.a, 1000)], ports=[mod(q, sign=1)], melt=True)
    return _m(s, [[a[0]], [b[0]]], s.pr(*a) + s.pr(*b), [0])


@att('melt.closed')
def direct_halves(s):
    P, C, g = _pc(s, s.a, melt=True)
    return _m(s, [[P[0]], [C[0]]], g, [0])


@att('melt.dir')
def m_orphan_child(s):
    P, C, g = _pc(s, s.a, melt=True)
    return _m(s, [[C[0]]], g)


@att('nf.unmelted')
def direct_dropped(s):
    P, C, g = _pc(s, s.a, melt=True)
    m = Melter(s.L, [[P[0]]], g[:1])
    s.L.apply(Block([m.drop([0]), C[0]], [m.g, g[1]]))
    return s.bad()


@att('tx.needs.unmelted')
def needs_dropped(s):
    t, m = _in(s)
    q, w = s.vpay(base=5, needs=t.ids()[2])
    s.L.apply(Block([m.drop([0]), q], [m.g] + s.pr(q, w)))
    return True


@att('eff.flags')
def flip_melt(s):
    t, w = s.one([s.vn[0]], [Out(s.v, M6)], [s.V.ak])
    p = t.parts[0]
    setouts(p, w[0], 1)
    p.memos = [memo(p.cms[0], p.w0(), 0, 0)]
    s.V.approve(t, 0, {0: w[0]})
    p.melt = True
    return _m(s, [[t]], s.pr(t, w))


@att('melt.flag')
def m_flag(s):
    t, w = s.vpay()
    return _m(s, [[t]], s.pr(t, w))


@att('wallet.meltAD')
def memo_burn(s):
    t, w = s.vpay(melt=True)
    return _m(s, [[t]], s.pr(t, w))


def _cp(s, melt, b):  # copy a bound cm into a foreign part
    t, w = s.vone([s.vn[0]], [Out(s.v, M6 - 9), Out(s.U.addr(), 9)], melt=True)
    o = mod(w[0].outs[1], b=b)
    q, x = s.one([s.an[0]], [Out(s.a, 991), o], melt=melt)
    x[0].outs[1] = o
    q.parts[0].cms[1] = o.cm()
    s.run(q, x)
    return s.has(t.parts[0].cms[1])


@att('out.bind')
def copy_cm_melt(s):
    return _cp(s, True, 1)


@att('cm.b')
def copy_cm(s):
    return _cp(s, False, 0)


@att('out.b')
def copy_cm_b(s):
    return _cp(s, False, 1)


# ---- one string of bytes read as other fields
@att('tx.j0')
def negative_level(s):  # level -1 indexes the last multiplier, and the chain's end is public
    t, w = s.vpay(base=20, k=0)
    g = s.pr(t, w)
    t.parts[0].j = -1
    s.L.apply(Block([t], g, t.fee()))
    return s.bad()


@att('tx.width')
def recut_slots(s):  # the same bytes cut elsewhere file other nullifiers
    t, w = s.one(s.an, [Out(s.a, 2000)])
    g = s.pr(t, w)
    x = b''.join(t.parts[0].slots)
    t.parts[0].slots = [x[:1], x[1:]]
    s.L.apply(Block([t], g))
    s.run(*s.one(s.an, [Out(s.a, 2000)]))
    return s.bad()


@att('tx.expiry32')
def wrapped_expiry(s):
    t, w = s.vpay(expiry=2)
    s.L.empty(2)
    t.parts[0].expiry += 1 << 32
    s.run(t, w)
    return True


@att('tx.zrange')
def wrapped_z(s):  # a multiple of 2^256, chosen after the challenge, makes any sum vanish modulo the prime
    t, w = s.one([s.an[0]], [Out(s.a, 5000)], rho=0, code=2)
    g = s.pr(t, w)
    p, q = t.parts[0], CODES[2].q
    p.z += (-p.z * pow(1 << 256, -1, q) % q) << 256
    s.L.apply(Block([t], g))
    return s.bad()


def _reread(s, t, w, **k):  # proves the statement with fields that wrap to the bytes the validator hashes
    p = t.parts[0]
    old = {f: getattr(p, f) for f in k}
    vars(p).update(k)
    g = s.pr(t, w)
    vars(p).update(old)
    s.L.apply(Block([t], g, t.fee()))
    return s.bad()


@att('stmt.fields')
def wrapped_base(s):  # a negative base meets the cap on any change
    return _reread(s, *s.one([s.an[0]], [Out(s.a, 1000)], base=5000), base=5000 - 65536)


@att('stmt.fields')
def wrapped_direct(s):  # a direct slot needs no inclusion, and the validator takes it for a nullifier
    i = In(*KEYS[s.a], 5000, 0, rb(), kind='X', par=(rb(), 0))
    t, w = s.one([i], [Out(s.a, 5000)])
    t.parts[0].nd = 0
    return _reread(s, t, w, nd=65536)


@att('melt.witness')
def wrapped_melt_expiry(s):
    t, w = s.vpay(expiry=2, melt=True)
    m = Melter(s.L, [[t]], s.pr(t, w), expiry=9 - (1 << 32))
    m.body.expiry = 9
    s.L.empty(2)
    s.L.apply(Block([m.body], [m.g]))
    return True


@att('in.width', 'out.width')
def recut_address(s):  # one address opens under two nullifier keys
    n, c, (a, b) = rb(), rb(), s.A.aks[:2]
    o = Out(mkpk(n, a, b + c), 1000)
    s.run(*s.one([s.an[0]], [o]))
    pos = s.L.st.notes[-1][2]
    for nk, ak, cv in ((n, a, b + c), (n + a, b, c)):
        s.run(*s.one([In(nk, ak, cv, 1000, 0, o.rcm, pos=pos)], [Out(s.a, 1000)], [ak]))
    return s.bad()


@att('stamp.level1')
def wrapped_levels(s):  # levels 1, 1 - 256, 1 - 512, ... decrease and have one encoding
    t, w = s.one([s.abig], [Out(s.a, 2 * M6)], base=12)
    g = s.pr(t, w)[0]
    e, tr = ('use', g[0]), g[1]
    for i in range(12):
        cm = Out(s.a, 0).cm()
        e, tr = ('toll', cm, (200, 1), e), ('T', cm, (200, 1 - 256 * (11 - i)), tr)
    s.L.apply(Block([t], [(aggregate(e, 1), tr)]))
    return sum(x.amt for x in notes(s.L) if x.mode == PUB) > 600


@att('melt.fields')
def wrapped_melt_fee(s):  # a larger level-0 fee with the same bytes lifts the cap on tolls
    t, w = s.vpay(base=12, melt=True)
    m = Melter(s.L, [[t]], s.pr(t, w))
    m.body.fee += FP((0, 1 << 64))
    s.L.apply(Block([m.body], [merge([m.g], (Out(s.a, 0).cm(), 1200))]))
    return notes(s.L)[-1].amt > 600


@att('stmt.fields', 'tx.counts')
def port_double(s):  # a port of sign 2 counts twice
    q = Port(2, {Z: 500})
    p1, w1 = s.P([s.an[0]], [Out(s.a, 500)], ports=[Port(-1, {Z: 500}, q.r)])
    p2, w2 = s.P([dummy()], [Out(s.a, 1000)], ports=[q])
    s.run(Tx([p1, p2]), [w1, w2])
    return s.bad()


@att('stmt.fields')
def port_zero(s):  # the prover reads sign 0 and the validator -1 from the same byte
    q = Port(1, {Z: 9000})
    p1, w1 = s.P([s.an[0]], [Out(s.a, 1000)], ports=[Port(0, {Z: 9000}, q.r)])
    p2, w2 = s.P([dummy()], [Out(s.a, 9000)], ports=[q])
    t = Tx([p1, p2])
    g = s.pr(t, [w1, w2])
    p1.ports = [(-1, p1.ports[0][1])]
    s.L.apply(Block([t], g))
    return s.bad()


@att('wit.rho')
def wrapped_rho(s):  # the mask is bound only up to a multiple of its field's size
    t, w = s.one([s.an[0]], [Out(s.a, 5000)], rho=0, code=2)
    p, c = t.parts[0], CODES[2]
    x = t.stmts([s.L.ctx(p.anchor)])[0]
    w[0].rho = (-c.phi(x.g, net_of(p, w[0])) * pow(1 << 8 * c.size, -1, c.q) % c.q) << 8 * c.size
    s.run(t, w)
    return s.bad()


@att('trim.width', 'toll.width')
def forged_leaf(s):  # an empty cut under a long toll commitment has the bytes of a toll over any leaf
    g = merge(s.pr(*s.one([s.an[0]], [Out(s.a, 1000)])) + s.pr(*s.one([s.an[1]], [Out(s.a, 1000)])))
    cut = ('trim', ('use', g[0]), ('N', ('C', b''), ('C', g[1][1][1] + g[1][2][1])), [], 0)
    while 1:
        t, w = s.one([s.vn[0]], [Out(s.a, M6)], [s.V.ak])
        d = t.stmts([s.L.ctx(t.parts[0].anchor)])[0].d()
        if 2 <= d[-1] <= Cfg.D:
            break
    cm = rb()
    st = aggregate(('toll', cm + u(0, 8) + u(1, 1) + d[:-9], (int.from_bytes(d[-9:-1], 'little'), d[-1]), cut), d[-1])
    s.L.apply(Block([t], [(st, ('T', cm, (0, 1), ('L', d)))]))
    return s.bad()


@att('sig.fields')
def recut_upgrade(s):  # the statement cut again names the attacker's key, carried as an asset of value 0
    n = Cfg.n
    k = rb()[:-1] + b'\0'
    FREEK.add(k)
    pub = {int.from_bytes(k, 'little'): 0}
    t, w = s.one([s.vn[1]], [Out(s.a, M6)], [s.V.ak], exp=True, kappas=[s.V.kappa(s.V.ak)], pub=pub)
    p = t.parts[0]
    g = s.pr(t, w)[0]
    x = t.stmts([s.L.ctx(p.anchor)])[0]
    b = x.w0 + u(p.base, 2) + p.pubb() + b''.join(p.cms + p.kappas + p.slots)
    num = lambda i, j: int.from_bytes(b[n + i : n + j], 'little')
    q = mod(p, base=num(-1, 1), pub={0: num(1, 9)}, cms=[b[n + 10 : n + 11]], kappas=[k], slots=[b[2 * n + 11 :]])
    SIGS.add((k, x.m))
    st = aggregate(('sig', ('use', g[0]), Stmt(q, x.ctx, b[: n - 1], x.m, None, 0), [sigma(k, x.m)]), 1)
    p.sig = None
    s.L.apply(Block([t], [(st, ('L', st.root))]))
    return s.bad()


@att('stmt.fields', 'sig.fields', 'tx.counts')
def hidden_slots(s):  # 65,536 more slots for the prover are 65,536 more keys for the validator
    t, w = s.one([s.an[0]] + [dummy() for _ in range(65536)], [Out(s.a, 1000)], exp=True, kappas=[s.A.kappa(s.ak)])
    p = t.parts[0]
    tv = Tx([mod(p, sigma=1, kappas=p.kappas + p.slots[:65536], slots=p.slots[65536:], sig=None)])
    xv = tv.stmts([s.L.ctx(p.anchor)])[0]
    x = Stmt(p, xv.ctx, xv.w0, xv.m, None, 0)
    k = p.kappas[0]
    SIGS.add((k, x.m))
    st = aggregate(('sig', ('use', prove(x, w[0])), x, [sigma(k, x.m)]), 1)
    s.L.apply(Block([tv], [(st, ('L', st.root))]))
    s.run(*s.one([s.an[0]], [Out(s.a, 1000)]))
    return s.bad()


@att('dev.fields')
def device_recut(s):  # the device is shown its keys cut one byte later, and so sees no loss
    t, w = s.one([s.vn[0]], [Out(s.a, M6)], [s.V.ak])
    i = w[0].ins[0]
    s.V.approve(t, 0, {0: mod(w[0], ins=[mod(i, nk=i.nk + i.ak[:1], ak=i.ak[1:])])})
    s.run(t, w)
    return s.bad()


@att('dev.fields')
def device_wrap(s):  # the device is shown its change plus 2^64
    t, w = s.one([s.vn[0]], [Out(s.v, 1), Out(s.a, M6 - 1)], [s.V.ak])
    o = w[0].outs
    s.V.approve(t, 0, {0: mod(w[0], outs=[mod(o[0], v=1 + (1 << 64)), o[1]])})
    s.run(t, w)
    return s.bad()


@att('dev.index')
def device_alias(s):  # the device is shown part 1 twice, once under a negative index, in place of part 2
    t, w = s.T(
        s.P([s.vn[0]], [Out(s.v, M6)], [(s.V.ak, 2, 0)], rho=0, code=2),
        s.P([s.vn[1]], [Out(s.v, M6)], [(s.V.ak, -1, 0)], rho=0, code=2),
        s.P([s.vn[2]], [Out(s.a, M6)], [(s.V.ak, -1, 0)], rho=0, code=2),
    )
    s.V.approve(t, 0, {0: w[0], 1: w[1], -2: w[1]})
    s.run(t, w)
    return s.bad()


def run(name, off):
    OFF.clear()
    OFF.update(off)
    try:
        return ATT[name][1](W())
    except Reject as e:
        return ('rej', str(e))
    except Exception as e:
        return ("EXC", repr(e), e.__traceback__.tb_next.tb_lineno)
    finally:
        OFF.clear()
        del WHERE[1:]


if __name__ == '__main__':
    cov_ = set()
    bad = 0
    for n, (off, _) in ATT.items():
        a, b = run(n, off[1:]), run(n, off)
        cov_.add(off[0])
        ok = a is not True and "EXC" not in str(a) and b is True
        bad += not ok
        print('OK ' if ok else 'BAD', n, off, a, b)
    print(len(ATT), 'attacks;', len(cov_), 'checks; no attack:', sorted(SEEN - cov_))
    raise SystemExit(bool(bad))
