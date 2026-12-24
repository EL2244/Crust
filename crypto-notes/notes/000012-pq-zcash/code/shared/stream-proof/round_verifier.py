# fragments of the verifier for steps with general gates; a generator yields a list of message descriptors per round
from circuits import *


# a gate is (a, b, c0, c1, c2, c3): c0 + c1 x_a + c2 x_b + c3 x_a x_b
def gate(g, a, b):
    return g[2] ^ mul(g[3], a) ^ mul(g[4], b) ^ mul(g[5], mul(a, b))


def qgates(G, off, first):  # homogenised gate constraints; column 0 = x0, wire i = column off+i
    return [
        [
            (1, 0, off + first + k),
            (g[2], 0, 0),
            (g[3], 0, off + g[0]),
            (g[4], 0, off + g[1]),
            (g[5], off + g[0], off + g[1]),
        ]
        for k, g in enumerate(G)
    ]


def qcirc(n, q):
    B = Bld(n)
    outs = []
    for mon in q:
        e = ({}, {})
        for c, i, k in mon:
            if c:
                e[0][B.P({i: 1}, {k: 1})] = c
        outs.append(e)
    return Circ(n, B.layers(outs))


class GatePar(Par):
    def __init__(s, lam, l, astar, Del, k1, G):
        super().__init__(lam, l, astar, Del, k1, k1, [g[:2] for g in G], [])
        s.FG = G
        s.qF = qcirc(1 + 2 * s.s, qgates(G, 1, s.s))
        s.enc += repr(G).encode()

    def step(s, c):
        r = list(c)
        for g in s.FG:
            r.append(gate(g, r[g[0]], r[g[1]]))
        return r[s.s :]


def cmb(cs, flat, w):
    o = H([0] * w)
    lib.combc(H(cs), ct.c_long(len(cs)), H(flat), w, o)
    return o[:w]


def one(cx, d, n):
    (m,) = yield [d]
    if len(m) != n:
        raise Reject('length')
    return list(m)


def drive_rounds(cx, g, prover):
    rounds = []
    try:
        ds = next(g)
        while True:
            ms = [prover(d) for d in ds]
            rounds.append(ms)
            cx.h.update(b'M' + b'|'.join(array('H', m).tobytes() for m in ms))
            ds = g.send(ms)
    except StopIteration:
        return True, rounds
    except (Reject, OverflowError):  # OverflowError: a value outside the field
        return False, rounds


def TB(src, j, a, maps, upto=None, folds=(), z=None):
    upto = len(maps) if upto is None else upto
    return dict(src=src, j=j, a=a, maps=tuple(maps), upto=upto, folds=tuple(folds), z=z)


def lin(tb, w, **k):
    return dict(t='lin', tab=tb, w=w, **k)


def SClist(cx, m, mk, last, q, nin, b, th, y, fixG=None):
    th = list(th)
    w = len(y)
    for i in range(b + 1, m + 1):
        t0, t1 = th[i - 1]

        def fix(p, t0=t0, t1=t1, y=y):
            e = vadd(y, vadd(vs(t0, p[:w]), vs(t1, p[w : 2 * w])))
            return (
                vadd(p[:w], vs(inv(t0), e)) + p[w:] if t0 else p[:w] + vadd(p[w : 2 * w], vs(inv(t1), e)) + p[2 * w :]
            )

        p = yield from one(cx, dict(mk(i, tuple(th)), fix=fix), 3 * w)
        cx.chk(vadd(vs(t0, p[:w]), vs(t1, p[w : 2 * w])) == y, 'sc')
        (r,) = cx.coin(1, 'sc')
        th[i - 1] = (1 ^ r, r)
        y = cmb(lag(3, r), p, w)
    G = yield from one(cx, dict(last(tuple(th)), fix=(lambda g: fixG(g, y)) if fixG else None), nin)
    cx.chk(q(G) == y, 'scG')
    return th, G


def LINlist(cx, tb, W, z):
    tb = dict(tb)
    np_ = cx.par.D + 2
    w = len(z)
    r = []
    for i in range(W.a):
        fix = lambda p, z=z: vadd(z, p[w : 2 * w]) + p[w:]
        p = yield from one(cx, lin(tb, ('round', W, tuple(r)), fix=fix), np_ * w)
        cx.chk(vadd(p[:w], p[w : 2 * w]) == z, 'lin')
        (c,) = cx.coin(1, 'lin')
        r.append(c)
        z = cmb(lag(np_, c), p, w)
    v = W(r)
    u = yield from one(cx, lin(tb, ('ten', tuple(eqt(r))), fix=lambda p: vs(inv(v), z) if v else p), w)
    cx.chk(vs(v, u) == z, 'linz')
    return r, u


def zero(cx, n, t0, qc, fixG=None):
    rho = cx.coin(n, 'rho')
    th, G = yield from SClist(
        cx,
        n,
        lambda i, th: dict(t='scb', tab=t0, i=i, th=th, q=qc),
        lambda th: lin(t0, ('ten', th)),
        lambda G: qc.ev(1, G),
        qc.n[0],
        0,
        eqt(rho),
        [0] * qc.n[1],
        fixG,
    )
    return [b for _, b in th], G


def wind(cx, n, mk, maps, r, G):
    for i, mp in enumerate(maps):
        if mp[0] == 'q':
            n -= cx.par.lam
        r, G = yield from LINlist(cx, mk(i + 1), Wt(cx.par, n, mp, 0, [(1, 't', 1, eqt(r))]), G)
    return r, G


def Base(cx, m, src, j, a, maps, qc, Gams=(), fixG=None):
    P = cx.par
    n = m - j * P.lam
    mk = lambda u: TB(src, j, a, maps, u, z='1')
    cx.st['base'] += 1
    cx.st['nmax'] = max(cx.st['nmax'], len(maps))
    r, G = yield from zero(cx, n, mk(0), qc, fixG)
    if Gams:
        (mu,) = cx.coin(1, 'mu')
        tm = [(1, 't', 0, eqt(r))]
        for k, (th, z) in enumerate(Gams):
            c = pw(mu, k + 1)
            tm.append((c, 't', 0, th))
            G = vadd(G, vs(c, [prod(u ^ v for u, v in th)] + z))
        r, G = yield from LINlist(cx, mk(0), Wt(P, n, None, 0, tm), G)
    r, G = yield from wind(cx, n, mk, maps, r, G)
    cx.chk(G[0] == 1, 'one')
    return r, G[1:]


def synmu(P, n, mu):
    Sm = Wt(P, n, None, 0, [(1, 's', 0, mu)])
    return [Sm([y >> i & 1 for i in range(n)]) for y in range(1 << n)]


def IPP(cx, mk, a, maps, ch, Psi, w):  # folding rounds and final check of the general case
    P = cx.par
    lam, L, Del = P.lam, P.L, P.Del
    new = []
    cs = []
    n = a
    cx.st['gen'] += 1
    for i in range((a - P.astar) // lam):
        co = cx.coin(2 * P.k1, 'kap')
        mp = ('k', n, tuple(co[: P.k1]), tuple(co[P.k1 :]))
        new.append(mp)
        tb = mk(list(maps) + new, cs)
        chj = yield from one(cx, lin(tb, ('syn', lam)), L * Del * w)
        (mu,) = cx.coin(1, 'mu')
        tm = [(pw(mu, k), 't', 1, eqt(p[0])) for k, p in enumerate(Psi)] + [(mul(mu, mu), 's', 1, mu)]
        val = cmb([pw(mu, b + 2) for b in range(Del)], ch, w)
        for k, p in enumerate(Psi):
            val = vadd(val, vs(pw(mu, k), p[1]))
        pt, z = yield from LINlist(cx, tb, Wt(P, n, mp, 0, tm), val)
        cs = cs + pt[:lam]
        ch = cmb(tens(eqt(pt[:lam])), chj, Del * w)
        Psi = [(pt[lam:], z)]
        n -= lam
    tb = mk(list(maps) + new, cs)
    f = yield from one(cx, lin(tb, ('all',), final=(ch, Psi)), w << n)
    for p, v in Psi:
        cx.chk(cmb(tens(eqt(p)), f, w) == v, 'finPsi')
    (mu,) = cx.coin(1, 'mu')
    cx.chk(cmb(synmu(P, n, mu), f, w) == cmb([pw(mu, b) for b in range(Del)], ch, w), 'finchi')
    cx.cur = tb
    mp = ('q', n, tuple(cx.coin(P.k2, 'h')))
    new.append(mp)
    rho = cx.coin(n - lam, 'rho3')
    fq = sum((f[y * w : (y + 1) * w] for y in (fwd(mp, n - lam, y0, lam)[1] for y0 in range(1 << (n - lam)))), [])
    return new, (cs + rho, cmb(tens(eqt(rho)), fq, w))
