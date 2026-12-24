# tuned batch protocol (one-bit shears, folded columns) and the one-pass tape
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/stream-proof'))
from round_queries import *


class PT(GatePar):
    def __init__(s, lam, l, astar, Del, k1, G, tuned, tape=None):
        super().__init__(lam, l, astar, Del, k1, G)
        s.tuned, s.tape = tuned, tape
        if tuned:
            s.D = l * lam * (k1.bit_length() - 1)
        if tape:  # v = (val 2 | state 2 | carry m | pos m); val has no gate
            m = l * lam
            n = s.s
            q = qgates(G, 1, n)[2:] + [
                [(1, 1 + i, 1 + i), (1, 0, 1 + i)] for i in [n, n + 1, 2, 3] + list(range(4 + m, n))
            ]
            s.qF = qcirc(1 + 2 * n, q)
            s.pos = list(range(4 + m, n))

    def step(s, c):
        if not s.tape:
            return super().step(c)
        r = list(c) + list(s.tape[sum(c[p] << i for i, p in enumerate(s.pos))])
        for g in s.FG[2:]:
            r.append(gate(g, r[g[0]], r[g[1]]))
        return r[s.s :]


def tapeG(m):
    n = 4 + 2 * m
    return (
        [(0, 0, 0, 0, 0, 0)] * 2
        + [(3, n, 0, 1, 1, 0), (2, 3, 1, 1, 1, 0), (n + 2, 0, 0, 1, 0, 0)]
        + [(4 + m + i, n + 4 + i, 0, 0, 0, 1) for i in range(m - 1)]
        + [(4 + m + i, n + 4 + i, 0, 1, 1, 0) for i in range(m)]
    )


def BaseH(cx, m, a, maps, Gams):
    P = cx.par
    s = P.s
    mk = lambda u: TB(('x',), 0, a, maps, u, z='1')
    cx.st['base'] += 1
    cx.st['nmax'] = max(cx.st['nmax'], len(maps))
    t0 = mk(0)
    qc = P.qF
    rho = cx.coin(m, 'rho')
    th, G = yield from SClist(
        cx,
        m,
        lambda i, th: dict(t='scb', tab=t0, i=i, th=th, q=qc),
        lambda th: lin(t0, ('ten', th)),
        lambda G: qc.ev(1, G),
        qc.n[0],
        0,
        eqt(rho),
        [0] * qc.n[1],
    )
    G1 = yield from one(cx, lin(mk(0), ('ten', tuple(eqt(rho)))), 1 + 2 * s)
    tt = mk(0)
    th2, (gw, *gu) = yield from SClist(
        cx,
        m,
        lambda i, t: dict(t='tape', tab=tt, i=i, th=t, rho=rho),
        lambda t: dict(t='tape', tab=tt, i=None, th=t, rho=rho),
        lambda G: vs(G[0], G[1:]),
        3,
        0,
        [(1, 1)] * m,
        G1[1 + s : 3 + s],
        lambda G, y: [G[0]] + vs(inv(G[0]), y) if G[0] else G,
    )
    cx.aside.append((th2, gu))
    B = Bld(1 + 2 * s)
    C = Circ(1 + 2 * s, B.layers([B.tree([{0: 1}] + [tf(t, {1 + p: 1}) for t, p in zip(th2, P.pos)])]))
    dl = len(C.ls)
    cx.st['tapedepth'] = dl
    t3, y = eqt(rho), [gw]
    while dl > 0:
        tc = mk(0)
        t3, y = yield from SClist(
            cx,
            m,
            lambda i, t: dict(t='scb', tab=tc, i=i, th=t, q=C, dl=dl),
            lambda t: dict(t='pt', tab=tc, th=t, q=C, dl=dl),
            lambda G: C.ev(dl, G),
            C.n[dl - 1],
            0,
            t3,
            y,
        )
        dl -= 1
    (mu,) = cx.coin(1, 'mu')
    tm = [(1, 't', 0, th)]
    for k, (t, z) in enumerate([(eqt(rho), G1), (t3, y)] + [(t, [prod(u ^ v for u, v in t)] + z) for t, z in Gams]):
        c = pw(mu, k + 1)
        tm.append((c, 't', 0, t))
        G = vadd(G, vs(c, z))
    r, G = yield from LINlist(cx, mk(0), Wt(P, m, None, 0, tm), G)
    r, G = yield from wind(cx, m, mk, maps, r, G)
    cx.chk(G[0] == 1, 'one')
    return r, G[1:]


def TBatch(cx, m, j, a, maps, Phi, Gams):
    P = cx.par
    s, lam, L, Del = P.s, P.lam, P.L, P.Del
    w = (L + 1) * s
    maps = list(maps)
    if j == 0:
        if P.tape:
            return (yield from BaseH(cx, m, a, maps, Gams))

        def fixG(G, y):
            G = list(G)
            for k in range(s):
                G[1 + s + k] = 0
                G[1 + s + k] = mul(inv(G[0]), y[k] ^ P.qF.ev(1, G)[k])
            return G

        return (yield from Base(cx, m, ('x',), 0, a, maps, P.qF, Gams, fixG=fixG))
    tM = lambda: TB(('M',), j, a, maps)
    bd = lambda v: v[:s] + v[L * s :]
    pl = lambda rp, Z: cmb(tens(eqt(rp)), sum((Z[d * s : (d + 2) * s] for d in range(L)), []), 2 * s)
    cf = lambda g, v: cmb(tens(eqt(g))[:w], v, 1)
    if 1 << a <= Del if P.tuned else a <= P.astar:
        cx.st['small'] += 1
        N = yield from one(cx, lin(tM(), ('all',)), w << a)
        if Phi:
            v = cmb(tens(eqt(Phi[0])), N, w)
            cx.chk((cf(Phi[2], v) if P.tuned else v) == Phi[1], 'smallPhi')
        rr, z = yield from TBatch(cx, m, j - 1, a + lam, maps, None, Gams)
        cx.chk(pl(rr[:lam], cmb(tens(eqt(rr[lam:])), N, w)) == z, 'smallsub')
        rho = cx.coin(a, 'rho2')
        return rho, bd(cmb(tens(eqt(rho)), N, w))
    chi = yield from one(cx, lin(tM(), ('syn', 0)), Del * w)
    rr, z = yield from TBatch(cx, m, j - 1, a + lam, maps, None, Gams)

    def fixZ(Z):
        e = vadd(z, pl(rr[:lam], Z))
        E = tens(eqt(rr[:lam]))
        return vadd(Z[:s], vs(inv(E[0]), e[:s])) + Z[s : L * s] + vadd(Z[L * s :], vs(inv(E[-1]), e[s:]))

    Z = yield from one(cx, lin(tM(), ('ten', tuple(eqt(rr[lam:]))), fix=fixZ), w)
    cx.chk(pl(rr[:lam], Z) == z, 'Z')
    Psi = [(rr[lam:], Z)]
    if not P.tuned:
        new, Ph = yield from IPP(
            cx, lambda mp, cs: TB(('M',), j, a, mp, folds=cs), a, maps, chi, Psi + ([Phi] if Phi else []), w
        )
        r_ = len(new) - 1
    else:
        if Phi:
            v = yield from one(
                cx,
                lin(
                    tM(),
                    ('ten', tuple(eqt(Phi[0]))),
                    fix=lambda v: [v[0] ^ mul(inv(tens(eqt(Phi[2]))[0]), cf(Phi[2], v)[0] ^ Phi[1][0])] + v[1:],
                ),
                w,
            )
            cx.chk(cf(Phi[2], v) == Phi[1], 'Phivec')
            Psi.append((Phi[0], v))
        g = [cx.coin(1, 'col')[0] for _ in range((w - 1).bit_length())]
        Psi = [(p, cf(g, v)) for p, v in Psi]
        ch = sum((cf(g, chi[b * w : (b + 1) * w]) for b in range(Del)), [])
        mk = lambda mp, cs: dict(TB(('M',), j, a, mp, folds=cs), cf=tuple(g))
        new = []
        cs = []
        n = a
        r_ = max(0, (a - P.astar) // lam)
        cx.st['gen'] += 1
        cx.st['r=%d' % r_] = cx.st.get('r=%d' % r_, 0) + 1
        for i in range(r_):
            co = cx.coin((n - lam) * P.k1, 'kap')
            sh = [('b', n, tuple(co[k * P.k1 : (k + 1) * P.k1]), lam + k) for k in range(n - lam)]
            chj = yield from one(cx, lin(mk(maps + new + sh, cs), ('syn', lam)), L * Del)
            (mu,) = cx.coin(1, 'mu')
            tm = [(pw(mu, k), 't', 1, eqt(p[0])) for k, p in enumerate(Psi)] + [(mul(mu, mu), 's', 1, mu)]
            z = cmb([pw(mu, b + 2) for b in range(Del)], ch, 1)
            for k, p in enumerate(Psi):
                z = vadd(z, vs(pw(mu, k), p[1]))
            for mp in sh:
                new.append(mp)
                pt, z = yield from LINlist(cx, mk(maps + new, cs), Wt(P, n, mp, 0, tm), z)
                tm = [(1, 't', 1, eqt(pt))]
            cs = cs + pt[:lam]
            ch = cmb(tens(eqt(pt[:lam])), chj, Del)
            Psi = [(pt[lam:], z)]
            n -= lam
        tb = mk(maps + new, cs)
        f = yield from one(cx, lin(tb, ('all',), final=(ch, Psi)), 1 << n)
        for p, v in Psi:
            cx.chk(cmb(tens(eqt(p)), f, 1) == v, 'finPsi')
        (mu,) = cx.coin(1, 'mu')
        cx.chk(cmb(synmu(P, n, mu), f, 1) == cmb([pw(mu, b) for b in range(Del)], ch, 1), 'finchi')
        cx.cur = tb
        mp = ('q', n, tuple(cx.coin(P.k2, 'h')))
        new.append(mp)
        rho = cx.coin(n - lam, 'rho3')
        Ph = (cs + rho, cmb(tens(eqt(rho)), [f[fwd(mp, n - lam, y, lam)[1]] for y in range(1 << n - lam)], 1), g)
    rho, z = yield from TBatch(cx, m, j, a - lam, maps + new, Ph, ())
    rho = rho[: r_ * lam] + [0] * lam + rho[r_ * lam :]
    for i in range(len(new), 0, -1):
        tm = [(1, 't', 1, eqt(rho))]
        if i == 1:
            (mu,) = cx.coin(1, 'mu')
            tm.append((mu, 's', 0, mu))
            z = vadd(z, bd(cmb([pw(mu, b + 1) for b in range(Del)], chi, w)))
        rho, z = yield from LINlist(cx, TB(('x',), j, a, maps + new[: i - 1]), Wt(P, a, new[i - 1], 1, tm), z)
    return rho, z


def RootT(cx, c, c2, Gams, u=None):  # u: V's oracle for the tape, read at ONE point
    P = cx.par
    m = P.l * P.lam
    cx.aside = []
    r, z = yield from TBatch(cx, m, P.l, 0, [], None, Gams)
    cx.chk(z == list(c) + list(c2), 'root')
    if u:
        (mu,) = cx.coin(1, 'mu')
        r, z = yield from LINlist(
            cx,
            TB(('u',), 0, m, []),
            Wt(P, m, None, 0, [(pw(mu, k), 't', 0, t) for k, (t, _) in enumerate(cx.aside)]),
            cmb([pw(mu, k) for k in range(len(cx.aside))], sum((v for _, v in cx.aside), []), 2),
        )
        cx.chk(cmb(tens(eqt(r)), sum(u, []), 2) == z, 'tape')


class TunedTP(TP):
    def row(s, tb, i):
        if tb['src'][0] == 'u':
            return s.P.tape[i]
        r = super().row(tb, i)
        return cmb(tens(eqt(tb['cf']))[: len(r)], r, 1) if tb.get('cf') else r

    def __call__(s, d):
        P = s.P
        tb = d['tab']
        if d['t'] == 'tape' or 'dl' in d:
            if '_u' not in tb:
                u, w = s.table(tb)
                R = [u[t * w : (t + 1) * w] for t in range(1 << s.m)]
                if 'dl' in d:
                    for i in range(1, d['dl']):
                        R = [d['q'].ev(i, r) for r in R]
                else:
                    W = [0] * len(R)
                    for e, r in zip(tens(eqt(d['rho'])), R):
                        W[sum(r[1 + p] << i for i, p in enumerate(P.pos))] ^= mul(e, r[0])
                    R = [[a] + list(b) for a, b in zip(W, P.tape)]
                tb['_u'] = (sum(R, []), len(R[0]))
            u, w = tb['_u']
            th = list(d['th'])
            i = d.get('i')
            if i is None:
                return cmb(tens(th), u, w)
            q = (lambda G: d['q'].ev(d['dl'], G)) if 'dl' in d else (lambda G: vs(G[0], G[1:]))
            hi = tens(th[i:])
            B = w << i
            o = []
            for X in range(3):
                lo = tens(th[: i - 1] + [(1 ^ X, X)])
                v = [q(cmb(lo, u[h * B : (h + 1) * B], w)) for h in range(len(hi))]
                o += cmb(hi, sum(v, []), len(v[0]))
            return o
        return super().__call__(d)


def active(maps, m, t, lam):  # undo the maps on a Boolean index
    a = m
    for mp in maps:
        if mp[0] == 'b':
            t = fwd(mp, a, t, lam)[1]
        elif mp[0] == 'k':
            t = next(
                y
                for y in (t & ((1 << a - mp[1] + lam) - 1) | v << a - mp[1] + lam for v in range(1 << mp[1] - lam))
                if fwd(mp, a, y, lam)[1] == t
            )
        else:
            off = a - mp[1]
            y = t & ((1 << off) - 1) | (t >> off + lam) << off
            a -= lam
            if fwd(mp, a, y, lam)[1] != t:
                return 0
            t = y
    return 1


def tape_pass(P, d, c):  # ONE pass over run and tape, both one-way, O(1) accumulators
    m = P.l * P.lam
    th = list(d['th'])
    i = d['i'] or m
    Xs = range(3) if d['i'] else (0,)
    it = iter(P.tape)
    acc = [[0] * 3 for _ in Xs]
    out = [[0, 0] for _ in Xs]
    p = -1
    wt = lambda p, X: prod((((1 ^ X, X) if k == i - 1 and d['i'] else th[k])[p >> k & 1]) for k in range(i))

    def adv():
        nonlocal p, acc, cell
        if p >= 0 and (p + 1) % (1 << i) == 0 and d['i']:
            h = prod(th[k][p >> k & 1] for k in range(i, m))
            for X in Xs:
                out[X] = vadd(out[X], vs(mul(h, acc[X][0]), acc[X][1:]))
            acc = [[0] * 3 for _ in Xs]
        p += 1
        cell = next(it, None)
        if cell is not None:
            for X in Xs:
                acc[X][1:] = vadd(acc[X][1:], vs(wt(p, X), cell))

    cell = None
    adv()
    for t in range(1 << m):
        pos = sum(c[k] << b for b, k in enumerate(P.pos))
        assert pos in (p, p + 1)
        if pos > p:
            adv()
        if active(d['tab']['maps'], m, t, P.lam):
            e = prod(r ^ 1 ^ (t >> k & 1) for k, r in enumerate(d['rho']))
            for X in Xs:
                acc[X][0] ^= mul(e, wt(p, X))
        r = list(c) + list(cell)
        for g in P.FG[2:]:
            r.append(gate(g, r[g[0]], r[g[1]]))
        c = r[P.s :]
    while cell is not None:
        adv()
    return sum(out, []) if d['i'] else acc[0]
