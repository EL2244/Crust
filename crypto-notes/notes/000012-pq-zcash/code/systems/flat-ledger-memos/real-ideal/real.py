# real.py: host, device, Resync
from term import *
from pub import *

MUT = set()
G = lambda k, *a: H('G', k, *[C(x) if isinstance(x, str) else x for x in a])


class Acct:
    def __init__(s, j):
        sd = N(('seed', j))
        s.sk = G(sd, 'gen')
        s.vk = vkof(s.sk)
        s.uw = C(0)
        s.vr = vr = G(sd, 'vr')
        s.kd = kd(s.vk, s.uw)
        s.ok = G(vr, 'ok')
        s.hk = G(vr, 'hk')
        s.og = G(vr, 'og')
        g = lambda r: [G(vr, r, C(u)) for u in range(J)]
        s.bl, s.nk, s.dk, s.lb = g('bl'), g('nk'), g('dk'), g('lb')
        s.ak = [ak(b, s.kd) for b in s.bl]
        s.pk = [pk(a, n) for a, n in zip(s.ak, s.nk)]
        s.l1 = g('lb1' if 'onelb' not in MUT else 'lb')
        s.str = [(s.pk[u], pubk(s.dk[u]), 0, s.lb[u], s.l1[u]) for u in range(J)]

    def own(s, r):
        k = r if 'keyconst' not in MUT else C(0)
        bl, nk = G(s.vr, 'bl0', k), G(s.vr, 'nk0', k)
        return bl, nk, pk(ak(bl, s.kd), nk)

    chk = lambda s, r: G(s.vr, 'chk', r if 'chkconst' not in MUT else C(0))
    pp = lambda s, r: G(s.vr, 'pp', r if 'ppconst' not in MUT else C(0))
    r0 = lambda s, p, w: H(
        'ch0',
        s.ok,
        H(
            'en0',
            C(w if 'etanow' not in MUT else 0),
            p[0] if 'etanor' not in MUT else C(0),
            p[3] if 'etanopost' not in MUT else C(0),
            *(p[4:] if 'etanorec' not in MUT else ()),
        ),
    )
    rec = lambda s, x, r, q: X(
        x, G(s.vr, 'out', r if 'recconst' not in MUT else C(0), C(q if 'recone' not in MUT else q // 3))
    )
    pw = lambda s, a, r: H('pd', s.ok, a if 'padconst' not in MUT else C(0), r if 'padnor' not in MUT else C(0))

    def chan(s, st, z):
        ct, K1 = encaps(
            st[1],
            G(
                s.og,
                'coin',
                *([st[0], st[1], C(st[2]), st[3], st[4]] if 'coinnostr' not in MUT else []),
                C(z * ('coinnoz' not in MUT) if 'nosalt' not in MUT else z % 2),
            ),
        )
        return ct, chkey(st, z, ct, K1)


class Real:
    def __init__(s, U, marks):
        s.A = [Acct(j) for j in range(U)]
        s.box = Box()
        s.ch = {0: Ch()}
        s.P = {}
        s.perm = {}
        s.sc = {}
        s.srv = {}
        s.ch['s'] = 's'

    def Post(s, bid, par, forms, evs):
        c = post(s.ch[par], forms, evs, s.box, bid)
        if c:
            s.ch[bid] = c
        return c is not None

    def scan(s, j, c):
        if c == 's':
            return {n: o for n, (a, o) in s.srv.items() if a == j}
        if (j, id(c)) in s.sc:
            return s.sc[(j, id(c))]
        A = s.A[j]
        o = {}
        ex = [
            (A.rec(f['p0'][13], f['p0'][0], 13), num(A.rec(f['p0'][14], f['p0'][0], 14)), i0 + f['n'] - 1)
            for t, i0, f in c.allforms()
            if f['p0'][13] != C(0) and (s.chg(A, f, t) or 'kpany' in MUT and f['p0'][1] == A.chk(f['a']))
        ]
        for i, (u, v, r, tx, n, lf, K, f, q, t) in resync(
            c, {u: (A.str[u], A.dk[u]) for u in range(J)}, 'ordered' in MUT, [x for x in ex if x[1] in range(J)]
        ).items():
            o[i] = dict(
                u=u,
                bl=A.bl[u],
                nk=A.nk[u],
                pk=A.pk[u],
                v=v,
                rcm=r,
                a=f['a'],
                j=q,
                tx=tx,
                c=f['cm'][q - 1],
                t=t,
                i=n,
                lf=lf,
                K=K,
            )
        for t, i0, f in c.allforms():
            x = s.chg(A, f, t)
            if x:
                o[i0 + f['n'] - 1] = x
        s.sc[(j, id(c))] = o
        return o

    def Fake(s, fid, *a):
        s.ch[fid] = fake(s.ch[a[0]], *a[1:])
        return True

    def Serve(s, n, j, fid, i, k):
        A = s.A[j]
        c = s.ch[fid]
        t, f, q = rowat(c, i)
        t2, g, q2 = rowat(c, k)
        ex = (
            [(A.rec(g['p0'][13], g['p0'][0], 13), num(A.rec(g['p0'][14], g['p0'][0], 14)), k)]
            if q
            and not q2
            and g['p0'][13] != C(0)
            and (s.chg(A, g, t2) or 'kpany' in MUT and g['p0'][1] == A.chk(g['a']))
            else []
        )
        o = (
            s.chg(A, f, t)
            if not q
            else light(c, i, k, {u: (A.str[u], A.dk[u]) for u in range(J)}, [x for x in ex if x[1] in range(J)])
        )
        if o and q:
            u, v, r, tx, m, lf, K = o[:7]
            o = dict(
                u=u,
                bl=A.bl[u],
                nk=A.nk[u],
                pk=A.pk[u],
                v=v,
                rcm=r,
                a=f['a'],
                j=q,
                tx=tx,
                c=f['cm'][q - 1],
                t=t,
                i=m,
                lf=lf,
                K=K,
            )
        if o:
            s.srv[n] = (j, o)
            return dict(u=o['u'], v=o['v'], i=o['i'], tg=o['tx'])

    def chg(s, A, f, t):
        p = f['p0']
        if p[1] != A.chk(f['a']):
            return
        w = num(X(p[2], A.pw(f['a'], p[0])))
        r = A.r0(p, w)
        bl, nk, p_ = A.own(p[0])
        if w is not None and 0 <= w - f['fee'] < MAXV and cm(ow(r, p_), f['a'], 0, w - f['fee']) == f['cm0']:
            return dict(
                u='c',
                bl=bl,
                nk=nk,
                pk=p_,
                v=w - f['fee'],
                rcm=r,
                a=f['a'],
                j=0,
                tx=X(p[3], A.pp(p[0])) if p[3] != C(0) else C(None),
                c=f['cm0'],
                t=t,
                i=None,
                lf=None,
                rec=[
                    [A.rec(p[4 + 3 * q + k], p[0], 3 * q + k) for k in range(3)] + [q]
                    for q in range(3)
                    if p[4 + 3 * q] != C(0)
                ],
            )

    def y(s, o, f):
        return ynf(kx(o['nk'], o['rcm'], o['c']), o['c'], f)

    def live(s, c, o):
        return all(name(s.y(o, f)) not in c.F.get(f, ()) for f in range(o['t'] // E, c.t // E + 2))

    def Scan(s, j, tip):
        c = s.ch[tip]
        return [
            (
                i,
                o['u'],
                o['v'],
                o['tx'],
                s.live(c, o),
                o['i'],
                o['lf'],
                [
                    (
                        next(
                            (
                                (a, u)
                                for a, A in enumerate(s.A)
                                for u in range(J)
                                if (sa(A.str[u]), dig(A.str[u])) == (x[1], x[2])
                            ),
                            'Z',
                        ),
                        num(x[0]),
                        x[3],
                    )
                    for x in o.get('rec', ())
                ],
            )
            for i, o in sorted(s.scan(j, c).items())
        ]

    def Show(s, j, u):
        x = s.A[j].str[u]
        return {'pk': x[0], 'ek': x[1], 'lb': [x[3], x[4]]}

    def File(s, j, u):
        return frow(s.A[j].str[u])

    def View(s, j, u):
        return dict(dk=s.A[j].dk[u])

    def Pak(s, j, u):
        return dict(ak=s.A[j].ak[u], nk=s.A[j].nk[u])

    def PakC(s, h):
        P = s.P[h]
        A = s.A[P['j']]
        bl, nk, _ = A.own(P['f']['p0'][0])
        return dict(ak=ak(bl, A.kd), nk=nk)

    def st(s, ad):
        return s.A[ad[1]].str[ad[2]] if ad[0] == 'sym' else ad[1:]

    def Plan(s, h, j, tip, I, fr, bd, perm, marks):
        A = s.A[j]
        n = I['n']
        ins = [s.scan(j, s.ch[b]).get(i) for b, i in I['in']]
        if None in ins or len({o['c'] for o in ins}) < len(ins):
            return False
        outs = [(s.st(ad), z, i, v, tx) for ad, z, i, v, tx in I['out']]
        if not all(ekok(o[0][2]) for o in outs) or not valid(I, [o['v'] for o in ins]):
            return False
        it = H(
            'tup',
            C((n, I['vbal'], I['exp'], I['tp'], I['w'], I['cap'], I['lm'], I['pt'])),
            I['post'] if 'nopostint' not in MUT else C(I['post'] == C(None)),
            H('tup', *[o['c'] for o in ins]),
            *[
                H('tup', a[0], a[1], C(a[2]), a[3], a[4], C((z, i, v) if 'nozi' not in MUT else v), tx)
                for a, z, i, v, tx in outs
            ],
        )
        kp = I.get('kp') and s.scan(j, s.ch[I['kp'][0]]).get(I['kp'][1])
        if I.get('kp') and not (kp and kp['j']):
            return False
        br = branch(s.ch[tip].t)
        ck = G(
            A.hk,
            'ck0',
            C(br),
            C(bd),
            C(fr),
            it,
            *((kp['K'], C(kp['u'])) if kp else ()),
            C(bool(marks['plan']) and 'nolent' not in MUT),
        )
        pi, po = s.perm.setdefault(ck, perm)
        ins = [(ins + [None] * n)[i] for i in pi]
        idx = list(po)
        r = G(ck, 'r') if 'rconst' not in MUT else G(A.hk, 'r')
        p0 = (
            [r, None, None, X(I['post'], A.pp(r)) if I['post'] != C(None) else C(0)]
            + [
                (
                    A.rec((C(outs[i][1]), sa(outs[i][0]), dig(outs[i][0]))[k], r, 3 * q + k)
                    if i < len(outs) and not outs[i][2]
                    else C(0)
                )
                for q, i in enumerate((idx + [9, 9])[:3])
                for k in range(3)
            ]
            + (
                [
                    A.rec(kp['K'], r, 13) if 'kpclear' not in MUT else kp['K'],
                    A.rec(C(kp['u'] if 'kpother' not in MUT else (kp['u'] + 1) % J), r, 14),
                ]
                if kp
                else [C(0)] * 2
            )
        )
        r0 = A.r0(p0, I['w'])
        o0 = ow(r0, A.own(r)[2])
        th = G(ck, 'th')
        B, a = aB(th, o0, I['w'], I['cap'], I['lm'], I['tp'][0], [o['c'] if o else C(0) for o in ins])
        p0[1] = A.chk(a)
        p0[2] = X(C(I['w']), A.pw(a, r))
        O = []
        pa = []
        for q, i in enumerate(idx):
            if i < len(outs):
                st, z, k, v, tx = outs[i]
                ct, K = A.chan(st, z)
                p = part(K, a, q + 1, 't' if k else 'f', tag(K, k) if k else lbz(st, z), ct, v, tx, st)
                x = rc(K, a, q + 1, p)
                O.append(dict(pk=st[0], v=v, rcm=x, ow=ow(x, st[0]), K=K))
                pa.append(p)
            else:
                O.append(dict(v=0, ow=G(ck, 'ow', C(q))))
                pa.append(
                    (C('t'), G(A.vr, 'pt', C(I['pt'])) if I['pt'] is not None and i == len(outs) else G(ck, 'S', C(q)))
                    + tuple(G(ck, 'S', C(q), C(z)) if 'fill0' not in MUT else C(0) for z in range(3))
                    + (C(0),)
                )
        f = dict(
            br=br,
            n=n,
            vbal=I['vbal'],
            exp=I['exp'],
            tp=I['tp'],
            cm=[cm(o['ow'], a, q + 1, o['v']) for q, o in enumerate(O)],
            pa=pa,
            p0=tuple(p0),
            a=a,
        )
        sk, uw = (A.sk, A.uw) if any(ins) else (G(ck, 'tsk'), C(0))
        m = txid(f)
        s.P[h] = dict(
            fr=fr,
            j=j,
            f=f,
            B=B,
            th=th,
            ins=ins,
            O=O,
            o0=o0,
            r0=r0,
            I=I,
            vk=vkof(sk),
            uw=uw,
            sig=sig(sk, m),
            m=m,
            idx=idx,
        )
        return True

    def dums(s, P, i, tr):
        return G(s.A[P['j']].hk, 's', C(P['fr']), P['th'], P['m'], C(i), C(tr))

    def wit(s, h, tip, l, fee, tr, pc):
        P = s.P[h]
        c = s.ch[tip]
        I = P['I']
        if not (0 <= l <= c.t < l + LIFE and l <= I['lm'] and 0 < fee <= I['cap']):
            return None
        cs = [o['c'] for o in P['ins'] if o]
        pl = places(c, l, cs, pc & 1)
        e = ix(l)
        p = pb(l)
        if pl is None:
            return None
        # places of paths; of reads (a made-up file may hold two gaps)
        b = {x: y[1] for x, y in zip(cs, pl)}
        s.pl = (tuple(x[0] for x in pl), pc >> 1 if c.anc[l].zid and any(x[1] < e for x in pl) else 0)
        Y = [
            [s.y(o, e + d) if o else ydm(s.dums(P, i, tr), e + d) for d in range(p + 1)] for i, o in enumerate(P['ins'])
        ]
        f = dict(
            P['f'],
            l=l,
            fee=fee,
            cm0=cm(P['o0'], P['f']['a'], 0, I['w'] - fee),
            nf0=[name(y[0]) for y in Y],
            nf1=[name(y[1]) for y in Y] if p else [],
        )
        w = dict(
            vk=P['vk'],
            uw=P['uw'],
            sig=P['sig'],
            th=P['th'],
            w=I['w'],
            cap=I['cap'],
            lm=I['lm'],
            ow=[P['o0']] + [o['ow'] for o in P['O']],
            vo=[o['v'] for o in P['O']],
            **{
                'in': [
                    (
                        dict(re=1, bl=o['bl'], nk=o['nk'], rcm=o['rcm'], v=o['v'], a=o['a'], j=o['j'], b=b[o['c']])
                        if o
                        else dict(re=0, s=s.dums(P, i, tr))
                    )
                    for i, o in enumerate(P['ins'])
                ]
            },
        )
        return (f, w, Y) if rel(c, f, w) else None

    def Release(s, h, tip, l, fee, fr, bd, tr, pc=0):
        r = s.wit(h, tip, l, fee, tr, pc)
        if r is None:
            return None
        f, w, Y = r
        P = s.P[h]
        c = s.ch[tip]
        A = s.A[P['j']]
        st = stm(c, f)
        ck = G(
            A.hk,
            'ck1',
            C(bd),
            C(fr),
            st[0],
            C(st[1:3]),
            st[3],
            *st[4],
            *st[5],
            *st[6],
            *[C(x.get('b')) for x in w['in']],
            C(s.pl),
            *([C(tr)] if 'cktr' in MUT else []),
        )
        k = G(ck, 'k')
        nu = G(ck, 'nu')
        wr = [
            wrap(k, kx(x['nk'], x['rcm'], o['c']), x['bl'], nu, i) if o else G(ck, 'wr', C(i))
            for i, (x, o) in enumerate(zip(w['in'], P['ins']))
        ]
        ex = {}
        if LED == 'key':
            ex['tg'], ex['ce'] = encwit(
                G(ck, 'ke'), nu, w, [o and kx(x['nk'], x['rcm'], o['c']) for x, o in zip(w['in'], P['ins'])]
            )
        s.box.rel.add(st)
        return dict(f=f, y=Y, B=P['B'], **ex, nu=nu, wr=wr, ct=X(P['sig'], H('st', k)), pf=G(ck, 'proof'))

    def Job(s, h, tip, l, fee, tr, pc=0):
        r = s.wit(h, tip, l, fee, tr, pc)
        return r and dict(f=s.P[h]['f'], w=r[1])

    def TellP(s, h, i):
        P = s.P[h]
        o = P['O'][P['idx'].index(i)]
        return dict(pk=o['pk'], v=o['v'], rcm=o['rcm'])

    def TellC(s, j, tip, i):
        o = s.scan(j, s.ch[tip]).get(i)
        return o and dict(pk=o['pk'], v=o['v'], rcm=o['rcm'])

    def List(s, j, tip, i, f):
        o = s.scan(j, s.ch[tip]).get(i)
        return o and dict(nf=name(s.y(o, f)))

    def Peek(s, k, j, *a):
        A = s.A[j]
        if k == 'name':
            return s.List(j, *a)
        if k == 'lb':
            return dict(lb=lbz(A.str[a[0]], a[1]))
        if k == 'dig':
            return dict(tg=dig(A.str[a[0]]))
        if k == 'coin':
            return dict(tg=G(A.hk, 'dec', C(a[0])))
        if k == 'pt':
            return dict(tg=G(A.vr, 'pt', C(a[0])))
        if k == 'chk':
            return a[1] == A.chk(a[0])
        if k == 'ck':
            o = s.scan(j, s.ch[a[0]]).get(a[1])
            return bool(o and o['j']) and a[5] == ckb(o['K'], *a[2:5])
        if k == 'in':
            o = s.scan(j, s.ch[a[0]]).get(a[1])
            return dict(tg=tag(o['K'], a[2])) if o and o['j'] else None
        st = s.st(a[0])
        if not ekok(st[2]):
            return None
        ct, K = A.chan(st, a[1])
        if k == 'out':
            return outtry(s.ch[a[2]], a[3], K, st)
        return dict(ct=ct) if k == 'ct' else dict(tg=tag(K, a[2]))
