# Real world: wallet, device, Scan. MUT holds mutants.
from term import *
from pub import *

MUT = set()
G = lambda k, *a: H('G', k, *[C(x) if isinstance(x, str) else x for x in a])


class Acct:
    def __init__(s, j):
        sd = N(('seed', j))
        s.sk = G(sd, 'gen')
        s.vk = vkof(s.sk)
        vr = G(sd, 'vr')
        s.kd = kd(s.vk, C(0))
        s.ok = G(vr, 'ok')
        s.hk = G(vr, 'hk')
        g = lambda r: [G(vr, r, C(u)) for u in range(J)]
        s.bl, s.nk, s.dk = g('bl'), g('nk'), g('dk')
        s.ak = [ak(b, s.kd) for b in s.bl]
        s.pk = [pk(a, n) for a, n in zip(s.ak, s.nk)]


class Real:
    def __init__(s, U, marks):
        s.A = [Acct(j) for j in range(U)]
        s.box = Box()
        s.ch = {0: Ch()}
        s.P = {}
        s.perm = {}
        s.luck = {}
        s.sc = {}

    def pad(s, j, a):
        return s.luck.get((j, a)) or H('pd', s.A[j].ok, a if 'padconst' not in MUT else C(0))

    def r0(s, j, ent):
        return H('ch', s.A[j].ok, H('en', ent[0][1])) if 'r0const' not in MUT else H('ch', s.A[j].ok)

    def lucky(s, j, a, x):
        s.luck[(j, a)] = x

    def Post(s, bid, par, forms, evs):
        c = post(s.ch[par], forms, evs, s.box, bid)
        if c:
            s.ch[bid] = c
        return c is not None

    def scan(s, j, c):
        if (j, id(c)) in s.sc:
            return s.sc[(j, id(c))]
        A = s.A[j]
        o = dict(s.scan(j, c.par)) if c.par else {}
        i0 = len(c.par.lv) if c.par else 0
        t = c.t - 1
        for f in c.forms:
            for q in range(1, f['n']):
                for u in range(J):
                    d = trial(A.dk[u], f['ent'][q - 1], f['a'], q)
                    if (
                        d
                        and num(d[0]) is not None
                        and 0 <= num(d[0]) < MAXV
                        and cm(ow(d[1], A.pk[u]), f['a'], q, num(d[0])) == f['cm'][q - 1]
                    ):
                        o[i0 + q - 1] = dict(
                            ns=d[3], u=u, v=num(d[0]), rcm=d[1], a=f['a'], j=q, tx=d[2], c=f['cm'][q - 1], t=t
                        )
            w = num(X(f['pe'], s.pad(j, f['a'])))
            r = s.r0(j, f['ent'])
            if w is not None and 0 <= w - f['fee'] < MAXV and cm(ow(r, A.pk[0]), f['a'], 0, w - f['fee']) == f['cm0']:
                o[i0 + f['n'] - 1] = dict(u=0, v=w - f['fee'], rcm=r, a=f['a'], j=0, tx=C(None), c=f['cm0'], t=t)
            i0 += f['n']
        s.sc[(j, id(c))] = o
        return o

    def y(s, j, o, f):
        return ynf(kx(s.A[j].nk[o['u']], o['rcm'], o['c']), o['c'], f)

    def live(s, j, c, o):
        return all(name(s.y(j, o, f)) not in c.F.get(f, ()) for f in range(o['t'] // E, c.t // E + 2))

    def Scan(s, j, tip):
        c = s.ch[tip]
        return [(i, o['u'], o['v'], o['tx'], s.live(j, c, o)) for i, o in sorted(s.scan(j, c).items())]

    def Show(s, j, u):
        return dict(pk=s.A[j].pk[u], ek=pubk(s.A[j].dk[u]))

    def View(s, j, u):
        return dict(dk=s.A[j].dk[u])

    def Pak(s, j, u):
        return dict(ak=s.A[j].ak[u], nk=s.A[j].nk[u])

    def Plan(s, h, j, tip, I, fr, bd, perm, marks):
        c = s.ch[tip]
        A = s.A[j]
        S = s.scan(j, c)
        n = I['n']
        if any(i not in S or not s.live(j, c, S[i]) for i in I['in']) or len(set(I['in'])) < len(I['in']):
            return False
        ins = [S[i] for i in I['in']]
        outs = []
        for ad, v, tx in I['out']:
            if ad[0] == 'sym':
                ad = ('str', s.A[ad[1]].pk[ad[2]], pubk(s.A[ad[1]].dk[ad[2]]), 0)
            if not ekok(ad[2:]):
                return False
            outs.append((ad[1], ad[2], ad[3], v, tx))
        if not valid(I, [o['v'] for o in ins]):
            return False
        it = H(
            'tup',
            C((n, I['vbal'], I['exp'], I['tp'], I['w'], I['cap'], I['lm'] * ('nolm' not in MUT))),
            H('tup', *[o['c'] for o in ins]),
            *[H('tup', p, e, C(b), C(v), tx) for p, e, b, v, tx in outs],
        )
        br = branch(c.t)
        ck = G(A.hk, 'ck0', C(br), C(bd), C(fr), it if 'noint' not in MUT else C(n))
        pi, po = s.perm.setdefault(ck, perm)
        ins = [(ins + [None] * n)[i] for i in pi]
        idx = list(po)
        O = []
        ent = []
        for q, i in enumerate(idx):
            if i < len(outs):
                p, e, b, v, tx = outs[i]
                r = G(ck, 'rcm', C(q + 1)) if 'nsconst' not in MUT else G(A.hk, 'rcm', p)
                O.append(dict(pk=p, v=v, ns=r, e=e, b=b))
                ent.append(enc(e, G(G(ck, 'ec', C(q)), 'enc', e, C(b), C(v), r, tx), C(v), r, tx))
            else:
                O.append(
                    dict(
                        v=0,
                        ow=(
                            G(ck, 'ow', C(q))
                            if LED != 'pins'
                            else oh(
                                owt(*[G(ck, 'ow', C(q), C(z)) if 'fill0' not in MUT else C(0) for z in range(3)]),
                                G(ck, 'rv', C(q)) if 'rvconst' not in MUT else G(A.hk, 'rv'),
                            )
                        ),
                    )
                )
                ent.append((G(ck, 'S1', C(q)), G(ck, 'S2', C(q))))
        r0 = s.r0(j, ent)
        o0 = ow(r0, A.pk[0])
        th = G(ck, 'th') if 'thconst' not in MUT else G(A.hk, 'th')
        B, a = aB(th, o0, I['w'], I['cap'], I['lm'], I['tp'][0], [o['c'] if o else C(0) for o in ins])
        for q, o in enumerate(O):
            if 'ns' in o:
                o['rcm'] = rd(o['ns'], a, q + 1, o['e'], o['b'])
                o['ow'] = ow(o['rcm'], o['pk'])
        f = dict(
            br=br,
            n=n,
            vbal=I['vbal'],
            exp=I['exp'],
            tp=I['tp'],
            cm=[cm(o['ow'], a, q + 1, o['v']) for q, o in enumerate(O)],
            ent=ent,
            pe=X(C(I['w']), s.pad(j, a)),
            a=a,
        )
        sk = A.sk if any(ins) else G(ck, 'tsk') if 'throwm' not in MUT else G(A.hk, 'tsk', th, txid(f))
        m = txid(f)
        s.P[h] = dict(j=j, f=f, B=B, th=th, ins=ins, O=O, o0=o0, r0=r0, I=I, vk=vkof(sk), sig=sig(sk, m), m=m, idx=idx)
        return True

    def wit(s, h, tip, l, fee):
        P = s.P[h]
        c = s.ch[tip]
        j = P['j']
        A = s.A[j]
        I = P['I']
        S = {o['c']: o for o in s.scan(j, c).values()}
        if not (0 <= l <= c.t < l + LIFE and l <= I['lm'] and 0 < fee <= I['cap']) or P['m'] in c.ms:
            return None
        if any(o and not (o['c'] in S and S[o['c']]['t'] < l and s.live(j, c, S[o['c']])) for o in P['ins']):
            return None
        e = ix(l)
        p = pb(l)
        Y = {i: [s.y(j, o, e + d) for d in range(p + 1)] for i, o in enumerate(P['ins']) if o}
        ss = firsts(
            c,
            l,
            [i for i, o in enumerate(P['ins']) if not o],
            lambda i, t: G(A.hk, 's', P['th'], P['m'], C(i), C(t)),
            [name(x) for v in Y.values() for x in v],
        )
        for i in ss:
            Y[i] = [ydm(ss[i], e + d) for d in range(p + 1)]
        n = I['n']
        f = dict(
            P['f'],
            l=l,
            fee=fee,
            cm0=cm(P['o0'], P['f']['a'], 0, I['w'] - fee),
            nf0=[name(Y[i][0]) for i in range(n)],
            nf1=[name(Y[i][1]) for i in range(n)] if p else [],
        )
        w = dict(
            vk=P['vk'],
            uw=C(0),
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
                        dict(
                            re=1,
                            bl=A.bl[o['u']],
                            nk=A.nk[o['u']],
                            rcm=o['rcm'],
                            v=o['v'],
                            a=o['a'],
                            j=o['j'],
                            b=S[o['c']]['t'] // E,
                        )
                        if o
                        else dict(re=0, s=ss[i])
                    )
                    for i, o in enumerate(P['ins'])
                ]
            },
        )
        if not rel(c, f, w):
            return None
        return f, w, Y

    def Release(s, h, tip, l, fee, fr, bd):
        r = s.wit(h, tip, l, fee)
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
            *(st[6] if 'cknozid' not in MUT else st[6][:-1]),
            *[C(x.get('b')) for x in w['in']],
        )
        k = G(ck, 'k')
        nu = G(ck, 'nu')
        wr = [
            (
                wrap(k, kx(x['nk'], x['rcm'], o['c']), x['bl'] if 'nobl' not in MUT else C(0), nu, i)
                if o
                else G(ck, 'wr', C(i))
            )
            for i, (x, o) in enumerate(zip(w['in'], P['ins']))
        ]
        ex = {}
        if LED == 'key':
            ke = (
                G(A.hk, 'ke', P['m'])
                if 'keplan' in MUT
                else (
                    k
                    if 'kek' in MUT
                    else G(A.hk, 'ke') if 'keconst' in MUT else G(nu, 'ke') if 'kenu' in MUT else G(ck, 'ke')
                )
            )
            ex['tg'], ex['ce'] = escrow(
                ke, nu, w, k, [o and kx(x['nk'], x['rcm'], o['c']) for x, o in zip(w['in'], P['ins'])]
            )
        s.box.rel.add(st)
        return dict(
            f=f,
            y=[Y[i] for i in range(f['n'])],
            B=P['B'],
            **ex,
            pt=[ports(o, v) for o, v in zip(w['ow'], [w['w'] - fee] + w['vo'])] if LED == 'pins' else [],
            nu=nu,
            wr=wr,
            ct=X(P['sig'], H('st', k)),
            pf=G(ck, 'proof'),
        )

    def Job(s, h, tip, l, fee):
        r = s.wit(h, tip, l, fee)
        return r and dict(f=s.P[h]['f'], w=r[1])

    def TellP(s, h, i):
        P = s.P[h]
        o = P['O'][P['idx'].index(i)]
        return dict(pk=o['pk'], v=o['v'], rcm=o['rcm'], **({'s': o['ns']} if 'tellns' in MUT else {}))

    def TellC(s, j, tip, i):
        o = s.scan(j, s.ch[tip]).get(i)
        return o and dict(pk=s.A[j].pk[o['u']], v=o['v'], rcm=o['rcm'])

    def List(s, j, tip, i, f):
        o = s.scan(j, s.ch[tip]).get(i)
        return o and dict(nf=name(s.y(j, o, f)))
