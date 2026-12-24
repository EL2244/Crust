# Simulator: sees the leak, posted blocks and its own strings. No peek, no F, no Real.
from term import C, H, X, num, fresh, enc, dec, pubk, vkof, sig
from pub import (
    ix,
    pb,
    name,
    kd,
    ak,
    pk,
    ow,
    cm,
    kx,
    ynf,
    Bof,
    txid,
    eta,
    wrap,
    stm,
    firsts,
    ydm,
    MAXV,
    oh,
    owt,
    ports,
    cmp_,
    aof,
    vx,
    LED,
    FORM,
    rd,
    trial,
    PM,
)

OFF = set()


class Sim:
    def __init__(s, box, padcoin, gen):
        s.box = box
        s.coin = padcoin
        s.ch = {0: gen}
        s.A = {}
        s.U = {}
        s.R = {}
        s.Ri = {}
        s.P = {}
        s.ai = {}
        s.Y = {}
        s.rel = {}
        s.stm = {}
        s.m = {}
        s.ent = {}
        s.eta = {}
        s.pad = {}
        s.ns = {}

    def strings(s):
        return [(y, (a['pk'], a['ek'], 0)) for y, a in s.A.items()]

    pl = staticmethod(lambda: H('pl', fresh()))

    def acct(s, y):
        if y not in s.U:
            sk = fresh()
            s.U[y] = dict(sk=sk, vk=vkof(sk))
        return s.U[y]

    def ad(s, d):
        if 'str' in d:
            return dict(pk=d['str'][0], ek=d['str'][1], b=d['str'][2], Z=1)
        if d['s'] not in s.A:
            a = dict(nk=fresh(), dk=fresh(), od=d['marks']['dk'])
            if 'acct' in d:
                u = s.acct(d['acct'])
                a.update(bl=fresh(), U=u)
                a['ak'] = ak(a['bl'], kd(u['vk'], C(0)))
            else:
                a['ak'] = s.pl()
            a.update(pk=pk(a['ak'], a['nk']), ek=pubk(a['dk']))
            s.A[d['s']] = a
        return s.A[d['s']]

    def rcm(s, r):
        if r[0] == 'str':
            return r[1]
        if r[1] not in s.R:
            s.R[r[1]] = fresh()
            s.Ri[s.R[r[1]]] = r[1]
        return s.R[r[1]]

    def opn(s, o):
        A = s.ad(o['ad'])
        r = s.rcm(o['rcm'])
        a = o['a'][1] if o['a'][0] == 'str' else s.P[o['a'][1]]['f']['a']
        c = cm(ow(r, A['pk']), a, o['j'], o['v'])
        return dict(A=A, rcm=r, a=a, j=o['j'], v=o['v'], c=c, kx=kx(A['nk'], r, c))

    def y(s, y):
        if y not in s.Y:
            s.Y[y] = s.pl()
        return s.Y[y]

    def Show(s, L):
        a = s.ad(L)
        a['od'] = 1
        return dict(pk=a['pk'], ek=a['ek'])

    def View(s, L):
        return dict(dk=s.ad(L)['dk'])

    def Pak(s, L):
        a = s.ad(L)
        return dict(ak=a['ak'], nk=a['nk'])

    def Tell(s, L):
        o = L['note']
        return dict(
            pk=s.ad(o['ad'])['pk'],
            v=o['v'],
            rcm=s.rcm(o['rcm']),
            **({'s': s.ns.setdefault(o['rcm'], fresh())} if 'tellns' in PM and L.get('P') else {}),
        )

    def List(s, L):
        if 'note' in L:
            o = s.opn(L['note'])
            return dict(nf=name(ynf(o['kx'], o['c'], L['f'])))
        return dict(nf=name(s.y(L['y'])))

    def plan(s, L):
        y = L['plan']
        if y in s.P:
            return s.P[y]
        n = L['n']
        op = L.get('open')
        ins = [s.opn(d['note']) if 'note' in d else None for d in L['slots']]
        O = []
        V = []
        ent = []
        Z = []
        late = {}
        for q, d in enumerate(L['out']):
            o = v = None
            e = (fresh(), fresh())
            z = 0
            if d:
                A = s.ad(d['note']['ad'])
                v = d['note']['v']
                z = A.get('Z', 0)
                if 'tx' in d:
                    r = fresh()
                    e = enc(A['ek'], fresh(), C(v), r, d['tx'])
                    late[q] = (A, r, d['note']['rcm'])
                else:
                    o = ow(s.rcm(d['note']['rcm']), A['pk'])
            elif op:
                o = oh(owt(fresh(), fresh(), fresh()), fresh()) if LED == 'pins' else s.pl()
                v = op['vo'][q - 1] if q else None
            O.append(o)
            V.append(v)
            ent.append(e)
            Z.append(z)
            if q and q not in late:
                s.ent[e] = (y, q)
        th = fresh()
        B = (
            Bof(th, O[0], op['w'], op['cap'], op['lm'], L['tp'][0], [o['c'] if o else C(0) for o in ins])
            if op
            else H('Bt', *[fresh() for _ in range(n + 2)]) if LED == 'pins' else s.pl()
        )
        FP = [(owt(fresh(), fresh(), fresh()), fresh(), fresh()) for _ in range(n)]
        pt = lambda q, v, sh: ports(O[q], v) if O[q] is not None else (FP[q][0], FP[q][1], vx(FP[q][2], sh))
        a = aof(B, *pt(0, 0, 0)[:2], L['tp'][0], n) if LED == 'pins' else name(B)
        s.ai[a] = y
        for q, (A, r, sy) in late.items():
            x = rd(r, a, q, A['ek'], A.get('b', 0))
            s.R[sy[1]] = x
            s.Ri[x] = sy[1]
            s.ns[sy] = r
            O[q] = ow(x, A['pk'])
        c0 = {}
        cq = (
            (lambda q, v, sh: cmp_(pt(q, v, sh), a, q))
            if LED == 'pins'
            else (lambda q, v, sh: cm(O[q], a, q, v) if O[q] is not None else c0.setdefault((q, sh), s.pl()))
        )
        f = dict(
            br=L['br'],
            n=n,
            vbal=L['vbal'],
            exp=L['exp'],
            tp=L['tp'],
            cm=[cq(q, V[q], 0) for q in range(1, n)],
            ent=ent[1:],
            pe=fresh(),
            a=a,
        )
        w = op['w'] if op else V[0] + L['fee'] if L['out'][0] else None
        a0 = L['out'][0]['note']['ad']['s'] if L['out'][0] else op['chg']['s'] if op and 'chg' in op else None
        if op and 'chg' in op:
            s.ad(op['chg'])
        if a0:
            s.eta[eta(f)] = (y, a0)
            s.pad[(a0, a)] = X(f['pe'], C(w))
        U = [o['A']['U'] for o in ins if o and 'U' in o['A']]
        U = U[0] if U else s.acct(('throw', y))
        m = txid(f)
        if op:
            s.m[m] = y
        s.P[y] = dict(f=f, B=B, th=th, ins=ins, O=O, V=V, Z=Z, w=w, U=U, sig=sig(U['sk'], m), pt=pt, cq=cq, op=op, s={})
        return s.P[y]

    def form(s, L):
        P = s.plan(L)
        l = L['l']
        e = ix(l)
        p = pb(l)
        n = L['n']
        op = L.get('open')
        Y = {}
        ss = {}
        for i, o in enumerate(P['ins']):
            if o:
                Y[i] = [ynf(o['kx'], o['c'], e + d) for d in range(p + 1)]
            elif not op:
                Y[i] = [s.y(x) for x in L['slots'][i]['y']]
        if op:
            c = s.ch[op['tip']]
            ss = firsts(
                c,
                l,
                [i for i in range(n) if i not in Y],
                lambda i, t: P['s'].setdefault((i, t), fresh()),
                [name(x) for v in Y.values() for x in v],
            )
            for i in ss:
                Y[i] = [ydm(ss[i], e + d) for d in range(p + 1)]
        P['p0'] = LED == 'pins' and P['pt'](0, (P['w'] or 0) - L['fee'], -L['fee'])
        c0 = P['cq'](0, (P['w'] or 0) - L['fee'], -L['fee'])
        return (
            P,
            dict(
                P['f'],
                l=l,
                fee=L['fee'],
                cm0=c0,
                nf0=[name(Y[i][0]) for i in range(n)],
                nf1=[name(Y[i][1]) for i in range(n)] if p else [],
            ),
            Y,
            ss,
        )

    def Release(s, L):
        P, f, Y, ss = s.form(L)
        key = (L['rel'], tuple(sorted(ss.items())))
        if key not in s.rel:
            k = fresh()
            nu = fresh()
            rd_ = [o and 'bl' in o['A'] for o in P['ins']]
            s.rel[key] = dict(
                nu=nu,
                wr=[wrap(k, o['kx'], o['A']['bl'], nu, i) if rd_[i] else fresh() for i, o in enumerate(P['ins'])],
                ct=X(P['sig'], H('st', k)) if any(rd_) else fresh(),
                pf=fresh(),
            )
            if LED == 'key':
                s.rel[key].update(tg=fresh(), ce=[fresh() for _ in range(4 + 8 * f['n'] - 2 * ('longkey' in PM))])
        st = (txid(f), f['l'], f['fee'], f['cm0'], tuple(f['nf0']), tuple(f['nf1']), L['roots'])
        s.box.rel.add(st)
        s.stm[st] = (L['rel'], L['plan'])
        return dict(
            f=f,
            y=[Y[i] for i in range(f['n'])],
            B=P['B'],
            pt=[P['p0']] + [P['pt'](q, P['V'][q], 0) for q in range(1, f['n'])] if LED == 'pins' else [],
            **s.rel[key],
        )

    def Job(s, L):
        P, f, Y, ss = s.form(L)
        op = L['open']
        b = dict(s.ch[op['tip']].lv)
        U = P['U']
        return dict(
            f=P['f'],
            w=dict(
                vk=U['vk'],
                uw=C(0),
                sig=P['sig'],
                th=P['th'],
                w=op['w'],
                cap=op['cap'],
                lm=op['lm'],
                ow=P['O'],
                vo=P['V'][1:],
                **{
                    'in': [
                        (
                            dict(
                                re=1,
                                bl=o['A']['bl'],
                                nk=o['A']['nk'],
                                rcm=o['rcm'],
                                v=o['v'],
                                a=o['a'],
                                j=o['j'],
                                b=b.get(o['c'], -1),
                            )
                            if o
                            else dict(re=0, s=ss[i])
                        )
                        for i, o in enumerate(P['ins'])
                    ]
                },
            ),
        )

    def Read(s, bid, par, forms, c):
        if c is None:
            return dict(valid=False)
        s.ch[bid] = c
        out = []
        for f in forms:
            st = stm(s.ch[par], f)
            r = dict(kind='c', fee=f['fee'], cr=[])
            P = None
            if st in s.stm:
                r.update(kind='a', rel=s.stm[st][0])
                P = s.P[s.stm[st][1]]
            elif st[0] in s.m:
                r.update(kind='b', plan=s.m[st[0]])
                P = s.P[r['plan']]
            elif f['a'] in s.ai and s.P[s.ai[f['a']]]['op'] and 'plainF' not in OFF:
                r.update(kind='t', plan=s.ai[f['a']], keep=[])
            a = ('sym', s.ai[f['a']]) if f['a'] in s.ai else ('str', f['a'])
            for q in range(1, f['n']):
                e = f['ent'][q - 1]
                if P and not P['Z'][q]:
                    continue
                if e in s.ent:
                    y, q0 = s.ent[e]
                    o = s.P[y]['O'][q0]
                    if 'plainF' not in OFF:
                        if (
                            r['kind'] == 't'
                            and (y, q0) == (r['plan'], q)
                            and s.P[y]['f']['cm'][q - 1] == f['cm'][q - 1]
                            and 'keep' not in OFF
                        ):
                            r['keep'].append(q)
                        continue
                    if o is not None and cm(o, f['a'], q, s.P[y]['V'][q0]) == f['cm'][q - 1]:
                        r['cr'].append((q, ('ow', y, q0), s.P[y]['V'][q0], a, 'copied'))
                    continue
                for y in list(s.A):
                    A = s.A[y]
                    d = trial(A['dk'], e, f['a'], q) if A['od'] or FORM != 'seed' else None
                    if (
                        d
                        and num(d[0]) is not None
                        and 0 <= num(d[0]) < MAXV
                        and cm(ow(d[1], A['pk']), f['a'], q, num(d[0])) == f['cm'][q - 1]
                    ):
                        r['cr'].append(
                            (q, ('ad', y, ('sym', s.Ri[d[1]]) if d[1] in s.Ri else ('str', d[1])), num(d[0]), a, d[2])
                        )
            if 'nopad' in OFF:
                if r['kind'] == 't' and (eta(f), f['pe']) == (eta(s.P[r['plan']]['f']), s.P[r['plan']]['f']['pe']):
                    r['keep'].append(0)
            elif not P and eta(f) in s.eta:
                y, a0 = s.eta[eta(f)]
                if (a0, f['a']) not in s.pad:
                    s.pad[(a0, f['a'])] = s.coin(a0, f['a'])
                w = num(X(f['pe'], s.pad[(a0, f['a'])]))
                if (
                    w is not None
                    and 0 <= w - f['fee'] < MAXV
                    and cm(s.P[y]['O'][0], f['a'], 0, w - f['fee']) == f['cm0']
                ):
                    if r['kind'] == 't' and y == r['plan']:
                        r['keep'].append(0)
                    else:
                        r['cr'].append((0, ('ow', y, 0), w - f['fee'], a, 'copied'))
            out.append(r)
        return dict(valid=True, forms=out)
