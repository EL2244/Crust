# sim.py: sees the leak, posted blocks and the coin table at symbols of the leak. No peek, no F, no Real.
from term import C, H, X, num, xi, encaps, pubk, vkof, sig
from pub import *

OFF = set()
pl = lambda *k: H('pl', xi('pl', *k))


def acct(y):
    sk = xi('sk', y)
    return dict(sk=sk, vk=vkof(sk), uw=C(0))


def own(d):  # owner record -> keys; no state
    if 'pk' in d:
        return dict(pk=d['pk'])
    y = d['o']
    a = dict(nk=xi('nk', y))
    if 'acct' in d:
        u = acct(d['acct'])
        a.update(bl=xi('bl', y), U=u)
        a['ak'] = ak(a['bl'], kd(u['vk'], u['uw']))
    else:
        a['ak'] = pl('ak', y)
    a['pk'] = pk(a['ak'], a['nk'])
    return a


def full(d):  # whole address record -> string
    return (
        d['str']
        if 'str' in d
        else (own(d)['pk'], pubk(xi('dk', d['d'])), 0, xi('lb', d['lb'][0]), xi('lb', d['lb'][1]))
    )


def chan(c):
    st = full(c['ad'])
    ct, K1 = encaps(st[1], xi('coin', c['ch']))
    return st, ct, chkey(st, c['z'], ct, K1)


class Sim:
    def __init__(s, box, gen):
        s.box = box
        s.ch = {0: gen}
        s.pay = {}
        s.R = {}
        s.Ri = {}
        s.P = {}
        s.ai = {}
        s.stm = {}
        s.m = {}

    def size(s):
        return tuple(map(len, (s.ch, s.pay, s.R, s.Ri, s.P, s.ai, s.stm, s.m, s.box.rel)))

    def note(s, d):  # a whole record of an honest address that may be paid
        if 'd' in d and 'o' in d:
            s.pay[d['d']] = d

    def rcm(s, r):
        return r[1] if r[0] == 'str' else s.R.get(r[1]) or xi('rcm', r[1])

    def opn(s, o):
        A = own(o['ad'])
        r = s.rcm(o['rcm'])
        a = o['a'][1] if o['a'][0] == 'str' else s.P[o['a'][1]]['f']['a']
        c = cm(ow(r, A['pk']), a, o['j'], o['v'])
        return dict(A=A, rcm=r, a=a, j=o['j'], v=o['v'], c=c, kx=kx(A['nk'], r, c))

    def Show(s, L):
        s.note(L)
        x = full(L)
        return {'pk': x[0], 'ek': x[1], 'lb': [x[3], x[4]]}

    def File(s, L):
        return frow(full(L)) if 'o' in L else dict(tg=[xi('row', L['row'], i) for i in range(5)])

    def View(s, L):
        s.note(L)
        return dict(dk=xi('dk', L['d']))

    def Pak(s, L):
        a = own(L)
        return dict(ak=a['ak'], nk=a['nk'])

    def Tell(s, L):
        o = L['note']
        return dict(pk=own(o['ad'])['pk'], v=o['v'], rcm=s.rcm(o['rcm']))

    def List(s, L):
        if 'note' in L:
            o = s.opn(L['note'])
            return dict(nf=name(ynf(o['kx'], o['c'], L['f'])))
        return dict(nf=name(pl('y', L['y'])))

    def plan(s, L):
        y = L['plan']
        if y in s.P:
            return s.P[y]
        n = L['n']
        op = L.get('open')
        ins = [s.opn(d['note']) if 'note' in d else None for d in L['slots']]
        d = L['out'][0]
        O = [ow(s.rcm(d['note']['rcm']), own(d['note']['ad'])['pk']) if 'note' in d else pl('ow', y, 0) if op else None]
        V = [None]
        pa = []
        shut = [0]
        th = xi('th', y)
        B = (
            Bof(th, O[0], op['w'], op['cap'], op['lm'], L['tp'][0], [o['c'] if o else C(0) for o in ins])
            if op
            else pl('B', y)
        )
        a = name(B)
        s.ai[a] = y
        for q, d in list(enumerate(L['out']))[1:]:
            if 'chan' in d:
                c = d['chan']
                s.note(c['ad'])
                st, ct, K = chan(c)
                v = d['note']['v']
                p = part(
                    K, a, q, 't' if c['i'] else 'f', tag(K, c['i']) if c['i'] else lbz(st, c['z']), ct, v, d['tx'], st
                )
                x = rc(K, a, q, p)
                sy = d['note']['rcm'][1]
                s.R[sy] = x
                s.Ri[x] = sy
                o = ow(x, st[0])
            else:
                u = lambda z: xi('x', y, q, z)
                k = d.get('kind', 't')
                if k == 'f' and 'd' in d:
                    st = full(dict(d['ad'], d=d['d']))
                    e = X(encaps(st[1], xi('coin', d['ch']))[0], mask(st, a, q))
                else:
                    e = u(3)
                if 'ad' in d:
                    s.note(d['ad'])
                t = xi('lb' if k == 'f' else 'tag', d['t'])
                p = (C(k), t, u(1), u(2), e, C(0) if k != 'f' else ckb(sa(st), a, q, t) if 'd' in d else u(4))
                shut.append(q)
                o = v = None
                if 'note' in d:
                    v = d['note']['v']
                    o = ow(s.rcm(d['note']['rcm']), own(d['note']['ad'])['pk'])
                elif op:
                    v = op['vo'][q - 1]
                    o = pl('ow', y, q)
            O.append(o)
            V.append(v)
            pa.append(p)
        cq = lambda q, v, sh: cm(O[q], a, q, v) if O[q] is not None else pl('cm', y, q, sh)
        f = dict(
            br=L['br'],
            n=n,
            vbal=L['vbal'],
            exp=L['exp'],
            tp=L['tp'],
            cm=[cq(q, V[q], 0) for q in range(1, n)],
            pa=pa,
            p0=(xi('r', y), xi('chk', y), xi('pw', y), xi('po', y) if L.get('post') else C(0))
            + tuple(
                xi('rec', y, q + 1, k) if q < n - 1 and pa[q][0] == C('f') else C(0) for q in range(3) for k in range(3)
            )
            + tuple(xi('kp', y, k) if L.get('kp') else C(0) for k in range(2)),
            a=a,
        )
        w = op['w'] if op else L['out'][0]['note']['v'] + L['fee'] if 'note' in L['out'][0] else None
        U = [o['A']['U'] for o in ins if o and 'U' in o['A']]
        U = U[0] if U else acct(('throw', y))
        m = txid(f)
        if op:
            s.m[m] = y
        s.P[y] = dict(f=f, B=B, th=th, ins=ins, O=O, V=V, w=w, U=U, sig=sig(U['sk'], m), cq=cq, op=op, shut=shut)
        return s.P[y]

    def form(s, L):
        P = s.plan(L)
        l = L['l']
        e = ix(l)
        p = pb(l)
        op = L.get('open')
        ss = {}
        Y = []
        for i, o in enumerate(P['ins']):
            if o:
                Y.append([ynf(o['kx'], o['c'], e + d) for d in range(p + 1)])
            elif op:
                ss[i] = xi('s', L['plan'], i, op.get('tr'))
                Y.append([ydm(ss[i], e + d) for d in range(p + 1)])
            else:
                Y.append([pl('y', x) for x in L['slots'][i]['y']])
        return (
            P,
            dict(
                P['f'],
                l=l,
                fee=L['fee'],
                cm0=P['cq'](0, (P['w'] or 0) - L['fee'], L['fee']),
                nf0=[name(y[0]) for y in Y],
                nf1=[name(y[1]) for y in Y] if p else [],
            ),
            Y,
            ss,
        )

    def Release(s, L):
        P, f, Y, ss = s.form(L)
        y = L['rel']
        k = xi('k', y)
        nu = xi('nu', y)
        rd = [o and 'bl' in o['A'] for o in P['ins']]
        r = dict(
            nu=nu,
            wr=[wrap(k, o['kx'], o['A']['bl'], nu, i) if rd[i] else xi('wr', y, i) for i, o in enumerate(P['ins'])],
            ct=X(P['sig'], H('st', k)) if any(rd) or P['op'] and 'kdeposit' not in OFF else xi('ct', y),
            pf=xi('pf', y),
        )
        # an open plan is proved with the true hash, so Sim needs a whole witness, clause 5 included
        if P['op']:
            c = next((c for c in s.ch.values() if c.t >= L['l'] and c.roots(L['l']) == L['roots']), None)
            if r['ct'] != X(P['sig'], H('st', k)) or c and not rel(c, f, s.Job(L)['w']):
                raise KeyError('no witness for an open plan')
        if LED == 'key':
            r.update(tg=xi('tg', y), ce=[xi('ce', y, i) for i in range(2 + 8 * f['n'])])
        st = (txid(f), f['l'], f['fee'], f['cm0'], tuple(f['nf0']), tuple(f['nf1']), L['roots'])
        s.box.rel.add(st)
        s.stm[st] = (y, L['plan'])
        return dict(f=f, y=Y, B=P['B'], **r)

    def Job(s, L):
        P, f, Y, ss = s.form(L)
        op = L['open']
        l = L['l']
        b = (
            dict(zip([o['c'] for o in P['ins'] if o], op['b']))
            if 'b' in op
            else dict(next(c for c in s.ch.values() if c.t == l and c.roots(l) == L['roots']).lv)
        )
        U = P['U']
        return dict(
            f=P['f'],
            w=dict(
                vk=U['vk'],
                uw=U['uw'],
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
                                b=b[o['c']],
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
            r = dict(kind='c', fee=f['fee'])
            if st in s.stm:
                r.update(kind='a', rel=s.stm[st][0])
            elif st[0] in s.m:
                r.update(kind='b', plan=s.m[st[0]])
            elif f['a'] in s.ai and s.P[s.ai[f['a']]]['op']:
                y = s.ai[f['a']]
                g = s.P[y]['f']
                r.update(
                    kind='t',
                    plan=y,
                    keep=[
                        q
                        for q in s.P[y]['shut']
                        if 'keep' not in OFF
                        and q < f['n']
                        and (
                            (f['pa'][q - 1], f['cm'][q - 1]) == (g['pa'][q - 1], g['cm'][q - 1])
                            if q
                            else f['p0'] == g['p0']
                        )
                    ],
                )
            out.append(r)
        cr = {}
        for i, (y, v, x, tx, n, lf, K, f, q, t) in resync(
            c, {y: (full(d), xi('dk', y)) for y, d in s.pay.items()}, 'ordered' in OFF
        ).items():
            cr[i] = (
                y,
                ('sym', s.Ri[x]) if x in s.Ri and 'rmap' not in OFF else ('str', x),
                v,
                ('sym', s.ai[f['a']]) if f['a'] in s.ai and 'amap' not in OFF else ('str', f['a']),
                q,
                tx,
                n,
                lf,
                K,
                t,
            )
        return dict(valid=True, forms=out, cr=cr)
