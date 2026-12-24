# func.py: the functionality F' and the leak L'; Ideal = F' + Sim + public validator
from term import C, xi, encaps, pubk
from pub import *
import sim as SM, collections

CUT = set()
DROP = set()


class Refuse(Exception):
    pass


class Ideal:
    def __init__(s, U, marks):
        s.mk = dict(marks)
        s.S = {}
        s.inv = {}
        s.show = {}
        s.pay = set()
        s.P = {}
        s.H = {}
        s.box = Box()
        s.ch = {0: Ch()}
        s.quiet = 0
        s.st = {0: dict(ca={}, cr={}, sp={}, mn=set(), fm=set())}
        s.inL = set()
        s.first = {}
        s.cmof = {}
        s.rm = {}
        s.R = {}
        s.ct = collections.Counter()
        s.sim = SM.Sim(s.box, s.ch[0])
        s.oL = set()
        s.st['s'] = dict(cr={})
        s.c0 = {}

    def sym(s, k):
        if k not in s.S:
            s.S[k] = len(s.S) + 1
            s.inv[s.S[k]] = k
        return s.S[k]

    def new(s):
        return s.sym(('new', len(s.S)))

    acc = lambda s, A: A[1] if A[0] == 'A' else s.P[A[1]]['j']
    m = lambda s, A: s.mk[A[1:]] if A[0] == 'A' else s.P[A[1]]['cm']

    def ow_(s, A, inner=0):  # owner symbol
        if A[0] == 'Z':
            return dict(pk=A[1])
        d = dict(o=s.sym(('O', A) if A[0] == 'A' or 'onechg' not in DROP else ('O', s.acc(A))))
        if s.m(A)['bl'] and 'acct' not in DROP:
            d['acct'] = s.sym(('U', s.acc(A)))
        if not s.quiet:
            s.oL.add(A)
        if not inner and A[0] == 'A' and s.m(A)['sa']:
            return s.whole(A)
        return d

    def whole(s, A):  # both symbols and the labels
        if A[0] == 'Z':
            return dict(str=A[1:])
        d = dict(s.ow_(A, 1), d=s.sym(('D', A)), lb=[s.sym(('B', A, z)) for z in (0, 1)])
        if not s.quiet:
            s.pay.add(A)
            s.show[SM.full(d)] = A
            s.sim.note(d)
        return d

    co = lambda s, A: A[0] == 'Z' or s.m(A)['dk']  # channel open

    def ro(s, r):
        return r[0] == 'S' or s.rm[r]

    def so(s, x):
        return ('str', x[1]) if x[0] == 'S' else ('sym', s.sym(x))

    def nt(s, o):
        return dict(ad=s.ow_(o[0]), rcm=s.so(o[1]), v=o[2], a=s.so(o[3]), j=o[4])

    def Show(s, j, u):
        return s.sim.Show(s.whole(('A', j, u)))

    def File(s, j, u):
        A = ('A', j, u)
        return s.sim.File(s.whole(A) if s.m(A)['sa'] else dict(row=s.sym(('W', A)) if 'row' not in DROP else s.new()))

    def View(s, j, u):
        return s.sim.View(s.whole(('A', j, u)))

    def Pak(s, j, u):
        return s.sim.Pak(s.ow_(('A', j, u)))

    def PakC(s, h):
        return s.sim.Pak(s.ow_(('C', s.H[h])))

    def Post(s, bid, par, forms, evs):
        c = post(s.ch[par], forms, evs, s.box, bid)
        rd = s.sim.Read(bid, par, forms, c)
        if not rd['valid']:
            return False
        s.ch[bid] = c
        o = s.st[par]
        st = dict(ca=dict(o['ca']), sp=dict(o['sp']), mn=set(o['mn']), fm=set(o['fm']))
        i0 = len(s.ch[par].lv)
        t = s.ch[par].t
        for f, r in zip(forms, rd['forms']):
            n = f['n']
            keep = ()
            if r['kind'] != 'c':
                k = s.R[r['rel']] if r['kind'] == 'a' else s.inv[r['plan']]
                P = s.P[k]
                I = P['I']
                if r['kind'] != 'a' and not (P['open'] and k in s.inL and r['fee'] <= I['cap'] and f['l'] <= I['lm']):
                    raise Refuse(r['kind'])
                if k in st['fm']:
                    raise Refuse('second')
                st['fm'].add(k)
                s.ct['kind ' + r['kind'] + (' real' if any(P['ins']) else ' deposit')] += 1
                if r['kind'] == 't':
                    if any(P['ins']) or n != I['n'] or not f['tp'][0] == I['tp'][0] != 0:
                        raise Refuse('t')
                    keep = r['keep']
                    s.ct['kept'] += len(keep)
                else:
                    if any(x in st['sp'] for x in P['ins'] if x):
                        raise Refuse('spent')
                    s.ct['spent uncredited'] += any(x and x not in [y[0] for y in o['cr'].values()] for x in P['ins'])
                    st['mn'].add(k)
                    st['sp'].update({x: t for x in P['ins'] if x})
                    keep = range(n)
                for q in keep:
                    x = P['O'][q - 1] if q else (('C', k), None, None, I['w'] - r['fee'], I['post'])
                    if not x:
                        st['ca'][i0 + q - 1] = None
                    elif x[0][0] != 'Z':
                        st['ca'][i0 + (q - 1 if q else n - 1)] = (
                            (x[0], ('R', k, q), x[3], k, q),
                            x[4],
                            t,
                            x[2],
                            q and (P['j'], x[0], x[1]),
                        )
            i0 += n
        ls = {}
        cr = {}
        for i, x in sorted(st['ca'].items()):
            if x and x[3] == 0:
                ls.setdefault(x[4], i)
        kps = [
            (i, s.P[x[0][3]]['kp'])
            for i, x in sorted(st['ca'].items())
            if x and not x[0][4] and s.P[x[0][3]]['kp'] and 'nokp' not in CUT
        ]
        for i, (A, ky) in kps:
            if ky[0] != 'K':
                s.ct['post lists closed'] += ky not in ls
                ls.setdefault(ky, i)
        s.quiet = 1
        ad = {A: (SM.full(s.whole(A)), C('none')) for i, (A, ky) in kps if ky[0] == 'K'}
        s.quiet = 0
        for i, (A, v, x, tx, n, lf, K, f, q, t0) in resync(
            c, ad, False, [(ky[1], A, i) for i, (A, ky) in kps if ky[0] == 'K']
        ).items():
            if i not in rd['cr'] and n and 'nokpopen' not in CUT:
                s.ct['post lists open'] += 1
                rd['cr'][i] = (
                    s.sym(('D', A)),
                    ('sym', s.sim.Ri[x]) if x in s.sim.Ri else ('str', x),
                    v,
                    ('sym', s.sim.ai[f['a']]) if f['a'] in s.sim.ai else ('str', f['a']),
                    q,
                    tx,
                    n,
                    lf,
                    K,
                    t0,
                )
        for i, x in st['ca'].items():
            if x and (not x[4] or x[4] in ls or 'nolist' in CUT) and not ('ordered' in CUT and x[4] and ls[x[4]] > i):
                cr[i] = x[:4] + (x[4] and ls.get(x[4]) if x[4] else None, x[4])
            elif x:
                s.ct['thin unlisted'] += 1
        for i, (y, rc_, v, a, q, tx, n, lf, K, t0) in rd['cr'].items():
            A = s.inv[y][1]
            z = (
                A,
                ('S', rc_[1]) if rc_[0] == 'str' else s.inv[rc_[1]],
                v,
                ('S', a[1]) if a[0] == 'str' else s.inv[a[1]],
                q,
            )
            if A not in s.pay:
                raise Refuse('unpayable')
            if i in st['ca']:
                x = st['ca'][i]
                if not (x and x[4] and s.co(A) and x[:4] == (z, tx, t0, n)):
                    raise Refuse('slot')
                s.ct['open thin by report'] += i not in cr
            else:
                s.ct['cr foreign ' + ('thin' if n else 'fat') + (' late' if lf > i else '')] += 1
            cr[i] = (z, tx, t0, n, lf, ('K', K))
        for i, x in cr.items():
            if x[5] and x[5][0] != 'K' and s.co(x[0][0]):
                raise Refuse('open output unreported')
            y = c.lv[i][0]
            if s.first.setdefault(y, x[0]) != x[0] or s.cmof.setdefault(x[0], y) != y:
                raise Refuse('other tuple')
            s.ct['late listing'] += bool(x[3]) and x[4] is not None and x[4] > i
        if len({x[0] for x in cr.values()}) < len(cr):
            raise Refuse('tuple twice')
        st['cr'] = cr
        s.st[bid] = st
        return True

    def Fake(s, fid, *a):
        s.ch[fid] = fake(s.ch[a[0]], *a[1:])
        return True

    def copy(s, c, i):  # a whole copy of an honest output in L on a closed channel: (plan, output)
        t, f, q = rowat(c, i)
        y = s.sim.ai.get(f['a'])
        g = y and s.sim.P[y]['f']
        if q and y and q < g['n'] and (f['pa'][q - 1], f['cm'][q - 1]) == (g['pa'][q - 1], g['cm'][q - 1]):
            k = s.inv[y]
            x = s.P[k]['O'][q - 1]
            return x and not s.co(x[0]) and (k, x, (s.P[k]['j'], x[0], x[1]))

    def serve(s, j, fid, i, k):
        c = s.ch[fid]
        t, f, q = rowat(c, i)
        y = s.sim.ai.get(f['a'])
        if not q:
            if not y or f['p0'] != s.sim.P[y]['f']['p0']:
                return
            p = s.inv[y]
            P = s.P[p]
            v = P['I']['w'] - f['fee']
            o = s.sim.P[y]['O'][0]
            a = 'nocopy' not in CUT and (
                s.c0.get((p, f['fee'])) == f['cm0'] or 'anyfee' in CUT and f['cm0'] in s.c0.values()
            )
            b = 'noowner' not in CUT and o is not None and 0 <= v < MAXV and cm(o, f['a'], 0, v) == f['cm0']
            s.ct['served change by open ow only'] += bool(b and not a and P['j'] == j)
            return (a or b) and P['j'] == j and ((('C', p), ('R', p, 0), v, p, 0), P['I']['post'], t, None, None, 0)
        kp = not rowat(c, k)[2] and 'nokps' not in CUT and s.serve(j, fid, k, k)
        kp = kp and s.P[kp[0][3]]['kp']
        x = s.copy(c, i)
        if x and kp and kp[1] == x[2] and x[1][2]:
            s.ct['served by post, closed'] += 1
            p, o, ch = x
            return ((o[0], ('R', p, q), o[3], p, q), o[4], t, o[2], k, ch)
        if x and 'nocopy' not in CUT:
            p, o, ch = x
            z = s.copy(c, k)
            return (
                o[0][1] == j
                and (not o[2] or 'nopair' in CUT or z and z[2] == ch and not z[1][2])
                and ((o[0], ('R', p, q), o[3], p, q), o[4], t, o[2], k, ch)
            )
        x = 'notrial' not in CUT and light(
            c,
            i,
            k,
            {y: (SM.full(d), xi('dk', y)) for y, d in s.sim.pay.items() if s.inv[y][1][1] == j},
            [(kp[1][1], s.sym(('D', kp[0])), k)] if kp and kp[1][0] == 'K' else [],
        )
        s.ct['served by post, open'] += bool(x and kp and x[4])
        if x:
            y_, v, r, tx, n, lf, K = x[:7]
            return (
                (
                    s.inv[y_][1],
                    s.inv[s.sim.Ri[r]] if r in s.sim.Ri else ('S', r),
                    v,
                    s.inv[y] if y else ('S', f['a']),
                    q,
                ),
                tx,
                t,
                n,
                k,
                ('K', K),
            )

    def Serve(s, n, j, fid, i, k):
        z = s.sim.size()
        x = s.serve(j, fid, i, k)
        assert z == s.sim.size()
        if not x:
            return None
        y = s.ch[fid].lv[i][0]
        s.ct[
            'served '
            + ('chg' if not x[5] else 'trial' if x[5][0] == 'K' else 'thin copy' if x[3] else 'fat copy')
            + (' new' if x[0] not in s.cmof else '')
        ] += 1
        if s.first.setdefault(y, x[0]) != x[0] or s.cmof.setdefault(x[0], y) != y:
            raise Refuse('other tuple')
        s.st['s']['cr'][n] = x
        return dict(u=x[0][0][2] if x[5] else 'c', v=x[0][2], i=x[3], tg=x[1])

    def nm(s, o, f):
        s.quiet = 1
        L = dict(y=s.sym(('Y', o, f)))
        if s.m(o[0])['nk'] and s.ro(o[1]):
            L.update(note=s.nt(o), f=f)
        s.quiet = 0
        return s.sim.List(L)['nf']

    def Scan(s, j, tip):
        st = s.st[tip]
        return [
            (
                i,
                o[0][2] if o[0][0] == 'A' else 'c',
                o[2],
                tx,
                o not in st['sp'],
                n,
                lf,
                (
                    [
                        (x[0][1:] if x[0][0] == 'A' else 'Z', x[1], q)
                        for q, x in enumerate(s.P[o[3]]['O'])
                        if x and not x[2]
                    ]
                    if o[0][0] == 'C'
                    else []
                ),
            )
            for i, (o, tx, t, n, lf, ch) in sorted(st['cr'].items())
            if s.acc(o[0]) == j
        ]

    def note(s, j, tip, i):
        x = s.st[tip]['cr'].get(i)
        return x[0] if x and s.acc(x[0][0]) == j else None

    def adr(s, ad):
        return ('A',) + ad[1:] if ad[0] == 'sym' else s.show.get(ad[1:]) or ('Z',) + ad[1:]

    def canopen(s, ins):
        return all(s.ro(o[1]) and s.m(o[0])['bl'] for o in ins)

    def Plan(s, h, j, tip, I, fr, bd, perm, marks):
        ins = [s.note(j, b, i) for b, i in I['in']]
        outs = [(s.adr(o[0]),) + o[1:] for o in I['out']]
        n = I['n']
        if (
            None in ins
            or len(set(ins)) < len(ins)
            or any(o[0][0] == 'Z' and not ekok(o[0][3]) for o in outs)
            or not valid(I, [o[2] for o in ins])
        ):
            return False
        if 'tipplan' in CUT and any(o in s.st[tip]['sp'] for o in ins):
            return False
        kp = I.get('kp') and s.st[I['kp'][0]]['cr'].get(I['kp'][1])
        if I.get('kp') and not (kp and kp[5] and s.acc(kp[0][0]) == j):
            return False
        kp = kp and (kp[0][0], kp[5])
        br = branch(s.ch[tip].t)
        k = (
            'P',
            j,
            br,
            bd,
            fr,
            bool(marks['plan']),
            kp,
            (
                n,
                I['vbal'],
                I['exp'],
                I['tp'],
                I['w'],
                I['cap'],
                I['lm'],
                I['pt'],
                I['post'] if 'p.post' not in DROP else I['post'] == C(None),
            ),
            tuple(ins),
            tuple(outs) if 'p.zi' not in DROP else tuple(o[:1] + o[3:] for o in outs),
        )
        s.H[h] = k
        if k not in s.P:
            pi, po = perm
            O = [outs[i] if i < len(outs) else None for i in po]
            s.P[k] = dict(
                kp=kp,
                j=j,
                br=br,
                I=I,
                ins=[(ins + [None] * n)[i] for i in pi],
                O=O,
                idx=list(po),
                open=marks['plan'] and s.canopen(ins),
                cm=marks['chg'],
                no=len(outs),
            )
            s.rm[('R', k, 0)] = bool(marks['rcm'][0])
            for q, x in enumerate(O):
                if x:
                    s.rm[('R', k, q + 1)] = bool(marks['rcm'][q + 1] or s.co(x[0]))
        return True

    def row(s, h, tip, l, fee, tr, pc):
        k = s.H[h]
        P = s.P[k]
        I = P['I']
        st = s.st.get(tip) or dict(sp={}, mn=(), cr={})
        c = s.ch[tip]
        j = P['j']
        if not (0 <= l <= c.t < l + LIFE and l <= I['lm'] and 0 < fee <= I['cap']):
            return None
        e = ix(l)
        ns = [o for o in P['ins'] if o]
        pl = places(c, l, [s.cmof[o] for o in ns], pc & 1)
        if pl is None or any(o in st['sp'] and st['sp'][o] // E < e for o in ns):
            return None
        if (
            c.fake
            and 'nonames' not in CUT
            and any(s.nm(o, g) in c.anc[l].F.get(g, ()) for o, x in zip(ns, pl) for g in range(x[1], e))
        ):
            s.ct['fake spent'] += 1
            return None
        s.ct['on fake roots' + (' real' if ns else '')] += c.anc[l].fake
        s.pl = (
            tuple(x['places' in DROP] for x in pl),
            pc >> 1 if c.anc[l].zid and any(x[1] < e for x in pl) and 'reads' not in DROP else 0,
        )
        if 'tiplive' in CUT and (k in st['mn'] or any(o in st['sp'] for o in P['ins'])):
            return None
        if 'tipcred' in CUT and any(o and o not in [x[0] for x in st['cr'].values()] for o in P['ins']):
            return None
        s.ct['rel of mined plan'] += k in st['mn']
        s.ct['rel of spent note'] += k not in st['mn'] and any(o in st['sp'] for o in P['ins'])
        L = dict(
            br=P['br'],
            n=I['n'],
            vbal=I['vbal'],
            exp=I['exp'],
            tp=I['tp'],
            fee=fee,
            l=l,
            plan=s.sym(k),
            slots=[],
            out=[],
            roots=c.roots(l),
            kp=bool(P['kp']),
            post=I['post'] != C(None) and 'post' not in DROP,
        )
        s.inL.add(k)
        for i, o in enumerate(P['ins']):
            d = dict(
                y=[
                    s.sym(('Y', o, f) if o else ('Y', k, i, tr * ('y.tr' not in DROP), f))
                    for f in range(e, e + pb(l) + 1)
                ]
            )
            if o and s.m(o[0])['nk'] and s.ro(o[1]):
                d['note'] = s.nt(o)
            L['slots'].append(d)
        for q, x in enumerate([(('C', k), None, None, I['w'] - fee, None)] + P['O']):
            d = {}
            if x and s.rm[('R', k, q)]:
                d['note'] = s.nt((x[0], ('R', k, q), x[3], k, q))
            if q and not x:
                d['t'] = s.sym(
                    ('T', j, I['pt'])
                    if I['pt'] is not None and P['idx'][q - 1] == P['no'] and 'pt' not in DROP
                    else ('T', k, q)
                )
            elif q:
                A, z, i = x[:3]
                ch = (j, A, z)
                if s.co(A):
                    d.update(
                        chan=dict(
                            ad=s.whole(A), ch=s.sym(('H', ch) if 'och' not in DROP else ('H', k, q)), z=z % 2, i=i
                        ),
                        tx=x[4],
                    )
                elif i:
                    d['t'] = s.sym(('T', ch, i) if 'tag' not in DROP else ('T', k, q))
                else:
                    d['t'] = s.sym(('B', A, z % 2 if 'saltlb' not in DROP else z) if 'lb' not in DROP else ('B', k, q))
                    if 'kind' not in DROP:
                        d['kind'] = 'f'
                    if s.m(A)['sa']:
                        d.update(
                            d=s.sym(('D', A) if 'd' not in DROP else ('D', k, q)),
                            ch=s.sym(('H', ch) if 'ch' not in DROP else ('H', k, q)),
                        )
                        d['ad'] = s.whole(A)
            L['out'].append(d)
        if P['open']:
            L['open'] = dict(
                w=I['w'],
                cap=I['cap'],
                lm=I['lm'],
                vo=[x[3] if x else 0 for x in P['O']],
                **({} if 'o.tr' in DROP else dict(tr=tr)),
                **({} if 'o.era' in DROP else dict(b=[x[1] for x in pl])),
            )
        return L

    def Release(s, h, tip, l, fee, fr, bd, tr, pc=0):
        L = s.row(h, tip, l, fee, tr, pc)
        if L is None:
            return None
        P = s.P[s.H[h]]
        L['rel'] = s.sym(
            (
                'L',
                s.H[h],
                l,
                L['roots'],
                fee,
                bd,
                fr,
                tr if (not all(P['ins']) or 'trall' in CUT) and 'r.tr' not in DROP else 0,
                s.pl,
            )
        )
        s.R[L['rel']] = s.H[h]
        r = s.sim.Release(L)
        s.c0[(s.H[h], fee)] = r['f']['cm0']
        return r

    def Job(s, h, tip, l, fee, tr, pc=0):
        L = s.row(h, tip, l, fee, tr, pc)
        return L and s.sim.Job(L)

    def TellP(s, h, i):
        k = s.H[h]
        P = s.P[k]
        q = P['idx'].index(i) + 1
        x = P['O'][q - 1]
        return s.sim.Tell(dict(note=s.nt((x[0], ('R', k, q), x[3], k, q))))

    def TellC(s, j, tip, i):
        o = s.note(j, tip, i)
        return o and s.sim.Tell(dict(note=s.nt(o)))

    def List(s, j, tip, i, f):
        o = s.note(j, tip, i)
        if o is None:
            return None
        L = dict(y=s.sym(('Y', o, f)))
        if s.m(o[0])['nk'] and s.ro(o[1]):
            L.update(note=s.nt(o), f=f)
        return s.sim.List(L)

    def Peek(s, *a):  # no leak: Sim's state, shown, payable and inL are untouched
        z = (s.sim.size(), len(s.pay), len(s.show), len(s.inL), len(s.oL))
        s.quiet = 1
        try:
            r = s.peek(*a)
        finally:
            s.quiet = 0
        assert z == (s.sim.size(), len(s.pay), len(s.show), len(s.inL), len(s.oL))
        return r

    def peek(s, k, j, *a):
        if k == 'name':
            return s.List(j, *a)
        if k == 'lb':
            return dict(lb=xi('lb', s.sym(('B', ('A', j, a[0]), a[1]))))
        if k == 'dig':
            A = ('A', j, a[0])
            return dict(
                tg=dig(SM.full(s.whole(A))) if s.m(A)['sa'] and 'digfree' not in CUT else xi('dig', s.sym(('G', A)))
            )
        if k == 'coin':
            return dict(tg=xi('dec', s.sym(('E', j, a[0]))))
        if k == 'pt':
            return dict(tg=xi('tag', s.sym(('T', j, a[0]))))
        if k == 'chk':
            y = s.sim.ai.get(a[0])
            return y is not None and s.P[s.inv[y]]['j'] == j and a[1] == xi('chk', y)
        if k == 'ck':  # check bytes of a listed key at any (a, j, tag)
            x = s.st[a[0]]['cr'].get(a[1])
            if not x or s.acc(x[0][0]) != j or not x[5]:
                return False
            if x[5][0] == 'K':
                return a[5] == ckb(x[5][1], *a[2:5])
            y = s.sim.ai.get(a[2])
            P = y and s.P[s.inv[y]]
            o = P and a[3] < P['I']['n'] and P['O'][a[3] - 1]
            return bool(
                o
                and o[2]
                and (P['j'], o[0], o[1]) == x[5]
                and a[4:] == (xi('tag', s.sym(('T', x[5], o[2]))), xi('x', y, a[3], 3))
            )
        if k == 'in':
            x = s.st[a[0]]['cr'].get(a[1])
            if not x or s.acc(x[0][0]) != j or not x[5]:
                return None
            return dict(tg=tag(x[5][1], a[2]) if x[5][0] == 'K' else xi('tag', s.sym(('T', x[5], a[2]))))
        A = s.adr(a[0])
        ch = (j, A, a[1])
        if A[0] == 'Z' and not ekok(A[3]):
            return None
        if k == 'out' and not s.co(A) and s.ch[a[2]].fake:
            x = s.copy(s.ch[a[2]], a[3])
            return dict(v=x[1][3], tg=x[1][4]) if x and x[2] == ch else None
        if k == 'out' and not s.co(A):
            x = s.st[a[2]]['ca'].get(a[3])
            return dict(v=x[0][2], tg=x[1]) if x and x[4] == ch else None
        if s.co(A):
            st, ct, K = SM.chan(dict(ad=s.whole(A), ch=s.sym(('H', ch)), z=a[1] % 2))
            return (
                outtry(s.ch[a[2]], a[3], K, st) if k == 'out' else dict(ct=ct) if k == 'ct' else dict(tg=tag(K, a[2]))
            )
        return (
            dict(ct=encaps(pubk(xi('dk', s.sym(('D', A)))), xi('coin', s.sym(('H', ch))))[0])
            if k == 'ct'
            else dict(tg=xi('tag', s.sym(('T', ch, a[2]))))
        )
