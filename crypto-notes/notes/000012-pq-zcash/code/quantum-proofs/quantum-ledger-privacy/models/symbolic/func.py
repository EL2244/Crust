# The functionality F and the leak L; Ideal = F + Sim + public validator. VAR holds variants of F, DROP items left out
# of L.
from term import C, fresh
from pub import *
import sim as SM, collections

VAR = set()
DROP = set()


class Refuse(Exception):
    pass


class Ideal:
    def __init__(s, U, marks):
        s.mk = marks
        s.Sh = set()
        s.fa = {}
        s.S = {}
        s.inv = {}
        s.show = {}
        s.shown = set()
        s.P = {}
        s.H = {}
        s.box = Box()
        s.ch = {0: Ch()}
        s.luck = {}
        s.st = {0: dict(cr={}, sp=set(), mn=set())}
        s.inL = set()
        s.first = {}
        s.rm = {}
        s.R = {}
        s.ct = collections.Counter()
        s.sim = SM.Sim(s.box, lambda a0, a: s.luck.get((s.inv[a0][1], a)) or fresh('pad'), s.ch[0])

    def lucky(s, j, a, x):
        s.luck[(j, a)] = x

    def sym(s, k):
        if k not in s.S:
            s.S[k] = len(s.S) + 1
            s.inv[s.S[k]] = k
        return s.S[k]

    def ad(s, A):
        if A[0] == 'Z':
            return dict(str=A[1:])
        m = s.mk[A[1:]]
        d = dict(s=s.sym(A))
        s.shown.add(A)
        if m['bl']:
            d['acct'] = s.sym(('U', A[1]))
        d['marks'] = dict(m)
        return d

    def ro(s, r):
        return r[0] == 'S' or s.rm[r]

    def so(s, x):
        return ('str', x[1]) if x[0] == 'S' else ('sym', s.sym(x))

    def nt(s, o):
        return dict(ad=s.ad(o[0]), rcm=s.so(o[1]), v=o[2], a=s.so(o[3]), j=o[4])

    def call(s, f, L):
        r = getattr(s.sim, f)(L)
        for y, st in s.sim.strings():
            s.show[st] = s.inv[y]
        return r

    def payable(s):
        return {A for A in s.shown if A in s.Sh or s.mk[A[1:]]['dk'] or FORM != 'seed'}

    def Show(s, j, u):
        A = ('A', j, u)
        s.Sh.add(A)
        s.shown.add(A)
        r = s.call('Show', s.ad(A))
        s.show[(r['pk'], r['ek'], 0)] = A
        return r

    def View(s, j, u):
        A = ('A', j, u)
        s.shown.add(A)
        return s.call('View', s.ad(A))

    def Pak(s, j, u):
        return s.call('Pak', s.ad(('A', j, u)))

    def Post(s, bid, par, forms, evs):
        c = post(s.ch[par], forms, evs, s.box, bid)
        rd = s.sim.Read(bid, par, forms, c)
        if not rd['valid']:
            return False
        s.ch[bid] = c
        o = s.st[par]
        st = dict(cr=dict(o['cr']), sp=set(o['sp']), mn=set(o['mn']), fm=set(o.get('fm', ())), tk=set(o.get('tk', ())))
        i0 = len(s.ch[par].lv)
        t = s.ch[par].t
        for f, r in zip(forms, rd['forms']):
            n = f['n']
            pos = lambda q: i0 + (q - 1 if q else n - 1)
            fl = {}
            if r['kind'] in 'ab':
                k = s.R[r['rel']] if r['kind'] == 'a' else s.inv[r['plan']]
                P = s.P[k]
                I = P['I']
                if r['kind'] == 'b' and not (P['open'] and k in s.inL and r['fee'] <= I['cap'] and f['l'] <= I['lm']):
                    raise Refuse('b')
                if k in st['mn']:
                    raise Refuse('mined')
                if any(x in st['sp'] for x in P['ins'] if x):
                    raise Refuse('spent')
                s.ct['kind ' + r['kind'] + (' real' if any(P['ins']) else ' deposit')] += 1
                s.ct['spent uncredited'] += any(x and x not in [y[0] for y in st['cr'].values()] for x in P['ins'])
                st['mn'].add(k)
                st['sp'] |= {x for x in P['ins'] if x}
                if k in st['fm'] and 'plainF' not in VAR:
                    raise Refuse('second')
                st['fm'].add(k)
                fl = {q + 1: k for q, x in enumerate(P['O']) if not x}
                for q, x in enumerate(P['O']):
                    if x and x[0][0] == 'A':
                        st['cr'][pos(q + 1)] = ((x[0], ('R', k, q + 1), x[1], k, q + 1), x[2], t)
                st['cr'][pos(0)] = ((('A', P['j'], 0), ('R', k, 0), I['w'] - r['fee'], k, 0), C(None), t)
            if r['kind'] == 't':  # twin of an open plan with no real input
                k = s.inv[r['plan']]
                P = s.P[k]
                I = P['I']
                if not (
                    P['open']
                    and k in s.inL
                    and not any(P['ins'])
                    and n == I['n']
                    and f['tp'][0] == I['tp'][0] != 0
                    and r['fee'] <= I['cap']
                    and f['l'] <= I['lm']
                ):
                    raise Refuse('t')
                s.ct['kind t'] += 1
                if k in st['fm'] and 'plainF' not in VAR:
                    raise Refuse('second')
                st['fm'].add(k)
                fl = {q: k for q in r['keep'] if q and not P['O'][q - 1]}
                for q in r['keep']:
                    x = P['O'][q - 1] if q else (('A', P['j'], 0), I['w'] - r['fee'], C(None))
                    if x and x[0][0] == 'A':
                        st['cr'][pos(q)] = ((x[0], ('R', k, q), x[1], k, q), x[2], t)
                        s.ct['kept ' + ('out' if q else 'chg')] += 1
            for q, how, v, a, tx in r['cr']:
                a = ('S', a[1]) if a[0] == 'str' else s.inv[a[1]]
                if how[0] == 'ad':
                    A = s.inv[how[1]]
                    rc = ('S', how[2][1]) if how[2][0] == 'str' else s.inv[how[2][1]]
                    if A not in s.payable():
                        raise Refuse('unshown')
                else:
                    k = s.inv[how[1]]
                    P = s.P[k]
                    q0 = how[2]
                    rc = ('R', k, q0)
                    if q0 and not P['O'][q0 - 1] and 'plainF' in VAR:
                        continue
                    if (q0 or q or r['kind'] != 'c' or 'nochg' in VAR) and 'plainF' not in VAR:
                        raise Refuse('copy')
                    if not (P['open'] or s.rm[rc]):
                        raise Refuse('ow closed')
                    A = P['O'][q0 - 1][0] if q0 else ('A', P['j'], 0)
                    tx = (P['O'][q0 - 1][2] if q0 else C(None)) if tx == 'copied' else tx
                if pos(q) in st['cr'] and 'plainF' not in VAR:
                    raise Refuse('slot')
                st['cr'][pos(q)] = ((A, rc, v, a, q), tx, t)
                s.ct[
                    'cr %s %s %s rcm:%s%s a:%s'
                    % (r['kind'], how[0], 'chg' if q == 0 else 'out', rc[0], 'o' if s.ro(rc) else 'c', a[0])
                ] += 1
            for q, y in enumerate([f['cm0']] + f['cm']):  # a cm keeps the tuple of its first credit
                x = st['cr'].get(pos(q))
                if q in fl:
                    s.ct['filler placed ' + r['kind']] += 1
                    if (
                        x
                        or s.first.setdefault(y, (('F', fl[q], q), None, t))[0] != ('F', fl[q], q)
                        or s.fa.setdefault(y, f['a']) != f['a']
                    ):
                        raise Refuse('filler')
                    continue
                if x is None:
                    continue
                z = s.first.setdefault(y, x)
                sa = s.fa.setdefault(y, f['a'])
                if (z[0][:3] + z[0][4:], sa) != (x[0][:3] + x[0][4:], f['a']) and 'plainF' not in VAR:
                    raise Refuse('other tuple')
                if 'plainF' not in VAR:
                    tk = x[0][:3] + (f['a'], q)
                    if tk in st['tk']:
                        raise Refuse('tuple twice')
                    st['tk'].add(tk)
                st['cr'][pos(q)] = (z[0], x[1], t)
            i0 += n
        if len({x[0] for x in st['cr'].values()}) < len(st['cr']) and 'plainF' not in VAR:
            raise Refuse('tuple twice')
        s.st[bid] = st
        return True

    def Scan(s, j, tip):
        st = s.st[tip]
        return [(i, o[0][2], o[2], tx, o not in st['sp']) for i, (o, tx, t) in sorted(st['cr'].items()) if o[0][1] == j]

    def note(s, j, tip, i):
        x = s.st[tip]['cr'].get(i)
        return x[0] if x and x[0][0][1] == j else None

    def key(s, j, tip, I, fr, bd):
        st = s.st[tip]
        ins = [s.note(j, tip, i) for i in I['in']]
        outs = []
        if any(o is None or o in st['sp'] for o in ins) or len(set(ins)) < len(ins):
            return None
        for ad, v, tx in I['out']:
            A = ('A',) + ad[1:] if ad[0] == 'sym' else s.show.get(ad[1:]) or ('Z',) + ad[1:]
            if A[0] == 'Z' and not ekok(A[2:]):
                return None
            outs.append((A, v, tx))
        if not valid(I, [o[2] for o in ins]):
            return None
        br = branch(s.ch[tip].t)
        k = (
            'P',
            j,
            br,
            bd,
            fr,
            (I['n'], I['vbal'], I['exp'], I['tp'], I['w'], I['cap'], I['lm']),
            tuple(ins),
            tuple(outs),
        )
        return k, br, ins, outs

    def canopen(s, ins):
        return all(s.ro(o[1]) and s.mk[o[0][1:]]['bl'] for o in ins)

    def Plan(s, h, j, tip, I, fr, bd, perm, marks):
        r = s.key(j, tip, I, fr, bd)
        if r is None:
            return False
        k, br, ins, outs = r
        s.H[h] = k
        n = I['n']
        if k not in s.P:
            pi, po = perm
            O = [outs[i] if i < len(outs) else None for i in po]
            s.P[k] = dict(
                j=j,
                br=br,
                I=I,
                ins=[(ins + [None] * n)[i] for i in pi],
                O=O,
                idx=list(po),
                open=marks['plan'] and s.canopen(ins),
            )
            s.rm[('R', k, 0)] = bool(marks['rcm'][0])
            for q, x in enumerate(O):
                if x:
                    s.rm[('R', k, q + 1)] = bool(marks['rcm'][q + 1] or x[0][0] == 'Z' or s.mk[x[0][1:]]['dk'])
        return True

    def row(s, h, tip, l, fee, bd=None):
        k = s.H[h]
        P = s.P[k]
        I = P['I']
        st = s.st[tip]
        c = s.ch[tip]
        cr = {o: t for o, tx, t in st['cr'].values()}
        if not (0 <= l <= c.t < l + LIFE and l <= I['lm'] and 0 < fee <= I['cap']) or k in st['mn']:
            return None
        if any(o and not (o in cr and cr[o] < l and o not in st['sp']) for o in P['ins']):
            return None
        e = ix(l)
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
        )
        L['roots'] = c.roots(l)
        if 'zid' in DROP:
            L['roots'] = [
                x.roots(l) for b, x in sorted(s.ch.items()) if x.t == l and x.roots(l)[:-1] == L['roots'][:-1]
            ][0]
        s.inL.add(k)
        for i, o in enumerate(P['ins']):
            d = dict(y=[s.sym(('Y', o, f) if o else ('Y', k, i, f)) for f in range(e, e + pb(l) + 1)])
            if o and s.mk[o[0][1:]]['nk'] and s.ro(o[1]) and ('in.note' not in DROP or P['open']):
                d['note'] = s.nt(o)
            L['slots'].append(d)
        for q, x in enumerate([(('A', P['j'], 0), I['w'] - fee, None)] + P['O']):
            d = None
            if x and s.rm[('R', k, q)] and not (('out.note' if q else 'chg.note') in DROP and x[0][0] == 'A'):
                d = dict(note=s.nt((x[0], ('R', k, q), x[1], k, q)))
                if q and (x[0][0] == 'Z' or s.mk[x[0][1:]]['dk']):
                    d['tx'] = x[2]
            L['out'].append(d)
        if P['open']:
            L['open'] = dict(
                w=I['w'], cap=I['cap'], lm=I['lm'], vo=[x[1] if x else 0 for x in P['O']], build=(k[3], bd), tip=tip
            )
            if 'o.chg' not in DROP:
                L['open']['chg'] = s.ad(('A', P['j'], 0))
        return L

    def Release(s, h, tip, l, fee, fr, bd):
        L = s.row(h, tip, l, fee, bd)
        if L is None:
            return None
        k = ('L', s.H[h], l, s.ch[tip].roots(l)[: -1 if 'r.zid' in DROP else None], fee, bd, fr)
        P = s.P[s.H[h]]
        s.ct[
            'rel '
            + 'co'[bool(P['open'])]
            + ' in:'
            + ''.join(
                sorted(
                    {
                        ('N' if s.mk[o[0][1:]]['nk'] else 'n')
                        + ('B' if s.mk[o[0][1:]]['bl'] else 'b')
                        + ('R' if s.ro(o[1]) else 'r')
                        + ' '
                        for o in P['ins']
                        if o
                    }
                )
            )
        ] += 1
        L['rel'] = s.sym(k)
        s.R[L['rel']] = s.H[h]
        return s.call('Release', L)

    def Job(s, h, tip, l, fee):
        L = s.row(h, tip, l, fee)
        return L and s.call('Job', L)

    def TellP(s, h, i):
        k = s.H[h]
        P = s.P[k]
        q = P['idx'].index(i) + 1
        x = P['O'][q - 1]
        return s.tell((x[0], ('R', k, q), x[1], k, q), x[2], 1)

    def TellC(s, j, tip, i):
        o = s.note(j, tip, i)
        return o and s.tell(o, s.st[tip]['cr'][i][1])

    def tell(s, o, tx, P=0):
        L = dict(P=P, note=s.nt(o))
        if o[0][0] == 'Z' or s.mk[o[0][1:]]['dk']:
            L['tx'] = tx
        return s.call('Tell', L)

    def List(s, j, tip, i, f):
        o = s.note(j, tip, i)
        if o is None:
            return None
        L = dict(y=s.sym(('Y', o, f)), marks=(s.mk[o[0][1:]]['nk'], s.ro(o[1])))
        if s.mk[o[0][1:]]['nk'] and s.ro(o[1]):
            L.update(note=s.nt(o), f=f)
        return s.call('List', L)
