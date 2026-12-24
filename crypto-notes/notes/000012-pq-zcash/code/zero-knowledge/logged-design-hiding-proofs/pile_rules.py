# Pile rules with piles of piles, over the free terms of pile_terms (ideal H, ideal proofs): safety events, completion
# of unmined entries (Frz), forks, joiner, linking test.
import random, copy, sys, hashlib
from collections import Counter
from multiprocessing import Pool
from pile_terms import *

WC = 3


class W2(Wd):
    def __init__(s, *a):
        super().__init__(*a)
        s.rec = {}
        s.rpsi = {}

    def plan(s, *a, **k):
        s._n = dict(ts=s.f('ts'), sr=s.f('sr'), iv=s.f('iv'))
        return super().plan(*a, **k)

    def build(s, p, A=None, M=None, psi=None):
        if 'sr' not in p:
            p.update(s._n)
            p['outs'][0]['rcm'] = H('rc', p['iv'], p['w'], p['sr'])
        super().build(p)
        ch = p['ts']
        for G in p['g']:
            ch = H('ch', G['B'], ch)
            G['ch'] = ch
        p['A'] = A or ch
        mc = p['ts']
        for g, G in enumerate(p['g']):
            G['Psi'] = H('Psi', p['A'], g)
            if psi and g == 0:
                s.al[G['Psi']] = psi
            G['psi'] = s.nm(G['Psi'])
            for j in (0, 1):
                if 2 * g + j < len(p['outs']):
                    p['outs'][2 * g + j].update(psi=G['psi'], j=j)
            G['c1'] = s.cm(0, G['psi'], 1, 0) if G['one'] else s.cmo(p['outs'][2 * g + 1])
            mc = H('mc', G['B'], mc, s.cmo(p['outs'][2 * g]) if g else 0, G['c1'], *G['mu'])
            if g == p['C'] - 1 and s.on('srM'):
                mc = H('sr', mc, p['sr'])
            G['mc'] = mc
        p['M'] = M or H('M', mc, p['n'], p['R'], p['vbal'], p['tau'])

    def approve(s, p):
        super().approve(p)
        if p['who'] != 'h' and p['id']:
            s.log.pop()

    root = lambda s, l: (
        tuple(c for c, _, h in s.leaves if h < l),
        tuple(frozenset(s.N.get(f, ())) for f in range(l // E)),
    )

    def prove(s, p, l, fee, **k):
        r = super().prove(p, l, fee, **k)
        if r:
            r.update(sr=p['sr'], rt=s.root(l), ok=True)
        return r

    def words(s, r, gs=None):  # (pile, word) of a ring's rows
        o = []
        for G in gs or r['gs']:
            n, g = G['st'][0], G['st'][5]
            k = 1 if (n % 2 and g == (n - 1) // 2) else 2
            w = G['wd']
            o += [(0, x) for x in w['y0'][:k]] + [(1, x) for x in w['y1'][:k]] + [('Q', (w['Psi'], w['oc']))]
        return o

    e = lambda s, r: r['gs'][0]['st'][2] // E

    def tree(s, P):
        return P['rs'] + [r for u in P['subs'] for r in s.tree(u)]

    def dead(s, P):
        return P['neg'] + P['cut'] + P['skip'] + [r for u in P['subs'] for r in s.dead(u)]

    def livers(s, P):
        d = Counter(G['id'] for r in s.dead(P) for G in r['gs'])
        o = []
        for r in s.tree(P):
            gs = []
            for G in r['gs']:
                if d[G['id']] > 0:
                    d[G['id']] -= 1
                else:
                    gs.append(G)
            if gs:
                o.append((r, gs))
        return o

    def src(s, P, ep):  # tagged sources and negative sinks; ep None: inner
        def tg(e, ws):
            if ep is None:
                return [w for w in ws if w[0] != 1 or P['h1']]
            return [
                ({0: 'T', 1: 'F', 'Q': 'Q'} if e < ep else {0: 'F', 'Q': 'Q'}).get(t)
                and (({0: 'T', 1: 'F', 'Q': 'Q'} if e < ep else {0: 'F', 'Q': 'Q'})[t], x)
                for t, x in ws
                if not (t == 1 and e >= ep)
            ]

        a = [w for r in P['rs'] for w in tg(s.e(r), s.words(r))] + [
            w for u in P['subs'] if not u.get('shut') for w in tg(u['e'], u['E'])
        ]
        eo = lambda r: next(
            (u['e'] for u in P['subs'] if any(r['gs'][0]['id'] in [G['id'] for G in x['gs']] for x in s.tree(u))),
            s.e(r),
        )
        return (
            a,
            [w for r in P['neg'] for w in tg(eo(r), s.words(r))],
            [w for r in P['cut'] for w in tg(eo(r), s.words(r))],
        )

    def mkP(s, rs, subs=(), neg=(), cut=(), inner=False, h1=True, skip=(), ep=None, opn=False):
        P = dict(
            rs=list(rs),
            subs=list(subs),
            neg=list(neg),
            cut=list(cut),
            skip=list(skip),
            h1=h1,
            ok=True,
            opn=opn,
            ep=s.h // E if ep is None else ep,
        )
        a, b, c = s.src(P, None if inner else P['ep'])
        x = list((Counter(a) - Counter(b) - Counter(c)).elements())
        if inner:
            P.update(E=x, e=max(s.e(r) for r in s.tree(P)))
            return P
        pr = {(G['wd']['Psi'], G['wd']['oc']): G['pair'] for r in s.tree(P) for G in r['gs']}
        P.update(
            F=[w for t, w in x if t == 'F'],
            T=[w for t, w in x if t == 'T'],
            Q=[(w[0], pr[w]) for t, w in x if t == 'Q'],
        )
        return P

    def bij(s, a, b, free, cnt):  # sources a pick sinks b and 'free' unnamed sinks by pile
        A, B = Counter(a), Counter(b)
        if any(A[x] < k for x, k in B.items()):
            return False
        R = A - B
        if not cnt:
            R = Counter({x: k % 2 if x in B else k for x, k in R.items()})
            R = +R
        return (
            Counter(t for t, _ in R.elements()) == +free if s.on('freetag') else sum(R.values()) == sum(free.values())
        )

    def rel_(s, P, ep):
        if not P['ok']:
            return not s.on('iproved')
        for r in P['rs']:
            if s.on('open_links' if P['opn'] else 'ilinks' if ep is None else 'links') and any(
                G['wd']['i'] != r['gs'][g - 1]['wd']['o'] for g, G in enumerate(r['gs'])
            ):
                return False
        below = Counter(G['id'] for u in P['subs'] for r, gs in s.livers(u) for G in gs)
        for r in P['neg'] + P['cut'] + P['skip']:
            for G in r['gs']:
                below[G['id']] -= 1
                if below[G['id']] < 0 and s.on('negmatch'):
                    return False
        if P['skip'] and s.on('deadneg'):
            return False
        for u in P['subs']:
            if u.get('shut') and s.on('reach'):
                return False
            if not s.rel_(u, None) or (s.on('onee') and any(s.e(r) != u['e'] for r in s.tree(u))):
                return False
            if s.on('has1') and not u['h1'] and (P['h1'] if ep is None else u['e'] < ep):
                return False
        a, b, c = s.src(P, ep)
        free = Counter(t for t, _ in c)
        if not s.on('negY1'):
            y1 = {x for r in P['neg'] for t, x in s.words(r) if t == 1}
            free.update(t for t, x in b if x in y1)
            b = [w for w in b if w[1] not in y1]
        if ep is None:
            return not (P['cut'] and s.on('cutfinal')) and s.bij(a, P['E'] + b, free, s.on('icount'))
        if P['opn'] and not s.on('open_seam'):
            a = [w for w in a if w[0] != 'T' or w[1] in P['T']]
        k = lambda w: (w[0], (w[1][0] if s.on('port_Psi' if w[0] == 'Q' else 'port_y') else 0, w[1][1]))
        eq = [
            (
                'Q',
                (
                    Y,
                    s.oc(
                        q[0],
                        q[1],
                        q[3] if len(q) > 3 else s.cm(0, q[0], 1, 0),
                        ('N', q[2]),
                        ('N', q[4]) if len(q) > 3 else 0,
                    ),
                ),
            )
            for Y, q in P['Q']
        ]
        return s.bij(
            map(k, a), [k(w) for w in [('F', x) for x in P['F']] + [('T', x) for x in P['T']] + eq + b], free, True
        )

    def cuts(s, P):
        return P['cut'] + [r for u in P['subs'] for r in s.cuts(u)]

    def V(s, Ps):
        ep = s.h // E
        ids = set()
        seen = set()
        if not s.on('deadfree'):  # control: a ring lies in one P, dead or not
            z = [G['id'] for P in Ps for r in s.tree(P) for G in r['gs']]
            if len(z) > len(set(z)):
                return False
        for P in Ps:
            if not s.rel_(P, ep if s.on('seamV') else P['ep']):
                return False
            for r in s.cuts(P):
                if s.on('cutrec') and any(s.rec.get(G['id'], -9) < s.h - WC for G in r['gs']):
                    return False
                if s.on('cutseam') and s.e(r) != ep:
                    return False
            if s.on('cutpsi') and any(s.rpsi.get(q[0], -9) >= s.h - WC for _, q in P['Q']):
                return False
            for r, lg in s.livers(P):
                gs = r['gs']
                n, R, l, fee, cl, _ = gs[0]['st']
                C = (n + 1) // 2
                if len(lg) < len(gs) and s.on('whole'):
                    return False
                if (
                    not all(G.get('ok', r['ok']) for G in lg)
                    or len(gs) != C
                    or any(G['st'] != (n, R, l, fee, cl, g) for g, G in enumerate(gs))
                    or not (l <= s.h < l + LIFE)
                    or len(r['ap']) != R
                    or r['rt'] != s.root(l)
                ):
                    return False
                if any(a['rk'] != gs[g]['rk'] or a['M'] != gs[g]['M'] for g, a in enumerate(r['ap'])):
                    return False
                if n % 2 and gs[-1]['wd']['y0'][1][0] != H('dm', 0, l // E):
                    return False
                if cl:
                    vb, i, tau, M = cl
                    if (
                        (tau[1] and tau[1] < s.h)
                        or (vb < 0 and not i)
                        or (i and (i in s.ids or i in ids or (i, M) not in s.sig))
                    ):
                        return False
                    if i:
                        ids.add(i)
            for x in P['F']:
                if x[1] in seen or x[1] in s.N.get(ep, ()):
                    return False
                seen.add(x[1])
            if any(x[1] in s.N.get(ep - 1, ()) for x in P['T']):
                return False
        for P in Ps:
            if s.on('port_y'):
                [s.nm(x[0], True) for x in P['F'] + P['T']]
            if s.on('port_Psi'):
                [s.nm(x[0], True) for x in P['Q']]
        s.ids |= ids
        return True

    def mine(s, Ps, force=False):
        try:
            if not force and not s.V(Ps):
                return False
        except Alias:
            s.ev['alias'] += 1
            return False
        ep = s.h // E
        recs = [r for P in Ps for r, _ in s.livers(P)]
        prs = [q for P in Ps for _, q in P['Q']]
        F = {x[1] for P in Ps for x in P['F']}
        sh = F | {x[1] for P in Ps for x in P['T']}
        outs = {(q[0], 0, q[1], q[2]) for q in prs} | {(q[0], 1, q[3], q[4]) for q in prs if len(q) > 3}
        st = [r['gs'][0]['st'] + (r['sr'],) for r in recs]
        cl = lambda p: (
            (p['vbal'], p['id'], p['tau'], p['M']) if (p['vbal'] or p['id'] or p['tau'] != (0, 0)) else False
        )
        fit = (
            lambda p, x: x[3] <= p['cap']
            and x[2] <= p['lmax']
            and any(
                z[:3] == (p['g'][0]['psi'], 0, s.cm(s.ow(p['outs'][0]), p['g'][0]['psi'], 0, p['w'] - x[3]))
                for z in outs
            )
        )
        mi = (
            lambda p: all((o['psi'], o['j'], s.cmo(o), p['parts'][J]) in outs for J, o in enumerate(p['outs']) if J)
            and any(z[:2] == (p['g'][0]['psi'], 0) and z[3] == p['parts'][0] for z in outs)
            and any(x[:2] == (p['n'], p['R']) and x[4] == cl(p) and x[6] == p['sr'] and fit(p, x) for x in st)
        )

        def scan(p):  # the owner opens part 0, tries the block's records
            o = p['outs'][0]
            return sum(
                z[3] == p['parts'][0]
                and z[2] == s.cm(H('ow', H('rc', p['iv'], p['w'], x[6]), o['kd'], o['nk']), z[0], 0, p['w'] - x[3])
                for z in outs
                for x in {(0, 0, 0, y[3], 0, 0, y[6]) for y in st}
            )

        for k, p in s.log:
            hit = any(G['psi'] == q[0] for G in p['g'] for q in prs)
            if hit and (
                any('nk' in i and ('N', s.y(i, ep)) not in F for i in p['ins']) or not any(fit(p, x) for x in st)
            ):
                s.ev['Dev'] += 1
            if not mi(p) and any(x[4] and x[4][3] == p['M'] for x in st):
                s.ev['Dev'] += 1
            if mi(p):
                s.mined.add(p['M'])
                s.ev['Lost'] += scan(p) != 1
            if (
                hit
                and not p['lent']
                and p['who'] == 'h'
                and not any(
                    [G['id'] for G in r['gs']] == [G['id'] for G in x['gs']]
                    for r in recs
                    for x in s.rel
                    if x['p']['M'] == p['M']
                )
            ):
                s.ev['Unreleased'] += 1
        for c, o in s.open.items():
            kd = o['kd']
            if kd != 'fill' and any(('N', s.y(o, f)) in sh for f in (ep - 1, ep, ep + 1)):
                by = Counter(
                    p['M']
                    for k, p in {(k, p['M']): (k, p) for k, p in s.log if k in kd[2]}.values()
                    if mi(p) and any('nk' in i and s.cmo(i) == c for i in p['ins'])
                )
                if sum(k[0] != 'held' for k in kd[2]) + max(by.values(), default=0) < kd[1]:
                    s.ev['Thf'] += 1
        for q in prs:
            s.ev['Dbl'] += q[0] in s.psis
            s.psis.append(q[0])
            s.rpsi[q[0]] = s.h
            for c in q[1::2]:
                s.ev['Dbl'] += any(c == x[0] for x in s.leaves)
                s.leaves.append((c, ep, s.h))
        for c, o in s.open.items():
            s.filed[c] += sum(('N', s.y(o, f)) in F for f in (ep - 1, ep, ep + 1))
            if s.filed[c] > 1:
                s.ev['Dbl'] += 1
                s.filed[c] = 1
        for r in recs:
            for G in r['gs']:
                s.rec[G['id']] = s.h
        s.N.setdefault(ep, set()).update(F)
        s.supply -= sum(x[3] + (x[4][0] if x[4] else 0) for x in st)
        s.ev['Sup'] += sum(o['v'] for o in s.live()) > s.supply
        s.ev = +s.ev
        s.blocks += 1
        return True

    ST = 'leaves N ids supply psis filed rec rpsi mined'.split()
    snap = lambda s: {k: copy.copy(getattr(s, k)) if k != 'N' else {f: set(v) for f, v in s.N.items()} for k in s.ST}

    def back(s, z):
        [setattr(s, k, v) for k, v in z.items()]

    def junk(s, l, like=None, v=99):  # an unproved ring with chosen words
        Y = s.f('Y')
        o = s.note(OWN, v, ('N', Y), 0)
        o1 = s.note(OWN, 0, ('N', Y), 1)
        s.open[s.cmo(o)] = o
        pr = (o['psi'], s.cmo(o), s.f('pt'), s.cmo(o1), s.f('pt'))
        nm = lambda: (lambda y: (y, ('N', y)))(s.f('j'))
        w = dict(
            y0=[nm(), nm()], y1=[nm(), nm()], Psi=Y, oc=s.oc(pr[0], pr[1], pr[3], ('N', pr[2]), ('N', pr[4])), i=0, o=0
        )
        if like:
            w.update(
                {
                    k: like['wd'][k]
                    for k in s.r.choice((('y0', 'y1'), ('y0',), ('y1',), ('Psi', 'oc'), ('y0', 'y1', 'Psi', 'oc')))
                }
            )
            pr = like['pair'] if w['Psi'] != Y else pr
        return dict(
            gs=[dict(id=s.f('stub'), st=(2, 1, l, 1, False, 0), wd=w, pair=pr, rk=0, M=0)],
            ap=[dict(rk=0, M=0)],
            ok=False,
            sr=0,
            rt=0,
            p=dict(M=0),
        )


def start(off, seed):
    s = W2(off, seed)
    s.mined = set()
    s.mint = []
    for kd in (SOLO, DUO, OWN):
        for i in range(9):
            b = H('bn', s.f('h'))
            o = s.note(kd, 20, ('N', b), 1)
            s.open[s.cmo(o)] = o
            s.leaves.append((s.cmo(o), 0, -1))
            s.supply += 20
            s.psis.append(o['psi'])
            s.mint.append((b, o))
    return s


def world(a):
    off, seed, hostile = a
    s = start(off, seed)
    r = s.r
    bad = 0
    old = []
    used = set()
    past = []
    sn = []
    mine_ = []
    cnt = Counter()

    def mk(kd, who, reuse=False):
        n = max(r.choice((2, 2, 3, 4, 5, 6)), 2 * kd[1] - 1)
        L = [o for o in (old if reuse else s.live(kd, s.h)) if o['v'] >= 8 and (who != 'h' or s.cmo(o) not in used)]
        t = r.random()
        if t < 0.12:
            p = s.plan(THR, [THR[2][0]], [], [(kd, 5)], n, vbal=-15, tp=s.f('tp'), idc=s.f('id'), who=who)
        elif not L:
            return
        else:
            I = r.sample(L, min(len(L), r.choice((1, 1, 2))))
            p = s.plan(
                kd,
                list(kd[2][: kd[1]]),
                I,
                [(r.choice((SOLO, OWN)), 2)],
                n,
                vbal=3 * (t > 0.9),
                tp=s.f('tp') if t > 0.9 else 0,
                who=who,
                lent=r.random() < 0.5,
            )
            used.update(s.cmo(o) for o in I) if who == 'h' else old.extend(I)
        s.approve(p)
        return p

    def nest(rs, hops, h1=True):
        by = {}
        for x in rs:
            by.setdefault(s.e(x), []).append(x)
        U = []
        for z in by.values():
            u = s.mkP(z[: len(z) - len(z) // 3], inner=True, h1=h1)
            for k in range(hops - 2):
                u = s.mkP(z[len(z) - len(z) // 3 :] if k == 0 else [], [u], inner=True, h1=h1)
            U.append(u)
            if hops == 2 and len(z) // 3:
                U.append(s.mkP(z[len(z) - len(z) // 3 :], inner=True, h1=h1))
        return U

    carry = None
    for s.h in range(16):
        if hostile and sn and r.random() < 0.2:
            s.back(sn[-1])
            cnt['fork'] += 1
        sn.append(s.snap())
        new = []
        for kd in (SOLO, DUO, SOLO):
            p = mk(kd, 'h')
            if p:
                x = s.prove(p, max(0, s.h - r.choice((0, 1))), r.choice((1, 2))) or s.prove(p, s.h, 1)
                if x:
                    s.rel.append(x)
                    new.append(x)
                else:
                    bad += 1
                if x and hostile and r.random() < 0.4:
                    s.rel.append(s.prove(p, x['gs'][0]['st'][2], x['gs'][0]['st'][3]))
        if not hostile:
            Ps = []
            if carry:
                U, x = carry
                seam = s.e(x) < s.h // E
                k = 'neg' if seam or r.random() < 0.5 else 'cut'
                cnt[k] += 1
                Ps.append(s.mkP([], U, **{k: [x]}))
                carry = None
            m = r.randrange(5)
            if m == 0 or len(new) < 2:
                Ps += [s.mkP([x], opn=True) for x in new]
            elif m == 1:
                Ps.append(s.mkP(new))
            elif m == 2:
                Ps.append(s.mkP(new[:1], nest(new[1:], r.choice((2, 3)))))
            elif m == 3:
                U = nest(new, 3)
                Ps += [s.mkP([], U, neg=new[:1]), s.mkP(new[:1], opn=True)]
            else:
                carry = (nest(new, r.choice((2, 3))), new[0])
                Ps.append(s.mkP(new[:1]))
            cnt[m] += 1
            bad += not s.mine(Ps)
            continue
        for _ in range(70):
            op = r.randrange(14)
            al0 = dict(s.al)
            l = max(0, s.h - r.randrange(LIFE))
            fee = r.choice((1, 1, 2, 4))
            vic = r.choice(s.rel[-8:])
            lent = [x['p'] for x in s.rel[-10:] if x['p']['lent']]
            if op == 0 and past:
                s.mine(copy.copy(r.choice(past[-30:])))
                continue
            if op in (1, 2) and lent:
                p = copy.deepcopy(r.choice(lent))
                M = p['M']
                p['sr' if op == 1 else 'ts'] = s.f('x')
                s.build(p, M=M if r.random() < 0.5 else None)
                rs = [s.prove(p, l, fee, Mshow=M)]
            elif op == 3:
                z = [x for x in s.rel if x['p']['M'] == vic['p']['M']]
                rs = [dict(vic, gs=[r.choice(z)['gs'][g] for g in range(len(vic['gs']))])]
            else:
                p = mk(OWN, 'a', r.random() < 0.5)
                kw = {}
                if not p:
                    continue
                if op == 4:
                    p['w'] += 50
                    p['outs'][0]['v'] += 50
                    s.build(p)
                    F_ = dict(p['g'][-1])
                    F_['B'] = F_['B'][:2] + (0,) + F_['B'][3:]
                    kw = dict(first=F_)
                if op == 5:
                    s.build(p, psi=r.choice(s.mint)[0])
                if op == 6:
                    p['sr'] = vic['sr']
                    s.build(p)
                s.approve(p)
                rs = [s.prove(p, l, fee, **kw)]
                if op >= 11:
                    for _ in range(r.choice((1, 2))):
                        I = [x for x in p['ins'] if 'nk' in x][:1]
                        if I:
                            q = s.plan(OWN, [OWN[2][0]], I, [], 2, who='a')
                            s.approve(q)
                            rs.append(s.prove(q, l, 1))
            if None in rs:
                continue
            if r.random() < 0.4 and all(vic['p']['M'] != x['p']['M'] for x in rs):
                rs.append(vic)
            sh = r.randrange(12)
            kw = {}
            top = []
            z = None
            if sh == 0:
                Ps = [s.mkP([x], opn=True) for x in rs]
                [P.update(T=[]) for P in Ps if r.random() < 0.5]
            elif sh == 1:
                Ps = [s.mkP(rs, ep=s.h // E - (r.random() < 0.3))]
            else:
                if sh in (2, 3, 4, 5):
                    z = s.junk(l, r.choice(r.choice(rs)['gs']) if r.random() < 0.6 else None)
                if sh in (6, 7, 8) and mine_:
                    z = r.choice(mine_[-6:])
                ins = rs + ([z] if z and sh != 5 else [])
                r.shuffle(ins)
                U = nest(ins, r.choice((2, 3)), r.random() < 0.8) if r.random() < 0.8 else [s.mkP(ins, inner=True)]
                if z:
                    kw = {{2: 'neg', 3: 'skip', 4: 'cut', 5: 'neg', 6: 'cut', 7: 'cut', 8: 'neg'}[sh]: [z]}
                if sh == 5:
                    s.junk(l)  # one more known opening
                if sh == 7 and len(U) == 1:
                    U = [s.mkP([], U, inner=True, h1=U[0]['h1'], **kw)]
                    kw = {}
                if sh == 9:
                    x = r.choice(rs)
                    kw = dict(neg=[dict(x, gs=[r.choice(x['gs'])])])
                if sh == 10:
                    r.choice(U)['shut'] = True
                u = r.choice(U)
                m = r.randrange(8)
                if m == 0:
                    u['E'] = list(dict.fromkeys(u['E']))
                if m == 1:
                    u['ok'] = False
                    u['E'] = [w for w in u['E'] if w[0] == 'Q' or r.random() < 0.5]
                if m == 2 and z and (u['cut'] or u['neg']):
                    t = r.choice((0, 1, 'Q'))
                    a_ = [i for i, w in enumerate(u['E']) if w[0] == t]
                    b_ = [w for w in s.words(z) if w[0] == t]
                    if a_:
                        u['E'][r.choice(a_)] = r.choice(b_)
                P = s.mkP(top, U, **kw)
                Ps = [P]
                if z and m > 2:  # keep a word of the dead ring, drop a live one
                    k = r.choice('FTQX')
                    G = r.choice(z['gs'])
                    w = G['wd']
                    if k == 'X' and P['F']:
                        P['F'].pop(r.randrange(len(P['F'])))
                        (P['Q'].append((w['Psi'], G['pair'])) if r.random() < 0.5 else P['T'].append(r.choice(w['y0'])))
                    elif k != 'X' and P[k]:
                        P[k][r.randrange(len(P[k]))] = (
                            (w['Psi'], G['pair']) if k == 'Q' else r.choice(w['y0'] + w['y1'])
                        )
            past.append(Ps)
            if s.mine(Ps):
                mine_ += [x for P in Ps for x, _ in s.livers(P)]
                cnt['ok%d' % sh] += 1
                cnt['cut'] += bool(z) and sh in (4, 6, 7)
                if r.random() < 0.6:
                    break
        # Frz: an unmined entry on live leaves completes, also beside a P that holds its stub dead
        for x in s.rel[-6:]:
            p = x['p']
            I = [i for i in p['ins'] if 'nk' in i]
            if (
                I
                and p['M'] not in s.mined
                and s.h <= p['lmax']
                and all(any(s.cmo(i) == c and h < s.h for c, _, h in s.leaves) for i in I)
            ):
                q = copy.deepcopy(p)
                q['ins'] = [dict(s=s.f('s')) if i.get('s') else i for i in q['ins']]
                y = s.prove(q, s.h, 1)
                z = s.snap()
                cnt['frz'] += 1
                if not y or not s.V([s.mkP([], [s.mkP([y], inner=True)], neg=[y]), s.mkP([y], opn=r.random() < 0.5)]):
                    s.ev['Frz'] += 1
                s.back(z)
    return s.ev, s.blocks, bad, cnt


def joiner():  # P split over two blocks: only the first is mined, pairs without record or names
    s = start((), 1)
    s.h = 1
    p = s.plan(OWN, [OWN[2][0]], s.live(OWN)[:1], [], 2, who='a')
    s.approve(p)
    x = s.prove(p, 1, 1)
    P = s.mkP([x])
    s.mine([dict(P, rs=[], F=[])], True)
    return dict(s.ev)


def craft(kind, off):  # seam attacks; returns (accepted, events)
    s = start(off, 3)
    s.h = 5
    N = s.live(OWN)

    def rel(o, l):
        p = s.plan(OWN, [OWN[2][0]], [o], [], 2, who='a')
        s.approve(p)
        return s.prove(p, l, 1)

    real = lambda x, k: [w for w, i in zip(x['gs'][0]['wd'][k], x['gs'][0]['I']) if 'nk' in i][0]
    x = rel(N[0], 5)
    D = rel(N[1], 5)
    if kind == 'negY1':
        s.h = 6
        z = s.junk(5)
        P = s.mkP([], [s.mkP([x, z], inner=True)], neg=[z])
        P['F'][P['F'].index(real(x, 'y1'))] = z['gs'][0]['wd']['y1'][0]
    if kind == 'cutseam':
        s.mine([s.mkP([D])])
        s.h = 6
        P = s.mkP([], [s.mkP([x, D], inner=True)], cut=[D])
        P['F'][P['F'].index(real(x, 'y1'))] = real(D, 'y1')
    if kind == 'cutseam2':
        s.mine([s.mkP([rel(N[0], 4)])])
        s.h = 6
        s.mine([s.mkP([D])])
        s.h = 7
        P = s.mkP([], [s.mkP([x, D], inner=True)], cut=[D])
        P['T'][P['T'].index(real(x, 'y0'))] = real(D, 'y0')
    if kind == 'onee':
        s.h = 6
        P = s.mkP([], [s.mkP([x, rel(N[2], 6)], inner=True)])
    if kind == 'has1':
        s.h = 6
        P = s.mkP([], [s.mkP([x], inner=True, h1=False)])
    return s.mine([P]), dict(s.ev)


# linking test: colour refinement on what a symbolic observer can compare or recompute
def view(swap, rd, brk):
    s = start((), 7)
    s.h = 2
    N = s.live(SOLO)
    a, b, c, d = N[:4]
    PX, PY = ('kd', 1, ('X',)), ('kd', 1, ('Y',))
    R = []
    K = {}
    sets = [([a, b], PX), ([c, d], PY)]
    if swap == 1:
        sets = [([a, b], PY), ([c, d], PX)]
    if swap == 2:
        sets = [([a, c], PX), ([b, d], PY)]
    if swap == 3:
        sets = sets[::-1]
    for i, (I, k) in enumerate(sets):
        p = s.plan(SOLO, [SOLO[2][0]], I, [(k, 2)], (2, 4)[i] if 'n4' in brk else 2)
        if 'nots' in brk:
            p['ts'] = 0
            s.build(p)
        s.approve(p)
        ln = 9 if k == PX else 7
        x = s.prove(p, 1 + i, (1 if k == PX else 2) if 'feebytes' in brk else 1 + i)
        R.append((p, x, ln))
        if 'payee' in rd and k == PX:
            o = p['outs'][1]
            K.update({o['rcm']: 'rX', o['nk']: 'nX', o['kd']: 'kX'})
    nodes = []
    lab = {}
    for nm_, o in zip('abcd', (a, b, c, d)):
        if 'list' in rd and nm_ in 'ab':
            lab[('N', s.y(o, 0))] = nm_
    for p, x, ln in R:
        st = x['gs'][0]['st']
        T = [H('mask', ('vr', 0), p['iv'], p['sr'])]
        ids = []
        if 'ivmask' in brk:
            T = [H('mask', p['iv'])]
        for g, G in enumerate(x['gs']):
            w = G['wd']
            Y1 = H('Y1', s.f('s1'), *w['y1'])
            hid = 'nosa' in brk
            pt = H(
                'pt',
                0 if hid else s.f('sa'),
                *[z for y in w['y0'] for z in y],
                w['Psi'],
                w['oc'],
                *(() if 'nolk' in brk else (Y1, w['i'], w['o'])),
            )
            cr = H('cr', s.f('k'), G['rk'], G['M'])
            T.append(H('d1', cr, pt))
            if 'bodies' in rd:
                T += [pt, cr, G['rk'], G['M']]
            if 'ring' in brk and g == 0:
                T += [p['g'][0]['B'], p['M']]
            if 'wid' in brk:
                T.append(H('wid', *[y[1] for y in w['y0']], G['pair'][0], T[1]))
            for y in w['y0']:
                nodes.append((('name',), list(y)))
            if 'handout' in rd:
                for y in w['y1']:
                    nodes.append((('name1',), list(y)))
            q = G['pair']
            nodes.append(
                (
                    ('pair', g > 0, ln if g == 0 else 7),
                    [w['Psi'], q[0], q[1], q[2], q[3], q[4]] + ([p['iv']] if g == 0 else []),
                )
            )
        nodes.append((('rec',) + st[:4], T))
    vis = {t for _, T in nodes for t in T}
    atom = lambda t: len(t) == 2 and isinstance(t[1], int)

    def der(t, top=False):
        if not isinstance(t, tuple) or t in K:
            return True
        if not top and t in vis:
            return True
        return not atom(t) and all(der(z) for z in t)

    def refs(t, top=True):
        if not isinstance(t, tuple):
            return [('c', repr(t))]
        if t in K:
            return [('c', K[t])]
        if not top and t in vis:
            return [('v', t)]
        return [z for u in t for z in refs(u, False)]

    hh = lambda x: hashlib.md5(repr(x).encode()).hexdigest()
    col = {t: hh(lab.get(t, 0)) for t in vis}
    rf = {t: refs(t) for t in vis if der(t, True)}
    for _ in range(8):
        nc = [hh((a_, [col[t] for t in T])) for a_, T in nodes]
        col = {
            t: hh(
                (
                    col[t],
                    sorted((c_, T.index(t)) for c_, (_, T) in zip(nc, nodes) if t in T),
                    [col[z] if k == 'v' else z for k, z in rf.get(t, [])],
                    sorted(col[u] for u, L in rf.items() if ('v', t) in L),
                )
            )
            for t in vis
        }
    return sorted(nc)


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    RD = ('payee', 'list', 'bodies', 'handout')
    for brk in (
        (), ('n4',), ('ring',), ('nosa',), ('nots',), ('ring', 'nots'), ('nosa', 'nolk'), ('wid',), ('ivmask',),
        ('feebytes',),
    ):
        print(
            'link',
            brk,
            {
                '+'.join(rd) or 'chain': [int(view(0, rd, brk) != view(k, rd, brk)) for k in (1, 2, 3)]
                for rd in ((), ('payee', 'list'), RD)
            },
        )
    print('joiner over two blocks', joiner())
    for k, o in (
        ('negY1', 'negY1'),
        ('cutseam', 'cutseam'),
        ('cutseam2', 'cutseam'),
        ('onee', 'onee'),
        ('has1', 'has1'),
    ):
        print('crafted', k, 'rule on', craft(k, ()), 'off', craft(k, (o,)))
    with Pool() as P:

        def run(off, h):
            R = P.map(world, [(off, i, h) for i in range(n)])
            c = Counter()
            k = Counter()
            for e, _, _, z in R:
                c.update({x: 1 for x in e})
                k.update(z)
            return (dict(sorted(c.items())), sum(x[1] for x in R), sum(x[2] for x in R), (dict(k) if not off else ''))

        print('honest', run((), False))
        n *= 4
        print('all', run((), True), flush=True)
        n //= 4
        for (
            k
        ) in 'srM deadfree seamV open_links open_seam port_Psi nu ilinks iproved icount reach onee has1 negmatch deadneg whole negY1 cutrec cutpsi cutseam cutfinal freetag'.split():
            print(k, run((k,), True), flush=True)
