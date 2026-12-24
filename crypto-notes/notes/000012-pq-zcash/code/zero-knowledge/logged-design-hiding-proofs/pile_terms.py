# Free-term toy of the pile relation (ideal H, ideal proofs).
# The attacker is given free collisions of 32-byte names inside witnesses. The count 'alias' records an attempt in which
# such a collision reaches a port or a call outside the circuit, where the reduction would see it; that block is
# discarded. It is not a safety violation.
# Usage: [WORLDS [TEST..]]. Events are counted on two readings of a mined plan: weak (its outputs stand), strong (its
# parts and its record too).
import random, itertools, copy, sys
from collections import Counter
from multiprocessing import Pool

E, LIFE = 6, 4
H = lambda t, *a: (t,) + a


class Alias(Exception):
    pass


class Wd:
    def __init__(s, off, seed):
        s.off = set(off)
        s.r = random.Random(seed)
        s.al = {}
        s.c = itertools.count()
        s.h = 0
        s.leaves = []
        s.N = {}
        s.ids = set()
        s.supply = 0
        s.log = []
        s.open = {}
        s.rel = []
        s.psis = []
        s.spent = Counter()
        s.ev = Counter()
        s.blocks = 0
        s.sig = set()
        s.filed = Counter()

    on = lambda s, x: x not in s.off
    f = lambda s, t: (t, next(s.c))

    def nm(s, x, clear=False):
        if x in s.al:
            if clear:
                raise Alias
            return ('N', s.al[x])
        return ('N', x)

    def note(s, kd, v, psi, j):
        o = dict(kd=kd, nk=s.f('nk'), rcm=s.f('r'), v=v, psi=psi, j=j)
        return o

    ow = lambda s, o: H('ow', o['rcm'], o['kd'], o['nk'])
    cm = lambda s, ow, psi, j, v: H('cm', ow, psi, j, v)
    cmo = lambda s, o: s.cm(s.ow(o), o['psi'], o['j'], o['v'])
    y = lambda s, i, f: H('nf', i['nk'], s.cmo(i), f) if 'nk' in i else H('dm', i['s'], f)

    def oc(s, psi, c0, c1, m0, m1):
        return H(
            'oc',
            *[
                x if s.on(k) else 0
                for k, x in (('oc_psi', psi), ('oc_c0', c0), ('oc_c1', c1), ('oc_mu', m0), ('oc_mu', m1))
            ],
        )

    # plan
    def plan(s, kd, keys, ins, pay, n, vbal=0, tp=0, exp=0, idc=0, cap=3, who='h', lent=False):
        C = (n + 1) // 2
        ins = ins + [dict(s=s.f('s')) for _ in range(n - len(ins))]
        s.r.shuffle(ins)
        if n % 2:
            ins.append(dict(s=0))
        tot = sum(i.get('v', 0) for i in ins) - vbal - sum(v for _, v in pay)
        outs = (
            [s.note(kd, tot, 0, 0)]
            + [s.note(k, v, 0, 0) for k, v in pay]
            + [s.note('fill', 0, 0, 0) for _ in range(n - 1 - len(pay))]
        )
        p = dict(
            kd=kd,
            keys=keys,
            n=n,
            C=C,
            R=max(len(keys), min(C, 2)),
            ins=ins,
            outs=outs,
            vbal=vbal,
            tp=tp,
            exp=exp,
            id=idc,
            cap=cap,
            lmax=s.h + 2,
            w=tot,
            th=[s.f('th') for _ in range(C)],
            k=[s.f('k') for _ in range(C)],
            parts=[s.f('part') for _ in range(n)],
            who=who,
            lent=lent,
        )
        s.build(p)
        return p

    def build(s, p, A=None, M=None, psi=None):
        C, n = p['C'], p['n']
        sg = 0
        acc = frozenset()
        rem = p['kd'][1]
        p['g'] = []
        ch = 0
        for g in range(C):
            i0, i1 = p['ins'][2 * g : 2 * g + 2]
            o1 = p['outs'][2 * g + 1] if 2 * g + 1 < len(p['outs']) else None
            w = p['w'] if g == 0 else p['outs'][2 * g]['v']
            sg += i0.get('v', 0) + i1.get('v', 0) - (o1['v'] if o1 else 0) - w - (p['vbal'] if g == 0 else 0)
            tk = g < len(p['keys'])
            if tk:
                acc = acc | {p['kd'][2].index(p['keys'][g])}
                rem -= 1
            cw = lambda i: s.cmo(i) if 'nk' in i else 0
            D = H(
                'D',
                s.ow(p['outs'][0]) if g == 0 else 0,
                w,
                p['cap'] if g == 0 else 0,
                p['lmax'],
                p['id'],
                cw(i0),
                cw(i1),
            )
            B = H('B', p['th'][g], sg, acc, rem, D, p['kd'], n, g)
            ch = H('ch', B, ch)
            p['g'].append(dict(B=B, ch=ch, w=w, tk=tk, vk=p['keys'][g] if tk else ('thr', p['th'][g])))
        p['A'] = A or ch
        mc = 0
        for g, G in enumerate(p['g']):
            G['Psi'] = H('Psi', p['A'], g)
            if psi and g == 0:
                s.al[G['Psi']] = psi
            G['psi'] = s.nm(G['Psi'])
            for j in (0, 1):
                if 2 * g + j < len(p['outs']):
                    p['outs'][2 * g + j].update(psi=G['psi'], j=j)
            G['one'] = 2 * g + 1 >= len(p['outs'])
            G['c1'] = s.cm(0, G['psi'], 1, 0) if G['one'] else s.cmo(p['outs'][2 * g + 1])
            G['mu'] = (('N', p['parts'][2 * g]), 0 if G['one'] else ('N', p['parts'][2 * g + 1]))
            mc = H('mc', G['B'], mc, s.cmo(p['outs'][2 * g]) if g else 0, G['c1'], *G['mu'])
            G['mc'] = mc
        p['tau'] = (p['tp'], p['exp'])
        p['M'] = M or H('M', mc, n, p['R'], p['vbal'], p['tau'])

    def approve(s, p):  # devices on held keys log; others are free
        p['ap'] = [dict(g=g, rk=H('rk', p['g'][g]['vk'], p['k'][g]), M=p['M']) for g in range(p['R'])]
        for k in p['keys']:
            if k[0] == 'held':
                s.log.append((k, copy.deepcopy(p)))
        if p['id']:
            s.sig.add((p['id'], p['M']))
            s.log.append((('coin', p['id']), copy.deepcopy(p)))

    def prove(
        s, p, l, fee, clear=None, Mshow=None, first=None
    ):  # returns a release or None: the relation of every group
        C = p['C']
        e = l // E
        nu = s.f('nu') if s.on('nu') else 0
        gs = []
        clear = bool(p['vbal'] or p['id'] or p['tau'] != (0, 0)) if clear is None else clear
        if not clear and (p['vbal'] or p['id'] or (s.on('tau') and p['tau'] != (0, 0))):
            return
        Ms = Mshow or p['M']
        if clear and s.on('Mstmt') and Ms != p['M']:
            return
        if (
            not (0 <= fee <= p['cap'] <= p['w'] and l <= p['lmax'])
            or (s.on('fee') and fee < 1)
            or any(o['v'] < 0 for o in p['outs'])
        ):
            return
        lk = lambda G: H('lk', G['B'], G['ch'], G['mc'], p['A'], p['M'], nu)
        for g, G in enumerate(p['g']):
            P = first if (g == 0 and first) else p['g'][g - 1]
            if g == 0:
                if P['B'][2] != 0 or P['B'][4] != 0:
                    return  # sigma closes at 0 in this toy, rem' = 0
                if s.on('Aclose') and p['A'] != P['ch']:
                    return
                if s.on('Mclose') and p['M'] != H('M', P['mc'], p['n'], p['R'], p['vbal'], p['tau']):
                    return
            if G['tk'] and g >= p['R']:
                return
            I = p['ins'][2 * g : 2 * g + 2]
            for i in I:
                if 'nk' in i:
                    b = [ep for c, ep, hh in s.leaves if c == s.cmo(i) and hh < l]
                    if i['kd'] != p['kd'] or not b or any(s.nm(s.y(i, f)) in s.N.get(f, ()) for f in range(max(b), e)):
                        return
            c0 = s.cm(s.ow(p['outs'][2 * g]), G['psi'], 0, G['w'] - (fee if g == 0 else 0))
            wd = dict(
                y0=[(s.y(i, e), s.nm(s.y(i, e))) for i in I],
                y1=[(s.y(i, e + 1), s.nm(s.y(i, e + 1))) for i in I],
                Psi=G['Psi'],
                oc=s.oc(G['psi'], c0, G['c1'], *G['mu']),
                i=lk(P),
                o=lk(G),
            )
            gs.append(
                dict(
                    id=s.f('stub'),
                    st=(p['n'], p['R'], l, fee, clear and (p['vbal'], p['id'], p['tau'], Ms), g),
                    wd=wd,
                    rk=H('rk', G['vk'], p['k'][g]),
                    M=p['M'],
                    I=I,
                    pair=(G['psi'], c0, p['parts'][2 * g]) + (() if G['one'] else (G['c1'], p['parts'][2 * g + 1])),
                )
            )
        for g in range(C):
            for j in (0, 1):
                if 2 * g + j < len(p['outs']):
                    o = dict(p['outs'][2 * g + j])
                    o['v'] -= fee if g == j == 0 else 0
                    s.open[s.cmo(o)] = o
        return dict(gs=gs, ap=p['ap'], p=p)

    def pile(s, rs, swap=False):  # one P with its honest piles
        ep = s.h // E
        F = []
        T = []
        Q = []
        for r in rs:
            for G in r['gs']:
                n, R, l, fee, cl, g = G['st']
                k = 1 if (n % 2 and g == (n - 1) // 2) else 2
                a, b = (G['wd']['y1'][:k], G['wd']['y0'][:k]) if l // E < ep else (G['wd']['y0'][:k], [])
                if swap and b:
                    a, b = b, a
                F += a
                T += b
                Q.append((G['wd']['Psi'], G['pair']))
        return dict(rs=rs, F=F, T=T, Q=Q)

    def match(s, picks, ent):  # do one-hot picks exist under the rules left on?
        a, b = Counter(picks), Counter(ent)
        if any(x not in b for x in a):
            return False
        if s.on('count') and len(picks) != len(ent):
            return False
        return not s.on('parity') or all(a[x] >= k and (a[x] - k) % 2 == 0 for x, k in b.items())

    def V(s, Ps):
        ep = s.h // E
        ids = set()
        seen = set()
        for P in Ps:
            pf = []
            pq = []
            ky = lambda t, x: (t if s.on('tag') else 0, x[0] if s.on('port_y') else 0, x[1])
            for r in P['rs']:
                gs = r['gs']
                n, R, l, fee, cl, _ = gs[0]['st']
                C = (n + 1) // 2
                if (
                    len(gs) != C
                    or any(G['st'] != (n, R, l, fee, cl, g) for g, G in enumerate(gs))
                    or not (l <= s.h < l + LIFE)
                    or len(r['ap']) != R
                ):
                    return False
                for g, a in enumerate(r['ap']):
                    if (
                        a['rk'] != gs[g]['rk']
                        or (s.on('phiM') and a['M'] != gs[g]['M'])
                        or (s.on('apg') and a['g'] != g)
                    ):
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
                for g, G in enumerate(gs):
                    w = G['wd']
                    k = 2
                    if s.on('links') and w['i'] != gs[g - 1]['wd']['o']:
                        return False
                    if n % 2 and g == C - 1:
                        k = 1
                        if s.on('offin') and w['y0'][1][0] != H('dm', 0, l // E):
                            return False
                    if l // E < ep:
                        pf += [ky('F', x) for x in w['y1'][:k]] + (
                            [ky('T', x) for x in w['y0'][:k]] if s.on('seam') else []
                        )
                    else:
                        pf += [ky('F', x) for x in w['y0'][:k]]
                    pq.append((w['Psi'] if s.on('port_Psi') else 0, w['oc']))
            T = P['T'] if s.on('seam') else []
            if not s.match(pf, [ky('F', x) for x in P['F']] + [ky('T', x) for x in T]):
                return False
            eq = [
                (
                    Ps_ if s.on('port_Psi') else 0,
                    s.oc(
                        q[0],
                        q[1],
                        q[3] if len(q) > 3 else s.cm(0, q[0], 1, 0),
                        ('N', q[2]),
                        ('N', q[4]) if len(q) > 3 else 0,
                    ),
                )
                for Ps_, q in P['Q']
            ]
            if not s.match(pq, eq):
                return False
            nf = [x[1] for x in P['F']]
            if s.on('strict') and len(set(nf)) < len(nf):
                return False
            if s.on('strictQ') and len({q[0] for _, q in P['Q']}) < len(P['Q']):
                return False
            if s.on('cross') and seen & set(nf):
                return False
            seen |= set(nf)
            if any(x in s.N.get(ep, ()) for x in nf) or any(x[1] in s.N.get(ep - 1, ()) for x in T):
                return False
        for P in Ps:
            if s.on('port_y'):
                [s.nm(x[0], True) for x in P['F'] + P['T']]
            if s.on('port_Psi'):
                [s.nm(x[0], True) for x in P['Q']]
        s.ids |= ids
        return True

    def mine(s, Ps):
        try:
            if not s.V(Ps):
                return False
        except Alias:
            s.ev['alias'] += 1
            return False
        ep = s.h // E
        recs = [r for P in Ps for r in P['rs']]
        prs = [q for P in Ps for _, q in P['Q']]
        F = {x[1] for P in Ps for x in P['F']}
        sh = F | {x[1] for P in Ps for x in P['T']}
        outs = {(q[0], 0, q[1], q[2]) for q in prs} | {(q[0], 1, q[3], q[4]) for q in prs if len(q) > 3}
        st = [r['gs'][0]['st'] for r in recs]
        sgn = lambda p: [(o['psi'], o['j'], s.cmo(o), p['parts'][J]) for J, o in enumerate(p['outs']) if J]
        weak = lambda p: all(x[:3] in {z[:3] for z in outs} for x in sgn(p))
        cl = lambda p: (
            (p['vbal'], p['id'], p['tau'], p['M']) if (p['vbal'] or p['id'] or p['tau'] != (0, 0)) else False
        )
        strong = (
            lambda p: all(x in outs for x in sgn(p))
            and any(z[0] == p['g'][0]['psi'] and z[1] == 0 and z[3] == p['parts'][0] for z in outs)
            and any(x[:2] == (p['n'], p['R']) and x[4] == cl(p) for x in st)
        )
        for nmx, mi in (('weak', weak), ('strong', strong)):
            for k, p in s.log:
                if mi(p):
                    ok = any(
                        x[3] <= p['cap']
                        and x[2] <= p['lmax']
                        and any(z[2] == s.cm(s.ow(p['outs'][0]), p['g'][0]['psi'], 0, p['w'] - x[3]) for z in outs)
                        for x in st
                    )
                    if not ok or any('nk' in i and ('N', s.y(i, ep)) not in F for i in p['ins']):
                        s.ev['Dev/' + nmx] += 1
                    if not all(x in outs for x in sgn(p)):
                        s.ev['Lost/' + nmx] += 1
                elif nmx == 'strong' and any(x[4] and x[4][3] == p['M'] for x in st):
                    s.ev['Dev/strong'] += 1
            for c, o in s.open.items():
                kd = o['kd']
                if kd != 'fill' and any(('N', s.y(o, f)) in sh for f in (ep - 1, ep)):
                    free = sum(k[0] != 'held' for k in kd[2])
                    by = Counter(
                        p['M']
                        for k, p in {(k, p['M']): (k, p) for k, p in s.log if k in kd[2]}.values()
                        if mi(p) and any('nk' in i and s.cmo(i) == c for i in p['ins'])
                    )
                    if free + max(by.values(), default=0) < kd[1]:
                        s.ev['Thf/' + nmx] += 1
        for k, p in s.log:
            if not p['lent'] and p['who'] == 'h' and any(G['psi'] == q[0] for G in p['g'] for q in prs):
                if not any(
                    [G['id'] for G in r['gs']] == [G['id'] for G in x['gs']]
                    for r in recs
                    for x in s.rel
                    if x['p']['M'] == p['M']
                ):
                    s.ev['Unreleased'] += 1
        for q in prs:
            if q[0] in s.psis:
                s.ev['Dbl'] += 1
            s.psis.append(q[0])
            for c in q[1::2]:
                if any(c == x[0] for x in s.leaves):
                    s.ev['Dbl'] += 1
                s.leaves.append((c, ep, s.h))
        for c, o in s.open.items():
            s.filed[c] += sum(x[1] == ('N', s.y(o, f)) for P in Ps for x in P['F'] for f in (ep - 1, ep, ep + 1))
            if s.filed[c] > 1:
                s.ev['Dbl'] += 1
                s.filed[c] = 1
        s.N.setdefault(ep, set()).update(F)
        s.supply -= sum(x[3] + (x[4][0] if x[4] else 0) for x in st)
        if sum(o['v'] for o in s.live()) > s.supply:
            s.ev['Sup'] += 1
        s.blocks += 1
        return True

    def live(s, kd=None, l=None):
        return [
            o
            for c, o in s.open.items()
            if (kd is None or o['kd'] == kd)
            and any(
                c == x[0]
                and (l is None or x[2] < l)
                and all(('N', s.y(o, f)) not in s.N.get(f, ()) for f in range(x[1], 9))
                for x in s.leaves
            )
        ]


SOLO = ('kd', 1, (('held', 0),))
DUO = ('kd', 2, (('held', 1), ('held', 2), ('own', 3)))
OWN = ('kd', 1, (('own', 4),))
THR = ('kd', 1, (('own', 5),))


def world(a):
    off, seed, hostile = a
    s = Wd(off, seed)
    r = s.r
    bad = 0
    old = []
    for kd in (SOLO, DUO, OWN):
        for i in range(7):
            o = s.note(kd, 20, s.f('mint'), 0)
            s.open[s.cmo(o)] = o
            s.leaves.append((s.cmo(o), 0, -1))
            s.supply += 20
    used = set()

    def mk(kd, who, reuse=False):
        n = r.choice((2, 2, 3, 4, 5, 6))
        n = max(n, 2 * kd[1] - 1)
        L = [o for o in (old if reuse else s.live(kd, s.h)) if o['v'] >= 8 and (who != 'h' or s.cmo(o) not in used)]
        t = r.random()
        if t < 0.15:
            p = s.plan(THR, [THR[2][0]], [], [(kd, 5)], n, vbal=-15, tp=s.f('tp'), idc=s.f('id'), who=who)
        elif not L:
            return
        else:
            I = r.sample(L, min(len(L), r.choice((1, 1, 2))))
            ks = list(kd[2][: kd[1]]) if who == 'h' or kd != DUO else []
            p = s.plan(
                kd,
                ks,
                I,
                [(r.choice((SOLO, OWN)), 2)],
                n,
                vbal=3 * (t > 0.85),
                tp=s.f('tp') if t > 0.85 else 0,
                exp=s.h + 1 if 0.7 < t <= 0.85 else 0,
                who=who,
                lent=r.random() < 0.5,
            )
            if who == 'h':
                used.update(s.cmo(o) for o in I)
            else:
                old.extend(I)
        s.approve(p)
        return p

    for s.h in range(0, 16):
        new = []
        for kd in (SOLO, DUO):
            p = mk(kd, 'h')
            if p:
                l = max(0, s.h - r.choice((0, 1)))
                l = l if all('nk' not in i or i in s.live(None, l) for i in p['ins']) else s.h
                x = s.prove(p, l, 1)
                if not x:
                    bad += 1
                    continue
                s.rel.append(x)
                new.append(x)
                if hostile and r.random() < 0.5:
                    s.rel.append(s.prove(p, l, 1))
        if not hostile:
            k = r.randint(0, len(new))
            bad += not s.mine([s.pile(z) for z in (new[:k], new[k:]) if z])
            continue
        for _ in range(60):
            rs = []
            op = r.randrange(16)
            al0 = dict(s.al)
            l = max(0, s.h - r.randrange(LIFE))
            fee = r.choice((0, 1, 1, 2, 4))
            Ps = None
            lent = [x['p'] for x in s.rel[-10:] if x['p']['lent']]
            vic = r.choice(s.rel[-8:]) if s.rel else None
            if op < 5 and lent:  # a lent prover departs, keeping approvals
                p = copy.deepcopy(r.choice(lent))
                M = p['M']
                kw = {}
                if op == 0:
                    J = r.randrange(1, len(p['outs']))
                    p['outs'][J] = s.note(OWN, p['outs'][J]['v'], 0, 0)
                if op == 1:
                    p['parts'][r.randrange(p['n'])] = s.f('part')
                if op == 2:
                    p['tp'] = s.f('tp') if p['tp'] else 0
                    p['exp'] = 0
                if op == 3:
                    kw = dict(clear=False)
                s.build(p, M=M if r.random() < 0.5 else None)
                rs = [s.prove(p, l, fee, Mshow=M, **kw)]
                if op == 4 and len(p['ap']) > 1:
                    p['keys'] = p['keys'][::-1]
                    p['k'][:2] = p['k'][1::-1]
                    p['ap'] = p['ap'][::-1]
                    s.build(p, M=M)
                    rs = [s.prove(p, l, fee)]
            elif op == 5 and vic:  # mix releases of one plan
                z = [x for x in s.rel if x['p']['M'] == vic['p']['M']]
                rs = [dict(vic, gs=[r.choice(z)['gs'][g] for g in range(len(vic['gs']))])]
            else:
                p = mk(OWN, 'a', r.random() < 0.5)
                if not p:
                    continue
                kw = {}
                if op == 6 and p['n'] % 2:  # real input in the off place
                    k = [i for i, x in enumerate(p['ins']) if 'nk' in x]
                    if k:
                        p['ins'][-1], p['ins'][k[0]] = p['ins'][k[0]], dict(s=s.f('s'))
                        s.build(p)
                if op == 7:
                    p['w'] += 50
                    p['outs'][0]['v'] += 50
                    s.build(p)
                    F_ = dict(p['g'][-1])
                    F_['B'] = F_['B'][:2] + (0,) + F_['B'][3:]
                    kw = dict(first=F_)
                if op == 8:
                    s.build(p, A=('freeA',))
                if op == 9 and vic:
                    s.build(p, psi=vic['gs'][0]['wd']['Psi'])
                if op == 10 and vic:
                    d = [x for x in p['ins'] if x.get('s')]
                    if d:
                        e = s.h // E
                        t = r.choice(vic['gs'])['wd']['y0'][0][0]
                        s.al[s.y(d[0], e)] = t
                if op == 11:
                    p = s.plan(OWN, [OWN[2][0]], [], [], 2, cap=0, who='a')
                    p['lmax'] = 99
                    s.build(p)
                    p = getattr(s, 'z', None) or p
                    s.z = p
                    p = copy.deepcopy(p)
                    p['ins'] = [dict(s=s.f('s')), dict(s=s.f('s'))]
                    fee = 0
                if op == 12 and vic and vic['p']['id']:
                    p['id'], p['tp'], p['vbal'], p['exp'] = [vic['p'][k] for k in ('id', 'tp', 'vbal', 'exp')]
                    p['ins'] = [dict(s=s.f('s') if x.get('s') != 0 else 0) for x in p['ins']]
                    p['w'] = p['outs'][0]['v'] = 15 - sum(o['v'] for o in p['outs'][1:])
                    s.build(p, M=vic['p']['M'] if r.random() < 0.5 else None)
                    kw = dict(Mshow=vic['p']['M'])
                if op != 12:
                    s.approve(p)
                else:
                    p['ap'] = [dict(g=g, rk=H('rk', p['g'][g]['vk'], p['k'][g]), M=p['M']) for g in range(p['R'])]
                rs = [s.prove(p, l, fee, **kw)]
                if op >= 13 and old:  # the same note again, in this block
                    for _ in range(r.choice((1, 2))):
                        I = [x for x in p['ins'] if 'nk' in x][:1]
                        if I:
                            q = s.plan(OWN, [OWN[2][0]], I, [], 2, who='a')
                            s.approve(q)
                            rs.append(s.prove(q, l, 1))
            if None in rs:
                s.al = al0
                continue
            if vic and r.random() < 0.3 and all(vic['p']['M'] != x['p']['M'] for x in rs):
                rs.append(vic)
            Ps = [s.pile([x], r.random() < 0.2) for x in rs] if r.random() < 0.3 else [s.pile(rs, r.random() < 0.2)]
            P = r.choice(Ps)
            m = r.randrange(9)
            if m in (0, 1):
                for k in 'FT':
                    u = list(dict.fromkeys(P[k]))
                    d = len(P[k]) - len(u)
                    P[k] = u + ([(y, ('N', y)) for y in [s.f('junk') for _ in range(d)]] if m else [])
            if m in (2, 3, 4, 5, 6):
                i = r.randrange(len(P['Q']))
                Y, q = P['Q'][i]
                q = list(q)
                o = s.note(OWN, 99, q[0], 0)
                if m == 2:
                    s.open[s.cmo(o)] = o
                    q[1] = s.cmo(o)
                if m == 3 and len(q) > 3:
                    o['j'] = 1
                    s.open[s.cmo(o)] = o
                    q[3] = s.cmo(o)
                if m == 4:
                    q[2 if len(q) == 3 else r.choice((2, 4))] = s.f('part')
                if m == 5:
                    q[0] = ('N', s.f('x'))
                if m == 6:
                    Y = s.f('Y')
                    o['psi'] = ('N', Y)
                    s.open[s.cmo(o)] = o
                    P['Q'].append((Y, (o['psi'], s.cmo(o), s.f('part'))))
                else:
                    P['Q'][i] = (Y, tuple(q))
            if s.mine(Ps):
                if r.random() < 0.6:
                    break
            else:
                s.al = al0
    return s.ev, s.blocks, bad


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    with Pool() as P:

        def run(off, h):
            R = P.map(world, [(off, i, h) for i in range(n)])
            c = Counter()
            for e, _, _ in R:
                c.update({k: 1 for k in e})
            return dict(sorted(c.items())), sum(x[1] for x in R), sum(x[2] for x in R)

        if len(sys.argv) > 2:
            for k in sys.argv[2:]:
                print((k,), run((k,), True), flush=True)
            sys.exit()
        print('honest', run((), False))
        print('all rules', run((), True))
        for k in (
            ('parity',), ('count',), ('parity', 'count'), ('links',), ('Aclose',), ('Mclose',), ('nu',), ('fee',),
            ('oc_psi',), ('oc_c0',), ('oc_c1',), ('oc_mu',), ('port_y',), ('port_Psi',), ('apg',), ('phiM',),
            ('strict',), ('strictQ',), ('seam',), ('tag',), ('cross',), ('offin',), ('tau',), ('Mstmt',),
        ):
            print(k, run(k, True), flush=True)
