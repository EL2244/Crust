# Toy ledger with piles on Benes networks, pads and piles of piles. H = free terms; a proof exists iff the relation
# holds on a witness; V reads block bytes only.
# Usage: WORLDS. Each name in ALL is one test; runs drop tests one or two at a time.
import random, itertools, sys
from collections import Counter

E, LAG, LIFE, W = 8, 1, 4, 3
H = lambda *a: a
name = lambda y: ('nm', y)
ep = lambda h: h // E
idx = lambda l: max(l - LAG, 0) // E
_c = itertools.count()
fr = lambda t: (t, next(_c))


def climb(leaves):  # depth 3, free siblings
    L = [leaves.get(i, 0) for i in range(8)]
    for k in (1, 2, 3):
        L = [H('oct', k, L[2 * i], L[2 * i + 1]) for i in range(len(L) // 2)]
    return L[0]


cmf = lambda ow, psi, j, v: H('cm', ow, psi, j, v)
ocf = lambda psi, c0, c1, m0, m1, off: H('oc', psi, c0, c1, m0, m1, off)


def ptf(t, rules):
    return H('pt', t['sa'], t['y0'], t['Y1'], t['Psi'], t['oc'], t['i'], t['o'], t['num'] if 'num' in rules else 0)


PAD = ('pp',)


def route(p):
    n = len(p)
    if n == 2:
        return [p[0]]
    inv = [0] * n
    for i, x in enumerate(p):
        inv[x] = i
    s = [None] * n
    for i in range(0, n, 2):
        j = i
        while s[j] is None:
            s[j] = 0
            k = inv[p[j] ^ 1]
            s[k] = 1
            j = k ^ 1
    h = [[0] * (n // 2), [0] * (n // 2)]
    o = [0] * (n // 2)
    for i in range(n):
        h[s[i]][i // 2] = p[i] // 2
        if s[i] == 0:
            o[p[i] // 2] = p[i] & 1
    return [[s[2 * i] for i in range(n // 2)], route(h[0]), route(h[1]), o]


def net(c, x):
    sw = lambda b, u, v: (v, u) if b else (u, v)
    if len(x) == 2:
        return list(sw(c[0], *x))
    a = [sw(b, x[2 * i], x[2 * i + 1]) for i, b in enumerate(c[0])]
    u, v = net(c[1], [t[0] for t in a]), net(c[2], [t[1] for t in a])
    return [z for i, b in enumerate(c[3]) for z in sw(b, u[i], v[i])]


# fmt: off
ALL = (
    'num', 'cnt', 'pad', 'nmpsi', 'once', 'negY1', 'has1', 'sube', 'above', 'seamneg', 'win', 'psiw', 'inne', 'tested',
)
# fmt: on


class N:
    def __init__(s, rules=()):
        s.rules = set(rules)
        s.h = 0
        s.N = {}
        s.leaves = []
        s.supply = 0
        s.md = {}
        s.mp = {}
        s.proved = set()
        s.notes = []
        s.filed = Counter()
        s.ev = Counter()
        s.trees = {}

    def mint(s, v, k='adv'):
        o = dict(ow=fr('ow'), psi=fr('mint'), j=0, v=v, k=k)
        s.notes.append(o)
        s.leaves.append((s.cm(o), -1))
        s.supply += v
        return o

    cm = lambda s, o: cmf(o['ow'], o['psi'], o['j'], o['v'])
    y = lambda s, i, f: H('nf', s.cm(i), f) if 'ow' in i else H('dm', i['s'], f)

    def ring(s, ins, n, l, fee, extra=None, pay=None, seed=None):
        """an honest-relation ring (group relation tested), own keys; extra: junk tickets at free places of the last octet"""
        C = (n + 1) // 2
        e = idx(l)
        seed = seed or fr('plan')
        I = list(ins) + [dict(s=fr('s')) for _ in range(n - len(ins))] + ([dict(s=0)] if n % 2 else [])
        for i in ins:
            assert any(c == s.cm(i) and h < l for c, h in s.leaves) and all(
                name(s.y(i, f)) not in s.N.get(f, ()) for f in range(e)
            )
        tot = sum(i['v'] for i in ins)
        pay = pay or [(fr('ow'), 0) for _ in range(n - 1)]
        w = tot - sum(v for _, v in pay)
        assert 0 < fee <= w
        O = [((seed, 'chg'), w - fee)] + list(pay) + ([(0, 0)] if n % 2 else [])
        parts = [(seed, 'p0')] + [('part', p[0]) for p in pay] + ([0] if n % 2 else [])
        B = [
            H(
                'B',
                (seed, 'th', g),
                [s.cm(i) if 'ow' in i else 0 for i in I[2 * g : 2 * g + 2]].__repr__(),
                w if g == 0 else O[2 * g][1],
                n,
                g,
            )
            for g in range(C)
        ]
        ch = []
        mc = []
        for g in range(C):
            ch.append(H('ch', (seed, 't*'), B[0]) if g == 0 else H('ch', B[g], ch[-1]))
        A = ch[-1]
        Psi = [H('Psi', A, g) for g in range(C)]
        cm = [cmf(O[J][0], s.ps(Psi[J // 2]), J % 2, O[J][1]) for J in range(2 * C)]
        for g in range(C):
            mc.append(
                H(
                    'mc',
                    (seed, 't*') if g == 0 else mc[-1],
                    B[g],
                    cm[2 * g] if g else 0,
                    cm[2 * g + 1],
                    parts[2 * g],
                    parts[2 * g + 1],
                )
            )
        sr = (seed, 'sr')
        M = H('M', mc[-1], n, sr)
        nu = fr('nu')
        out = [H('lk', nu, B[g], ch[g], mc[g], A, M) for g in range(C)]
        nx = ('nx', n, l, fee, sr)
        T = []
        for g in range(C):
            off = n % 2 and g == C - 1
            y = lambda d: tuple((s.y(i, e + d), name(s.y(i, e + d))) for i in I[2 * g : 2 * g + 2])
            s1 = fr('s1')
            pr = (s.ps(Psi[g]), cm[2 * g], parts[2 * g]) + (() if off else (cm[2 * g + 1], parts[2 * g + 1]))
            T.append(
                dict(
                    sa=fr('sa'),
                    y0=y(0),
                    y1=y(1),
                    s1=s1,
                    Y1=H('Y1', s1, y(1)),
                    Psi=Psi[g],
                    oc=s.oc(pr),
                    i=out[g - 1],
                    o=out[g],
                    cr=H('cr', fr('key'), nx, M),
                    pair=pr,
                    num=(n, g, e),
                )
            )
        for J in range(n):
            s.notes.append(dict(ow=O[J][0], psi=s.ps(Psi[J // 2]), j=J % 2, v=O[J][1], k='adv'))
        lv = {g: T[g] for g in range(C)}
        for p, f in (extra or {}).items():
            lv[p] = f(T)
        d1 = climb({p: H('d', t['cr'], ptf(t, s.rules)) for p, t in lv.items()})
        s.trees[d1] = lv
        for g in range(C):
            s.proved.add((d1, g, nx))
        return dict(n=n, l=l, fee=fee, sr=sr, d1=d1, M=M, T=T, ins=ins)

    def oc(s, q):
        return ocf(q[0], q[1], q[3] if len(q) > 3 else cmf(0, q[0], 1, 0), q[2], q[4] if len(q) > 3 else 0, len(q) == 3)

    def junk(s, v, link=None, num=None, y0=None, y1=None):
        P = fr('P')
        o = dict(ow=fr('ow'), psi=name(P), j=0, v=v, k='adv')
        s.notes.append(o)
        pr = (o['psi'], s.cm(o), fr('x'), cmf(fr('o'), o['psi'], 1, 0), fr('x'))
        y = lambda: tuple((a, name(a)) for a in (fr('j'), fr('j')))
        y1 = y1 or y()
        s1 = fr('s')
        return dict(
            sa=fr('sa'),
            y0=y0 or y(),
            y1=y1,
            s1=s1,
            Y1=H('Y1', s1, y1),
            Psi=P,
            oc=s.oc(pr),
            i=link,
            o=link,
            cr=fr('cr'),
            pair=pr,
            num=num,
        )

    def jring(s, ts):
        lv = dict(enumerate(ts))
        d1 = climb({p: H('d', t['cr'], ptf(t, s.rules)) for p, t in lv.items()})
        s.trees[d1] = lv
        return d1

    # --- relation of P: rows on x = (d1, n) and the e it claims
    def rows(s, d1, n, e, with1, wire=True):
        C = (n + 1) // 2
        lv = s.trees[d1]
        o = []
        if any(g not in lv for g in range(C)):
            return None
        for g in range(C):
            t = lv[g]
            k = 1 if n % 2 and g == C - 1 else 2
            if wire and t['i'] != lv[(g - 1) % C]['o']:
                return None
            if 'num' in s.rules and t['num'] != (n, g, e):
                return None
            o += (
                [(0, x) for x in t['y0'][:k]]
                + ([(1, x) for x in t['y1'][:k]] if with1 else [])
                + [('Q', (t['Psi'], t['oc']))]
            )
        return o

    def tag(s, ws, seam):
        return [({0: 'T', 1: 'F', 'Q': 'Q'}[t] if seam else {0: 'F', 'Q': 'Q'}[t], x) for t, x in ws if seam or t != 1]

    fp = None

    def ps(s, P):
        return s.fp or name(P)

    def w(s, d, n, e, wire=True):
        r = s.rows(d, n, e, True, wire)
        return r and [(t, x[0] if t != 'Q' else H('k', *x)) for t, x in r]

    def cl(s, ws, P, e, y1=True):
        if P['inner']:
            return [x for x in ws if x[0] != 1 or (P['h1'] and y1)]
        return s.tag(ws, e == ep(s.h) - 1)

    def io(s, P):
        a = []
        b = []
        f = Counter()
        for d, n, e, st in P['rows']:
            r = s.w(d, n, e)
            if r is None:
                return None
            a += s.cl(r, P, e)
        for u in P['subs']:
            a += s.cl([(t, x) for t in u['out'] for x in u['out'][t]], P, u['e'])
        for d, n, e, sm, y1 in P['neg']:
            r = s.w(d, n, e, False)
            if r is None:
                return None
            b += s.cl(r, P, ep(s.h) - sm, y1)
        for d, n, e in P['cut']:
            f['F'] += n
            f['Q'] += (n + 1) // 2
        return a, b, f

    def mk(s, rows=(), subs=(), neg=(), cut=(), inner=0, e=0, h1=1, key=None, want=None):
        P = dict(
            rows=list(rows), subs=list(subs), neg=list(neg), cut=list(cut), inner=inner, e=e, h1=h1, out={}, bits={}
        )
        z = s.io(P)
        if z is None or None in P['subs']:
            return None
        a, b, f = z
        for t in ((0, 1, 'Q') if inner else 'FTQ'):
            A = [x for c, x in a if c == t]
            B = [x for c, x in b if c == t]
            n = 4
            while n < len(A) + len(B) + f[t] + 2:
                n *= 2
            A += [PAD] * (n - len(A))
            R = Counter(A)
            R.subtract(B)
            if min(R.values()) < 0:
                return None
            L = sorted([x for x in R.elements() if x != PAD], key=key or repr)
            k = len(L) - f[t] if want is None else want[t]
            k = max(k, 0)
            out = (L + [PAD] * n)[:k]
            rest = list((R - Counter(out)).elements())
            rest.sort(key=lambda x: x == PAD)
            S = out + B + rest
            if len(S) != n:
                return None
            pos = {}
            for i, x in enumerate(S):
                pos.setdefault(x, []).append(i)
            P['bits'][t] = (n, route([pos[x].pop() for x in A]))
            P['out'][t] = out
        return P

    def rel(s, P):
        z = s.io(P)
        if z is None:
            return False
        a, b, f = z
        if set(P['bits']) != set((0, 1, 'Q') if P['inner'] else 'FTQ') or set(P['out']) != set(P['bits']):
            return False  # every network is there
        for t, (n, c) in P['bits'].items():
            A = [x for u, x in a if u == t]
            y = net(c, A + [PAD] * (n - len(A)))
            if len(A) > n or len(y) != n:
                return False  # and loses no wire
            S = P['out'][t] + [x for u, x in b if u == t]
            if y[: len(S)] != S or ('pad' in s.rules and any(x != PAD for x in y[len(S) + f[t] :])):
                return False
        return all(s.rel(u) for u in P['subs'])

    def tree(s, P, anc=()):
        return [(P, anc)] + [z for u in P['subs'] for z in s.tree(u, anc + (P,))]

    def V(s, P, recs):
        if P is None or not s.rel(P):
            return False
        on = s.rules
        x = ep(s.h)
        by = {r['d1']: r for r in recs}
        seen = Counter()
        T = s.tree(P)
        dead = []
        for r in recs:
            if not (r['l'] <= s.h < r['l'] + LIFE) or any(
                (r['d1'], g, ('nx', r['n'], r['l'], r['fee'], r['sr'])) not in s.proved
                for g in range((r['n'] + 1) // 2)
            ):
                return False
        for u, anc in T:
            if anc:
                p = anc[-1]
                if u['e'] not in (x, x - 1) or u['cut']:
                    return False
                if p['inner'] and (('sube' in on and p['e'] != u['e']) or ('has1' in on and p['h1'] and not u['h1'])):
                    return False
                if not p['inner'] and u['e'] < x and not u['h1']:
                    return False
            for d, n, e, st in u['rows']:
                if anc and e != u['e']:
                    return False
                if st == 'live':
                    if d not in by or by[d]['n'] != n or idx(by[d]['l']) != e:
                        return False
                    seen[d] += 1
                elif not anc:
                    return False
                else:
                    dead.append([(d, n, e), anc, 0, 0])
        if any(seen[d] != 1 for d in by):
            return False
        for u, anc in T:
            for j, L in ((2, u['neg']), (3, u['cut'])):
                for z in L:
                    o = next(
                        (
                            o
                            for o in dead
                            if o[0] == z[:3]
                            and not o[j]
                            and not ('once' in on and o[5 - j])
                            and ('above' not in on or any(a is u for a in o[1]))
                        ),
                        None,
                    )
                    if not o:
                        return False
                    o[j] = 1
                    if j == 2 and (
                        ('negY1' in on and not z[4]) or ('seamneg' in on and not u['inner'] and z[3] != (z[2] < x))
                    ):
                        return False
                    if j == 3 and (
                        ('win' in on and (s.md.get(z[0], (-99,))[0] < s.h - W or s.md[z[0]][2] != x))
                        or ('inne' in on and z[2] != x)
                    ):
                        return False
        if 'once' in on and any(not (o[2] or o[3]) for o in dead):
            return False
        pr = {H('k', t['Psi'], t['oc']): t for lv in s.trees.values() for t in lv.values()}
        if PAD in P['out']['Q']:
            return False
        F = [name(y) for y in P['out']['F']]
        Tt = [name(y) for y in P['out']['T']]
        Q = [pr[k]['pair'] for k in P['out']['Q']]
        if 'nmpsi' in on and any(name(pr[k]['Psi']) != pr[k]['pair'][0] for k in P['out']['Q']):
            return False
        if 'cnt' in on and (len(F), len(Tt), len(Q)) != (
            sum(r['n'] for r in recs),
            sum(r['n'] for r in recs if idx(r['l']) < x),
            sum((r['n'] + 1) // 2 for r in recs),
        ):
            return False
        if len(set(F)) < len(F) or len(set(Tt)) < len(Tt) or len({q[0] for q in Q}) < len(Q):
            return False
        if P['cut'] and 'psiw' in on and any(s.mp.get(q[0], -99) >= s.h - W for q in Q):
            return False
        if any(f in s.N.get(x, ()) for f in F) or ('tested' in on and any(t in s.N.get(x - 1, ()) for t in Tt)):
            return False
        ins = {s.cm(i) for r in recs for i in r['ins']}
        sh = set(F + Tt)
        for o in s.notes:
            if s.cm(o) not in ins and any(name(s.y(o, f)) in sh for f in (x - 1, x, x + 1)):
                s.ev['Thf'] += 1
        for c in ins:
            s.filed[c] += 1
            s.ev['Dbl'] += s.filed[c] > 1
            s.ev['Dev'] += name(H('nf', c, x)) not in F
        s.N.setdefault(x, set()).update(F)
        for q in Q:
            s.ev['Dbl'] += q[0] in s.mp
            s.mp[q[0]] = s.h
            s.leaves += [(c, s.h) for c in q[1::2]]
        for r in recs:
            s.md[r['d1']] = (s.h, r['n'], idx(r['l']))
            s.supply -= r['fee']
        L = dict(s.leaves)
        live = {
            s.cm(o): o['v']
            for o in s.notes
            if s.cm(o) in L and all(name(s.y(o, f)) not in s.N.get(f, ()) for f in range(x + 1))
        }
        s.ev['Sup'] += sum(live.values()) > s.supply
        s.ev = +s.ev
        return True


def fuzz(rules, seed):
    r = random.Random(seed)
    s = N(rules)
    [s.mint(30) for _ in range(14)]
    past = []
    ok = Counter()
    for s.h in range(1, 26):
        for _ in range(50):
            L = dict(s.leaves)
            rs = []
            x = ep(s.h)
            for _ in range(r.choice((1, 1, 2, 3))):
                l = max(0, s.h - r.randrange(LIFE))
                c = [
                    o
                    for o in s.notes
                    if o['v'] > 3
                    and L.get(s.cm(o), 99) < l
                    and all(name(s.y(o, f)) not in s.N.get(f, ()) for f in range(idx(l)))
                ]
                if r.random() < 0.85:
                    c = [o for o in c if all(name(s.y(o, f)) not in s.N.get(f, ()) for f in range(x + 1))]
                if not c:
                    continue
                n = r.choice((2, 2, 2, 3, 4, 5))
                C = (n + 1) // 2
                n2 = r.choice((2 * C + 1, 2 * C + 2))
                s.fp = r.choice(list(s.mp)) if n == 2 and s.mp and r.random() < 0.05 else None
                rs.append(
                    s.ring(
                        [r.choice(c)],
                        n,
                        l,
                        1,
                        extra=({C: lambda T: s.junk(99, T[-1]['o'], (n2, C, idx(l)))} if r.random() < 0.4 else None),
                    )
                )
                s.fp = None
            if not rs:
                continue
            R = lambda y, st='live': (y['d1'], y['n'], idx(y['l']), st)
            a = rs[0]
            ea = idx(a['l'])
            v = a['T'][0]
            pp = ((PAD, 0), (PAD, 0))
            vic = r.choice(s.notes)
            vy = lambda f: ((s.y(vic, f), 0), (fr('j'), 0))

            def J(e):
                c = lambda: r.choice((None, None, v['y0'], v['y1'], pp, vy(x), (v['y0'][0], (PAD, 0))))
                return (s.jring([s.junk(99, 0, (2, 0, e), y0=c(), y1=c())]), 2, e)

            def O():
                o = r.choice(past[-5:])
                return (
                    o['d1'],
                    r.choice((o['n'],) * 4 + (o['n'] + 1, o['n'] + 2)),
                    r.choice((idx(o['l']),) * 3 + (x,)),
                )

            I = lambda rows, e, **k: s.mk(rows, inner=1, e=e, h1=k.pop('h1', r.random() < 0.75), **k)
            ng = lambda z: z + (r.random() < 0.3 if r.random() < 0.3 else z[2] < x, r.random() < 0.6)
            mine = {y[0] for t in a['T'] for y in t['y0'] + t['y1']} | {H('k', t['Psi'], t['oc']) for t in a['T']}
            key = lambda y: (name(y) in s.N.get(x, ()) or (y[0] == 'k' and name(y[1]) in s.mp), y in mine, r.random())
            cn = dict(
                F=sum(y['n'] for y in rs),
                T=sum(y['n'] for y in rs if idx(y['l']) < x),
                Q=sum((y['n'] + 1) // 2 for y in rs),
            )
            want = r.choice((None, cn, cn, dict(cn, F=cn['F'] + r.choice((-1, 1)))))
            m = r.randrange(9)
            top = [R(y) for y in rs[1:]]
            e2 = r.choice((ea, ea, x, x - 1))
            K = dict(key=key, want=want)
            try:
                if m == 0:
                    P = s.mk([R(y) for y in rs], **K)
                elif m == 1:
                    P = s.mk(top, [I([R(a)], ea)], **K)
                elif m == 2:
                    j = J(e2)
                    P = s.mk(top, [I([R(a)], ea), I([j + ('dead',)], e2)], neg=[ng(j)] if r.random() < 0.8 else [], **K)
                elif m == 3:
                    j = J(ea)
                    P = s.mk(
                        top, [I([], e2, subs=[I([R(a)], ea), I([j + ('dead',)], ea, h1=1)], neg=[ng(j)], h1=1)], **K
                    )
                elif m == 4:
                    j = J(ea)
                    P = s.mk(top, [I([j + ('dead',)], ea), I([], ea, subs=[I([R(a)], ea)], neg=[ng(j)])], **K)
                elif m == 5:
                    P = s.mk(top, [I([], e2, subs=[I([R(a)], ea), I([R(a, 'dead')], ea)], neg=[ng(R(a)[:3])])], **K)
                elif not past:
                    continue
                elif m == 6:
                    o = O() if r.random() < 0.8 else J(x)
                    P = s.mk(top, [I([R(a)], ea), I([o + ('dead',)], o[2])], cut=[o], **K)
                elif m == 7:
                    o = O()
                    j = J(e2)
                    P = s.mk(
                        top,
                        [I([R(a)], ea), I([o + ('dead',)], o[2]), I([j + ('dead',)], e2)],
                        cut=[o],
                        neg=[ng(r.choice((o, j)))],
                        **K,
                    )
                else:
                    o = O()
                    P = s.mk(top, [I([R(a), o + ('dead',)], ea)], cut=[o], **K)
            except (TypeError, KeyError):
                continue
            if s.V(P, rs):
                past += rs
                ok[m] += 1
                break
        if s.ev:
            break
    return dict(s.ev), ok


if __name__ == '__main__':
    for n in (2, 4, 8):

        def allb(n):
            if n == 2:
                return [[0], [1]]
            S = allb(n // 2)
            B = list(itertools.product((0, 1), repeat=n // 2))
            return (
                ([a, u, v, o] for a in B for u in S for v in S for o in B)
                if n == 8
                else [[a, u, v, o] for a in B for u in S for v in S for o in B]
            )

        z = Counter(tuple(net(c, list(range(n)))) for c in allb(n))
        print(
            'wires',
            n,
            'settings',
            sum(z.values()),
            'distinct perms',
            len(z),
            'all perms',
            all(sorted(k) == list(range(n)) for k in z),
            flush=True,
        )
    from multiprocessing import Pool

    n = int(sys.argv[1])
    less = lambda *k: tuple(a for a in ALL if a not in k)
    J = (
        [('all', ALL, 4 * n)]
        + [('less ' + k, less(k), n) for k in ALL]
        + [
            ('less ' + ','.join(k), less(*k), n)
            for k in (
                ('negY1', 'has1'),
                ('cnt', 'pad'),
                ('cnt', 'negY1'),
                ('cnt', 'has1'),
                ('cnt', 'sube'),
                ('cnt', 'seamneg'),
                ('win', 'inne'),
                ('cnt', 'above'),
            )
        ]
    )
    with Pool() as p:
        for nm, fx, k in J:
            Z = p.starmap(fuzz, [(fx, i) for i in range(k)])
            c = Counter()
            e = Counter()
            [c.update(b) for _, b in Z]
            [e.update(a.keys()) for a, _ in Z]
            print(nm, '| worlds', k, dict(e), '| blocks', sum(c.values()), dict(sorted(c.items())), flush=True)
