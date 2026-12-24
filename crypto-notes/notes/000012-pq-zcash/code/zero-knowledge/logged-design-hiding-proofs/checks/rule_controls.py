# Exhaustive and seeded random checks of toy models on free terms for the logged design: pile acceptance and supply,
# half-step name tables, and approval chains.
import itertools, random

# H builds free terms; a proof exists iff its relation holds. A flag set to 1 applies that test; a flag set to 0 gives a
# control without it.
H = lambda *a: a


# ---------- piles ----------
def y(o, f):
    return H('nf', o, f) if o[0] == 'n' else H('dm', o, f)


def group(rec, g, e, w, leaves, N, F):
    # w: ins, outs(v0=w,v1), sp, s, y1, Bp..; returns pt or None
    n = rec['n']
    off = n % 2 == 1 and g == (n + 1) // 2 - 1
    v = []
    for j, o in enumerate(w['ins']):
        if off and j == 1 and (o != ('d', 0) or w['outs'][1] != 0):
            return None
        if o[0] == 'n':
            if o not in leaves or any(H('nm', y(o, f)) in N.get(f, ()) for f in range(leaves[o], e)):
                return None
            v.append(o[2])
        else:
            v.append(0)
    fee = rec['fee'] if g == 0 else 0
    if g == 0 and fee <= 0:
        return None
    if fee > w['outs'][0] or w['s'] != w['sp'] + sum(v) - sum(w['outs']):
        return None
    y0 = [y(o, e) for o in w['ins']]
    y1 = w.get('y1') or [y(o, e + 1) for o in w['ins']]
    if F['next_names'] and y1 != [y(o, e + 1) for o in w['ins']]:
        return None
    psi = H('psi', w['A'], g)
    pair = (psi, w['outs'][0] - fee, None if off else w['outs'][1])
    C = (n + 1) // 2
    return dict(
        y0=y0, y1=y1, pair=pair, inn=H('lk', w['A'], (g - 1) % C, w['sp']), out=H('lk', w['A'], g, w['s']), off=off
    )


def src(p, seam):
    k = 1 if p['off'] else 2
    return ([H('nm', a) for a in (p['y1'] if seam else p['y0'])[:k]], [H('nm', a) for a in p['y0'][:k]] if seam else [])


def sub(a, b):
    b = list(b)
    for x in a:
        if x not in b:
            return False
        b.remove(x)
    return True


def block(st, ep, Ps, opens, F):
    L, N = dict(st['L']), {f: set(s) for f, s in st['N'].items()}
    fil = []
    tes = []
    prs = []
    fees = 0

    def ring(r):
        if r['n'] > 1024 or (F['min_two'] and r['n'] < 2) or not (ep - 1 <= r['e'] <= ep):
            return None
        C = (r['n'] + 1) // 2
        if len(r['w']) != C:
            return None
        ps = [group(r, g, r['e'], r['w'][g], st['L'], st['N'], F) for g in range(C)]
        return None if None in ps else ps

    for P in Ps:
        rows = []
        for r in P['recs']:
            ps = ring(r)
            if ps is None:
                return None
            fees += r['fee']
            rows += [(p, ps[(g + 1) % len(ps)], r['e'] == ep - 1) for g, p in enumerate(ps)]
        if F['capacity'] and len(rows) > P['N']:
            return None
        if (len(P['f']), len(P['t']), len(P['p'])) != (
            sum(r['n'] for r in P['recs']),
            sum(r['n'] for r in P['recs'] if r['e'] == ep - 1),
            len(rows),
        ):
            return None
        if any(len(set(P[k])) != len(P[k]) for k in 'ftp'):
            return None
        rows = rows[: P['N']]
        if any(p['out'] != q['inn'] for p, q, _ in rows):
            return None
        for k, S, wid in (
            ('f', [a for p, _, s in rows for a in src(p, s)[0]], 2 * P['N']),
            ('t', [a for p, _, s in rows for a in src(p, s)[1]], 2 * P['N']),
            ('p', [p['pair'] for p, _, _ in rows], P['N']),
        ):
            ent = P[k][:wid]
            if len(ent) != len(S) or not sub(S, ent):
                return None
        fil += P['f']
        tes += P['t']
        prs += P['p']
    for r in opens:
        ps = ring(r)
        if ps is None:
            return None
        fees += r['fee']
        s = r['e'] == ep - 1
        if F['link_single'] or len(ps) > 1:
            if any(p['out'] != ps[(g + 1) % len(ps)]['inn'] for g, p in enumerate(ps)):
                return None
        f = [a for p in ps for a in src(p, s)[0]]
        t = [a for p in ps for a in src(p, s)[1]]
        q = [p['pair'] for p in ps]
        if F['exact_lists']:
            if (r['f'], r['t'], r['p']) != (f, t, q):
                return None
        elif not (set(f) <= set(r['f']) and set(t) <= set(r['t']) and set(q) <= set(r['p'])):
            return None
        fil += r['f']
        tes += r['t']
        prs += r['p']
    for a in tes:
        if a in N.get(ep - 1, ()):
            return None
    for a in fil:
        if a in N.setdefault(ep, set()):
            return None
        N[ep].add(a)
    if len({p[0] for p in prs}) != len(prs):
        return None
    for p in prs:
        for j in (1, 2):
            if p[j] is not None:
                L[('n', (p[0], j), p[j])] = ep
    if st['supply'] - fees < 0:
        return None
    return dict(L=L, N=N, supply=st['supply'] - fees)


def sup(st):
    return (
        sum(o[2] for o, b in st['L'].items() if not any(H('nm', y(o, f)) in s for f, s in st['N'].items() if f >= b))
        > st['supply']
    )


def fuzzP(F, seed, T=4000):
    R = random.Random(seed)
    ev = acc = 0
    c = itertools.count()
    for _ in range(T):
        st = dict(L={('n', i, 9): 0 for i in range(4)}, N={}, supply=36)
        ep = 0
        for h in range(3):
            ep += R.random() < 0.4
            recs = []
            for _ in range(R.randint(1, 2)):
                n = R.choice([0, 1, 2, 2, 3, 4])
                C = (n + 1) // 2
                e = max(0, ep - R.randint(0, 1))
                A = next(c)
                ws = []
                s = sp = 0
                for g in range(C):
                    off = n % 2 and g == C - 1
                    ins = [R.choice(list(st['L'])) if R.random() < 0.6 else ('d', 1 + next(c)) for j in (0, 1)]
                    if off:
                        ins[1] = ('d', 0)
                    tot = sum(o[2] for o in ins if o[0] == 'n')
                    ex = 5 if (C == 1 and R.random() < 0.15) else 0
                    w = dict(ins=ins, outs=[tot + ex, 0], sp=ex, s=0, A=A)
                    if R.random() < 0.15:
                        w['y1'] = [H('x', next(c)), H('x', next(c))]
                    ws.append(w)
                r = dict(n=n, e=e, fee=1, w=ws)
                G = dict(F, next_names=False)
                ps = [group(r, g, e, ws[g], st['L'], st['N'], G) for g in range(C)]
                if None in ps:
                    continue
                sm = e == ep - 1
                r['f'] = [a for p in ps for a in src(p, sm)[0]]
                r['t'] = [a for p in ps for a in src(p, sm)[1]]
                r['p'] = [p['pair'] for p in ps]
                m = R.random()
                if m < 0.1:
                    r['p'] = r['p'] + [(H('j', next(c)), 7, None)]
                elif m < 0.2 and r['p']:
                    r['p'] = r['p'][:-1] + [(H('j', next(c)), 70, None)]
                elif m < 0.35:
                    for k in 'ft':
                        u = list(dict.fromkeys(r[k]))
                        r[k] = u + [H('j', next(c)) for _ in range(len(r[k]) - len(u))]
                recs.append(r)
            op = [r for r in recs if R.random() < 0.4]
            pl = [r for r in recs if r not in op]
            Ps = (
                [dict(recs=pl, N=R.choice([1, 2, 4]), **{k: [a for r in pl for a in r[k]] for k in 'ftp'})]
                if pl
                else []
            )
            s2 = block(st, ep, Ps, op, F)
            if s2:
                st = s2
                acc += 1
            if sup(st):
                ev += 1
                break
    return acc, ev


# tests: next_names = second names are those of the next epoch; min_two = a ring has at least two actions;
# capacity = a pile holds at most its row count; link_single = the link check also runs on one-group opens;
# exact_lists = open records list exactly their names and pairs
full = dict(next_names=1, min_two=1, capacity=1, link_single=1, exact_lists=1)
print('piles all tests', fuzzP(full, 1, 20000))
for k in full:
    print('piles control without', k, fuzzP(dict(full, **{k: 0}), 2))


# ---------- half steps ---------- exhaustive; Kt = K of the table used (cache)
def ep(K, Kt, e, b, sp):
    L = max(e - K, 0)
    for sw, far in itertools.product((0, 1), (0, 1)):
        if (not far and b[sw] < L) or b[1 - sw] < (e if far else L):
            continue
        ok = True
        for col in (0, 1):
            u = sw if col == 0 or far else 1 - sw
            for i in range(K):
                f = i if col and far else i + K * (i < L)
                if b[u] <= f < e:
                    fl = i + Kt * (f // K)
                    if i >= Kt or fl >= e or (fl == f and sp[u] == f):
                        ok = False
        if ok:
            return True
    return False


def run(pairs):
    n = ev = 0
    for K, Kt in pairs:
        for e in range(0, 2 * min(K, Kt) + 1):
            for b in itertools.product(range(e + 2), repeat=2):
                for s in range(b[0], e):
                    n += 1
                    ev += ep(K, Kt, e, b, (s, None))
    return n, ev


print(
    'half steps, table of the same K',
    run([(K, K) for K in range(1, 8)]),
    'table cached from smaller K',
    run([(K + 1, K) for K in range(1, 7)]),
    'from larger',
    run([(K, K + 1) for K in range(1, 7)]),
)


# ---------- signing approval for piles ----------
# Full chains on free terms. The host keeps the device's M and alters every other word; V's view must equal the plan.
def ring(n, pl, F):
    C = (n + 1) // 2
    B = [H('B', pl['in'][g], pl['ow0'] if g == 0 else 0, pl['w'][g], n, g) for g in range(C)]
    ch = H(pl['t1'], B[0])
    for g in range(1, C):
        ch = H(B[g], ch)
    mc = None
    pairs = []
    for g in range(C):
        off = n % 2 and g == C - 1
        psi = H('psi', ch, g)
        c0 = H('cm', pl['ow0'] if g == 0 else pl['o0'][g], psi, 0, pl['w'][g] - (pl['fee'] if g == 0 else 0))
        c1 = H('cm', 0, psi, 1, 0) if off else H('cm', pl['o1'][g], psi, 1, 1)
        m0, m1 = pl['p0'][g], ('' if off else pl['p1'][g])
        bit = off if F['bit'] else pl['bit'][g]
        if bit and (c1, m1) != (H('cm', 0, psi, 1, 0), ''):
            return None  # V fills a single
        mc = H(pl['t2'], B[0], c1, m0, m1) if g == 0 else H(B[g], mc, c0, c1, m0, m1)
        pairs.append((psi, c0, m0) if bit else (psi, c0, m0, c1, m1))
    return H(mc, n, pl['R'], pl['vbal'], pl['tp'], pl['sr']), pairs, pl['in'][:C]


def search(F):
    t = ev = 0
    for n in range(2, 7):
        C = (n + 1) // 2
        pl = dict(
            ow0='a',
            t1='t',
            t2='t',
            fee=1,
            R=1,
            vbal=0,
            tp=0,
            sr=0,
            **{k: [5 + g if k == 'w' else (k, g) for g in range(3)] for k in ('in', 'w', 'o0', 'o1', 'p0', 'p1')},
            bit=[bool(n % 2 and g == C - 1) for g in range(3)],
        )
        M, P, I = ring(n, pl, F)
        mv = [(k, None) for k in pl if not isinstance(pl[k], list) and k != 'fee'] + [
            (k, g) for k in pl if isinstance(pl[k], list) for g in range(C)
        ]
        for r in (1, 2, 3):
            for S in itertools.combinations(mv, r):
                for n2 in (n - 1, n, n + 1):
                    if not 2 <= n2 <= 6:
                        continue
                    q = {k: list(v) if isinstance(v, list) else v for k, v in pl.items()}
                    for k, g in S:
                        if g is None:
                            q[k] = 9
                        else:
                            q[k][g] = (not q[k][g]) if k == 'bit' else 99
                    x = ring(n2, q, F)
                    t += 1
                    ev += bool(x and x[0] == M and (x[1], x[2]) != (P, I))
    return t, ev


print('approval, bit forced', search(dict(bit=1)), 'control with bit free', search(dict(bit=0)))
