# Usage: WORLDS. Toy of facts (ring lanes, units, chain of joins, pages under d_1, lock). Free terms as hashes, ideal
# proofs.
# FALSE counts a false fact and TWICE a second spend. The toy also lets a bundle lock its facts to one payment (wake),
# which must be mined before any other payment uses them; UNPAID counts a breach of that lock.
import random, sys

K = 3
OC = 4  # groups per page, an octet in the design (toy)
PAD = lambda i: ('pp', i)


def nf(key, f):
    return ('nf', key, f)


def fact(key, lo, top):
    return ('fo', key, lo, top)


class Chain:
    def __init__(s):
        s.files = {}
        s.cur = set()
        s.ep = 0
        s.leaves = []
        s.pages = []
        s.spent = []
        s.paid = set()

    def close(s):
        s.files[s.ep] = s.cur
        s.prev = s.cur
        s.cur = set()
        s.ep += 1


def climb(x, path):
    for h, (b, sib) in enumerate(path):
        x = ('nd', h, sib, x) if b else ('nd', h, x, sib)
    return x


def tree(L):
    lv = [list(L)]
    h = 0
    while len(lv[-1]) > 1:
        a = lv[-1]
        lv.append([('nd', h, a[i], a[i + 1]) for i in range(0, len(a), 2)])
        h += 1
    return lv


def path(lv, i):
    p = []
    for a in lv[:-1]:
        p.append((i & 1, a[i ^ 1]))
        i >>= 1
    return p


place = lambda p: sum(b << h for h, (b, _) in enumerate(p))


def padnode(h, i):
    return tree([PAD(j) for j in range(i << h, (i + 1) << h)])[-1][0]


def lane(ch, e, L, off):
    key, lo, top, laps, live = L
    if 'len' not in off and top > lo + K:
        return False
    for i in range(K):
        f = lo + ((i - lo) % K)
        if 'live' not in off and live[i] != (f < top):
            return False
        if not live[i]:
            continue
        ft = i + K * laps[i]
        if 'lap' not in off and ft != f:
            return False
        if ft >= e:
            if 'future' not in off:
                return False
            continue
        if ft < 0:
            return False
        if 'gap' not in off and nf(key, f) in ch.files[ft]:
            return False
    return True


def unit(ch, B, g, X, U, lk, off):
    # returns (key,lo,top,taint) or None
    if U is None:
        return (None, 0, 0, 0)
    if U[0] == 'vac':
        return (U[1], U[2], U[2], 0)
    src, key, lo, top, pw, sx, plk, px, top1, mode = U
    Xc = climb(('pg', sx, plk, climb(fact(key, lo, top), pw)), px)
    if src == 'own':
        if Xc != X:
            return None
        if 'order' not in off and not place(px) > g % OC:
            return None
    elif src == 'next':
        o = g // OC + 1
        if o >= len(B['d1']):
            if 'wrap' not in off:
                return None
            o = 0
        if ('an', top1, Xc) != B['d1'][o]:
            return None
    else:
        d = ('an', top1, Xc)
        if 'leaf' not in off and (d, 2) not in ch.leaves:
            return None
    t = 0
    if 'lock' not in off:
        if mode == 0:
            if plk != 0:
                return None
        elif mode == 1:
            if plk != B['m']:
                return None
        else:
            if 'carry' not in off and plk != lk:
                return None
            t = 1
    return (key, lo, top, t)


def group(ch, B, g, off):
    w = B['w'][g]
    e = B['e']
    X = w['X']
    C = len(B['w'])
    if 'port' not in off and B['d1'][g // OC] != ('an', B['top'][g // OC], X):
        return False
    if 'signed' not in off and w['lk'] != B['lk']:
        return False
    for L in w['lanes']:
        if not lane(ch, e, L, off):
            return False
    src = []
    for j in (0, 1):
        u = unit(ch, B, g, X, w['units'][j], w['lk'], off)
        if u is None:
            return False
        L = w['lanes'][j]
        src += [u, (L[0], L[1], L[2], 0)]
    acc = [src[0]]
    for i in (1, 2, 3):
        a, b = acc[-1], src[i]
        if w['join'][i - 1]:
            if 'key' not in off and a[0] != b[0]:
                return False
            if 'meet' not in off and not b[1] <= a[2]:
                return False
            acc.append((b[0], a[1], b[2], (a[3] | b[3]) if 'taintflow' not in off else b[3]))
        else:
            acc.append(b)
    lv = [fact(*a[:3]) for a in acc]
    if 'full' in off and w.get('free') is not None:
        lv[0] = w['free']
    Xg = ('pg', w['sx'], w['lk'], tree(lv)[-1][0])
    if 'climb' not in off:
        if climb(Xg, w['px']) != X:
            return False
        if 'place' not in off and place(w['px']) != g % OC:
            return False
    if 'absent' not in off and g == C - 1:
        i = g % OC
        for h, (b, sib) in enumerate(w['px']):
            if not (i >> h) & 1 and sib != padnode(h, (i >> h) ^ 1):
                return False
    for j, inp in enumerate(w['in']):
        if inp is None:
            continue
        key, b = inp
        if ((key, b), 1) not in ch.leaves:
            return False
        if b < e:
            a = acc[w['pick'][j]]
            if 'inkey' not in off and a[0] != key:
                return False
            if 'inlo' not in off and not a[1] <= b:
                return False
            if 'intop' not in off and a[2] != e:
                return False
            if 'taint' not in off and a[3]:
                return False
    w['acc'] = acc
    w['lv'] = lv
    return True


def shaped(B):  # what the format fixes: one root for each page, the depth of a page, the counts in a group
    return len(B['d1']) == len(B['top']) == -(-len(B['w']) // OC) and all(
        1 << len(w['px']) == OC
        and [len(w[k]) for k in ('units', 'lanes', 'join', 'in', 'pick')] == [2, 2, 3, 2, 2]
        and all(len(L[3]) == len(L[4]) == K for L in w['lanes'])
        and all(p in range(4) for p in w['pick'])
        for w in B['w']
    )


def valid(ch, B, off):
    if not (B['e'] == ch.ep):
        return False  # toy: p=0, window = this epoch
    if 'shape' not in off and not shaped(B):
        return False
    seen = set()
    for w in B['w']:
        for inp in w['in']:
            if inp:
                n = nf(inp[0], B['e'])
                if n in ch.cur or n in seen:
                    return False
                seen.add(n)
    return all(group(ch, B, g, off) for g in range(len(B['w'])))


true = lambda ch, k, lo, top: all(f in ch.files and nf(k, f) not in ch.files[f] for f in range(lo, top))
cnt = [0]


def fresh():
    cnt[0] += 1
    return cnt[0]


def L_(key, lo, top):
    f = [lo + ((i - lo) % K) for i in range(K)]
    return (key, lo, top, [x // K for x in f], [x < top for x in f])


def okl(ch, key, lo, top):
    return all(nf(key, f) not in ch.files[f] for f in range(lo, min(top, ch.ep)))


MUT = 'len live lap future gap cyc unk mode mode lk key meet free junk inp dup'.split()


def build(R, ch, keys, known, notes, wild, lk=0, m=None, C=None, off=(), dead=()):
    C = C or R.choice((1, 1, 1, 2, 3, 5))
    e = ch.ep
    m = m or ('m', fresh())
    mut = R.choice(MUT) if wild else None
    mg = R.randrange(C)
    spentk = [k for k, b in ch.spent] or keys
    focus = (
        R.choice(spentk)
        if wild and mut not in ('mode', 'lk') and R.random() < 0.7
        else R.choice(keys[:6]) if R.random() < 0.6 else R.choice(keys)
    )
    junk = (focus, 0, e)
    W = [None] * C
    tgt = [[None, None] for _ in range(C)]
    acc = [[junk + (0,)] * 4 for _ in range(C)]
    used = set()
    for g in reversed(range(C)):
        mu = mut if g == mg else None
        w = W[g] = dict(sx=fresh(), lk=0 if mu == 'lk' else lk, units=[None, None], lanes=[], join=[], pick=[1, 1])
        w['in'] = [None, None]
        if mu == 'free':
            w['free'] = fact(*junk)
        s = []
        for j in (0, 1):
            o = g // OC
            cand = []
            for op in known:
                if op[5] in (0, m, w['lk']) or mu == 'mode':
                    cand.append((('k', op), op[:3] + (int(op[5] not in (0, m)),)))
            for x in range(g + 1, C):
                if x // OC <= o + 1:
                    for i in range(4):
                        cand.append(
                            (
                                ('g', x, i),
                                (W[x]['free'][1:] if i == 0 and 'full' in off and W[x].get('free') else acc[x][i][:3])
                                + (int(W[x]['lk'] not in (0, m)),),
                            )
                        )
            if mu == 'unk' and dead:
                cand = [(('k', op), op[:3] + (0,)) for op in dead]
            if mu == 'cyc' and j == 0:
                x = R.choice([y for y in range(C) if y <= g])
                cand = [(('g', x, 0), junk + (int(lk not in (0, m)),))]
            if mu == 'junk' and j == 0 and R.random() < 0.5:
                cand = [(('g', -1, 0), junk + (0,))]
            c2 = [c for c in cand if c[1][0] == focus and c[1][1] < c[1][2]]
            if c2 and R.random() < 0.8:
                cand = c2
            u = (None, 0, 0, 0)
            if cand and (R.random() < 0.7 or mu in ('cyc', 'junk', 'unk', 'mode')):
                tgt[g][j], u = R.choice(cand)
            prev = u if u[0] is not None else (s[-1] if s and R.random() < 0.7 else None)
            if prev and R.random() < 0.85:
                key = prev[0]
                lo = min(max(prev[2], 0), e)
            else:
                key = focus if R.random() < 0.7 else R.choice(keys)
                lo = R.choice((0, R.randrange(e + 1), max(0, e - K)))
            if mu == 'meet':
                lo = min(e, lo + R.randrange(1, 3))
            if mu == 'key':
                key = focus
            top = min(e, lo + K)
            if mu == 'len':
                top = min(e, lo + 2 * K)
            if mu == 'future':
                top = lo + K
            if mu not in ('gap', 'live', 'lap', 'len'):
                while not okl(ch, key, lo, top):
                    top -= 1
            L = L_(key, lo, top)
            for i in range(K):
                f = lo + ((i - lo) % K)
                if f < min(top, e) and nf(key, f) in ch.files[f]:
                    if mu == 'live':
                        L[4][i] = False
                    if mu == 'lap':
                        L[3][i] = R.randrange(0, e // K + 1)
            w['lanes'].append(L)
            s += [u, L[:3] + (0,)]
        a = [s[0]]
        for i in (1, 2, 3):
            p, q = a[-1], s[i]
            if q[0] is None and p[0] is not None:
                q = s[i] = (p[0], p[2], p[2], 0)
                w['units'][1] = ('vac',) + q[:3]
            ok = p[0] == q[0] and q[1] <= p[2]
            jn = (
                (ok and R.random() < 0.9)
                or (mu == 'key' and q[1] <= p[2] and p[0] is not None)
                or (mu == 'meet' and p[0] == q[0])
            )
            w['join'].append(jn)
            a.append((q[0], p[1], q[2], p[3] | q[3]) if jn else q)
        acc[g] = a
        for j in (0, 1):
            c = [
                (n, i)
                for n in notes
                for i in range(4)
                if n not in used
                and (
                    n[1] >= e
                    or (a[i][0] == n[0] and a[i][1] <= n[1] and a[i][2] == e and (not a[i][3] or mu in ('mode', 'inp')))
                )
            ]
            if mu == 'inp':
                c += [(n, i) for n in ch.spent for i in range(4)]
            c = [x for x in c if nf(x[0][0], e) not in ch.cur]
            c = [x for x in c if x[0][1] > 0 or e >= 7 or x[0][0] == 'a']
            if c and R.random() < 0.5:
                w['in'][j], w['pick'][j] = R.choice(c)
                used.add(w['in'][j])
    if mut == 'cyc':
        x = tgt[mg][0][1]
        if x < mg:  # close the loop: x's first unit cites mg's first leaf
            tgt[x][0] = ('g', mg, 0)
            t = W[x]['lanes'][0][:3] + (0,)
            W[x]['join'] = [False, False, False]
            W[x]['in'] = [None, None]
            tgt[x][1] = None
            W[x]['units'][1] = None
            acc[x] = [junk + (0,), t, (None, 0, 0, 0), W[x]['lanes'][1][:3] + (0,)]
            for y in range(x):
                tgt[y] = [None, None]
                W[y]['join'] = [False] * 3
                W[y]['in'] = [None, None]
                W[y]['units'] = [None, None]
                acc[y] = [(None, 0, 0, 0), W[y]['lanes'][0][:3] + (0,), (None, 0, 0, 0), W[y]['lanes'][1][:3] + (0,)]
    if mut == 'dup' and C == 2:
        W[0] = dict(W[1])
        W[0]['in'] = [None, None]
        W[0]['units'] = list(W[1]['units'])
        acc[0] = acc[1]
        tgt[0] = tgt[1]
    acc = [[x[:3] for x in a] for a in acc]
    wild = mut == 'junk'
    NO = -(-C // OC)
    T = []
    XT = []
    d1 = []
    tops = []
    for g in range(C):
        lv = [fact(*a) for a in acc[g]]
        if 'full' in off and W[g].get('free'):
            lv[0] = W[g]['free']
        T.append(tree(lv))
    jt = tree([fact(*junk)] * 4)
    jx = ('pg', 0, 0, jt[-1][0])
    jpl = {}
    for o in range(NO):
        xs = [
            ('pg', W[g]['sx'], W[g]['lk'], T[g][-1][0]) if g < C else PAD(g % OC) for g in range(o * OC, (o + 1) * OC)
        ]
        pl = list(range(OC))
        if wild and o == mg // OC:
            i = R.randrange(OC)
            if o * OC + i < C and R.random() < 0.5:  # move a group to another place, junk in its own
                i2 = R.randrange(OC)
                if o * OC + i2 >= C:
                    xs[i2] = xs[i]
                    pl[i] = i2
            xs[i] = jx
            jpl[o] = i
        if mut == 'dup' and C == 2:
            xs[0] = jx
            jpl[0] = 0
            pl[0] = 1
        t = tree(xs)
        XT.append(t)
        tops.append(fresh())
        d1.append(('an', tops[-1], t[-1][0]))
        for g in range(o * OC, min(C, (o + 1) * OC)):
            W[g]['X'] = t[-1][0]
            W[g]['px'] = path(t, pl[g % OC])
            if 'port' in off and o in jpl:
                xs2 = [
                    ('pg', W[x]['sx'], W[x]['lk'], T[x][-1][0]) if x < C else PAD(x % OC)
                    for x in range(o * OC, (o + 1) * OC)
                ]
                t2 = tree(xs2)
                W[g]['X'] = t2[-1][0]
                W[g]['px'] = path(t2, g % OC)
    ops = []
    for g in range(C):
        for i in range(4):
            ops.append(
                T[g][0][i][1:] + (path(T[g], i), W[g]['sx'], W[g]['lk'], path(XT[g // OC], g % OC), tops[g // OC])
            )
    for o, i in jpl.items():
        ops.append(junk + (path(jt, 0), 0, 0, path(XT[o], i), tops[o]))
    for g in range(C):
        for j in (0, 1):
            t = tgt[g][j]
            if t is None:
                continue
            if t[0] == 'k':
                op = t[1]
                src = 'chain'
            elif t[1] < 0:
                o = g // OC
                if o not in jpl:
                    continue
                op = junk + (path(jt, 0), 0, 0, path(XT[o], jpl[o]), tops[o])
                src = 'own'
            else:
                op = ops[4 * t[1] + t[2]]
                src = 'own' if t[1] // OC == g // OC else 'next'
            plk = op[5]
            mode = 0 if plk == 0 else 1 if plk == m else 2
            if mut == 'mode' and R.random() < 0.5:
                mode = R.randrange(3)
            W[g]['units'][j] = (src,) + op + (mode,)
    return dict(e=e, m=m, lk=lk, w=W, d1=d1, top=tops), ops


def world(seed, off, steps=300):
    R = random.Random(seed)
    ch = Chain()
    keys = ['a', 'b', 'c', 'd', 'e', 'f']
    notes = [(k, 0) for k in keys]
    ch.leaves = [(n, 1) for n in notes]
    known = []
    dead = []
    acc = 0
    old = 0
    locked = {}  # (page salt, key, lo, top) -> whether the fact rests on a lock
    wake = ('m', 'wake')
    for s in range(steps):
        if R.random() < 0.04 and ch.ep < 10:
            ch.close()
            k = 'n%d' % ch.ep
            keys.append(k)
            notes.append((k, ch.ep))
            ch.leaves.append(((k, ch.ep), 1))
        r = R.random()
        lk = wake if r < 0.5 else 0
        m = wake if 0.5 <= r < 0.52 else None
        B, ops = build(R, ch, keys, known, notes, R.random() < 0.5, lk, m, off=off, dead=dead)
        if R.random() < 0.1 or not valid(ch, B, off):
            dead += ops[:1] + ops[-1:]
            dead = dead[-20:]  # dropped or refused forms stay known
            continue
        acc += 1
        # provenance: does an input rest on a page of a sponsored plan, outside the wake, before the wake is mined?
        for g in reversed(range(len(B['w']))):
            w = B['w'][g]
            dep = []
            for j in (0, 1):
                U = w['units'][j]
                d = U is not None and U[0] != 'vac' and U[2] < U[3] and locked.get((U[5], U[1], U[2], U[3]), False)
                dep += [d, False]
            da = [dep[0]]
            for i in (1, 2, 3):
                da.append((da[-1] or dep[i]) if w['join'][i - 1] else dep[i])
            for i, a in enumerate(w['acc']):
                locked[(w['sx'],) + a[:3]] = locked.get((w['sx'],) + a[:3], True) and (
                    (B['lk'] != 0) or (da[i] and B['m'] != wake)
                )
            for j, inp in enumerate(w['in']):
                if inp and inp[1] < B['e'] and da[w['pick'][j]] and B['m'] != wake:
                    return 'UNPAID', acc, old
        for w in B['w']:
            for x in w['lv']:
                if x[2] < x[3] and not true(ch, *x[1:]):
                    return 'FALSE', acc, old
            for inp in w['in']:
                if inp:
                    if inp in ch.spent:
                        return 'TWICE', acc, old
                    ch.spent.append(inp)
                    ch.cur.add(nf(inp[0], B['e']))
                    old += B['e'] - inp[1] > 2 * K
        for d in B['d1']:
            ch.leaves.append((d, 2))
        known += [o for o in ops if o[0] is not None and o[1] < o[2]]
        known = known[-40:]
    return None, acc, old


def misshapen(kind):  # a valid bundle of five groups, given room for facts that no group tested, or a pick out of range
    ch = Chain()
    ch.close()
    notes = [(k, 0) for k in 'ab']
    ch.leaves = [(n, 1) for n in notes]
    for seed in range(999):
        B = build(random.Random(seed), ch, ['a', 'b'], [], notes, False, C=5)[0]
        spend = [(w, j) for w in B['w'] for j in (0, 1) if w['in'][j] and w['pick'][j] == 3]
        if spend and valid(ch, B, ()):
            break
    junk = ('pg', 0, 0, tree([fact('a', 0, 9)] * 4)[-1][0])
    if kind == 'extra root':
        B['top'].append(0)
        B['d1'].append(('an', 0, junk))
    if kind == 'deeper page':
        for w in B['w'][:OC]:
            w['X'] = ('nd', 2, w['X'], junk)
            w['px'] = w['px'] + [(0, junk)]
            w['units'] = [u[:7] + (u[7] + [(0, junk)],) + u[8:] if u and u[0] == 'own' else u for u in w['units']]
        B['d1'][0] = ('an', B['top'][0], B['w'][0]['X'])
    if kind == 'pick -1':
        spend[0][0]['pick'][spend[0][1]] = -1
    return B, ch


if __name__ == '__main__':
    N = int(sys.argv[1])
    a = o = bad = 0
    for s in range(N):
        r = world(s, ())
        bad += r[0] is not None
        a += r[1]
        o += r[2]
    print('intact worlds', N, 'events', bad, 'accepted', a, 'spends older than two lanes', o, flush=True)
    for (
        m
    ) in 'len live lap future gap order wrap leaf lock carry port signed key meet taintflow full climb place absent inkey inlo intop taint'.split():
        ev = {}
        for s in range(N // 3):
            r = world(10**6 + s, (m,))[0]
            ev[r] = ev.get(r, 0) + 1
        print(m, ev, flush=True)
    for kind in ('as built', 'extra root', 'deeper page', 'pick -1'):
        B, ch = misshapen(kind)
        print(
            'crafted,', kind + ': accepted', valid(ch, B, ()), '| without the test of shape', valid(ch, B, ('shape',))
        )
