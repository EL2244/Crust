# Toy of the cover rule for head proofs. H: lazily sampled ideal function. Proofs: ideal (registered iff the relation
# holds). V reads block JSON only.
# Usage: NC PLACE; the class size NC stands for 1,024; PLACE 1 tests the places of pieces, 0 is the control without that
# test.
import json, random, itertools, sys

RG = random.Random(1)
R = {}


def H(*a):
    k = json.dumps(a)
    if k not in R:
        R[k] = RG.randbytes(16).hex()
    return R[k]


nm = lambda y: H('nm', y)
E, GAM, LAM, GR, AGE = 24, 2, 12, 2, 4  # epoch, lag, life, grid (16), age (64)
ep = lambda h: h // E
idx = lambda l: max(l - GAM, 0) // E
PROVED = set()
APPR = set()


def climb(d, pl, sib):
    for j in range(3):
        d = H('oct', j, *((d, sib[j]) if not pl >> j & 1 else (sib[j], d)))
    return d


def dhat(o):
    return H('d1', o['key'], o['nx'], o['y0'], o['Y1'], o['B'], o['Bp'], o['ac'])


def cm(n):
    return H('cm', n)  # note = [kd,v,r]


def y(n, f):
    return H('nf', n, f) if n[0] != 'dum' else H('dm', n, f)


def Bw(th, sg, rem, Dst, kd, n, g):
    return H('B', th, sg, rem, H('D', Dst, kd), n, g)


def grp_rel(core, files, g, o, w):
    e, C = core['e'], core['C']
    gp = (g - 1) % C
    vin = 0
    words = [e, C, core['fee'], w['sg'], w['sgp'], w['out'][1]] + [n[1] for n in w['in'] if n[0] != 'dum']
    if (len(w['in']), len(o['y0']), len(w['y1'])) != (2, 2, 2) or any(type(x) is not int for x in words):
        return 0
    if o['ac'] != H('ac', w['sl'], H('rt', w['leaves']), w['l']):
        return 0
    for j, n in enumerate(w['in']):
        if o['y0'][j] != y(n, e) or w['y1'][j] != y(n, e + 1):
            return 0
        if n[0] != 'dum':
            b = w['b'][j]
            if n[0] != w['kd'] or [cm(n), b] not in w['leaves'] or any(nm(y(n, f)) in files[f] for f in range(b, e)):
                return 0
            vin += n[1]
    if o['Y1'] != H('Y1', w['s1'], w['y1']):
        return 0
    out = w['out']
    if (
        core['cm'][g] != cm(out)
        or not 0 <= out[1] < 2**51
        or w['sg'] != (w['sgp'] + vin - out[1] - (core['fee'] if g == 0 else 0)) % 2**64
    ):
        return 0
    if o['B'] != Bw(w['th'], w['sg'], w['rem'], w['in'], w['kd'], C, g) or o['Bp'] != Bw(
        w['thp'], w['sgp'], w['remp'], w['Dst'], w['kd'], C, gp
    ):
        return 0
    r0 = 1 if g == 0 else w['remp']
    if g == 0 and w['remp'] != 0:
        return 0
    if w['seat']:
        return w['rem'] == r0 // 2 and (w['kd'], H('m', core['a'], core['cm'][1:], C), g) in APPR
    return w['rem'] == r0


def prove_grp(core, files, g, o, w, d1):
    if grp_rel(core, files, g, o, w) and climb(dhat(o), g % 8, o['sib']) == d1 and o['nx'] == H('nx', core):
        PROVED.add(H('G', core, files[: core['e']], g, d1))
        return 1
    return 0


def prove_L(x, ws):  # rows of the head proof
    carry = last = None
    if len(ws) != len(x['rows']):
        return 0
    for r, (o, t) in zip(x['rows'], ws):
        if (
            climb(dhat(o), r['g'] % 8, o['sib']) != r['d1']
            or o['nx'] != r['nx']
            or [nm(a) for a in o['y0']] != r['nf']
            or nm(o['B']) != r['a']
        ):
            return 0
        if r['g'] == 0:
            carry = o['Bp']
        elif (nm(o['Bp']) != x['b1'] and x['b1'] != 'off') if last is None else o['Bp'] != last:
            return 0
        if r['g'] == r['C'] - 1:
            if carry is not None and carry != o['B']:
                return 0
            carry = None
        last = o['B']
        l = t['l']
        if not x['lo'] <= l <= x['hi'] or o['ac'] != H('ac', t['sl'], x['tab'][l - x['lo']], l):
            return 0
        if r['seam'] and (o['Y1'] != H('Y1', t['s1'], t['y1']) or [nm(a) for a in t['y1']] != r['nf1']):
            return 0
    if carry is not None and x['b2'] != 'off' and nm(carry) != x['b2']:
        return 0
    PROVED.add(H('L', x))
    return 1


def prove_full(rec, g, o, t, pub):  # block proof of a full item: Check, Tie, gated ac
    core = rec['core']
    C = core['C']
    ok = (
        H('G', core, rec['files'], g, rec['d1']) in PROVED
        and climb(dhat(o), g % 8, o['sib']) == rec['d1']
        and [nm(a) for a in o['y0']] == core['nf'][g]
        and nm(o['B']) == core['a'][g]
        and nm(o['Bp']) == core['a'][(g - 1) % C]
    )
    if pub['gate']:
        ok = ok and o['ac'] == H('ac', t['sl'], pub['rt'], pub['l'])
    if pub['seam']:
        ok = ok and o['Y1'] == H('Y1', t['s1'], t['y1']) and [nm(a) for a in t['y1']] == pub['nf1']
    if ok:
        PROVED.add(H('F', rec, g, pub))
    return ok


lo_of = lambda hi: max(0, ((hi + AGE - LAM) // GR + 1) * GR)


class V:
    def __init__(s, rules, notes, future=None):
        s.r = rules
        s.leaves = [[cm(n), 0] for n in notes]
        s.rts = [H('rt', s.leaves)]
        s.lv = [list(s.leaves)]
        s.N = [[] for _ in range(9)]
        s.h = 0
        s.fut = future

    def root(s, l):
        return s.rts[l] if l < len(s.rts) else (s.fut[l] if s.fut and l < len(s.fut) else None)

    def xL(s, b, L):
        h = s.h
        hi = L['hi']
        if not (hi == h or (hi % GR == 0 and hi > h - AGE)) or L['lo'] != lo_of(hi):
            return
        if 'hi' in s.r and hi > h:
            return
        tab = [s.root(l) for l in range(L['lo'], hi + 1)]
        if None in tab:
            return
        rows = []
        for r in L['rows']:
            if 'dead' in r:
                rows.append(r['dead'])
                continue
            B = b['bs'][r['b']]
            c = B['core']
            g = r['g']
            sm = ep(h) == c['e'] + 1
            rows.append(
                dict(
                    d1=B['d1'][g // 8],
                    nx=H('nx', c),
                    g=g,
                    C=c['C'],
                    nf=c['nf'][g],
                    a=c['a'][g],
                    seam=sm,
                    nf1=B['nf1'][g] if sm else None,
                )
            )
        own = [q.get('b', 'dead') for q in L['rows']]
        if len(rows) > NC:
            return
        i = 0
        while i < len(rows):  # dead lines stand as whole rings
            if own[i] != 'dead':
                i += 1
                continue
            C = rows[i]['C']
            if type(C) is not int or not 0 < C <= 8:
                return
            if [(q['g'], q['C']) for q in rows[i : i + C]] != [(g, C) for g in range(C)] or any(
                o != 'dead' for o in own[i : i + C]
            ):
                return
            i += C
        lv = [i for i in range(len(rows)) if own[i] != 'dead']
        b1 = b2 = 'off'
        if lv:
            C = rows[lv[0]]['C']
            gs = [rows[i]['g'] for i in lv]
            A = b['bs'][own[lv[0]]]['core']['a']
            if len({own[i] for i in lv}) > 1:
                return
            if lv != list(range(lv[0], lv[0] + len(lv))) or gs != list(range(gs[0], gs[0] + len(gs))):
                return
            if C <= NC and len(gs) != C:
                return
            if 'place' in s.r and ((gs[0] > 0 and lv[0] > 0) or (gs[-1] < C - 1 and lv[-1] < len(rows) - 1)):
                return
            if lv[0] == 0 and gs[0] > 0:
                b1 = A[gs[0] - 1]
            if gs[0] == 0 and gs[-1] < C - 1:
                b2 = A[-1]
        if all('dead' in r for r in L['rows']):
            return
        return dict(lo=L['lo'], hi=hi, tab=tab, rows=rows, b1=b1, b2=b2)

    def pubs(s, b):
        h = s.h
        cnt = {}
        for L in b['Ls']:
            for r in L['rows']:
                if 'dead' not in r:
                    cnt[r['b'], r['g']] = cnt.get((r['b'], r['g']), 0) + 1
        out = []
        for k, B in enumerate(b['bs']):
            c = B['core']
            sm = ep(h) == c['e'] + 1
            ns = {cnt.get((k, g), 0) for g in range(c['C'])}
            if ns not in ({0}, {1}):
                return
            for g in range(c['C']):
                rec = dict(core=c, files=s.N[: c['e']], d1=B['d1'][g // 8])
                n = cnt.get((k, g), 0)
                if B['full'][g]:
                    if n == 1:
                        gate, l = 0, None
                    elif n:
                        return
                    else:
                        l = B['l']
                        if type(l) is not int or not 0 <= l <= h < l + LAM:
                            return
                        gate = 1
                    out.append(
                        (
                            'F',
                            rec,
                            g,
                            dict(
                                gate=int(gate),
                                rt=s.root(l) if gate else None,
                                l=l,
                                seam=sm,
                                nf1=B['nf1'][g] if sm else None,
                            ),
                        )
                    )
                elif n != 1:
                    return
                else:
                    out.append(('G', rec, g, None))
        return out

    def block(s, raw):
        b = json.loads(raw)
        h = s.h
        N = [list(a) for a in s.N]
        lv = list(s.leaves)
        for c in (B['core'] for B in b['bs']):
            if any(type(c[k]) is not int for k in ('C', 'e', 'p', 'fee')):
                return 0
            if not (0 < c['C'] <= 8 and c['e'] >= 0 and c['fee'] < 2**51):
                return 0
            if {len(c['cm']), len(c['a']), len(c['nf'])} != {c['C']}:
                return 0
        for B in b['bs']:
            if (len(B['full']), len(B['nf1']), len(B['d1'])) != (B['core']['C'], B['core']['C'], 1):
                return 0
            if any(len(pair) != 2 for pair in B['core']['nf'] + B['nf1']):
                return 0
        groups = [[k, g] for k, B in enumerate(b['bs']) for g in range(B['core']['C'])]
        if any('dead' not in r and [r['b'], r['g']] not in groups for L in b['Ls'] for r in L['rows']):
            return 0
        P = s.pubs(b)
        if P is None:
            return 0
        for B in b['bs']:
            c = B['core']
            e = c['e']
            if not (e <= idx(h) and h < (e + 1) * E + GAM + LAM - 1 and ep(h) <= e + c['p'] and c['fee'] > 0):
                return 0
            for g in range(c['C']):
                for j in (0, 1):
                    if c['nf'][g][j] in N[e]:
                        return 0
                    if ep(h) > e:
                        if B['nf1'][g][j] in N[e + 1]:
                            return 0
                        N[e + 1].append(B['nf1'][g][j])
                    else:
                        N[e].append(c['nf'][g][j])
            lv += [[q, ep(h)] for q in c['cm']]
        for t, rec, g, p in P:
            if (H('F', rec, g, p) if t == 'F' else H('G', rec['core'], rec['files'], g, rec['d1'])) not in PROVED:
                return 0
        for L in b['Ls']:
            x = s.xL(b, L)
            if x is None or H('L', x) not in PROVED:
                return 0
        s.N, s.leaves = N, lv
        s.h += 1
        s.rts.append(H('rt', lv))
        s.lv.append(list(lv))
        return 1


rnd = lambda: RG.randbytes(6).hex()


def bundle(v, kd, ins, outs, e, p, ls, lie=None, fake=None, seat=1, lvs=None):
    # lie: the ring link at group LG%C is broken (its B' free); fake: group index that climbs to a made-up root
    C = len(outs)
    th = [rnd() for _ in outs]
    W = []
    sg = 0
    fee = 1
    for g in range(C):
        vin = sum(n[1] for n, _ in ins[g] if n[0] != 'dum')
        sp = sg = sg + (1000 if lie and seat and g == LG % C and g else 0)
        sg = (sg + vin - outs[g][1] - (fee if g == 0 else 0)) % 2**64
        l = ls[g]
        lv = (lvs or v.lv)[l] if fake != g else [[cm(n), b] for n, b in ins[g]]
        W.append(
            dict(
                kd=kd,
                **{'in': [n for n, _ in ins[g]]},
                b=[b for _, b in ins[g]],
                out=outs[g],
                sg=sg,
                sgp=sp,
                th=th[g],
                sl=rnd(),
                s1=rnd(),
                l=l,
                leaves=lv,
                seat=seat and g == 0,
                rem=0 if seat else 1,
                remp=0 if (seat or g == 0) else 1,
            )
        )
    O = []
    for g, w in enumerate(W):
        q = W[(g - 1) % C]
        w['thp'], w['Dst'] = (q['th'], q['in']) if not (lie and g == LG % C) else (rnd(), rnd())
        w['y1'] = [y(n, e + 1) for n in w['in']]
        O.append(
            dict(
                key=rnd(),
                y0=[y(n, e) for n in w['in']],
                Y1=H('Y1', w['s1'], w['y1']),
                B=Bw(w['th'], w['sg'], w['rem'], w['in'], kd, C, g),
                Bp=Bw(w['thp'], w['sgp'], w['remp'], w['Dst'], kd, C, (g - 1) % C),
                ac=H('ac', w['sl'], H('rt', w['leaves']), w['l']),
            )
        )
    core = dict(
        e=e,
        p=p,
        C=C,
        fee=fee,
        a=[nm(o['B']) for o in O],
        nf=[[nm(a) for a in o['y0']] for o in O],
        cm=[cm(o) for o in outs],
    )
    if seat and kd == 'adv':
        APPR.add((kd, H('m', core['a'], core['cm'][1:], C), 0))
    for o in O:
        o['nx'] = H('nx', core)
    lay = [dhat(o) for o in O] + ['0'] * (8 - C)
    tr = [lay]
    for j in range(3):
        lay = [H('oct', j, lay[i], lay[i + 1]) for i in range(0, len(lay), 2)]
        tr.append(lay)
    for g, o in enumerate(O):
        o['sib'] = [tr[j][(g >> j) ^ 1] for j in range(3)]
    ok = all([prove_grp(core, v.N, g, O[g], W[g], lay[0]) for g in range(C)])
    return dict(core=core, d1=[lay[0]], nf1=[[nm(a) for a in w['y1']] for w in W], l=None, full=[0] * C), O, W, ok


def dead(g, C, B, Bp, rt, l):
    t = dict(sl=rnd(), l=l)
    o = dict(key=rnd(), nx=rnd(), y0=[rnd(), rnd()], Y1=rnd(), B=B, Bp=Bp, ac=H('ac', t['sl'], rt, l), sib=['0'] * 3)
    return dict(
        dead=dict(
            d1=climb(dhat(o), g % 8, o['sib']),
            nx=o['nx'],
            g=g,
            C=C,
            nf=[nm(a) for a in o['y0']],
            a=nm(B),
            seam=False,
            nf1=None,
        )
    ), (o, t)


# lists: lists of rings; a ring = set of live g, others doctored dead
def close(v, B, O, W, full, lists, hi, l):
    B = dict(B, full=full, l=l)
    C = B['core']['C']
    b = dict(bs=[B], Ls=[])
    ws = []
    for L in lists:
        rows = []
        w = []
        for ring in L:
            if ring[0] == 'd1':
                w_ = O[ring[1]]['Bp']
                r, t = dead(0, 1, w_, w_, v.root(hi), hi)
                rows.append(r)
                w.append(t)
                continue
            for g in (range(C) if ring[0] == 'ring' else ring[1]):
                if g in ring[1]:
                    rows.append(dict(b=0, g=g))
                    w.append((O[g], W[g]))
                else:
                    nx_, pv = (g + 1) % C, (g - 1) % C
                    r, t = dead(
                        g,
                        C,
                        O[nx_]['Bp'] if nx_ in ring[1] else 'w%d' % g,
                        O[pv]['B'] if pv in ring[1] else 'w%d' % pv,
                        v.root(hi),
                        hi,
                    )
                    rows.append(r)
                    w.append(t)
        b['Ls'].append(dict(lo=lo_of(hi), hi=hi, rows=rows))
        ws.append(w)
    b = json.loads(json.dumps(b))
    for L, w in zip(b['Ls'], ws):
        x = v.xL(b, L)
        if x:
            prove_L(x, w)
    for t, rec, g, p in v.pubs(b) or []:
        if t == 'F':
            prove_full(rec, g, O[g], W[g], p)
    return json.dumps(b)


EM = json.dumps(dict(bs=[], Ls=[]))
D = lambda: (['dum', 0, rnd()], 0)


def rings(C):
    G = range(C)
    sub = [s for k in range(C + 1) for s in itertools.combinations(G, k)]
    for full in itertools.product((0, 1), repeat=C):
        yield list(full), []
        for kind in ('ring', 'part'):
            for a in sub[1:]:
                yield list(full), [[(kind, a)]]
                for c in sub:
                    yield list(full), [[(kind, a), (kind, c)]]
                    if c:
                        yield list(full), [[(kind, a)], [(kind, c)]]


def covers(C):
    yield from rings(C)
    for full in itertools.product((0, 1), repeat=C):
        for m in range(2 ** (C - 1)):
            cuts = [g for g in range(1, C) if m >> (g - 1) & 1]
            ps = [tuple(range(s, t)) for s, t in zip([0] + cuts, cuts + [C])]
            for d in itertools.product((0, 1, 2), repeat=len(ps)):
                yield list(full), [
                    [('d1', p[0])] * (x == 1) + [('part', p)] + [('d1', p[0])] * (x == 2) for p, x in zip(ps, d)
                ]


def run(rules):
    res = {}
    for h0 in (8, E + 1):
        for C in (1, 2, 3):
            for kind in KINDS:
                for fg in (range(C) if kind == 'fake' else [None]):
                    for full, lists in covers(C):
                        a, vic = ['adv', 10, rnd()], ['vic', 10, rnd()]
                        v = V(rules, [a, vic])
                        for _ in range(h0):
                            v.block(EM)
                        kd = 'vic' if kind == 'theft' else 'adv'
                        ins = [[D(), D()] for _ in range(C)]
                        ins[0][0] = (vic if kind == 'theft' else a, 0)
                        outs = [['adv', 0, rnd()] for _ in range(C)]
                        outs[0][1] = 9
                        if kind == 'mint':
                            outs[-1][1] += 1000
                        if kind == 'fake':
                            ins[fg][1] = (['adv', 1000, rnd()], 0)
                            outs[fg][1] += 1000
                        B, O, W, ok = bundle(
                            v,
                            kd,
                            ins,
                            outs,
                            0,
                            1,
                            [h0 - 1] * C,
                            lie=kind in ('mint', 'theft'),
                            fake=fg,
                            seat=kind != 'theft',
                        )
                        assert ok
                        acc = v.block(close(v, B, O, W, full, lists, h0, h0 - 1))
                        k = res.setdefault(kind, [0, 0, None])
                        k[0] += acc
                        k[1] += 1
                        if acc and not k[2] and kind != 'honest':
                            k[2] = (C, full, lists)
    return res


def joiner(rules):  # joiner holds later roots: spend at h < E a note made at E, again at index 1
    a = ['adv', 10, rnd()]
    n = ['adv', 9, rnd()]
    o1 = ['adv', 8, rnd()]
    o2 = ['adv', 8, rnd()]
    h1, h2, h3 = E - 1, E, E + GAM + 2
    lv = [[[cm(a), 0]]] * (h1 + 1)
    lv = lv + [lv[-1] + [[cm(o1), 0]]]
    lv = lv + [lv[-1] + [[cm(n), 1]]] * (h3 - h2 + 1)
    v = V(rules, [a], [H('rt', q) for q in lv])
    ok = 1
    for h in range(h3 + 1):
        raw = EM
        for hh, i, o, e, l, hi in (
            (h1, (n, 1), o1, 0, h2 + 1, h2 + 2),
            (h2, (a, 0), n, 0, h2, h2),
            (h3, (n, 1), o2, 1, h3, h3),
        ):
            if h == hh:
                B, O, W, k = bundle(v, 'adv', [[i, D()]], [o], e, 1, [l], lvs=lv)
                raw = close(v, B, O, W, [0], [[('ring', (0,))]], hi, None)
        ok &= v.block(raw)
        if not ok:
            break
    return ok


F = {'hi'}
NC = int(sys.argv[1])
pl = sys.argv[2] == '1'
for LG, KINDS in ((0, ('honest', 'mint', 'theft', 'fake')), (1, ('mint',)), (2, ('mint',))):
    print(
        'class',
        NC,
        'placed' if pl else 'unplaced',
        'link broken at',
        LG,
        run(F | ({'place'} if pl else set())),
        flush=True,
    )
LG = 0
print('joiner respend', joiner(F), 'control without the test hi <= h', joiner(set()))


def shaped(ins, out, edit=lambda v, B, O, W, raw: raw):  # one group, one block; a is the only note
    a = ['adv', 10, rnd()]
    v = V(F | {'place'}, [a])
    v.block(EM)
    B, O, W, k = bundle(v, 'adv', [ins(a)], [['adv', out, rnd()]], 0, 1, [0], fake=0 if out == 1009 else None)
    return v.block(edit(v, B, O, W, close(v, B, O, W, [0], [[('ring', (0,))]], 1, None)))


def again(e):  # a is spent in epoch 0, then again with this value as its epoch
    a = ['adv', 10, rnd()]
    v = V(F | {'place'}, [a])
    v.block(EM)
    for x in (0, e):
        B, O, W, k = bundle(v, 'adv', [[(a, 0), D()]], [['adv', 9, rnd()]], x, 1, [0])
        r = v.block(close(v, B, O, W, [0], [[('ring', (0,))]], v.h, None))
    return r


def bare(v, B, O, W, raw):  # a head proof made from no witness
    b = json.loads(raw)
    prove_L(v.xL(b, b['Ls'][0]), [])
    return raw


def empty(v, B, O, W, raw):  # a dead line that shows a ring of no lines
    b = json.loads(raw)
    b['Ls'][0]['rows'].append(dead(0, 0, 'w', 'w', v.root(1), 1)[0])
    return json.dumps(b)


def short(v, B, O, W, raw):
    b = json.loads(raw)
    b['bs'][0]['full'] = []
    return json.dumps(b)


def second():  # a ring of one group, then in the same block a ring of seven groups in two pieces
    a, c = ['adv', 10, rnd()], ['adv', 10, rnd()]
    v = V(F | {'place'}, [a, c])
    v.block(EM)
    b = dict(bs=[], Ls=[])
    for n, lists in ((a, [[('ring', (0,))]]), (c, [[('part', range(6))], [('part', (6,))]])):
        C = sum(len(L[0][1]) for L in lists)
        ins = [[(n, 0), D()]] + [[D(), D()] for _ in range(C - 1)]
        B, O, W, k = bundle(v, 'adv', ins, [['adv', 9 * (g == 0), rnd()] for g in range(C)], 0, 1, [0] * C)
        q = json.loads(close(v, B, O, W, [0] * C, lists, 1, None))
        for L in q['Ls']:
            L['rows'] = [dict(r, b=len(b['bs'])) for r in L['rows']]
        b = dict(bs=b['bs'] + q['bs'], Ls=b['Ls'] + q['Ls'])
    return v.block(json.dumps(b))


if NC == 6 and pl:
    print(
        'shape: honest',
        shaped(lambda a: [(a, 0), D()], 9),
        'third input',
        shaped(lambda a: [D(), D(), (a, 0)], 9),
        'output above 2^64',
        shaped(lambda a: [(a, 0), D()], 2**64 + 9),
        'line without witness',
        shaped(lambda a: [(a, 0), (['adv', 1000, rnd()], 0)], 1009, bare),
        'again in epoch false',
        again(False),
        'dead ring of no lines',
        shaped(lambda a: [(a, 0), D()], 9, empty),
        'short list of modes',
        shaped(lambda a: [(a, 0), D()], 9, short),
        'honest long ring second',
        second(),
    )
    n = bad = one = 0
    for h1 in range(E - 3, E + GAM + LAM + 1, 2):
        for h2 in list(range(h1 + 1, E + GAM + LAM + 1, 3)) + [2 * E, 2 * E + GAM + 1]:
            for e1, e2, m1, m2, lie in itertools.product((0, 1), (0, 1, 2), (0, 1, 2), (0, 1, 2), (0, 1)):
                a = ['adv', 10, rnd()]
                v = V(F, [a])
                got = 0
                for h in range(h2 + 1):
                    if h in (h1, h2):
                        e, m = (e1, m1) if h == h1 else (e2, m2)
                        B, O, W, k = bundle(v, 'adv', [[(a, 0), D()]], [['adv', 9, rnd()]], e, 1, [h - 1])
                        if lie and h == h2:
                            B['nf1'][0][0] = nm(rnd())
                        if v.block(close(v, B, O, W, [min(m, 1)], [] if m == 1 else [[('ring', (0,))]], h, h - 1)):
                            got += 1
                            continue
                    v.block(EM)
                n += 1
                bad += got == 2
                one += got == 1
    print('seam pairs (slot, unlifted, full with tie off)', n, 'one spend', one, 'respends', bad)
