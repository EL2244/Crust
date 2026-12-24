# Toy chain with head proofs. Leaf proofs, merge proofs and block proofs are ideal (a handle verifies iff its stored
# witness meets the relation); V reads block fields and handles only. H = tagged toy oracle.
# The class size N stands for 1,024. FULL: with the tests on places, rings and life of objects; LOOSE: without them;
# FREE: FULL with free fields in dead lines; 'last': the unfinished piece is the one that ends its list.
import hashlib, os, random

R = random.Random(1)
rb = lambda n=64: R.randbytes(n)


def H(tag, *a):
    return hashlib.blake2b(repr((tag, a)).encode()).digest()


name = lambda y: H('nm', y)[:32]
Z = bytes(64)
LAM = 4096
E = 2**15
GAM = 512
M = 2**64


def root(leaves):
    r = Z
    for x in leaves:
        r = H('nd', r, x)
    return r


class Chain:
    def __init__(s):
        s.leaves = [[]]
        s.N = {}
        s.h0 = 0

    def rt(s, l):
        return root(s.leaves[min(l - s.h0, len(s.leaves) - 1)]) if l >= s.h0 else root([])

    h = property(lambda s: s.h0 + len(s.leaves) - 1)


cm = lambda kd, nk, v, r: H('cm', kd, nk, v, r)[:62]
yf = lambda nk, c, f: H('nf', nk, c, f)
dm = lambda s, f: H('dm', s, f)
Bw = lambda th, sg, acc, rem, D, kd, n, g: H('B', th, sg, acc, rem, H('D', D, kd), n + 4096 * g)


def dh(nx, p):
    return H('d1', p['key'], nx, p['y'][0], p['y'][1], p['B'], p['Bp'], p['ac'], p['cr'])


def climb(x, pl, sib):
    for j in range(3):
        x = H('t', j, *((sib[j], x) if pl >> j & 1 else (x, sib[j])))
    return x[:62]


def octet(nx, ps):
    v = [dh(nx, p) for p in ps] + [Z] * (8 - len(ps))
    for p in ps:
        p['sib'] = []
    for j in range(3):
        for i, p in enumerate(ps):
            p['sib'].append(v[(i >> j) ^ 1])
        v = [H('t', j, v[2 * i], v[2 * i + 1]) for i in range(len(v) // 2)]
    return v[0][:62]


Open = lambda nx, g, p, d: climb(dh(nx, p), g % 8, p['sib']) == d


def rel(core, g, p, w, files):  # the group relation, with the anchor word ac
    n, e = core['n'], core['e']
    C = (n + 1) // 2
    vs = []
    words = (
        [n, e, core['fee'], w['sg'], w['sgp'], w['l'], w['lmax']]
        + [o[2] for o in w['out']]
        + [i['v'] for i in w['in'] if i['real']]
    )
    if (len(w['in']), len(p['y'])) != (2, 2) or any(type(x) is not int for x in words) or not 0 <= core['fee'] < 2**51:
        return 0
    if p['ac'] != H('ac', w['sl'], root(w['lv']), w['l']) or w['l'] > w['lmax']:
        return 0
    for j, i in enumerate(w['in']):
        if i['real']:
            c = cm(w['kd'], i['nk'], i['v'], i['r'])
            if (c, i['b']) not in w['lv'] or p['y'][j] != yf(i['nk'], c, e):
                return 0
            if any(name(yf(i['nk'], c, f)) in files.get(f, ()) for f in range(i['b'], e)):
                return 0
            vs.append(i['v'])
        else:
            if p['y'][j] != dm(i['s'], e):
                return 0
            vs.append(0)
    fee = core['fee'] * (g == 0)
    o = w['out']
    if any(core['cm'][2 * g + j] != cm(*o[j]) or not 0 <= o[j][2] < 2**51 for j in (0, 1)):
        return 0
    if w['sg'] != (w['sgp'] + sum(vs) - o[0][2] - o[1][2] - fee) % M:
        return 0
    if p['B'] != Bw(w['th'], w['sg'], w['acc'], w['rem'], w['D'], w['kd'], n, g):
        return 0
    if p['Bp'] != Bw(w['thp'], w['sgp'], w['accp'], w['remp'], w['Dp'], w['kd'], n, (g - 1) % C):
        return 0
    if w['kd'] != H('po', w['vk'], w['hv']):
        return 0  # solo, tm = 1
    a, r = (0, 1) if g == 0 else (w['accp'], w['remp'])
    if g == 0 and w['remp']:
        return 0
    if w['seat']:
        if a or w['rkvk'] != w['vk']:
            return 0
        a, r = 1, r >> 1
    if H('F', w['ask']) != w['rkvk']:
        return 0  # phi + ideal approval on rk
    return (a, r) == (w['acc'], w['rem'])


lo_of = lambda hi: max(0, ((hi + 64 - LAM) // 16 + 1) * 16)


def mk(ch, acct, ins, outs, e, l, lv=None, seat=True, free=None, fee=1):
    "ins, outs by group; free: g -> (sgp,accp,remp) forged B'; lv: g -> leaf list"
    C = len(ins)
    n = 2 * C
    ask, hv = acct
    vk = acct.vk
    kd = H('po', vk, hv)
    W = []
    P = []
    sg = R.randrange(M)
    acc, rem = 0, 1
    for g in range(C):
        o = [(H('me'), b'k', v, rb(8)) for v in outs[g]]
        w = dict(
            kd=kd,
            vk=vk,
            hv=hv,
            l=l,
            lmax=l,
            sl=rb(32),
            lv=(lv or {}).get(g, ch.leaves[min(l - ch.h0, len(ch.leaves) - 1)]),
            out=o,
            th=rb(8),
            D=rb(8),
            seat=seat and g == 0,
        )
        w['in'] = [dict(real=1, **i) if i else dict(real=0, s=rb(8)) for i in ins[g]]
        w['ask'] = ask if w['seat'] else rb(8)
        w['rkvk'] = H('F', w['ask'])
        if free and g in free and g:
            sg = free[g][0]
            acc, rem = free[g][1:]
        w['sgp'] = sg
        sg = (sg + sum(i['v'] for i in ins[g] if i) - sum(outs[g]) - fee * (g == 0)) % M
        w['sg'] = sg
        if w['seat']:
            acc, rem = 1, rem >> 1
        w['acc'], w['rem'] = acc, rem
        W.append(w)
    for g, w in enumerate(W):
        q = W[g - 1]
        if free and g in free:
            w.update(thp=rb(8), Dp=rb(8), accp=free[g][1], remp=free[g][2])
        else:
            w.update(thp=q['th'], Dp=q['D'], accp=q['acc'], remp=q['rem'])
        y = [yf(i['nk'], cm(kd, i['nk'], i['v'], i['r']), e) if i['real'] else dm(i['s'], e) for i in w['in']]
        P.append(
            dict(
                key=rb(32),
                cr=rb(),
                y=y,
                B=Bw(w['th'], w['sg'], w['acc'], w['rem'], w['D'], kd, n, g),
                Bp=Bw(w['thp'], w['sgp'], w['accp'], w['remp'], w['Dp'], kd, n, (g - 1) % C),
                ac=H('ac', w['sl'], root(w['lv']), l),
            )
        )
    core = dict(
        n=n,
        e=e,
        fee=fee,
        nf=[name(y) for p in P for y in p['y']],
        a=[name(p['B']) for p in P],
        cm=[cm(*o) for w in W for o in w['out']],
    )
    nx = H('nx', sorted(core.items()))[:32]
    return dict(
        core=core,
        d=[octet(nx, P[i : i + 8]) for i in range(0, C, 8)],
        body=list(zip(P, W)),
        l=l,
        nx=nx,
        C=C,
        out=sum(map(sum, outs)),
    )


def row(bu, g):
    p, w = bu['body'][g]
    c = bu['core']
    return dict(d=bu['d'][g // 8], nx=bu['nx'], g=g, C=bu['C'], nf=c['nf'][2 * g : 2 * g + 2], a=c['a'][g]), (
        p,
        w['sl'],
        w['l'],
    )


def dead(ch, bu, g, B, Bp, l):  # no group proof behind it: any head
    sl = rb(32)
    p = dict(key=rb(32), cr=rb(), y=[rb(), rb()], B=B, Bp=Bp, ac=H('ac', sl, ch.rt(l), l), sib=[Z] * 3)
    return dict(
        d=climb(dh(bu['nx'], p), g % 8, p['sib']), nx=bu['nx'], g=g, C=bu['C'], nf=[name(y) for y in p['y']], a=name(B)
    ), (p, sl, l)


def Lp(hi, rows, live):
    return dict(x=dict(w=(lo_of(hi), hi), rows=[r[0] for r in rows]), wit=[r[1] for r in rows], live=live)


class A(tuple):
    pass


def acct():
    a = A((rb(8), rb(8)))
    a.vk = H('F', a[0])
    return a


def note(a, v, b=0):
    return dict(nk=rb(8), v=v, r=rb(8), b=b)


leaf = lambda a, i: (cm(H('po', a.vk, a[1]), i['nk'], i['v'], i['r']), i['b'])
from collections import Counter
import itertools

IDLE = dict(idle=1)


def Lrel(x, wit, ch):  # rows: Open, nm, link gate, carried word, two border names, ac
    lo, hi = x['w']
    last = None
    car = None
    first = True
    if len(wit) != len(x['rows']):
        return 0
    for r, w in zip(x['rows'], wit):
        if r.get('idle'):
            continue
        p, sl, l = w
        if not Open(r['nx'], r['g'], p, r['d']) or [name(y) for y in p['y']] != r['nf'] or name(p['B']) != r['a']:
            return 0
        if r['g'] == 0:
            car = p['Bp']
        elif first:
            if x['b1'] is not None and name(p['Bp']) != x['b1']:
                return 0
        elif p['Bp'] != last:
            return 0
        if r['g'] == r['C'] - 1:
            if car is not None and car != p['B']:
                return 0
            car = None
        last = p['B']
        first = False
        if not lo <= l <= hi or p['ac'] != H('ac', sl, ch.rt(l), l):
            return 0
    if x['b2'] is not None and car is not None and name(car) != x['b2']:
        return 0
    return 1


def V(ch, blk, N, rules=(), h=None):
    h = ch.h if h is None else h
    NN = {f: set(s) for f, s in ch.N.items()}
    live = {}
    for bu in blk['b']:
        c = bu['core']
        C = bu['C']
        if any(type(x) is not int for x in (C, c['n'], c['e'], c['fee'])):
            return 'shape'
        if not 0 < C < 2048 or (c['n'], len(c['nf']), len(c['cm']), len(c['a'])) != (2 * C, 2 * C, 2 * C, C):
            return 'shape'
        if (len(bu['body']), len(bu['d']), len(bu.get('mode', bu['body']))) != (C, (C + 7) // 8, C):
            return 'shape'
    groups = {(b + 1, g) for b, bu in enumerate(blk['b']) for g in range(bu['C'])}
    if any(len(L['live']) != len(L['x']['rows']) or not set(L['live']) <= groups | {0} for L in blk['L']):
        return 'shape'
    for k, L in enumerate(blk['L']):
        lo, hi = L['x']['w']
        rows = L['x']['rows']
        if len(rows) > N or not (
            hi <= h < lo + LAM and (hi == h or (hi % 16 == 0 and hi > h - 64)) and lo == lo_of(hi)
        ):
            return 'window'
        ni = sum(1 for r in rows if r.get('idle'))
        if any(r.get('idle') for r in rows[ni:]) or any(L['live'][:ni]) or not any(L['live']):
            return 'idle/backs'
        i = ni  # dead lines stand as whole rings by their shown g, C
        while i < len(rows):
            if L['live'][i]:
                i += 1
                continue
            C = rows[i]['C']
            if type(C) is not int or not 0 < C < 2048:
                return 'shape'
            if [(r['g'], r['C']) for r in rows[i : i + C]] != [(g, C) for g in range(C)] or any(L['live'][i : i + C]):
                if not ('deadpart' in rules):
                    return 'dead not whole'
                C = 1
            i += C
        A = lambda c, g: blk['b'][c[0] - 1]['core']['a'][g]
        f = L['live'][ni]
        x = dict(L['x'], b1=A(f, f[1] - 1) if f and f[1] > 0 else None, b2=None)
        unf = [c for c in L['live'] if c and c[1] == 0 and (c[0], blk['b'][c[0] - 1]['C'] - 1) not in L['live']]
        if 'last' in rules:
            t = L['live'][-1]
            unf = (
                [t]
                if t
                and t[1] < blk['b'][t[0] - 1]['C'] - 1
                and len(rows) - 1 - t[1] >= ni
                and L['live'][len(rows) - 1 - t[1]] == (t[0], 0)
                else []
            )
        if len(unf) > 1:
            return 'two unfinished'
        if unf:
            x['b2'] = A(unf[0], -1)
        if not Lrel(x, L['wit'], ch):
            return 'head proof'
        for i, c in enumerate(L['live']):
            if c:
                if c in live:
                    return 'two lines'
                live[c] = (k, i, ni, len(rows))
    for b, bu in enumerate(blk['b']):
        c = bu['core']
        e = c['e']
        C = bu['C']
        nx = H('nx', sorted(c.items()))[:32]
        if not (e <= max(h - GAM, 0) // E and h // E <= e and h < (e + 1) * E + GAM + LAM - 1):
            return 'epoch'
        for nf in c['nf']:
            if nf in NN.setdefault(e, set()):
                return 'filed'
            NN[e].add(nf)
        s = [live.get((b + 1, g)) for g in range(C)]
        mode = bu.get('mode', ['slot'] * C)
        lifted = any(s)
        nat = [m == 'head' for m in mode]
        if lifted:
            if any(x is None and not (nat[g] and 'objring' not in rules) for g, x in enumerate(s)):
                return 'line missing'
            if not any(nat):
                if C <= N:
                    if s != [(s[0][0], s[0][1] + g) + s[0][2:] for g in range(C)]:
                        return 'not consecutive'
                else:
                    for g in range(1, C):
                        same = s[g][0] == s[g - 1][0]
                        # several pieces of one ring in one list
                        if 'pieces' in rules:
                            same = same and s[g][1] == s[g - 1][1] + 1
                        elif same and s[g][1] != s[g - 1][1] + 1:
                            return 'not consecutive'
                        if (
                            not same
                            and 'place' in rules
                            and not (s[g][1] == s[g][2] and s[g - 1][1] == s[g - 1][3] - 1)
                        ):
                            return 'place'
        for g in range(C):
            p, w = bu['body'][g]
            d = bu['d'][g // 8]
            if not (Open(nx, g, p, d) and rel(c, g, p, w, ch.N)):
                return 'Check'
            if s[g] and blk['L'][s[g][0]]['x']['rows'][s[g][1]] != dict(
                d=d, nx=nx, g=g, C=C, nf=c['nf'][2 * g : 2 * g + 2], a=c['a'][g]
            ):
                return 'row'
            if mode[g] != 'slot' and (
                [name(y) for y in p['y']] != c['nf'][2 * g : 2 * g + 2]
                or name(p['B']) != c['a'][g]
                or name(p['Bp']) != c['a'][g - 1]
            ):
                return 'Tie'
            if not s[g]:
                if mode[g] == 'slot':
                    return 'no line'
                l = bu['l']
                if ('life' if mode[g] == 'full' else 'objlife') in rules and not l <= h < l + LAM:
                    return 'life'
                if p['ac'] != H('ac', w['sl'], ch.rt(l), l):
                    return 'ac tie'
    return ('ok', NN)


def dring(ch, bu, Bs, l, C=None, g0=0, Bp0=None):  # dead ring with chosen words
    C = C or len(Bs)
    out = []
    for i, B in enumerate(Bs):
        r, w = dead(ch, bu, g0 + i, B, (Bs[i - 1] if (i or Bp0 is None) else Bp0), l)
        r['C'] = C
        out.append(((r, w), 0))
    return out


LL = lambda hi, x, ni=0: Lp(hi, [(IDLE, None)] * ni + [r[0] for r in x], [0] * ni + [r[1] for r in x])
a = acct()
vic = acct()
n1 = note(a, 10)
nv = note(vic, 1000)
forged = note(a, 10**9)
ch = Chain()
ch.h0 = 6000
ch.leaves = [[leaf(a, n1), leaf(vic, nv)]] * 40
h = ch.h
l = h - 10
th = A((rb(8), vic[1]))
th.vk = vic.vk
LOOSE = ('life',)
FULL = ('life', 'place', 'objring', 'objlife')
FREE = FULL + ('deadpart',)
