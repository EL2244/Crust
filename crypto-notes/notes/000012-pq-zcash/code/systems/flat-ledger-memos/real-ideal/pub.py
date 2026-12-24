# Public functions, chain, validator, relation, ideal proof box
import os
from term import C, H, X, num, ver, decaps, pubk

# 'key': the variant of Section 7 in which each proof carries its witness, encrypted for the extractor of the quantum
# proof (encwit; run.sh runs both)
LED = os.environ.get('LED', 'plain')
PM = set()  # scheme mutants that change public functions
E, LAG, LIFE, MAXV, J, HB, NI = 4, 1, 3, 16, 3, 7, 3
ix = lambda l: max(l - LAG, 0) // E
pb = lambda l: int((l + LIFE - 1) // E > ix(l))
branch = lambda t: int(t >= HB)
name = lambda y: H('nm', y)
kd = lambda vk, uw: H('kd', H('vk', vk), uw)  # uw: the upgrade word, 0 in honest accounts
ak = lambda bl, k: H('ak', bl, k)
pk = lambda a, nk: H('pk', a, H('nk', nk))
ow = lambda rcm, p: H('ow', rcm, p)
cm = lambda o, a, j, v: H('cm', o, a, C(j), C(v))
kx = lambda nk, rcm, c: X(H('k1', nk, c), H('k2', rcm, c))


def Bof(th, o0, w, cap, lm, idn, cs):
    D = H('fe', H('fe', o0, C(w), C(cap), C(lm)), C(idn))
    for i, c in enumerate(cs):
        D = H('D', D, c, C(i + 1))
    return H('B', th, D, C(len(cs)))


def aB(*x):
    B = Bof(*x)
    return B, name(B)


# ---- channels. A string is (pk, ek, b, lb_0, lb_1), where the bit b stands for a second encoding of ek that Encaps
# treats alike and lb_0, lb_1 are labels;
# a part is (kind, tag or label, x1, x2, masked ct or check bytes, check bytes of a fat part or 0)
lbz = lambda s, z: s[3 + z % 2]  # z = label + 2 salt
# a digest of ek and its parse bit b
sa = lambda s: H('sa', s[0]) if 'sapk' in PM else H('sa', s[3]) if 'salb' in PM else H('sa', s[1], C(s[2]))
# hides ct, which repeats on a channel
mask = lambda s, a, j: (
    H('mk', sa(s), a if 'mk.noa' not in PM else C(0), C(j * ('mk.noj' not in PM))) if 'nomask' not in PM else C(0)
)
ckb = lambda K, a, j, t: H('ck', K, a if not PM & {'noa', 'ck.noa'} else C(0), C(j * (not PM & {'noj', 'ck.noj'})), t)


def chkey(s, z, ct, K1):  # the channel key comes from the KEM key; dg binds it to address, label and ct
    dg = H('en', sa(s), s[0], s[1], C(s[2]), lbz(s, z), ct) if 'nodg' not in PM else C(0)
    return H('kc', K1 if 'nokem' not in PM else C(0), dg)


tag = lambda K, i: H('tg', K, C(i))
lam = lambda p: H('fm', *p)
pad = lambda K, a, j, n: H(
    'pd%d' % n, K, a if not PM & {'noa', 'pad.noa'} else C(0), C(j * (not PM & {'noj', 'pad.noj'}))
)
rc = lambda K, a, j, p: H(
    'ch',
    K,
    a if not PM & {'noa', 'rc.noa'} else C(0),
    lam(p) if 'nolam' not in PM else C(0),
    C(j * (not PM & {'noj', 'rc.noj'})),
)


def part(K, a, j, kind, t, ct, v, tx, s):
    return (
        C(kind),
        t,
        X(C(v), pad(K, a, j, 1)),
        X(tx, pad(K, a, j, 2)),
        X(ct, mask(s, a, j)) if kind == 'f' else ckb(K, a, j, t),
        ckb(sa(s), a, j, t) if kind == 'f' else C(0),
    )


def trial(K, p_, p, a, j, c):  # (v, rcm, text) or None
    v = num(X(p[2], pad(K, a, j, 1)))
    if v is None or not 0 <= v < MAXV:
        return None
    r = rc(K, a, j, p)
    return (v, r, X(p[3], pad(K, a, j, 2))) if cm(ow(r, p_), a, j, v) == c else None


# ads: key -> (string, dk). leaf -> (key, v, rcm, text, i, listing leaf, K, form, j, t)
def resync(ch, ads, ordered=False, extra=()):
    o = {}
    L = {}
    th = []
    lab = {}
    for k, (s, dk) in ads.items():
        lab.setdefault(s[3], (k, 0))
        lab.setdefault(s[4], (k, 1))
    for t, i0, f in ch.allforms():
        for q in range(1, f['n']):
            p = f['pa'][q - 1]
            if p[0] != C('f'):
                th.append((t, i0 + q - 1, f, q))
                continue
            k = lab.get(p[1])
            if k is None:
                continue
            k, z = k
            s, dk = ads[k]
            ct = X(p[4], mask(s, f['a'], q))
            K = chkey(s, z, ct, decaps(dk, ct))
            d = trial(K, s[0], p, f['a'], q, f['cm'][q - 1])
            if d and p[5] == ckb(sa(s), f['a'], q, p[1]):
                o[i0 + q - 1] = (k,) + d + (0, L.setdefault((K, k), i0 + q - 1), K, f, q, t)
    tg = {}
    for K, k, lf in extra:
        L.setdefault((K, k), lf)  # keys listed by a post
    for (K, k), lf in L.items():
        for i in range(1, NI):
            tg.setdefault(tag(K, i), []).append((K, k, lf, i))
    for t, i, f, q in th:
        for K, k, lf, n in tg.get(f['pa'][q - 1][1], ()):
            d = trial(K, ads[k][0][0], f['pa'][q - 1], f['a'], q, f['cm'][q - 1])
            if d and f['pa'][q - 1][4] == ckb(K, f['a'], q, f['pa'][q - 1][1]) and not (ordered and lf > i):
                o[i] = (k,) + d + (n, lf, K, f, q, t)
    return o


def encwit(ke, nu, w, kxs):  # the witness encrypted under the key ke
    sw = (
        [kd(w['vk'], w['uw']), w['th'], C(w['w'] | w['cap'] << 8 | w['lm'] << 16)]
        + list(w['ow'])
        + [C(v) for v in w['vo']]
    )
    for x, q in zip(w['in'], kxs):
        sw += (
            [x['bl'], x['nk'], x['rcm'], q, x['a'], C(x['v'] | x['j'] << 8 | x['b'] << 16 | 1 << 24)]
            if x['re']
            else [C(0), C(0), C(0), x['s'], C(0), C(0)]
        )
    return H('tge', ke, nu), [X(y, H('kp', ke, nu, C(i))) for i, y in enumerate(sw)]


ynf = lambda k, c, f: H('nf', k, c, C(f))
ydm = lambda s, f: H('dm', s, C(f))


def txid(f):
    return H(
        'tx',
        C(f['br']),
        C(f['n']),
        C(('z', f['vbal'])),
        C(f['exp']),
        C(f['tp']),
        *f['cm'],
        *[lam(p) for p in f['pa']],
        lam(f['p0']),
        f['a'],
    )


# clause 5 of the relation: the key k that encrypts the signature, itself encrypted under kx and bl of input i
wrap = lambda k, kxx, bl, nu, i: X(k, H('w1', kxx, nu, C(i)), H('w2', bl, nu, C(i)))
ekok = lambda b: b in (0, 1)  # public parse test; Encaps ignores the bit


class Ch:
    def __init__(s, par=None, forms=(), bid=0):
        s.bid = bid
        s.par = par
        s.forms = list(forms)
        if par is None:
            s.t = 0
            s.lv = []
            s.lm = []
            s.F = {}
            s.ids = set()
            s.ms = set()
            s.anc = [s]
        else:
            s.t = par.t + 1
            s.lv = list(par.lv)
            s.lm = list(par.lm)
            s.F = {k: set(v) for k, v in par.F.items()}
            s.ids = set(par.ids)
            s.ms = set(par.ms)
            s.anc = par.anc + [s]
        s._r = None
        s.zid = ()
        s.fake = False

    def roots(s, l):
        a = s.anc[l]
        if a._r is None:
            a._r = (
                (
                    H(
                        'rt',
                        *[
                            H('lf', c, C(b), *((m, C(t)) if 'nolamrt' not in PM else ()))
                            for (c, b), (m, t) in zip(a.lv, a.lm)
                        ],
                    ),
                )
                + tuple(H('file', *sorted(a.F.get(f, ()))) for f in range(ix(l)))
                + a.zid
            )
        return a._r

    def allforms(s):
        i = 0
        for b in s.anc[1:]:
            for f in b.forms:
                yield b.t - 1, i, f
                i += f['n']  # leaves: cm'_1.., then cm'_0


def stm(ch, f):
    return (txid(f), f['l'], f['fee'], f['cm0'], tuple(f['nf0']), tuple(f['nf1']), ch.roots(f['l']))


def rel(ch, f, w):
    l = f['l']
    e = ix(l)
    p = pb(l)
    A = ch.anc[l]
    n = f['n']
    k = kd(w['vk'], w['uw'])
    cs = []
    tot = 0
    if len(w['in']) != n or len(w['ow']) != n or len(w['vo']) != n - 1:
        return False
    for i, x in enumerate(w['in']):
        if x['re']:
            if not 0 <= x['v'] < MAXV:
                return False
            c = cm(ow(x['rcm'], pk(ak(x['bl'], k), x['nk'])), x['a'], x['j'], x['v'])
            if (c, x['b']) not in A.lv:
                return False
            q = kx(x['nk'], x['rcm'], c)
            y = lambda g: ynf(q, c, g)
            if any(name(y(g)) in A.F.get(g, ()) for g in range(x['b'], e)):
                return False
            tot += x['v']
        else:
            c = C(0)
            y = lambda g: ydm(x['s'], g)
        cs.append(c)
        if f['nf0'][i] != name(y(e)) or (p and f['nf1'][i] != name(y(e + 1))):
            return False
    if not (f['fee'] <= w['cap'] <= w['w'] < MAXV and l <= w['lm']):
        return False
    if any(not 0 <= v < MAXV for v in w['vo']) or tot != sum(w['vo']) + w['w'] + f['vbal']:
        return False
    if f['a'] != aB(w['th'], w['ow'][0], w['w'], w['cap'], w['lm'], f['tp'][0], cs)[1]:
        return False
    if f['cm0'] != cm(w['ow'][0], f['a'], 0, w['w'] - f['fee']):
        return False
    if any(f['cm'][j - 1] != cm(w['ow'][j], f['a'], j, w['vo'][j - 1]) for j in range(1, n)):
        return False
    return ver(w['vk'], txid(f), w['sig'])


UNS = set()


class Box:  # ideal proofs: a released statement, or a witness
    def __init__(s):
        s.rel = set()

    def ok(s, ch, f, ev):
        return True if UNS else stm(ch, f) in s.rel if ev is None else rel(ch, f, ev)


def post(par, forms, evs, box, bid=0):
    if len(evs) != len(forms):
        return None
    c = Ch(par, forms, bid)
    t = par.t
    for f, ev in zip(forms, evs):
        l = f['l']
        n = f['n']
        if not (
            0 <= l <= t < l + LIFE
            and n in (2, 4)
            and f['br'] == branch(t)
            and (f['exp'] == 0 or t <= f['exp'])
            and 0 < f['fee'] < MAXV
        ):
            return None
        e = ix(l)
        p = pb(l)
        if len(f['nf0']) != n or len(f['nf1']) != n * p or len(f['cm']) != n - 1 or len(f['pa']) != n - 1:
            return None
        i0 = f['tp'][0]
        if f['vbal'] < 0 and not i0:
            return None
        if i0:
            if i0 in c.ids:
                return None
            c.ids.add(i0)
        if not box.ok(par, f, ev):
            return None
        for i in range(n):
            if f['nf0'][i] in c.F.get(e, ()) or (p and f['nf1'][i] in c.F.get(e + 1, ())):
                return None
            c.F.setdefault(t // E, set()).add(f['nf0'][i] if t // E == e else f['nf1'][i])
        leaves(c, f, t)
    return c


def leaves(c, f, t):
    c.lv += [(x, t // E) for x in f['cm'] + [f['cm0']]]
    c.lm += [
        (H('fl', lam(x), f['a'], C(f['fee']), C(q), *f['nf0'], *f['nf1']), t)
        for q, x in enumerate(list(f['pa']) + [f['p0']])
    ]
    c.ms.add(txid(f))


def fake(par, blocks, extra, zid):  # made-up blocks on a true prefix: no test at all
    for forms in blocks:
        c = Ch(par, forms)
        t = par.t
        c.fake = True
        for f in forms:
            c.F.setdefault(t // E, set()).update(f['nf0'] if t // E == ix(f['l']) or not f['nf1'] else f['nf1'])
            leaves(c, f, t)
        par = c
    for g, x, on in extra:
        (c.F.setdefault(g, set()).add if on else c.F.setdefault(g, set()).discard)(x)
    c.zid = zid
    return c


def rowat(ch, i):
    for t, i0, f in ch.allforms():
        if i0 <= i < i0 + f['n']:
            return t, f, (i - i0 + 1) % f['n']


class Two:  # two rows as a chain, for the light trial
    def __init__(s, ch, i, k):
        s.r = [(x,) + rowat(ch, x) for x in (k, i)]

    def allforms(s):
        for n, (x, t, f, q) in enumerate(s.r):
            if q:
                yield t, 100 * n, dict(
                    f, pa=[p if z == q - 1 and (n or p[0] == C('f')) else (C('x'),) * 6 for z, p in enumerate(f['pa'])]
                )


def light(ch, i, k, ads, ex=()):
    w = Two(ch, i, k)
    return resync(w, ads, False, ex).get(100 + w.r[1][3] - 1)


def places(ch, l, cs, pc):  # (place, era) of each input, occurrence pc
    o = []
    for c in cs:
        x = [(i, b) for i, (y, b) in enumerate(ch.anc[l].lv) if y == c]
        if not x:
            return None
        o.append(x[pc % len(x)])
    return o


def valid(I, vs):  # intent test on numbers; vs = input values; out = (address, z, i, v, text)
    n = I['n']
    return (
        n in (2, 4)
        and len(vs) <= n
        and len(I['out']) < n
        and 0 <= I['cap'] <= I['w'] < MAXV
        and all(0 <= o[3] < MAXV and 0 <= o[2] < NI and o[1] in (0, 1, 2, 3) for o in I['out'])
        and sum(vs) == sum(o[3] for o in I['out']) + I['w'] + I['vbal']
        and (I['vbal'] >= 0 or I['tp'][0] != 0)
    )


def outtry(ch, i, K, st):  # the payer's trial at a leaf
    for t, i0, f in ch.allforms():
        q = i - i0 + 1
        if 1 <= q < f['n']:
            d = trial(K, st[0], f['pa'][q - 1], f['a'], q, f['cm'][q - 1])
            return d and dict(v=d[0], tg=d[2])


dig = lambda s: H('dig', sa(s), s[0], s[1], C(s[2]), s[3], s[4])  # the handle's digest, free to show
# stored address row
frow = lambda s: dict(
    tg=[H('rk', sa(s))]
    + [X(s[i], H('rp', sa(s) if 'fileclear' not in PM else C(0), C(i * ('fileone' not in PM)))) for i in (0, 1, 3, 4)]
)
