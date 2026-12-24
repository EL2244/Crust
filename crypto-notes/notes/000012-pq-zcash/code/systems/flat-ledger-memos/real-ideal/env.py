# env.py: the test of static equivalence and the hostile environment; two worlds in lock step, values are pairs
import term, random, collections
from term import *
from pub import *
import real, func, sim


class Mis(Exception):
    pass


HALT = set()


class Eq:
    def __init__(s):
        s.K = ({}, {})
        s.done = (set(), set())
        s.B = ({}, {})
        s.mm = ({}, {})
        s.sigs = []
        s.new = 0
        s.tests = 0

    def add(s, a, b, why=''):
        s.tests += 1
        if peek(a)[0] == 'C' or peek(b)[0] == 'C':
            if a != b:
                raise Mis('const ' + why + ' ' + show(a) + ' / ' + show(b))
            return
        x, y = s.K[0].get(a), s.K[1].get(b)
        if x is None and y is None:
            s.K[0][a] = b
            s.K[1][b] = a
            s.new += 1
            s.mm = ({}, {})
        elif x != b or y != a:
            raise Mis(
                'equality '
                + why
                + ' '
                + show(a)
                + ' / '
                + show(b)
                + (' real repeats' if x is not None else ' ideal repeats')
            )

    def addw(s, w, t, u, why):
        s.add(*((t, u) if w == 0 else (u, t)), why)

    def syn(s, w, t):
        x = peek(t)
        if x[0] == 'C':
            return t
        r = s.K[w].get(t)
        if r is not None:
            return r
        m = s.mm[w]
        if t not in m:
            m[t] = s.build(w, t, x)
        return m[t]

    def red(s, w, x, val):
        U = set()
        for c in x[2]:
            r = s.syn(w, c)
            if r is None:
                U.add(c)
            else:
                val = X(val, r)
        while True:
            p = [c for c in U if c in s.B[w]]
            if not p:
                return U, val
            u, v = s.B[w][max(p)]
            U ^= u
            val = X(val, v)

    def build(s, w, t, x):
        if x[0] == 'N':
            return None
        if x[0] == 'x':
            U, v = s.red(w, x, C(x[1]))
            return None if U else v
        o = 2 if x[0] == 'h' else 1
        a = []
        for c in x[o:]:
            r = s.syn(w, c)
            if r is None:
                return None
            a.append(r)
        if x[0] == 'h' and x[1] == 'file':
            a.sort()
        return term._mk(x[:o] + tuple(a))

    def sat(s):
        while s.new:
            s.new = 0
            for w in (0, 1):
                K = s.K[w]
                s.B[w].clear()
                s.mm = ({}, {})
                for t in [t for t in K if peek(t)[0] == 'x']:
                    x = peek(t)
                    U, v = s.red(w, x, X(K[t], C(x[1])))
                    if not U:
                        s.addw(w, C(0), v, 'xor ' + show(t))
                    elif len(U) == 1:
                        s.addw(w, U.pop(), v, 'unxor')
                    else:
                        s.B[w][max(U)] = (U, v)
                        s.mm = ({}, {})
                for t in list(K):
                    if t in s.done[w]:
                        continue
                    x = peek(t)
                    u = K[t]
                    y = peek(u)
                    if x[0] in 'Nx':
                        s.done[w].add(t)
                        continue
                    # the premise is IND-CCA, so a readable ciphertext is taken to show ek
                    if x[0] == 'kem':
                        if y[0] != 'kem':
                            raise Mis('kem w%d ' % w + show(t) + ' / ' + show(u))
                        s.addw(w, x[1], y[1], 'ek')
                    if x[0] == 'kem' and peek(x[1])[:2] == ('h', 'pub'):
                        d = s.syn(w, peek(x[1])[2])
                        if d is not None:
                            if y[0] != 'kem' or y[1] != pubk(d):
                                raise Mis('decap w%d ' % w + show(t) + ' / ' + show(u))
                            s.addw(w, x[2], y[2], 'coins')
                    if x[0] == 'kem' and x[1] == C('any'):
                        if y[:2] != x[:2]:
                            raise Mis('wild kem')
                        s.addw(w, x[2], y[2], 'coins')
                    if x[0] == 'sig':  # a readable signature is taken to show its key
                        if y[0] != 'sig':
                            raise Mis('sig w%d ' % w + show(t) + ' / ' + show(u))
                        s.addw(w, vkof(x[1]), vkof(y[1]), 'vk')
                        s.addw(w, x[2], y[2], 'msg')
                        s.done[w].add(t)
                        if w == 0:
                            s.sigs.append((t, u))
                        continue
                    b = s.build(w, t, x)
                    if b is not None:
                        s.tests += 1
                        s.done[w].add(t)
                        if b != u:
                            raise Mis('recompute w%d ' % w + show(t) + ' gives ' + show(b) + ' / ' + show(u))

    def pair(s, w, t):
        r = s.syn(w, t)
        return None if r is None else ((t, r) if w == 0 else (r, t))


# fmt: off
TK = {
    'pk', 'ek', 'dk', 'ak', 'nk', 'rcm', 'nf', 'B', 'nu', 'wr', 'ct', 'pf', 'y', 'cm', 'pa', 'p0', 'a', 'cm0', 'nf0',
    'nf1', 'vk', 'uw', 'sig', 'th', 'ow', 'bl', 's', 'tg', 'ce', 'lb',
}
# fmt: on
OPT = set()


class Lz:  # a payment of Z's, finished once a, j are known
    def __init__(s, ch, kind, t, v, tx, bad=None, b2=None):
        s.ch, s.kind, s.t, s.v, s.tx, s.bad, s.b2 = ch, kind, t, v, tx, bad, b2

    def part(s, w, a, j):
        p = part(s.ch['K'][w], a, j, s.kind, s.t[w], s.ch['ct'][w], s.v, s.tx[w], s.ch['st'][w])
        return p if not s.bad else p[:4] + (s.bad[w], s.b2[w] if s.b2 else p[5])

    def ow(s, w, a, j):
        return ow(rc(s.ch['K'][w], a, j, s.part(w, a, j)), s.ch['st'][w][0])


class Rm:  # a copied fat part, masked again under a known ek
    def __init__(s, p, ct, st):
        s.p, s.ct, s.st = p, ct, st

    def part(s, w, a, j):
        return s.p[w][:4] + (X(s.ct[w], mask(s.st[w], a, j)), ckb(sa(s.st[w]), a, j, s.p[w][1]))


def flat(x, k=None, o=None):
    o = [] if o is None else o
    if isinstance(x, dict):
        for q in sorted(x):
            flat(x[q], q, o)
    elif isinstance(x, (list, tuple)) and k != 'tp':
        o.append(('len ' + str(k), C(('len', len(x)))))
        for q in x:
            flat(q, k, o)
    else:
        o.append((k, x if k in TK else C(('n', x))))
    return o


L2 = lambda f, *a: tuple(f(*[x[w] if isinstance(x, tuple) else x for x in a]) for w in (0, 1))
# string of pairs -> pair of strings
sw = lambda st: tuple(tuple(x[w] if isinstance(x, tuple) else x for x in st) for w in (0, 1))


class Env:
    def __init__(s, seed, U=2):
        term.reset()
        C('zero')
        s.r = r = random.Random(seed)
        s.U = U
        s.po = po = r.choice((0.15, 0.5, 0.85))
        marks = {}
        for j in range(U):
            # mark sa: the string is shown; an open dk gives ek, so it needs that mark
            for u in range(J):
                m = s.bn()
                x = r.random()
                o = u == 1 or r.random() < 0.6
                marks[(j, u)] = dict(m, dk=o and x < po * 0.7, sa=o)
        s.mk = marks
        s.W = (real.Real(U, marks), func.Ideal(U, marks))
        s.F = s.W[1]
        s.eq = Eq()
        s.tr = []
        s.tips = [0]
        s.h = {0: 0}
        s.nb = 0
        s.nz = 0
        s.nid = 0
        s.plans = []
        s.rels = []
        s.specs = []
        s.forms = []
        s.ss = []
        s.zc = []
        s.tags = []
        s.cts = []
        s.used = []
        s.ct = collections.Counter()
        s.blk = {}
        s.pay_at = {}
        s.keep = []
        s.last = None
        s.fakes = []
        s.ns = 0
        s.names = []
        s.zsk, s.zuw, s.zbl, s.znk, s.zdk = [s.z() for _ in range(5)]
        s.zvk = L2(vkof, s.zsk)
        s.zpk = L2(pk, L2(ak, s.zbl, L2(kd, s.zvk, s.zuw)), s.znk)
        s.zst = (s.zpk, L2(pubk, s.zdk), 0, s.z(), s.z())

    def bn(s):
        bl = s.r.random() < s.po
        return dict(bl=bl, nk=bl or s.r.random() < s.po)

    def z(s):
        s.nz += 1
        t = N(('z', s.nz))
        s.eq.add(t, t)
        return (t, t)

    def do(s, mv, *a, quiet=False):
        if not quiet:
            s.tr.append((mv,) + tuple(x if not callable(x) else getattr(x, 'd', '..') for x in a))
        o = []
        for w in (0, 1):
            try:
                o.append(getattr(s.W[w], mv)(*[x(w) if callable(x) else x for x in a]))
            except func.Refuse as e:
                raise Mis('F refuses: ' + str(e))
            except (KeyError, TypeError, StopIteration) as e:
                if w == 0:
                    raise
                raise Mis('Sim or F stuck in %s: %r' % (mv, e))
        if mv == 'Scan':
            if [x[:3] + x[4:] for x in o[0]] != [x[:3] + x[4:] for x in o[1]]:
                raise Mis(
                    'Scan %s real %s ideal %s' % (a, [x[:3] + x[4:] for x in o[0]], [x[:3] + x[4:] for x in o[1]])
                )
            for x, y in zip(*o):
                s.eq.add(x[3], y[3], 'text')
            return o[0]
        if mv == 'Peek':
            mv += ' ' + a[0]
        if not isinstance(o[0], dict) or not isinstance(o[1], dict):
            if (o[0] if not isinstance(o[0], dict) else 'ok') != (o[1] if not isinstance(o[1], dict) else 'ok'):
                raise Mis('answer of %s: real %s ideal %s' % (mv, bool(o[0]), bool(o[1])))
            s.ct[mv + (' ok' if o[0] else ' no')] += 1
            return o[0]
        s.ct[mv + ' ok'] += 1
        x, y = flat(o[0]), flat(o[1])
        if [k for k, _ in x] != [k for k, _ in y]:
            raise Mis('shape of ' + mv)
        for (k, p), (_, q) in zip(x, y):
            s.eq.add(p, q, mv + '.' + str(k))
        s.eq.sat()
        return o

    # ---- knowledge
    def known(s):
        return [[s.eq.pair(0, x) if i != 2 else 0 for i, x in enumerate(st)] for A in s.W[0].A for st in A.str]

    def addr(s, clean=0.6):  # a string of pairs
        r = s.r
        K = s.known()
        M = [k for k in K if None not in k]
        x = r.random()
        if x < clean:
            return tuple(r.choice(M)) if M and r.random() < 0.8 else s.zst
        k = [y if y is not None else s.z() for y in r.choice([k for k in K if k[0] and k[1]] or K)]
        if r.random() < 0.55:
            i = r.choice((0, 1, 1, 2, 3, 4))
            k[i] = (
                r.choice((1, 1, 2))
                if i == 2
                else r.choice(
                    [y[i] for y in K if y[i]] + [s.zst[i], s.z()] + [(C('any'),) * 2, (C('weak'),) * 2] * (i == 1)
                )
            )
        return tuple(k)

    def newch(s, st=None):
        r = s.r
        st = st or s.addr()
        z = r.randrange(2)
        x = r.random()
        S = sw(st)
        e = L2(encaps, st[1] if x > 0.15 else (C('any'),) * 2, s.z())
        ct, K1 = (e[0][0], e[1][0]), (e[0][1], e[1][1])
        if x > 0.85:  # an old or junk ciphertext, with the key that a known dk gives
            y = peek(st[1][0])
            d = y[:2] == ('h', 'pub') and s.eq.pair(0, y[2])
            ct = r.choice(s.cts + [s.z()])
            K1 = L2(decaps, d, ct) if d else s.z()
        c = dict(
            st=S, z=z, ct=ct, K=tuple(chkey(S[w], z, ct[w], K1[w]) for w in (0, 1)), lb=(lbz(S[0], z), lbz(S[1], z))
        )
        s.zc.append(c)
        return c

    def hon(s):  # a channel of an honest payer whose key Z can derive
        if not s.used:
            return
        j, ad, z = s.r.choice(s.used)
        R = s.W[0]
        st = R.st(ad if ad[0] == 'sym' else ('str',) + sw(ad[1:])[0])
        ct, K = R.A[j].chan(st, z)
        K = s.eq.pair(0, K)
        if K:
            s.ct['honest key known'] += 1
            S = sw([x if i == 2 else s.eq.pair(0, x) or s.z() for i, x in enumerate(st)])
            return dict(st=S, z=z, ct=s.eq.pair(0, ct) or s.z(), K=K, lb=(lbz(S[0], z), lbz(S[1], z)))

    def tx(s):
        if s.r.random() < 0.1:
            t = s.r.choice(list(s.eq.K[0]))
            return (t, s.eq.K[0][t])
        return (C(('tx', s.r.randrange(3))),) * 2

    def pay(s, c=None, kind=None, v=None):
        r = s.r
        c = c or (r.random() < 0.25 and s.hon()) or (r.choice(s.zc[-5:]) if s.zc and r.random() < 0.6 else s.newch())
        k = kind or r.choice('fftt')
        t = c['lb'] if k == 'f' else L2(tag, c['K'], r.choice((1, 1, 2, 2, NI)))
        if not kind and r.random() < 0.1:
            t = r.choice(s.tags + [s.z()])
        v = r.choice((0, 2, 3, 3, 5, 6)) if v is None else v
        x = Lz(c, k, t, v, s.tx(), s.z() if not kind and r.random() < 0.05 else None)
        return x, v, x

    pa = staticmethod(lambda f, q: (f[0]['pa'][q - 1], f[1]['pa'][q - 1]))

    def anyp(s):
        f = s.r.choice(s.forms)
        return s.pa(f, s.r.randrange(1, f[0]['n']))

    def junk(s):
        return sw(((C(s.r.choice('tf')),) * 2, s.z(), s.z(), s.z(), s.z(), s.z()))

    def maul(s, p, v):  # splice or flip one field of a part
        r = s.r
        i = r.randrange(7)
        put = lambda i, x: tuple(p[w][:i] + (x[w],) + p[w][i + 1 :] for w in (0, 1))
        if i == 0:
            return put(0, (C('t' if p[0][0] == C('f') else 'f'),) * 2), v
        if i == 2 and r.random() < 0.7:
            d = r.randrange(1, 4)
            return put(2, L2(X, (p[0][2], p[1][2]), C(d))), r.choice((v ^ d, v ^ d, v))
        if i == 3 and r.random() < 0.7:
            return put(3, L2(X, (p[0][3], p[1][3]), C(('tx', 0)), C(('tx', 1)))), v
        if i == 5:
            M = [k for k in s.known() if k[1] and p[0][1] in (k[3] and k[3][0], k[4] and k[4][0])]
            if M and s.cts:
                s.ct['remask'] += 1
                return Rm(p, r.choice(s.cts), sw([x if x is not None else s.z() for x in M[0]])), v
            i = 4
        if i == 6:
            i = 5
        g = s.anyp()
        return put(i, r.choice(((g[0][i], g[1][i]), s.z(), r.choice(s.tags) if i == 1 and s.tags else s.z()))), v

    def learn(s, f):  # ciphertexts under known masks
        for q in range(1, f[0]['n']):
            p = f[0]['pa'][q - 1]
            s.tags.append((p[1], f[1]['pa'][q - 1][1]))
            x = peek(p[4])
            for y in (x[2] if x[0] == 'x' else [p[4]]):
                c = peek(y)[0] == 'kem' and s.eq.pair(0, y)
                if c and c not in s.cts:
                    s.cts.append(c)

    def opn(s, tip, i):
        w = s.r.randrange(2)
        c, b = s.W[w].ch[tip].lv[i]
        try:
            g = lambda t, tag: peek(t)[2:] if peek(t)[:2] == ('h', tag) else [][0]
            o, a, j, v = g(c, 'cm')
            rc_, p = g(o, 'ow')
            A, n = g(p, 'pk')
            (nk,) = g(n, 'nk')
            bl, k = g(A, 'ak')
            hv, uw = g(k, 'kd')
            (vk,) = g(hv, 'vk')
        except (IndexError, ValueError):
            return None
        d = {q: s.eq.pair(w, t) for q, t in dict(bl=bl, nk=nk, rcm=rc_, a=a, vk=vk, uw=uw).items()}
        return None if None in d.values() else dict(d, re=1, j=num(j), v=num(v))

    def ows(s):
        o = []
        for f in s.r.sample(s.forms, min(len(s.forms), 8)):
            w = s.r.randrange(2)
            for q, c in enumerate([f[w].get('cm0')] + f[w]['cm']):
                x = peek(c) if c else ()
                if x[:2] == ('h', 'cm'):
                    p = s.eq.pair(w, x[2])
                    if p:
                        o.append((q, p, num(x[5]), f))
        return o

    def out(s):
        r = s.r
        x = r.random()
        O = s.ows()
        if x < 0.3 and O:
            q, p, v, f = r.choice(O)
            e = s.pa(f, q or 1)
            y = r.random()
            s.ct['copy try'] += 1
            if y < 0.15:
                v = r.randrange(6)
            elif y < 0.5:
                e, v = s.maul(e, v)
            elif y < 0.6:
                e = s.anyp()
            return p, v, e
        o, v, e = s.pay()
        if x > 0.9:
            e = s.junk() if r.random() < 0.5 or not s.forms else s.anyp()
        return o, v, e

    def p0(s, f=None):
        r = s.r
        p = [s.z(), s.z(), s.z(), r.choice((s.z(), (C(0),) * 2))] + [(C(0),) * 2] * 11 if f is None else list(zip(*f))
        if s.forms and (f or r.random() < 0.4):
            g = r.choice(s.forms)
            g = list(zip(g[0]['p0'], g[1]['p0']))
            x = r.random()
            if x < 0.3 and not f:
                p = g
            elif x < 0.6:
                i = r.choice((0, 1, 2, 3, 4, 5, 6, 13, 14))
                p[i] = r.choice((g[i], s.z(), L2(X, p[i], C(1))))
            elif x < 0.8:
                p[3] = L2(X, p[3], C(('tx', 0)), C(('tx', 1))) if p[3][0] != C(0) and r.random() < 0.7 else (C(0),) * 2
            else:
                p[2] = L2(X, p[2], C(r.randrange(1, 4)))
        return sw(p)

    def newid(s):
        if s.nid and s.r.random() < 0.15:
            return s.r.randrange(1, s.nid + 1)
        s.nid += 1
        return s.nid

    def fresh_spec(s, tip, outs=None, n=None, spend=True):
        r = s.r
        n = n or r.choice((2, 2, 2, 4))
        c = s.W[0].ch[tip]
        ins = []
        sp = dict(vk=s.zvk, uw=s.zuw, sk=s.zsk)
        if spend and c.lv and r.random() < 0.4:
            o = [x for x in (s.opn(tip, i) for i in r.sample(range(len(c.lv)), min(6, len(c.lv)))) if x]
            if o:
                ins = [x for x in o if x['vk'] == o[0]['vk']][: r.choice((1, 1, 2))]
                if o[0]['vk'] != s.zvk:
                    sp = dict(vk=o[0]['vk'], uw=o[0]['uw'], sk=None)
                    s.ct['theft try'] += 1
        ins += [dict(re=0, s=r.choice(s.ss) if s.ss and r.random() < 0.25 else s.z()) for _ in range(n - len(ins))]
        r.shuffle(ins)
        O = outs or [s.out() for _ in range(n - 1)]
        w = r.choice((1, 2, 3, 5))
        o0 = L2(ow, s.z(), s.zpk)
        p0 = s.p0()
        Z = [o for o in s.ows() if o[0] == 0 or r.random() < 0.1] if not outs else []
        if Z and r.random() < 0.35:
            q, o0, v, f = r.choice(Z)
            p0 = (f[0]['p0'], f[1]['p0'])
            w = min(MAXV - 1, v + r.choice((1, 1, 2)))
            s.ct['change copy try'] += 1
            if r.random() < 0.3:
                p0 = s.p0(p0)
        vb = sum(x.get('v', 0) for x in ins) - sum(o[1] for o in O) - w
        sp.update(
            br=branch(c.t),
            n=n,
            vbal=vb,
            exp=0,
            tp=(s.newid() if vb < 0 or r.random() < 0.1 else 0, 0),
            th=s.z(),
            ow=[o0] + [o[0] for o in O],
            vo=[o[1] for o in O],
            w=w,
            cap=w,
            lm=40,
            ins=ins,
            pa=[o[2] for o in O],
            p0=p0,
            d='fresh',
        )
        s.specs.append(sp)
        return sp

    def vary(s, sp, tip):
        r = s.r
        sp = dict(sp, pa=list(sp['pa']), ow=list(sp['ow']), vo=list(sp['vo']))
        n = sp['n']
        d = []
        sp['ins'] = [
            dict(re=0, s=r.choice((x['s'], x['s'], s.z(), r.choice(s.ss or [x['s']])))) if not x['re'] else x
            for x in sp['ins']
        ]
        if r.random() < 0.6:
            x = r.choice((0, 1, 1, 1, 2, 3, 4, 4, 5, 6, 7, 7))
            q = r.randrange(1, n)
            d.append(x)
            # a new ciphertext under the mask of a known one
            if x == 7 and isinstance(sp['pa'][q - 1], tuple):
                p = sp['pa'][q - 1]
                y = peek(p[0][4])
                c0 = [c for c in s.cts if y[0] == 'x' and c[0] in y[2]]
                M = [k for k in s.known() if k[1] and p[0][1] in (k[3] and k[3][0], k[4] and k[4][0])]
                if c0 and M:
                    c = s.newch(tuple(z if z is not None else s.z() for z in M[0]))
                    o = Lz(
                        c,
                        'f',
                        c['lb'],
                        sp['vo'][q - 1],
                        s.tx(),
                        L2(X, (p[0][4], p[1][4]), c0[0], c['ct']),
                        (p[0][5], p[1][5]),
                    )
                    sp['ow'][q] = sp['pa'][q - 1] = o
                    s.ct['ct swap'] += 1
            if x == 0:
                sp['pa'][q - 1] = s.junk()
            elif x == 1 and isinstance(sp['pa'][q - 1], tuple) and s.forms:
                sp['pa'][q - 1], v = s.maul(sp['pa'][q - 1], sp['vo'][q - 1])
                sp['vbal'] += sp['vo'][q - 1] - v
                sp['vo'][q - 1] = v
            elif x == 2:
                o = s.out()
                sp['vbal'] += sp['vo'][q - 1] - o[1]
                sp['ow'][q], sp['vo'][q - 1], sp['pa'][q - 1] = o
            elif x == 3:
                sp['exp'] = 30
            elif x == 4:
                sp['p0'] = s.p0(sp['p0'])
            elif x == 5:
                k = r.randrange(1, n)
                for a, o in (('pa', 1), ('vo', 1), ('ow', 0)):
                    sp[a][q - o], sp[a][k - o] = sp[a][k - o], sp[a][q - o]
            elif x == 6:
                sp['th'] = s.z()
                sp['tp'] = (s.newid() if sp['tp'][0] else 0, 0)
        if not any(x['re'] for x in sp['ins']):
            sp.update(vk=s.zvk, uw=s.zuw, sk=s.zsk)
        if sp['sk']:
            sp['br'] = branch(s.h[tip])
        sp['d'] = 'vary' + str(d) + sp['d'][:9]
        return sp

    def make(s, sp, tip, l, fee):
        F = []
        Wt = []
        n = sp['n']
        e = ix(l)
        p = pb(l)
        for w in (0, 1):
            c = s.W[w].ch[tip]
            b = dict(c.lv)
            I = []
            cs = []
            Y = []
            k = kd(sp['vk'][w], sp['uw'][w])
            for x in sp['ins']:
                x = {q: (v[w] if isinstance(v, tuple) else v) for q, v in x.items()}
                if x['re']:
                    cc = cm(ow(x['rcm'], pk(ak(x['bl'], k), x['nk'])), x['a'], x['j'], x['v'])
                    x['b'] = b.get(cc, 0)
                    Y.append([ynf(kx(x['nk'], x['rcm'], cc), cc, e + d) for d in (0, 1)])
                else:
                    cc = C(0)
                    Y.append([ydm(x['s'], e + d) for d in (0, 1)])
                I.append(x)
                cs.append(cc)
            a = aB(sp['th'][w], sp['ow'][0][w], sp['w'], sp['cap'], sp['lm'], sp['tp'][0], cs)[1]
            o = [x.ow(w, a, q) if isinstance(x, Lz) else x[w] for q, x in enumerate(sp['ow'])]
            f = dict(
                br=sp['br'],
                n=n,
                vbal=sp['vbal'],
                exp=sp['exp'],
                tp=sp['tp'],
                cm=[cm(o[q], a, q, sp['vo'][q - 1]) for q in range(1, n)],
                pa=[x[w] if isinstance(x, tuple) else x.part(w, a, q + 1) for q, x in enumerate(sp['pa'])],
                p0=sp['p0'][w],
                a=a,
                l=l,
                fee=fee,
                cm0=cm(o[0], a, 0, sp['w'] - fee),
                nf0=[name(y[0]) for y in Y],
                nf1=[name(y[1]) for y in Y] if p else [],
            )
            F.append(f)
            Wt.append(
                dict(
                    vk=sp['vk'][w],
                    uw=sp['uw'][w],
                    th=sp['th'][w],
                    w=sp['w'],
                    cap=sp['cap'],
                    lm=sp['lm'],
                    ow=o,
                    vo=sp['vo'],
                    **{'in': I},
                )
            )
        m = (txid(F[0]), txid(F[1]))
        g = (
            L2(sig, sp['sk'], m)
            if sp['sk']
            else next((x for x in s.eq.sigs if any(ver(sp['vk'][w], m[w], x[w]) for w in (0, 1))), None)
            or L2(sig, s.zsk, m)
        )
        for w in (0, 1):
            Wt[w]['sig'] = g[w]
        return tuple(F), tuple(Wt), sp['d'], sp

    def post(s, tip, it):
        s.nb += 1
        b = s.nb
        f = lambda w: [x[0][w] for x in it]
        g = lambda w: [x[1] and x[1][w] for x in it]
        f.d = [(x[2], x[0][0]['l'], x[0][0]['fee']) for x in it]
        g.d = ''
        s.pay_at[b] = set(s.F.pay)
        # no soundness: a block at which the game halts is withdrawn
        if UNS and s.W[0].Post(b, tip, f(0), g(0)):
            s.tips.append(b)
            h = s.anyhalt()
            s.tips.pop()
            s.keep.append(s.W[0].ch.pop(b))
            if h:
                s.ct[h] += 1
                return None
        if not s.do('Post', b, tip, f, g):
            s.tr[-1] += ('invalid',)
            return None
        s.tips.append(b)
        s.h[b] = s.h[tip] + 1
        s.blk[b] = (tip, it)
        for x in it:
            s.ct['mined ' + x[2][:4]] += 1
            if x[1]:
                s.forms.append(x[0])
            for (k, p), (_, q) in zip(flat(x[0][0]), flat(x[0][1])):
                s.eq.add(p, q, 'posted ' + str(k))
        for j in range(s.U):
            s.do('Scan', j, b, quiet=True)
        if HALT and not UNS:
            s.halts(b)
        return b

    def adw(s, a):
        g = lambda w: a if a[0] == 'sym' else ('str',) + sw(a[1:])[w]
        g.d = a if a[0] == 'sym' else ('str',) + tuple(show(x[0], 2)[:24] if isinstance(x, tuple) else x for x in a[1:])
        return g

    def plan(s, j, tip, I, fr=0, bd=0):
        r = s.r
        n = I['n']
        perm = (r.sample(range(n), n), r.sample(range(n - 1), n - 1))
        marks = dict(plan=r.random() < s.po, rcm=[r.random() < s.po for _ in range(n)], chg=s.bn())
        g = lambda w: dict(I, post=I['post'][w], out=[(s.adw(a)(w), z, i, v, t[w]) for a, z, i, v, t in I['out']])
        g.d = dict(I, out=[(s.adw(a).d, z, i, v) for a, z, i, v, t in I['out']])
        h = len(s.plans)
        if s.do('Plan', h, j, tip, g, fr, bd, perm, marks):
            s.plans.append((j, I, fr, bd))
            s.used += [(j, o[0], o[1]) for o in I['out']]
            return h

    def release(s, *a):
        o = s.do('Release', *a)
        if o:
            s.last = a
            f = (o[0]['f'], o[1]['f'])
            s.rels.append(f)
            s.forms.append(f)
            s.learn(f)
            s.ct['thin out'] += sum(bool(x and x[2]) for x in s.F.P[s.F.H[a[0]]]['O'])
            return f

    def job(s, *a):
        o = s.do('Job', *a)
        if not o:
            return
        f = (o[0]['f'], o[1]['f'])
        w = (o[0]['w'], o[1]['w'])
        P = lambda d, k: (d[0][k], d[1][k])
        s.forms.append(f)
        s.learn(f)
        n = f[0]['n']
        ins = [{k: ((a[k], b[k]) if k in TK else a[k]) for k in a} for a, b in zip(w[0]['in'], w[1]['in'])]
        s.ss += [x['s'] for x in ins if not x['re']]
        sp = dict(
            {k: f[0][k] for k in ('br', 'n', 'vbal', 'exp', 'tp')},
            **{k: w[0][k] for k in ('w', 'cap', 'lm', 'vo')},
            **{k: P(w, k) for k in ('vk', 'uw', 'th')},
            sk=None,
            ow=list(zip(w[0]['ow'], w[1]['ow'])),
            ins=ins,
            pa=[s.pa(f, q) for q in range(1, n)],
            p0=P(f, 'p0'),
            d='job',
        )
        s.specs += [sp, sp]
        return sp

    def fund(s):
        for j in range(s.U):
            s.do('Show', j, 1)
        M = [tuple(k) for k in s.known() if None not in k]
        s.post(
            0,
            [
                s.make(
                    s.fresh_spec(
                        0, [s.pay(s.newch(s.r.choice(M)), 'f', s.r.choice((3, 5, 6))) for _ in range(3)], 4, False
                    ),
                    0,
                    0,
                    1,
                )
                for _ in range(2)
            ],
        )

    def twin(s, tip):  # a fork with forms dropped, other parts, or shifted by idle blocks
        r = s.r
        path = []
        while tip and len(path) < r.choice((1, 2, 3, 5)):
            tip, it = s.blk[tip]
            path.append(it)
        sh = r.random() < 0.25
        if sh:
            tip = s.post(tip, []) or tip
        for it in path[::-1]:
            new = []
            for x in it:
                if r.random() < 0.2:
                    continue
                sp = (
                    x[3]
                    if len(x) > 3
                    else next((q for q in s.specs if q['d'] == 'job' and q['p0'][0] == x[0][0]['p0']), None)
                )
                if sp and len(x) < 4 and not any(i['re'] for i in sp['ins']):
                    sp = dict(sp, vk=s.zvk, uw=s.zuw, sk=s.zsk)
                if sp and r.random() < 0.8:
                    if sp['sk']:
                        sp = dict(
                            sp,
                            pa=[
                                r.choice((e, e, s.junk(), s.maul(e, 0)[0] if isinstance(e, tuple) else e))
                                for e in sp['pa']
                            ],
                            d='twin',
                            br=branch(s.h[tip]),
                            p0=s.p0(sp['p0']) if r.random() < 0.3 else sp['p0'],
                        )
                    x = s.make(sp, tip, min(s.h[tip], x[0][0]['l'] + sh), x[0][0]['fee'])
                new.append(x)
            tip = s.post(tip, new) or s.post(tip, [x for x in new if x[1]]) or s.post(tip, []) or tip

    def terms(s):  # the terms of the proof, in Real: value -> symbol; two symbols on one value is a tie
        R, F = s.W
        T = {}
        ent = {}

        def put(v, y):
            if T.setdefault(v, y) != y:
                raise Mis('HALT tie %s %s' % (y[0], T[v][0]))

        for h, P in R.P.items():
            if h >= len(s.plans):
                continue
            k = F.H[h]
            op = F.P[k]['open']
            f = P['f']
            for q, o in enumerate([dict(ow=P['o0'])] + P['O']):
                if q and F.P[k]['O'][q - 1]:
                    ent[f['pa'][q - 1]] = F.P[k]['O'][q - 1][0]
                if not (op or F.rm.get(('R', k, q))):
                    for v in ([o['v']] if q else range(P['I']['w'])):
                        put(cm(o['ow'], f['a'], q, v), ('cm', o['ow'], f['a'], q, v))
            if not op:
                put(f['a'], ('B', k))
                for i, o in enumerate(P['ins']):
                    if not o:
                        for g in range(6):
                            for tr in (0, 1):
                                put(name(ydm(R.dums(P, i, tr), g)), ('dm', k, i, tr, g))
        for c in {
            o['c']: o for b in s.tips[1:] + ['s'] for j in range(s.U) for o in R.scan(j, R.ch[b]).values()
        }.values():
            for g in range(6):
                put(name(R.y(c, g)), ('y', c['c'], g, c['c']))
        return T, ent

    def halts(s, b, final=False):
        if not final and s.nb % 5:
            return
        R, F = s.W
        if not final or b == s.tips[1]:
            s.T = s.terms()
        T, ent = s.T
        c = R.ch[b]
        par = c.par
        M = {P['m']: (P, F.P[F.H[h]]['open']) for h, P in R.P.items() if h < len(s.plans)}
        s.ct['halt tests'] += 1
        for f in c.forms:
            if stm(par, f) in R.box.rel:
                continue
            P, op = M.get(txid(f), (None, 0))
            e = ix(f['l'])
            for v in [f['a'], f['cm0']] + f['cm']:
                if v in T and 'show' not in UNS:
                    raise Mis('HALT stray shows ' + T[v][0])
            Q = None if P else next((x for x, o in M.values() if o and x['f']['a'] == f['a']), None)
            if Q:
                I = Q['I']
                if any(Q['ins']) and 'twreal' not in UNS:
                    raise Mis('HALT stray twin real')
                if (f['n'], f['tp'][0]) != (I['n'], I['tp'][0]) and 'twid' not in UNS:
                    raise Mis('HALT stray twin id')
                if (f['fee'] > I['cap'] or f['l'] > I['lm']) and 'twcap' not in UNS:
                    raise Mis('HALT stray twin cap')
                if f['cm0'] != cm(Q['o0'], f['a'], 0, I['w'] - f['fee']) and 'twchg' not in UNS:
                    raise Mis('HALT stray twin chg')
            for d, ns in enumerate((f['nf0'], f['nf1'])):
                for i, v in enumerate(ns):
                    o = P['ins'][i] if op else None
                    if v in T and not (o and T[v][0] == 'y' and T[v][3] == o['c']) and 'name' not in UNS:
                        raise Mis('HALT stray name ' + T[v][0])
                    if o and v != name(R.y(o, e + d)) and 'dev' not in UNS:
                        raise Mis('HALT Dev')
                    if o and o['c'] not in [x for x, _ in par.anc[f['l']].lv] and 'leaf' not in UNS:
                        raise Mis('HALT nonleaf')
            if (
                op
                and (
                    f['fee'] > P['I']['cap']
                    or f['l'] > P['I']['lm']
                    or f['cm0'] != cm(P['o0'], f['a'], 0, P['I']['w'] - f['fee'])
                )
                and 'dev' not in UNS
            ):
                raise Mis('HALT Dev')
        fs = [f for _, _, f in c.allforms()]
        sp = [T[f['nf0'][i]][1] for f in fs for i in range(f['n']) if T.get(f['nf0'][i], '-')[0] == 'y']
        for nm, L in (('cm', [x for x, _ in c.lv]), ('plan', [txid(f) for f in fs if txid(f) in M]), ('spend', sp)):
            if len(set(L)) < len(L) and 'r' + nm not in UNS:
                raise Mis('HALT repeat ' + nm)
        for j in range(s.U):
            if any(('A', j, u) not in F.pay and s.eq.pair(0, R.A[j].str[u][1]) for u in range(J)):
                raise Mis('HALT blind ek')
            fm = {i0 + q - 1: (f, q, t) for t, i0, f in c.allforms() for q in range(1, f['n'])}
            for i, o in R.scan(j, c).items():
                if (
                    o['j']
                    and ('A', j, o['u']) not in s.pay_at[c.anc[o['t'] + 1].bid]
                    and ent.get(fm[i][0]['pa'][o['j'] - 1]) != ('A', j, o['u'])
                ):
                    raise Mis('HALT blind')
        if any(
            op and s.eq.pair(0, P['f']['a']) and not any(F.H[h] in F.inL for h, Q in R.P.items() if Q['m'] == m)
            for m, (P, op) in M.items()
        ):
            raise Mis('HALT blind a')

    def anyhalt(s):
        try:
            for b in s.tips[1:]:
                s.halts(b, True)
        except Mis as m:
            return str(m)

    def forge(s, x, tip):  # any known word in any place; anchor and names made to fit
        r = s.r
        t = s.h[tip]
        F = [dict(g, cm=list(g['cm']), pa=list(g['pa']), nf0=list(g['nf0']), nf1=list(g['nf1'])) for g in x[0]]
        n = F[0]['n']
        d = []

        def st(k, i, v):
            for w in (0, 1):
                if i is None:
                    F[w][k] = v[w]
                else:
                    F[w][k][i] = v[w]

        def word(k):
            g = r.choice(s.forms or [x[0]])
            y = r.random()
            if y < 0.25:
                return s.z()
            if y < 0.45 and k[0] == 'n' and s.W[0].ch[tip].lv:  # a name that Z can compute
                c = s.W[0].ch[r.choice(s.tips)]
                S = list(s.W[0].scan(r.randrange(s.U), c).values())
                p = S and s.eq.pair(0, name(s.W[0].y(r.choice(S), t // E + r.randrange(2))))
                if p:
                    return p
            k = r.choice(('a', 'cm', 'cm0', 'nf0', 'nf1')) if y < 0.55 else k
            v = [g[w].get(k) for w in (0, 1)]
            if isinstance(v[0], list):
                i = r.randrange(len(v[0])) if v[0] else None
                v = [q[i] for q in v] if i is not None else [None]
            return tuple(v) if v[0] is not None else s.z()

        for _ in range(r.choice((1, 1, 2, 3))):
            # fmt: off
            k = r.choice((
                'a', 'cm', 'cm0', 'nf0', 'nf1', 'p0', 'pa', 'fee', 'l', 'ow', 'tp', 'names', 'names', 'both', 'maul',
            ))
            # fmt: on
            d.append(k)
            if k == 'fee':
                st(k, None, (r.randrange(1, 4),) * 2)
            elif k == 'names':
                for q in ('nf0', 'nf1'):
                    for i in range(len(F[0][q])):
                        st(q, i, s.z())
            elif k == 'tp':
                st(k, None, ((s.newid(), 0),) * 2)
            elif k == 'l':
                st(k, None, (t, t))
                st('br', None, (branch(t),) * 2)
                z = [s.z() for _ in range(n * pb(t))]
                st(
                    'nf1',
                    None,
                    tuple((F[w]['nf1'] if len(F[w]['nf1']) == len(z) else [q[w] for q in z]) for w in (0, 1)),
                )
            elif k == 'pa':
                s.forms and st(k, r.randrange(n - 1), s.anyp())
            elif k == 'maul':
                if s.forms:
                    q = r.randrange(1, n)
                    e = s.maul(s.pa(F, q), 0)[0]
                    st('pa', q - 1, e if isinstance(e, tuple) else tuple(e.part(w, F[w]['a'], q) for w in (0, 1)))
            elif k == 'both':  # a, part and cm of another form
                if s.forms:
                    g = r.choice(s.forms)
                    q = r.randrange(1, g[0]['n'])
                    j = q if q < n and r.random() < 0.7 else r.randrange(1, n)
                    st('pa', j - 1, s.pa(g, q))
                    st('cm', j - 1, (g[0]['cm'][q - 1], g[1]['cm'][q - 1]))
                    if r.random() < 0.6:
                        st('a', None, (g[0]['a'], g[1]['a']))
            elif k == 'p0':
                st(k, None, s.p0((F[0]['p0'], F[1]['p0'])))
            elif k == 'ow':  # change on another known ow under this a, with its record
                O = [o for o in s.ows() if o[0] == 0]
                if O:
                    q, o, v, g = r.choice(O)
                    v = r.choice((v, 2, 3, 4))
                    st('cm0', None, tuple(cm(o[w], F[w]['a'], 0, v) for w in (0, 1)))
                    st('p0', None, (g[0]['p0'], g[1]['p0']))
            elif k in ('a', 'cm0'):
                st(k, None, word(k))
            elif F[0][k]:
                st(k, r.randrange(len(F[0][k])), word(k))
        return tuple(F), x[1] or (1, 1), 'forg' + str(d) + x[2][:8]

    # a made-up view: held, lent, forged, own and repeated forms; names filed or unfiled at will
    def lie(s, tip):
        r = s.r
        B = []
        seen = []
        t = s.h[tip]
        for _ in range(r.choice((1, 2, 3, 5))):
            it = []
            for _ in range(r.choice((0, 1, 2, 3))):
                y = r.random()
                if y < 0.2 and seen:
                    x = r.choice(seen)
                elif y < 0.6 and s.rels:
                    x = (r.choice(s.rels[-8:]), None, 'copy')
                else:
                    sp = s.vary(r.choice(s.specs[-8:]), tip) if y < 0.88 and s.specs else s.fresh_spec(tip)
                    x = s.make(sp, tip, t, r.randrange(sp['w'] + 1))
                if r.random() < 0.25:
                    x = s.forge(x, tip)
                elif r.random() < 0.15:
                    d = r.choice((1, 2, 4))
                    e = r.choice((d, d, -d))
                    x = (
                        tuple(
                            dict(g, fee=g['fee'] + e, p0=g['p0'][:2] + (X(g['p0'][2], C(d)),) + g['p0'][3:])
                            for g in x[0]
                        ),
                        None,
                        'shift',
                    )
                    s.ct['pad and fee shifted'] += 1
                jb = [q for q in s.specs if q['d'] == 'job']
                # graft: a lent plan's record on a released plan's a, with a guess of its w
                if jb and s.rels and r.random() < 0.3:
                    q = r.choice(jb[-4:])
                    g = r.choice(s.rels[-6:])
                    e = r.choice([y['I']['w'] for y in s.F.P.values()][-8:])
                    x = (
                        tuple(
                            dict(
                                g[w],
                                fee=1,
                                p0=q['p0'][w][:1] + (g[w]['p0'][1], X(g[w]['p0'][2], C(e ^ q['w']))) + q['p0'][w][3:],
                                cm0=cm(q['ow'][0][w], g[w]['a'], 0, q['w'] - 1),
                            )
                            for w in (0, 1)
                        ),
                        None,
                        'graft',
                    )
                    s.ct['graft'] += 1
                if s.rels and r.random() < 0.6:  # aimed repk: guess post, channel, address
                    R = s.W[0]
                    F = s.F
                    c_ = []
                    for z in [z for z in s.rels if z[0]['p0'][13] != C(0)][-6:]:
                        for j, A in enumerate(R.A):
                            if z[0]['p0'][1] != A.chk(z[0]['a']):
                                continue
                            K = A.rec(z[0]['p0'][13], z[0]['p0'][0], 13)
                            tg_ = {tag(K, i) for i in range(1, NI)}
                            c_ += [
                                (z, j, g, q) for g in s.rels for q in range(1, g[0]['n']) if g[0]['pa'][q - 1][1] in tg_
                            ]
                    if c_:
                        z, j, g, q = r.choice(c_)
                        h = next(h for h in R.P if R.P[h]['f']['a'] == g[0]['a'])
                        if F.rm.get(('R', F.H[h], q)) and F.H[h] in F.inL:
                            s.do('TellP', h, F.P[F.H[h]]['idx'][q - 1])
                        for u in range(J):
                            if s.mk[(j, u)]['sa']:
                                s.do('Show', j, u)
                            elif s.mk[(j, u)]['nk']:
                                s.do('Pak', j, u)
                        s.eq.sat()
                        y = peek(g[0]['cm'][q - 1])
                        rc_ = s.eq.pair(0, peek(y[2])[2])
                        for p in [p for p in (s.eq.pair(0, p) for p in R.A[j].pk) if p and rc_]:
                            e = tuple(
                                dict(
                                    g[w],
                                    cm=g[w]['cm'][: q - 1]
                                    + [cm(ow(rc_[w], p[w]), g[w]['a'], q, num(y[5]))]
                                    + g[w]['cm'][q:],
                                )
                                for w in (0, 1)
                            )
                            it.append(e)
                            s.ct['repk aimed'] += 1
                            for (k, p1), (_, p2) in zip(flat(e[0]), flat(e[1])):
                                s.eq.add(p1, p2, 'served ' + str(k))
                        x = (z, None, 'copy')
                # repk: an honest thin part over cm(ow(told rcm, another known pk)), beside a released post
                elif s.rels and r.random() < 0.5:
                    c_ = []
                    for g in s.rels[-14:]:
                        for q in range(1, g[0]['n']):
                            y = peek(g[0]['cm'][q - 1])
                            if (
                                g[0]['pa'][q - 1][0] == C('t')
                                and y[:2] == ('h', 'cm')
                                and peek(y[2])[:2] == ('h', 'ow')
                            ):
                                rc_ = s.eq.pair(0, peek(y[2])[2])
                                if rc_:
                                    c_.append((g, q, rc_, num(y[5])))
                    pk_ = [p for p in (s.eq.pair(0, p) for A in s.W[0].A for p in A.pk) if p]
                    if c_ and pk_:
                        g, q, rc_, v = r.choice(c_)
                        p = r.choice(pk_)
                        x = (
                            tuple(
                                dict(
                                    g[w],
                                    cm=g[w]['cm'][: q - 1] + [cm(ow(rc_[w], p[w]), g[w]['a'], q, v)] + g[w]['cm'][q:],
                                )
                                for w in (0, 1)
                            ),
                            None,
                            'repk',
                        )
                        s.ct['repk'] += 1
                        it += [z for z in s.rels if z[0]['p0'][13] != C(0)][-3:]
                seen.append(x)
                it.append(x[0])
                for (k, p), (_, q) in zip(flat(x[0][0]), flat(x[0][1])):
                    s.eq.add(p, q, 'served ' + str(k))
            B.append(it)
        N_ = s.names + [
            (f[0][k][i], f[1][k][i]) for f in s.rels[-6:] for k in ('nf0', 'nf1') for i in range(len(f[0][k]))
        ]
        ex = (
            [(r.randrange((t + len(B)) // E + 1), r.choice(N_), r.random() < 0.6) for _ in range(r.choice((0, 2, 6)))]
            if N_
            else []
        )
        z = s.z() if r.random() < 0.5 else None
        fid = ('f', len(s.fakes))
        s.do(
            'Fake',
            fid,
            tip,
            lambda w: [[f[w] for f in b] for b in B],
            lambda w: [(g, x[w], on) for g, x, on in ex],
            lambda w: (z[w],) if z else (),
        )
        s.fakes.append(fid)
        s.h[fid] = t + len(B)
        c = s.W[0].ch[fid]
        n = len(c.lv)
        fat = [i for i in range(n) if (lambda t, f, q: q and f['pa'][q - 1][0] == C('f'))(*rowat(c, i))]
        for i in range(max(0, n - 12), n):
            for j in range(s.U):
                for k in {
                    i,
                    *r.sample(fat, min(3, len(fat))),
                    *[x for x in range(n) if (lambda t, f, q: not q and f['p0'][13] != C(0))(*rowat(c, x))][-3:],
                }:
                    s.ns += 1
                    s.do('Serve', s.ns, j, fid, i, k, quiet=True)

    def liar(s):
        r = s.r
        F = s.F
        x = r.random()
        j = r.randrange(s.U)
        S = [(n, y) for n, y in F.st['s']['cr'].items() if F.acc(y[0][0]) == j]
        if x < 0.2 or not s.fakes:
            return s.lie(r.choice(s.tips))
        fid = r.choice(s.fakes[-3:])
        t = s.h[fid]
        l = t - r.choice((0, 0, 0, 1))
        c = s.W[1].ch[fid]
        lv = {y for y, b in c.lv}
        if x < 0.4 and S:
            S = list({y[0]: (n, y) for n, y in S}.values())
            S = [y for y in S if F.cmof[y[1][0]] in lv] or S
            S = r.sample(S, min(len(S), r.choice((1, 2))))
            tot = sum(y[0][2] for n, y in S)
            O = [s.dest(j) + (0, s.tx())][: r.randrange(2)]
            w = max(1, min(MAXV - 1, tot))
            s.plan(
                j,
                r.choice(s.tips[-3:]),
                dict(
                    n=2,
                    out=O,
                    vbal=tot - w,
                    exp=0,
                    tp=(s.newid() if tot < w else 0, 0),
                    w=w,
                    cap=min(w, 2),
                    lm=40,
                    post=(C(None),) * 2,
                    pt=None,
                    **{'in': [('s', n) for n, y in S]},
                ),
                r.randrange(2),
                0,
            )
        elif x < 0.75 and s.plans:
            h = r.randrange(max(0, len(s.plans) - 4), len(s.plans))
            a = (h, fid, l, r.choice((1, 1, 2)), r.randrange(2), 0, 0)
            for pc in r.sample(range(4), 2):
                s.release(*a, pc)
        elif x < 0.83:
            o = [h for h in range(len(s.plans)) if F.P[F.H[h]]['open']]
            o and s.job(r.choice(o[-4:]), fid, l, 1, 0, r.randrange(4))
        elif x < 0.88:
            a, z, i = s.dest(j)
            n = len(c.lv)
            [s.do('Peek', 'out', j, s.adw(a), z, fid, i, quiet=True) for i in range(max(0, n - 8), n)]
        elif S:
            n, y = r.choice(S)
            k = r.randrange(4)
            if k == 0:
                F.ro(y[0][1]) and s.do('TellC', j, 's', n)
            elif k == 1:
                s.do('Peek', 'in', j, 's', n, r.randrange(1, NI))
            else:
                o = s.do(*(('List',) if k == 2 else ('Peek', 'name')), j, 's', n, r.randrange(5))
                s.names.append((o[0]['nf'], o[1]['nf']))

    def dest(s, j):
        r = s.r
        U = [x for x in s.used if x[0] == j]
        if U and r.random() < 0.55:
            a, z = r.choice(U[-4:])[1:]
            return a, z ^ 2 * (r.random() < 0.25), r.choice((0, 1, 1, 2))
        return (
            (('sym', r.randrange(s.U), r.randrange(J)) if r.random() < 0.65 else ('str',) + s.addr(0.5)),
            r.randrange(4),
            r.choice((0, 0, 0, 1)),
        )

    def step(s):
        r = s.r
        F = s.F
        x = r.random()
        tip = r.choice(s.tips[-3:]) if r.random() < 0.85 else r.choice(s.tips)
        t = s.h[tip]
        j = r.randrange(s.U)
        u = r.randrange(J)
        lo = max(0, t - LIFE + 1)
        l = r.randrange(lo, t + 1) if r.random() < 0.3 else t
        mine = [i for i, y in F.st[tip]['cr'].items() if F.acc(y[0][0]) == j]
        tr = r.choice((0, 0, 0, 1))
        po = lambda: s.tx() if r.random() < 0.35 else (C(None),) * 2
        if 'lie' in OPT and r.random() < 0.3:
            return s.liar()
        if 'nosy' in OPT and x < 0.04 and s.used:  # what can be had of one paid address without its string
            j2, a, z = r.choice(s.used)
            if a[0] == 'sym':
                s.mk[a[1:]]['nk'] and s.do('Pak', *a[1:])
                s.do('Peek', 'lb', *a[1:], 0)
                s.do('Peek', 'lb', *a[1:], 1)
                s.do('Peek', 'dig', *a[1:])
                s.do('File', *a[1:])
        elif x < 0.04:
            s.mk[(j, u)]['sa'] and s.do('Show', j, u)
        elif x < 0.05:
            s.do('File', j, u)
        elif x < 0.07:
            s.mk[(j, u)]['dk'] and s.do('View', j, u)
        elif x < 0.09:
            s.mk[(j, u)]['nk'] and s.do('Pak', j, u)
        elif x < 0.10:
            o = [h for h in range(len(s.plans)) if F.P[F.H[h]]['cm']['nk']]
            o and s.do('PakC', r.choice(o))
        elif x < 0.28:
            # clone, rollback: the same intent again, by symbol or string, one field changed
            if s.plans and r.random() < 0.25:
                j2, I, fr, bd = r.choice(s.plans)
                I = dict(I)
                O = []
                K = s.known()
                for o in I['out']:
                    k = o[0][0] == 'sym' and K[o[0][1] * J + o[0][2]]
                    O.append((('str',) + tuple(k),) + o[1:] if k and None not in k and r.random() < 0.6 else o)
                I['out'] = O
                y = r.randrange(11)
                if y == 0:
                    I['lm'] += 1
                if y == 4 and O:
                    O[0] = (r.choice((O[0][0], ('sym', j, u))),) + O[0][1:4] + (s.tx(),)
                if y == 5 and O:
                    O[0] = (O[0][0], 1 - O[0][1]) + O[0][2:]
                if y == 6 and O:
                    O[0] = O[0][:2] + (r.randrange(NI),) + O[0][3:]
                if y == 7:
                    I['post'] = s.tx()
                if y == 8:
                    I['pt'] = r.randrange(2)
                return s.plan(j if y == 1 else j2, tip, I, 1 - fr if y == 2 else fr, 1 - bd if y == 3 else bd)
            S = [
                (b, o)
                for b in [tip] + [r.choice(s.tips)] * (r.random() < 0.3)
                for o in s.do('Scan', j, b, quiet=True)
                if o[4] or r.random() < 0.2
            ]
            n = r.choice((2, 2, 4))
            k = min(len(S), r.choice((0, 1, 1, 1, 2, 2, n)))
            S = r.sample(S, k)
            tot = sum(o[2] for b, o in S)
            O = [s.dest(j) + (r.choice((0, 2, 3)), s.tx()) for _ in range(r.choice((0, 1, 1, 1, n - 1)))]
            if len(O) > 1 and r.random() < 0.3:
                O[1] = O[0][:2] + O[1][2:]
            w = max(1, min(MAXV - 1, tot - sum(o[3] for o in O))) if tot and r.random() < 0.7 else r.choice((2, 4))
            vb = tot - sum(o[3] for o in O) - w
            s.plan(
                j,
                tip,
                dict(
                    n=n,
                    out=O,
                    vbal=vb,
                    exp=r.choice((0, 0, 9)),
                    tp=(s.newid() if vb < 0 or r.random() < 0.1 else 0, r.randrange(2)),
                    w=w,
                    cap=min(w, r.choice((1, 2, 3))),
                    lm=r.choice((t + 2, 40, 40)),
                    post=po(),
                    pt=r.choice((None, None, 0, 1)),
                    kp=(
                        lambda b: (lambda m: m and r.random() < 0.5 and (b, r.choice(m)) or None)(
                            [i for i, y in F.st[b]['cr'].items() if F.acc(y[0][0]) == j and y[5]]
                        )
                    )(r.choice(s.tips)),
                    **{'in': [(b, o[0]) for b, o in S]},
                ),
                r.randrange(2),
                r.randrange(2),
            )
        # the same release, one field flipped
        elif x < 0.31 and s.last:
            a = list(s.last)
            i = r.choice((4, 5, 6, 6))
            a[i] = 1 - a[i]
            s.release(*a)
        elif x < 0.46:
            s.plans and s.release(
                r.randrange(max(0, len(s.plans) - 4), len(s.plans)),
                tip,
                l,
                r.choice((1, 1, 2)),
                r.randrange(2),
                r.randrange(2),
                tr,
            )
        elif x < 0.52:
            o = [h for h in range(len(s.plans)) if F.P[F.H[h]]['open']]
            o and s.job(r.choice(o[-4:]), tip, l, r.choice((1, 1, 2)), tr)
        elif x < 0.55:
            o = [
                (h, i)
                for h in range(len(s.plans))
                for q, i in enumerate(F.P[F.H[h]]['idx'])
                if F.rm.get(('R', F.H[h], q + 1)) and F.H[h] in F.inL
            ]
            o and s.do('TellP', *r.choice(o))
        elif x < 0.58:
            o = [i for i in mine if F.ro(F.st[tip]['cr'][i][0][1])]
            o and s.do('TellC', j, tip, r.choice(o))
        elif x < 0.60:
            mine and s.do('List', j, tip, r.choice(mine), r.randrange(max(0, t // E - 1), t // E + 2))
        elif x < 0.68:
            k = r.choice(('name', 'name', 'lb', 'pt', 'chk', 'in', 'in', 'ct', 'tag', 'tag', 'ck', 'ck', 'out', 'out'))
            o = None
            if k == 'out':
                a, z, i = s.dest(j)
                n = len(s.W[0].ch[tip].lv)
                for i in range(max(0, n - 8), n):
                    s.do('Peek', k, j, s.adw(a), z, tip, i, quiet=True)
                return
            if k == 'ck':
                if mine and s.forms:
                    i = r.choice(mine)
                    for f in r.sample(s.forms, min(6, len(s.forms))):
                        q = r.randrange(1, f[0]['n'])
                        g = r.choice((f, f, f, r.choice(s.forms)))
                        s.do(
                            'Peek',
                            k,
                            j,
                            tip,
                            i,
                            lambda w: g[w]['a'],
                            q,
                            lambda w: f[w]['pa'][q - 1][1],
                            lambda w: f[w]['pa'][q - 1][4],
                            quiet=True,
                        )
                return
            if k == 'name':
                mine and s.do('Peek', k, j, tip, r.choice(mine), r.randrange(max(0, t // E - 1), t // E + 2))
            elif k == 'lb':
                o = s.do('Peek', k, j, u, r.randrange(2))
            elif k == 'pt':
                o = s.do('Peek', k, j, r.randrange(2))
                s.do('Peek', 'dig', j, u)
                s.do('Peek', 'coin', j, r.randrange(3))
            elif k == 'chk':
                if s.forms:
                    f = r.choice(s.forms)
                    g = r.choice((f, f, r.choice(s.forms)))
                    s.do('Peek', k, j, lambda w: f[w]['a'], lambda w: g[w]['p0'][1])
            elif k == 'in':
                o = mine and s.do('Peek', k, j, tip, r.choice(mine), r.randrange(1, NI))
            else:
                a, z, i = s.dest(j)
                if k == 'ct' and a[0] == 'sym':  # a ciphertext goes to holders of the string
                    if not s.mk[a[1:]]['sa']:
                        return
                    s.do('Show', *a[1:])
                o = s.do('Peek', k, j, s.adw(a), z, i or 1)
                o and s.used.append((j, a, z))
            if o:
                q = list(o[0])[0]
                (s.cts if q == 'ct' else s.tags).append((o[0][q], o[1][q]))
        elif x < 0.71:
            s.twin(tip)
        elif t < 15:
            it = []
            for _ in range(r.choice((0, 1, 1, 1, 2))):
                y = r.random()
                if y < 0.5 and s.rels:
                    c = s.W[0].ch[tip]
                    f = r.choice(
                        [
                            g
                            for g in s.rels
                            if g[0]['l'] <= t < g[0]['l'] + LIFE
                            and txid(g[0]) not in c.ms
                            and stm(c, g[0]) in s.W[0].box.rel
                        ][-6:]
                        or s.rels[-5:]
                    )
                    d = 'copy'
                    if r.random() < 0.1:
                        k = r.choice(('fee', 'l', 'exp'))
                        f = tuple(dict(g, **{k: g[k] + 1}) for g in f)
                        d = 'maul'
                    it.append((f, None, d))
                else:
                    sp = s.vary(r.choice(s.specs[-8:]), tip) if y < 0.78 and s.specs else s.fresh_spec(tip)
                    it.append(s.make(sp, tip, l, min(r.choice((1, 1, 2)), sp['w'])))
            if UNS:
                it = [s.forge(x, tip) if r.random() < 0.5 else x for x in it]
            s.post(tip, it)


def run(seed, steps=120):
    e = Env(seed, U=2 + seed % 2)
    try:
        if seed % 4 < 3:
            e.fund()
        for _ in range(steps):
            e.step()
        e.eq.sat()
        if HALT:
            for b in e.tips[1:]:
                e.halts(b, True)
        return None, e
    except Mis as m:
        if UNS and e.anyhalt():
            e.ct['late halt'] += 1
            return None, e
        return str(m), e
