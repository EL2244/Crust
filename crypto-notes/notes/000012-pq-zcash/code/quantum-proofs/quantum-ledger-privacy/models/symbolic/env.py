# The test of static equivalence and the malicious environment; two worlds in lock step, values are pairs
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
        s.AD = ({}, {})

    def add(s, a, b, why=''):
        s.tests += 1
        if peek(a)[0] == 'C' or peek(b)[0] == 'C':
            if a != b:
                raise Mis('const ' + why + ' ' + show(a) + ' / ' + show(b))
            return
        if peek(a)[0] == 'a' or peek(b)[0] == 'a':
            p, q = peek(a), peek(b)
            if p[0] != q[0]:
                raise Mis('add shape ' + why)
            if s.AD[0].setdefault(p[1], (q[1], q[2] - p[2])) != (q[1], q[2] - p[2]) or s.AD[1].setdefault(
                q[1], (p[1], p[2] - q[2])
            ) != (p[1], p[2] - q[2]):
                raise Mis('add offset ' + why + ' ' + show(a) + ' / ' + show(b))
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
        if x[0] == 'a':
            r = s.syn(w, x[1])
            if r is not None:
                return add(r, x[2])
            r = s.AD[w].get(x[1])
            return r and add(r[0], x[2] + r[1])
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
                    if x[0] == 'a':
                        r = s.syn(w, x[1])
                        if r is not None:
                            s.done[w].add(t)
                            s.tests += 1
                            if add(r, x[2]) != u:
                                raise Mis('unpad w%d ' % w + show(t) + ' / ' + show(u))
                        continue
                    if x[0] == 'h' and x[1] in TR:
                        if y[:2] != x[:2] or len(x) != len(y):
                            raise Mis('tuple w%d ' % w + show(t) + ' / ' + show(u))
                        for p, q in zip(x[2:], y[2:]):
                            s.addw(w, p, q, 'part ' + x[1])
                        s.done[w].add(t)
                        continue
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
                    if x[0] == 'dem':
                        k = s.syn(w, x[1])
                        if k is not None:
                            if y[0] != 'dem' or y[1] != k:
                                raise Mis('dem w%d ' % w + show(t) + ' / ' + show(u))
                            for i in (2, 3, 4):
                                s.addw(w, x[i], y[i], 'plain')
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
    'pk', 'ek', 'dk', 'ak', 'nk', 'rcm', 'nf', 'B', 'nu', 'wr', 'ct', 'pf', 'y', 'cm', 'ent', 'pe', 'a', 'cm0', 'nf0',
    'nf1', 'vk', 'uw', 'sig', 'th', 'ow', 'bl', 's', 'pt', 'tg', 'ce',
}
# fmt: on
OPT = set()


class Lz:  # an ow that Z finishes once a, j are known
    def __init__(s, ns, p, k):
        s.ns, s.p, s.k = ns, p, k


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


class Env:
    def __init__(s, seed, U):
        term.reset()
        C('zero')
        s.r = r = random.Random(seed)
        s.U = U
        po = r.choice((0.15, 0.5, 0.85))
        marks = {}
        for j in range(U):
            for u in range(J):
                bl = r.random() < po
                marks[(j, u)] = dict(bl=bl, nk=bl or r.random() < po, dk=r.random() < po * 0.7)
        s.mk = marks
        s.po = po
        s.W = (real.Real(U, marks), func.Ideal(U, marks))
        s.F = s.W[1]
        s.eq = Eq()
        s.tr = []
        s.tips = [0]
        s.h = {0: 0}
        s.nb = 0
        s.nz = 0
        s.nid = 0
        s.pts = []
        s.plans = []
        s.rels = []
        s.specs = []
        s.forms = []
        s.ss = []
        s.rc = []
        s.ct = collections.Counter()
        s.blk = {}
        s.shown_at = {}
        s.keep = []
        s.zsk, s.zuw, s.zbl, s.znk, s.zdk = [s.z() for _ in range(5)]
        s.zvk = L2(vkof, s.zsk)
        s.zpk = L2(pk, L2(ak, s.zbl, L2(kd, s.zvk, s.zuw)), s.znk)
        s.zek = L2(pubk, s.zdk)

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
            except (KeyError, TypeError) as e:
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
    def strs(s):
        P = [s.zpk]
        K = [s.zek]
        M = [(s.zpk, s.zek)]
        for A in s.W[0].A:
            for u in range(J):
                p = s.eq.pair(0, A.pk[u])
                k = s.eq.pair(0, pubk(A.dk[u]))
                if p:
                    P.append(p)
                if k:
                    K.append(k)
                if p and k:
                    M.append((p, k))
        return P, K, M

    def addr(s):
        P, K, M = s.strs()
        r = s.r
        x = r.random()
        if x < 0.7:
            p, k = r.choice(M[1:] or M) if r.random() < 0.75 else M[0]
        else:
            p, k = (r.choice(P) if r.random() < 0.6 or LED != 'pins' else s.mix(P)), r.choice(
                K + [s.z()] + [(C('any'),) * 2] * 3 + [(C('weak'),) * 2] * 2
            )
        return p, k, r.choice((0, 0, 0, 0, 1, 1, 2)) if x > 0.45 else 0

    def mix(s, P):
        a, b = s.r.choice(P), s.r.choice(P)
        return tuple(adr(parts(a[w])[0], parts(b[w])[1]) for w in (0, 1))

    @staticmethod
    def unow(o):  # test only: (rcm, address) under an owt, or None
        if LED != 'pins':
            x = peek(o)
            return x[2:] if x[:2] == ('h', 'ow') else None
        a, b, c = parts(o)
        x = peek(a)
        if x[:2] != ('h', 'pinow'):
            return None
        m = parts(parts(ow(x[2], adr(C(0), C(0))))[0])
        return x[2], adr(X(b, m[1]), X(c, m[2]))

    @staticmethod
    def val(x, tv):
        if peek(x)[0] == 'a':
            return peek(x)[2]
        t = peek(tv)
        return num(X(x, H('pv', t[2]))) if t[:2] == ('h', 'pincv') else None

    def opn(s, tip, i):
        w = s.r.randrange(2)
        c, b = s.W[w].ch[tip].lv[i]
        try:
            g = lambda t, tag: peek(t)[2:] if peek(t)[:2] == ('h', tag) else [][0]
            if LED == 'pins':
                o, tv, a, j, v = g(c, 'cm')
                rc, p = s.unow(o) or [][0]
                A, n = parts(p)
                v = C(s.val(v, tv))
                (nk,) = g(n, 'pinnk')
            else:
                o, a, j, v = g(c, 'cm')
                rc, p = g(o, 'ow')
                A, n = g(p, 'pk')
                (nk,) = g(n, 'nk')
            bl, k = g(A, 'ak')
            hv, uw = g(k, 'kd')
            (vk,) = g(hv, 'vk')
        except (IndexError, ValueError):
            return None
        d = {q: s.eq.pair(w, t) for q, t in dict(bl=bl, nk=nk, rcm=rc, a=a, vk=vk, uw=uw).items()}
        return None if None in d.values() else dict(d, re=1, j=num(j), v=num(v))

    def ows(s):
        o = []
        for f in s.r.sample(s.forms, min(len(s.forms), 8)):
            w = s.r.randrange(2)
            for q, c in enumerate([f[w].get('cm0')] + f[w]['cm']):
                x = peek(c) if c else ()
                if x[:2] == ('h', 'cm') and LED != 'pins':
                    p = s.eq.pair(w, x[2])
                    if p:
                        o.append((q, p, num(x[5]), f))
                elif x[:2] == ('h', 'cm'):
                    t = peek(x[3])
                    p = t[:2] == ('h', 'pincv') and s.eq.pair(w, oh(x[2], t[2]))
                    if p:
                        o.append((q, p, s.val(x[6], x[3]), f))
                    elif s.r.random() < 0.3:  # a shown ow under a value key of Z's own
                        p = s.eq.pair(w, x[2])
                        if p:
                            s.ct['copied ow'] += 1
                            o.append((q, L2(oh, p, s.z()), s.r.randrange(6), f))
        return o

    ent = staticmethod(
        lambda f, q: ((f[0]['ent'][q - 1][0], f[1]['ent'][q - 1][0]), (f[0]['ent'][q - 1][1], f[1]['ent'][q - 1][1]))
    )

    def enc(s, k, v, rc, tx):
        c = s.z()
        e = L2(enc, k, c, C(v), rc, tx)
        return ((e[0][0], e[1][0]), (e[0][1], e[1][1]))

    def tx(s):
        if s.r.random() < 0.1:
            t = s.r.choice(list(s.eq.K[0]))
            return (t, s.eq.K[0][t])
        return (C(('tx', s.r.randrange(3))),) * 2

    def reenc(s, o, v):  # a proper entry of Z's own for a known ow
        if isinstance(o, Lz):
            return s.enc(s.r.choice((o.k, o.k, (C('any'),) * 2)), v, o.ns, s.tx())
        w = s.r.randrange(2)
        x = s.unow(parts(o[w])[0] if LED == 'pins' else o[w])
        if not x:
            return
        y = peek(x[0])
        rc, p = (y[:2] == ('h', 'rd') and s.eq.pair(w, y[2])) or s.eq.pair(w, x[0]), s.eq.pair(w, x[1])
        if rc and p:
            return s.enc(s.r.choice([k for q, k in s.strs()[2] if q == p] + [(C('any'),) * 2]), v, rc, s.tx())

    def reuse(s, f, q):  # Z holds the seed of an entry
        r = s.r
        w = r.randrange(2)
        e = s.ent(f, q)
        x = peek(e[1][w])
        ns = x[0] == 'dem' and s.eq.pair(w, x[3])
        if ns and num(x[2]) is not None:
            s.ct['reseed'] += 1
            p, k, b = s.addr()
            return Lz(ns, p, r.choice((k, r.choice(s.strs()[1])))), num(x[2]), e, 'ow'

    def out(s):
        r = s.r
        x = r.random()
        O = [o for o in s.ows()]
        if x < 0.3 and O:
            q, p, v, f = r.choice(O)
            e = s.ent(f, q or 1)
            y = r.random()
            if y < 0.2:
                v = r.randrange(6)
            elif y < 0.3:
                e = (s.z(), e[1])
            elif y < 0.4:
                e = s.ent(r.choice(s.forms), 1)
            elif y < 0.6:
                v = r.choice((v, 3))
                e = s.reenc(p, v) or e
            elif y < 0.75:
                return s.reuse(f, q or 1) or (p, v, e, 'ow')
            s.ct['copy try'] += 1
            return p, v, e, 'ow'
        p, k, b = s.addr()
        rc = r.choice(s.rc) if s.rc and r.random() < 0.35 else s.z()
        v = r.choice((0, 2, 3, 3, 5, 6))
        s.rc.append(rc)
        e = s.enc(k, v, rc, s.tx())
        if x > 0.88:
            e = (s.z(), s.z()) if r.random() < 0.6 or not s.forms else s.ent(r.choice(s.forms), 1)
        if k == (C('any'),) * 2:
            s.ct['wild try'] += 1
            return Lz(rc, p, r.choice([y for q, y in s.strs()[2] if q == p] + [k])), v, e, (k, v, rc)
        return Lz(rc, p, k), v, e, (k, v, rc)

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
        pe = s.z()
        ent = [o[2] for o in O]
        lk = None
        Z = [o for o in s.ows() if o[0] == 0 or r.random() < 0.1] if not outs else []
        if Z and r.random() < 0.35:
            q, o0, v, f = r.choice(Z)
            e = s.ent(f, 1)
            y = r.random()
            if y < 0.8:
                ent[0] = e if r.random() < 0.5 else (s.z(), e[1])
            if r.random() < 0.7:
                lk = r.randrange(s.U)
            else:
                pe = L2(X, (f[0]['pe'], f[1]['pe']), C(r.randrange(4)))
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
            ent=ent,
            pe=pe,
            lk=lk,
            good=[o[3] for o in O],
            d='fresh',
        )
        s.specs.append(sp)
        return sp

    def vary(s, sp, tip):
        r = s.r
        sp = dict(sp, ent=list(sp['ent']), ow=list(sp['ow']), vo=list(sp['vo']), lk=None)
        n = sp['n']
        d = []
        sp['ins'] = [
            dict(re=0, s=r.choice((x['s'], x['s'], s.z(), r.choice(s.ss or [x['s']])))) if not x['re'] else x
            for x in sp['ins']
        ]
        if r.random() < 0.55:
            x = r.randrange(7)
            q = r.randrange(1, n)
            d.append(x)
            if x == 0:
                sp['ent'][q - 1] = (s.z(), s.z())
            elif x == 1:
                g = sp.get('good', [0] * n)[q - 1]
                e = s.reenc(sp['ow'][q], sp['vo'][q - 1])
                if e and r.random() < 0.7:
                    sp['ent'][q - 1] = e
                elif isinstance(g, tuple):
                    sp['ent'][q - 1] = s.enc(r.choice((g[0], r.choice(s.strs()[1]))), g[1], g[2], s.tx())
                elif s.rc:
                    sp['ent'][q - 1] = s.enc(r.choice(s.strs()[1]), sp['vo'][q - 1], r.choice(s.rc), s.tx())
            elif x == 2:
                o = s.out()
                sp['vbal'] += sp['vo'][q - 1] - o[1]
                sp['ow'][q], sp['vo'][q - 1], sp['ent'][q - 1] = o[:3]
            elif x == 3:
                sp['exp'] = 30
            elif x == 4:
                sp['pe'] = L2(X, sp['pe'], C(r.randrange(1, 4)))
            elif x == 5:
                k = r.randrange(1, n)
                for a, o in (('ent', 1), ('vo', 1), ('ow', 0)):
                    sp[a][q - o], sp[a][k - o] = sp[a][k - o], sp[a][q - o]
            else:
                sp['th'] = s.z()
                sp['tp'] = (s.newid() if sp['tp'][0] else 0, 0)
                sp['lk'] = r.randrange(s.U)
                sp['pe'] = s.z()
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
            o = [ow(rd(x.ns[w], a, q, x.k[w]), x.p[w]) if isinstance(x, Lz) else x[w] for q, x in enumerate(sp['ow'])]
            f = dict(
                br=sp['br'],
                n=n,
                vbal=sp['vbal'],
                exp=sp['exp'],
                tp=sp['tp'],
                cm=[cm(o[q], a, q, sp['vo'][q - 1]) for q in range(1, n)],
                ent=[(x[0][w], x[1][w]) for x in sp['ent']],
                pe=sp['pe'][w],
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
            # the 2^-56 guess of a pad, on a new a
            if sp.get('lk') is not None and 'noluck' not in OPT:
                s.W[w].lucky(sp['lk'], a, X(f['pe'], C(sp['w'])))
        sp['lk'] = None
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
        sh0 = s.F.payable()
        # no soundness: a block at which the game halts is withdrawn
        if UNS and s.W[0].Post(b, tip, f(0), g(0)):
            s.tips.append(b)
            s.shown_at[b] = sh0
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
        s.shown_at[b] = sh0
        if HALT and not UNS:
            s.halts(b)
        return b

    def plan(s, j, tip, I, fr, bd):
        r = s.r
        n = I['n']
        perm = (r.sample(range(n), n), r.sample(range(n - 1), n - 1))
        marks = dict(plan=r.random() < s.po, rcm=[r.random() < s.po for _ in range(n)])
        g = lambda w: dict(
            I, out=[(a if a[0] == 'sym' else ('str', a[1][w], a[2][w], a[3]), v, t[w]) for a, v, t in I['out']]
        )
        g.d = dict(
            I,
            out=[
                (a if a[0] == 'sym' else ('str', show(a[1][0], 2)[:40], show(a[2][0], 3)[:40], a[3]), v)
                for a, v, t in I['out']
            ],
        )
        h = len(s.plans)
        if s.do('Plan', h, j, tip, g, fr, bd, perm, marks):
            s.plans.append((j, I, fr, bd, [s.W[0].ch[tip].lv[i][0] for i in I['in']]))
            return h

    def release(s, h, tip, l, fee, fr=0, bd=0):
        o = s.do('Release', h, tip, l, fee, fr, bd)
        if o:
            f = (o[0]['f'], o[1]['f'])
            s.rels.append(f)
            s.forms.append(f)
            s.pts.append((f, o[0]['pt'], o[1]['pt']))
            return f

    def job(s, h, tip, l, fee):
        o = s.do('Job', h, tip, l, fee)
        if not o:
            return
        f = (o[0]['f'], o[1]['f'])
        w = (o[0]['w'], o[1]['w'])
        P = lambda d, k: (d[0][k], d[1][k])
        s.forms.append(f)
        n = f[0]['n']
        ins = [{k: ((a[k], b[k]) if k in TK else a[k]) for k in a} for a, b in zip(w[0]['in'], w[1]['in'])]
        s.ss += [x['s'] for x in ins if not x['re']]
        s.rc += [x[k] for x in ins if x['re'] for k in ('rcm', 'rcm', 'nk')]
        sp = dict(
            {k: f[0][k] for k in ('br', 'n', 'vbal', 'exp', 'tp')},
            **{k: w[0][k] for k in ('w', 'cap', 'lm', 'vo')},
            **{k: P(w, k) for k in ('vk', 'uw', 'th')},
            sk=None,
            ow=list(zip(w[0]['ow'], w[1]['ow'])),
            ins=ins,
            ent=[s.ent(f, q) for q in range(1, n)],
            pe=P(f, 'pe'),
            d='job',
        )
        s.specs += [sp, sp]
        return sp

    def tell(s, *a):
        o = s.do(*a)
        if o:
            s.rc.append((o[0]['rcm'], o[1]['rcm']))
        return o

    def pay(s, p, k, v):
        rc = s.z()
        s.rc.append(rc)
        return Lz(rc, p, k), v, s.enc(k, v, rc, s.tx()), (k, v, rc)

    def fund(s):
        for j in range(s.U):
            s.do('Show', j, s.r.choice((1, 2)))
        M = s.strs()[2][1:]
        s.post(
            0,
            [
                s.make(
                    s.fresh_spec(0, [s.pay(*s.r.choice(M), s.r.choice((3, 5, 6))) for _ in range(3)], 4, False), 0, 0, 1
                )
                for _ in range(2)
            ],
        )

    def twin(s, tip):  # a fork with the same leaves and names, other memos; or shifted by idle blocks
        r = s.r
        path = []
        while tip and len(path) < r.choice((1, 2, 3, 5)):
            tip, it = s.blk[tip]
            path.append(it)
        sh = r.random() < 0.25
        if sh:
            tip = s.post(tip, [])
        for it in path[::-1]:
            new = []
            for x in it:
                sp = (
                    x[3]
                    if len(x) > 3
                    else next(
                        (
                            q
                            for q in s.specs
                            if q['d'] == 'job' and q['pe'][0] == x[0][0]['pe'] and not any(i['re'] for i in q['ins'])
                        ),
                        None,
                    )
                )
                if sp and len(x) < 4:
                    sp = dict(sp, vk=s.zvk, uw=s.zuw, sk=s.zsk)
                if sp and sp['sk'] and r.random() < 0.7:
                    sp = dict(
                        sp,
                        ent=[
                            r.choice((e, (s.z(), s.z()), s.reenc(sp['ow'][q + 1], sp['vo'][q]) or e))
                            for q, e in enumerate(sp['ent'])
                        ],
                        d='twin',
                        br=branch(s.h[tip]),
                    )
                    if r.random() < 0.2:
                        sp['pe'] = s.z()
                    x = s.make(sp, tip, x[0][0]['l'] + sh, x[0][0]['fee'])
                new.append(x)
            tip = s.post(tip, new) or s.post(tip, [])

    # the terms of the proof, in Real: value -> symbol; two symbols on one value is a meet
    def terms(s):
        R, F = s.W
        T = {}
        ent = {}
        cl = {}
        cns = set()
        plant = set()

        def put(v, y):
            if T.setdefault(v, y) != y:
                raise Mis('HALT meet %s %s' % (y[0], T[v][0]))

        for h, P in R.P.items():
            if h >= len(s.plans):
                continue
            k = F.H[h]
            op = F.P[k]['open']
            f = P['f']
            A = R.A[P['j']]
            for q, o in enumerate([dict(ow=P['o0'])] + P['O']):
                cl[o['ow']] = not (op or F.rm.get(('R', k, q)))
                if op and not F.rm.get(('R', k, q)):
                    plant.add(o['ow'])
                if q and F.P[k]['O'][q - 1] and F.P[k]['O'][q - 1][0][0] == 'A':
                    ent[f['ent'][q - 1]] = F.P[k]['O'][q - 1][0]
                    if not s.mk[F.P[k]['O'][q - 1][0][1:]]['dk']:
                        cns.add(o['ns'])
                if cl[o['ow']]:
                    for v in ([o['v']] if q else range(P['I']['w'])):
                        put(cm(o['ow'], f['a'], q, v), ('cm', o['ow'], f['a'], q, v))
            if not op:
                put(f['a'], ('B', k))
                for i, o in enumerate(P['ins']):
                    if not o:
                        for g in range(6):
                            put(name(ydm(real.G(A.hk, 's', P['th'], P['m'], C(i), C(0)), g)), ('dm', k, i, g))
        for b in s.tips[1:]:
            c = R.ch[b]
            for j in range(s.U):
                for i, o in R.scan(j, c).items():
                    if o['t'] == c.t - 1:
                        for g in range(6):
                            put(name(R.y(j, o, g)), ('y', (j, o['c']) if UNS else F.st[b]['cr'][i][0], g, o['c']))
                for f in c.forms:  # trials
                    o = ow(R.r0(j, f['ent']), R.A[j].pk[0])
                    w = num(X(f['pe'], R.pad(j, f['a'])))
                    if w is not None and cl.get(o, True):
                        put(cm(o, f['a'], 0, w - f['fee']), ('cm', o, f['a'], 0, w - f['fee']))
                    for q in range(1, f['n']):
                        for u in range(J):
                            d = trial(R.A[j].dk[u], f['ent'][q - 1], f['a'], q)
                            if d and num(d[0]) is not None:
                                o = ow(d[1], R.A[j].pk[u])
                                if (
                                    cl.get(o) is False
                                    and o in plant
                                    and d[3] not in cns
                                    and 'plainF' not in func.VAR
                                    and (FORM == 'seed' or f['ent'][q - 1] not in ent)
                                ):
                                    raise Mis('HALT tie ow')
                                if cl.get(o, FORM == 'seed' and d[3] in cns and 'trial' not in UNS):
                                    put(cm(o, f['a'], q, num(d[0])), ('cm', o, f['a'], q, num(d[0])))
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
            Q = (
                None
                if P or 'plainF' in func.VAR
                else next((x for x, o in M.values() if o and x['f']['a'] == f['a']), None)
            )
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
            for d, nn in enumerate((f['nf0'], f['nf1'])):
                for i, v in enumerate(nn):
                    o = P['ins'][i] if op else None
                    if v in T and not (o and T[v][0] == 'y' and T[v][3] == o['c']) and 'name' not in UNS:
                        raise Mis('HALT stray name ' + T[v][0])
                    if o and v != name(R.y(P['j'], o, e + d)) and 'dev' not in UNS:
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
            if any(('A', j, u) not in F.shown and s.eq.pair(0, R.A[j].pk[u]) for u in range(J)):
                raise Mis('HALT blind pk')
        if any(
            op and s.eq.pair(0, P['f']['a']) and not any(F.H[h] in F.inL for h, Q in R.P.items() if Q['m'] == m)
            for m, (P, op) in M.items()
        ):
            raise Mis('HALT blind a')
        i0 = len(par.lv)
        for f in c.forms:
            for j in range(s.U):
                for q in range(1, f['n']):
                    o = R.scan(j, c).get(i0 + q - 1)
                    if o and ('A', j, o['u']) not in s.shown_at[b] and ent.get(f['ent'][q - 1]) != ('A', j, o['u']):
                        raise Mis('HALT blind')
            i0 += f['n']

    def anyhalt(s):
        try:
            for b in s.tips[1:]:
                s.halts(b, True)
        except Mis as m:
            return str(m)

    def forge(s, x, tip):  # any known word in any place; anchor and names made to fit
        r = s.r
        t = s.h[tip]
        F = [dict(g, cm=list(g['cm']), ent=list(g['ent']), nf0=list(g['nf0']), nf1=list(g['nf1'])) for g in x[0]]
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
                j = r.randrange(s.U)
                S = list(s.W[0].scan(j, c).values())
                p = S and s.eq.pair(0, name(s.W[0].y(j, r.choice(S), t // E + r.randrange(2))))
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
                'a', 'cm', 'cm0', 'nf0', 'nf1', 'pe', 'ent', 'fee', 'l', 'ow', 'tp', 'names', 'names', 'port', 'port',
            ))
            # fmt: on
            d.append(k)
            # Z is HANDED the cm of a trial on a copied entry (an impossible guess)
            if 'guess' in OPT and r.random() < 0.2 and s.rels:
                g = r.choice(s.rels)
                q = r.randrange(1, g[0]['n'])
                j = r.randrange(1, n)
                e = s.ent(g, q)
                R = s.W[0]
                for A in R.A:
                    for u in range(J):
                        y = trial(A.dk[u], (e[0][0], e[1][0]), F[0]['a'], j)
                        if (
                            y
                            and s.eq.syn(0, y[3]) is None
                            and not s.mk[(R.A.index(A), u)]['dk']
                            and (F[0]['a'], j) != (g[0]['a'], q)
                            and any(
                                o.get('ns') == y[3] and o['b'] == 0 and o['pk'] == A.pk[u] and o['e'] == pubk(A.dk[u])
                                for P in R.P.values()
                                for o in P['O']
                            )
                        ):
                            s.ct['guess'] += 1
                            st('ent', j - 1, ((e[0][0], e[1][0]), (e[0][1], e[1][1])))
                            st('cm', j - 1, (cm(ow(y[1], A.pk[u]), F[0]['a'], j, num(y[0])), fresh('g')))
                break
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
            elif k == 'ent':
                e = s.ent(r.choice(s.forms or [x[0]]), 1)
                st(k, r.randrange(n - 1), ((e[0][0], e[1][0]), (e[0][1], e[1][1])))
            elif k == 'ow':  # change on another known ow under this a, with its DEM part
                O = [o for o in s.ows() if o[0] == 0]
                if O:
                    q, o, v, g = r.choice(O)
                    v = r.choice((v, 2, 3, 4))
                    e = s.ent(g, 1)
                    st('cm0', None, tuple(cm(o[w], F[w]['a'], 0, v) for w in (0, 1)))
                    st('ent', 0, ((e[0][0], e[1][0]), (e[0][1], e[1][1])))
            elif k == 'port':  # a commitment on shown ports, under this a, value shifted, with the entry
                if s.pts and LED == 'pins':
                    g, *pt = r.choice(s.pts)
                    q = r.randrange(g[0]['n'])
                    j = r.randrange(1, n) if q else 0
                    sh = r.choice((0, 0, 1, -1, 2))
                    e = s.ent(g, q or 1)
                    s.ct['port forge'] += 1
                    c = tuple(
                        cmp_(pt[w][q][:2] + (add(peek(pt[w][q][2])[1], peek(pt[w][q][2])[2] + sh),), F[w]['a'], j)
                        for w in (0, 1)
                    )
                    st('cm' if j else 'cm0', j - 1 if j else None, c)
                    st('ent', j - 1 if j else 0, ((e[0][0], e[1][0]), (e[0][1], e[1][1])))
            elif k in ('a', 'cm0', 'pe'):
                st(k, None, word(k))
            elif F[0][k]:
                st(k, r.randrange(len(F[0][k])), word(k))
        return tuple(F), x[1] or (1, 1), 'forg' + str(d) + x[2][:8]

    def lend(s, j, tip, i, v, fr):  # an open plan that sweeps leaf i into change, and its Job
        t = s.h[tip]
        h = s.plan(j, tip, dict(n=2, out=[], vbal=0, exp=0, tp=(0, 0), w=v, cap=1, lm=40, **{'in': [i]}), fr, 0)
        return h is not None and s.F.P[s.F.H[h]]['open'] and s.job(h, tip, t, 1)

    def idle(s, tip, e):  # empty blocks until the tip, as an anchor, has index e
        while tip is not None and ix(s.h[tip]) < e:
            tip = s.post(tip, [])
        return tip

    def aim(s, tip):  # scripts aimed at one clause of the rule for stray chains
        r = s.r
        j = r.randrange(s.U)
        S = [o for o in s.do('Scan', j, tip, quiet=True) if o[4] and o[2]]
        if not S:
            return
        i, _, v = r.choice(S)[:3]
        a = s.lend(j, tip, i, v, 0)
        if not a:
            return
        if 'respend' in OPT:  # two lent plans spend one note, in different epochs
            b = s.lend(j, tip, i, v, 1)
            t = s.h[tip]
            tip = b and s.post(tip, [s.make(a, tip, t, 1)])
            tip = tip and s.idle(tip, t // E + 1)
            if tip and branch(s.h[tip]) == b['br']:
                s.ct['aimed'] += 1
                s.post(tip, [s.make(b, tip, s.h[tip], 1)])
        else:  # a lent plan is mined on a fork that gets its input only in a later epoch
            c = s.W[0].ch[tip].lv[i][0]
            b = tip
            while b and c not in [y for x in s.blk[b][1] for y in x[0][0]['cm']]:
                b = s.blk[b][0]
            x = b and next(x for x in s.blk[b][1] if c in x[0][0]['cm'])
            if not x or len(x) < 4 or not x[3] or not x[3]['sk'] or any(y['re'] for y in x[3]['ins']):
                return
            tip = s.blk[b][0]
            t = s.h[tip]
            if branch(t) != a['br']:
                return
            tip = s.post(tip, [s.make(a, tip, t, 1)])
            tip = tip and s.idle(tip, t // E + 1)
            if tip:
                s.ct['aimed'] += 1
                s.post(tip, [s.make(dict(x[3], br=branch(s.h[tip])), tip, s.h[tip], x[0][0]['fee'])])

    def step(s):
        if OPT & {'respend', 'nonleaf'} and s.r.random() < 0.05 and s.h[s.tips[-1]] < 11:
            return s.aim(s.tips[-1])
        r = s.r
        F = s.F
        x = r.random()
        tip = r.choice(s.tips[-3:]) if r.random() < 0.85 else r.choice(s.tips)
        t = s.h[tip]
        j = r.randrange(s.U)
        u = r.randrange(J)
        lo = max(0, t - LIFE + 1)
        l = r.randrange(lo, t + 1) if r.random() < 0.3 else t
        if x < 0.07:
            s.do('Show', j, u or 1)
        elif x < 0.10:
            s.mk[(j, u)]['dk'] and s.do('View', j, u)
        elif x < 0.13:
            s.mk[(j, u)]['nk'] and s.do('Pak', j, u)
        elif x < 0.30:
            # clone, restore: the same intent again, by symbol or string, other fr, build, account, tip
            if s.plans and r.random() < 0.25:
                j2, I, fr, bd, cs = r.choice(s.plans)
                lv = [c for c, b in s.W[0].ch[tip].lv]
                if any(c not in lv for c in cs):
                    return
                I = dict(I, **{'in': [lv.index(c) for c in cs]})
                O = []
                for a, v, tx in I['out']:
                    if a[0] == 'sym' and r.random() < 0.6:
                        A = s.W[0].A[a[1]]
                        p, k = s.eq.pair(0, A.pk[a[2]]), s.eq.pair(0, pubk(A.dk[a[2]]))
                        if p and k:
                            a = ('str', p, k, 0)
                    O.append((a, v, tx))
                I['out'] = O
                y = r.randrange(8)
                if y == 0:
                    I['lm'] = I['lm'] + 1
                if y == 4 and O:
                    I['out'] = [(r.choice((O[0][0], ('sym', j, u))), O[0][1], s.tx())] + O[1:]
                if y == 5 and cs:
                    S = s.do('Scan', j2, tip, quiet=True)
                    v = [o[2] for o in S if o[0] == I['in'][0]]
                    S = [o[0] for o in S if [o[2]] == v]
                    if S:
                        I['in'] = [r.choice(S)] + I['in'][1:]
                return s.plan(j if y == 1 else j2, tip, I, 1 - fr if y == 2 else fr, 1 - bd if y == 3 else bd)
            S = s.do('Scan', j, tip, quiet=True)
            S = [o for o in S if o[4] or r.random() < 0.1]
            n = r.choice((2, 2, 4))
            k = min(len(S), r.choice((0, 1, 1, 1, 2, 2, n)))
            S = r.sample(S, k)
            tot = sum(o[2] for o in S)
            O = []
            for _ in range(r.choice((0, 1, 1, n - 1))):
                a = ('sym', r.randrange(s.U), r.choice((0, 1, 1, 2, 2))) if r.random() < 0.55 else ('str',) + s.addr()
                O.append((a, r.choice((0, 2, 3)), s.tx()))
            w = max(1, min(MAXV - 1, tot - sum(o[1] for o in O))) if tot and r.random() < 0.7 else r.choice((2, 4))
            vb = tot - sum(o[1] for o in O) - w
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
                    lm=r.choice((t + 2, 40)),
                    **{'in': [o[0] for o in S]},
                ),
                r.randrange(2),
                r.randrange(2),
            )
        elif x < 0.48:
            s.plans and s.release(
                r.randrange(max(0, len(s.plans) - 5), len(s.plans)),
                tip,
                l,
                r.choice((1, 1, 2)),
                r.randrange(2),
                r.randrange(2),
            )
        elif x < 0.54:
            o = [h for h in range(len(s.plans)) if F.P[F.H[h]]['open']]
            o and s.job(r.choice(o[-4:]), tip, l, r.choice((1, 1, 2)))
        elif x < 0.58:
            o = [
                (h, i)
                for h in range(len(s.plans))
                for q, i in enumerate(F.P[F.H[h]]['idx'])
                if F.rm.get(('R', F.H[h], q + 1)) and F.H[h] in F.inL
            ]
            o and s.tell('TellP', *r.choice(o))
        elif x < 0.62:
            o = [i for i, (n, _, _) in F.st[tip]['cr'].items() if n[0][1] == j and F.ro(n[1])]
            o and s.tell('TellC', j, tip, r.choice(o))
        elif x < 0.67:
            o = [i for i, (n, _, _) in F.st[tip]['cr'].items() if n[0][1] == j]
            o and s.do('List', j, tip, r.choice(o), r.randrange(max(0, t // E - 1), t // E + 2))
        elif x < 0.70:
            s.twin(tip)
        elif t < 15:
            it = []
            for _ in range(r.choice((0, 1, 1, 1, 2))):
                y = r.random()
                if y < 0.45 and s.rels:
                    f = r.choice(
                        [
                            g
                            for g in s.rels
                            if g[0]['l'] <= t < g[0]['l'] + LIFE and txid(g[0]) not in s.W[0].ch[tip].ms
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
                    sp = s.vary(r.choice(s.specs[-8:]), tip) if y < 0.75 and s.specs else s.fresh_spec(tip)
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
