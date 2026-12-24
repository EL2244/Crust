"""Logged design as a plug-in of the P-IND engine.
Logged(plant, **dials).  A mask y xor pad is the engine's strippable F('mask', y, pad)
(extension.py shows a reused pad); a body under ke is enc under pub(ke); mk is one-way in both halves; the KEM is the engine's ideal 'e'."""

import itertools
from collections import Counter
import extension
from extension import choose, mask, unmask
from sym import *
import game
from game import ep, ins, outs, cells

Z = C(0)


# a derived coin; A may put any term it knows
def dv(coin, label, term, srt='F'):
    if coin.adv and label in coin.over and label not in coin.log:
        return coin(label, srt)
    coin.log.setdefault(label, term)
    return term


# a uniform order, drawn exactly up to symmetric pads
def spread(coin, sigs, label):
    c = Counter(sigs)
    l = sorted(c)
    return l[choose(coin, [c[k] for k in l], label)]


D0 = dict(
    W=False,
    E=3,
    Ed=6,
    lag=2,
    life=3,
    G=2,
    pad=None,
    cap='lit',
    capn=3,
    LQ=2,
    LA=4,
    keys=2,
    mg=None,
    shows=True,
    kmax=99,
    nmax=99,
    deep=0,
    strict_tp=True,
    delay=1,
    off=1,
    fresh=False,
    keep=True,
    badtext=None,
    resend=False,
    flat=False,
    J=3,
    tipdeep=None,
    cls=(2, 4, 8),
    P=False,
    lastonly=False,
    skip=False,
)


class Logged:
    F0 = 2
    branch = True

    def no(s, why):
        s.why = why

    def __init__(s, plant=None, **d):
        s.x = plant
        s.__dict__.update(D0)
        s.__dict__.update(d)
        s.pad = s.pad or ('k' if s.W else 'least')
        s.two = s.mg == 'node'
        s.why = ''
        s.absent = ('ask',) + ('merge',) * (not s.mg)
        assert s.lag + s.life <= s.Ed
        # plain wallet: full padding; Release tests only the type and the cap
        if s.P:
            s.pad, s.cap, s.LA = 'full', 'w', 999
        # flat design: one proof, classes 2, 4, 8
        if s.flat:
            s.G, s.fresh = 8, d.get('fresh', True)
        s.inband = s.W or None
        s.ALL = (
            ['O', 'N']
            + ['C', 'Y'] * (not s.P)
            + ['C'] * (s.P and not s.flat)
            + ['T'] * (s.P and s.kmax < 99)
            + ['B']
            + ['X'] * bool(s.badtext)
            + ['Jn'] * s.flat
            + ['Fit'] * (s.P and s.cls[-1] < 4)
            + ['Q'] * s.resend
            + ['E'] * (s.E != s.Ed or s.off - s.deep != s.lag - 1)
            + ['V'] * s.fresh
            + ['K'] * (s.W and not s.flat)
        )
        if s.pad == 'full':
            s.ALL.remove('N')
        s.PLANTS = PLANTS + PLANTS_W * s.W
        s.AGE = [('wait', 1)] * s.deep
        H = lambda i: ('h', i)
        d = s.deep or s.tipdeep or 0
        a = (0, (('sl', H(0), 4), ('sl', H(1), 2)), -12, 2, s.deep, 30, 0)
        b = (1, (('sl', H(2), 4),), -7, 2, s.E - d + s.deep, 31, 1)
        # fmt: off
        s.START = [
            ('addr', 0, 0), ('addr', 0, 0), ('addr', 1, 1), ('wait', d), ('pay', a, a), ('block', (0,)), ('tick',),
            ('pay', b, b), ('block', (1,)), ('wait', d),
        ]
        # fmt: on
        s.LABELS = ['rcm', 'ow', 's', 'theta', 'alpha', 'iv', 'ke', 'key'] + [
            'ec',
            'ct',
            'ek',
            'part',
            'pv',
            'part0',
        ] * s.W
        s.PATHS = [
            (1, 8, 0, 0, 1, 0),
            (3, 0, 0, 4, 1, 0, 1, 0),
            (1, 5, 0, 0, 1),
            (3, 0, 0, 4, 2),
            (3, 0, 0, 5),
            (2, 0),
        ] + [(1, 5, 0, 0, 2), (1, 5, 0, 0, 2, 1)] * s.W
        s.OPATH = [(2,), (3,)] + [(5, 1), (5, 2)] * s.W

    VMAX = 15
    WAITS = (2,)
    HINT = {
        **dict.fromkeys('B V T Y Y-lmax Y-live Y-fee Y-coin Y-type N-none seal_order'.split(), 'quiet'),
        'E': 'link',
        'nf_const': 'link',
        'dummy_no_epoch': 'link',
        'dummy_redraw': 'link',
        'theta_reuse': 'three',
        'in_order': 'three',
        'dm_raw': 'steal',
        'unbound_memo': 'steal',
        **dict.fromkeys('mk_no_nk mk_no_c retake_ok take_any_addr scan_no_cm'.split(), 'sender'),
        **dict.fromkeys('mk_no_c nf_const theta_reuse unbound_memo retake_ok E'.split(), 'twin'),
    }

    def rs(s, w):
        h = s.height(w.L)
        return [h, h - 1, h - s.life + 1, h - s.life]

    def adv(s, w):
        n, o, k = len(w.pool), len(w.opens), len(w.picked)
        M = []
        if 'U' not in w.level:
            return M
        if 'N' in w.level:
            M += [
                [('x', 'mint', ('h', 0), 4, z), ('wait', 1), ('give', 0, ('o', o))] + s.AGE
                for z in [None] + [len(w.owncoins) - 1] * bool(w.owncoins) + [('k', k - 1)] * bool(k)
            ]
        if n > 2:
            M += [[('x', 'blank', n - 1), ('block', (n,))], [('block', ((n - 1,),))]]
        if n > 3:
            M += [[('x', 'mix', n - 1, n - 2, j), ('block', (n,))] for j in (1, 2, 5)] + [
                [('block', (('/', (n - 1, n - 2), n - 2),))]
            ] * s.two
        if s.W and 'N' in w.level:
            M += [
                [
                    ('x', 'str', ('h', 0), ('h', 1), j),
                    ('own', (), ('k', k), 4, ()),
                    ('block', (n,)),
                    ('give', 0, ('o', o)),
                ]
                for j in (1, 2)
            ] + [[('own', (), ('h', 0), 1, (('pv', ('c', 4)),)), ('block', (n,)), ('give', 0, ('o', o))]]
        return M

    def radv(s, w, R):
        M = s.adv(w)
        n = len(w.pool)
        a = lambda: R.choice([('h', R.randrange(len(w.addrs))), ('a', 0)])
        if M:
            M += [
                [('x', 'mix', R.randrange(n), R.randrange(n), R.randint(1, 5))],
                [('x', 'str', a(), a(), R.randrange(4))],
                [('own', (), a(), 3, (('n3', ('h', 0)),))],
            ]
        return R.choice(M) if M else None

    # ---- public arithmetic
    # anchor l = state after l blocks of the design; its height = game height + off
    def anc(s, r):
        return r + 1 + s.off - s.deep

    def e(s, l):
        return max(l - s.lag, 0) // s.Ed

    def p(s, l):
        return int((l + s.life - 1) // s.Ed > s.e(l))

    def win(s, r):
        l = s.anc(r)
        return set(range(s.e(l), s.e(l) + s.p(l) + 1))

    def floor(s, p):
        return 1 + p * (not s.flat)

    def size(s, i, o, k):
        n = max(
            2,
            {'least': max(i, o + 1), 'k': max(i, o + 1, k + 1), 'full': max(i + o, k + 1) if s.W else i + o + 1}[s.pad],
        )
        return (
            ([c for c in s.cls if c >= n] + [c for c in s.cls[-1:] if c >= max(i, o + 1)] + [100])[0] if s.flat else n
        )

    def lmax(s, r):
        return s.anc(r) // s.LQ * s.LQ + s.LA

    def capof(s, w):
        return {'w': w, 'lit': s.capn, 'min': min(w, s.capn)}[s.cap]

    # ---- keyless algorithms
    def setup(s, coin):
        return {'h': 0, 'cm': {}, 'nf': {}, 'ids': {}, 'young': {}, 'pool': 0, 'M': coin('pp')}

    def height(s, L):
        return L['h']

    def psi(s, a, g):
        return F('psi', a, C(g))

    # nx (the bundle, roots of l: one chain, so l names them) and txid
    def ids(s, b):
        n, R, vb, info, a, O, l, fee, Nf = un(b, 't', 9)
        O = [[un(x, 't', 3) for x in un(o, 's')] for o in un(O, 't')]
        if s.x == 'unbound_memo':
            O = [[x[:2] + (Z,) for x in o] for o in O]
            b = T(n, R, vb, info, a, T(*[S(T(*x) for x in o) for o in O]), l, fee, Nf)
        m = F(
            'tx',
            n,
            R,
            vb,
            info,
            a,
            T(*[S(T(x[0], Z if g == 0 and x[0] == Z else x[1], x[2]) for x in o) for g, o in enumerate(O)]),
        )
        return F('nx', b), Z if s.x == 'approval_unbound' else m

    def form(s, b):  # well-formed lengths and ranges
        n, R, vb, info, a, O, l, fee, Nf = un(b, 't', 9)
        n, R, vb, l, fee = map(val, (n, R, vb, l, fee))
        if not all(type(y) is int for y in (n, R, vb, l, fee)) or not 2 <= n <= s.nmax:
            raise Bad()
        Cn = -(-n // s.G)
        p = s.p(l)
        un(a, 't', Cn)
        size = lambda g: min(s.G, n - g * s.G)
        O = [[un(x, 't', 3) for x in un(o, 's', size(g))] for g, o in enumerate(un(O, 't', Cn))]
        Nf = [
            [(un(x, 't', 2)[0], un(un(x, 't')[1], 't', p + 1)) for x in un(o, 's', size(g))]
            for g, o in enumerate(un(Nf, 't', Cn))
        ]
        if any(len({x[0] for x in o}) < len(o) for o in O + Nf) or Z not in [x[0] for x in O[0]]:
            raise Bad()
        if (
            not (min(Cn, 2) <= R <= Cn or s.x == 'no_input_no_approval' or s.flat and R == 0)
            or not s.floor(p) <= fee <= game.VMAX
            or abs(vb) > game.VMAX
            or s.e(l) > s.kmax
        ):
            raise Bad()
        if info == Z and (vb < 0 or s.strict_tp and vb):
            raise Bad()
        return n, R, vb, info, a, O, l, fee, Nf

    def opens(s, b, st, heads):  # heads open d_1 and tie
        n, R, vb, info, a, O, l, fee, Nf = s.form(b)
        nx, m = s.ids(b)
        gs, As = un(st, 't', 2)
        a = un(a, 't')
        un(As, 't', R)
        if len(heads) != len(a) or gs != F('d', T(*[F('chi', nx, h) for h in heads])):
            raise Bad()
        for g, h in enumerate(heads):
            key, ys, B, B1, cw, cr = un(h, 't', 6)
            if F('nm', B) != a[g] or F('nm', B1) != a[g - 1]:
                raise Bad()
            if sorted(
                (un(y, 't')[0], tuple(F('nm', z) for z in un(un(y, 't')[1], 't'))) for y in un(ys, 's')
            ) != sorted(Nf[g]):
                raise Bad()
        return nx, m

    def check(s, rel):  # full items: Check, one rk, Tie
        _, b, st, gb, ab = un(rel, 't', 5)
        gb = [un(un(x, 'p')[0], 't', 8) for x in un(gb, 't')]
        ab = [un(un(x, 'p')[0], 't', 6) for x in un(ab, 't')]
        nx, m = s.opens(b, st, [x[4] for x in gb])
        gs, As = un(st, 't')
        As = un(As, 't', len(ab))
        for g, x in enumerate(gb):
            if x[:4] != (C('g'), C(g), nx, gs):
                raise Bad()
            if g < len(ab) and (ab[g][:4] != (C('a'), C(g), m, As[g]) or ab[g][5] != x[5]):
                raise Bad()
        return b, st, [x[4] for x in gb]

    # unmasked steps: all they read, or one function of it
    def leak(s, bodies):
        return S(bodies) if s.shows else F('om', S(bodies))

    def lab(s, t):
        k = un(t, 't')
        return F('lab', S(map(s.lab, un(k[1], 's'))), k[2]) if k[0] == C('nd') else k[1]

    def live(s, t):
        k = un(t, 't')
        return [y for x in un(k[1], 's') for y in s.live(x)] if k[0] == C('nd') else [k[1]] * (k[0] == C('grp'))

    # merged object: (bundle, stubs, heads)s, tops = (log, body)
    def obj(s, x):
        _, bs, tops = un(x, 't', 3)
        bs = [un(y, 't', 3) for y in un(bs, 's')]
        tops = [un(y, 't', 2) for y in un(tops, 's')]
        if not s.two:
            raise Bad()
        for b, st, hd in bs:
            s.opens(b, st, un(hd, 't'))
        for lg, pf in tops:
            if un(un(pf, 'p')[0], 't', 3)[:2] != (C('top'), s.lab(lg)) or not s.live(lg):
                raise Bad()
        if sorted(y for lg, _ in tops for y in s.live(lg)) != sorted(F('gl', b, st) for b, st, _ in bs):
            raise Bad()
        return bs, tops

    def kind(s, x):
        k = un(x, 't')
        return val(k[0]) if k else None

    def items(s, x):  # the (bundle, stubs) that a string covers
        k = s.kind(x)
        if k == 'rel':
            return [s.check(x)[:2]]
        if k == 'obj':
            return [y[:2] for y in s.obj(x)[0]]
        if k != 'seal':
            raise Bad()
        _, it, lg, pf = un(x, 't', 4)
        if un(un(pf, 'p')[0], 't', 4)[:3] != (C('seal'), it, lg):
            raise Bad()
        return [un(y, 't', 2) for y in un(it, 's')]

    def seal(s, ups):
        it, lg, rd = [], [], []
        for u in ups:
            it += [T(*y) for y in s.items(u)]
            if s.kind(u) == 'rel':
                rd += un(un(u, 't')[3], 't') + un(un(u, 't')[4], 't')
            elif s.kind(u) == 'obj':
                bs, tops = s.obj(u)
                lg += [y[0] for y in tops]
                rd += [y[1] for y in tops] + [y[2] for y in bs]
            else:
                raise Bad()  # seals never merge
        extra = [F('first', it[0])] if s.x == 'seal_order' else []
        return T(C('seal'), S(it), S(lg + extra), prove(T(C('seal'), S(it), S(lg + extra), s.leak(rd)), True, 0))

    # one node over all tops (arity unbounded; the sort is public)
    def node(s, ups):
        bs, ch, rd = [], [], []
        for u in ups:
            if s.kind(u) == 'rel':
                b, st, hd = s.check(u)
                bs.append(T(b, st, T(*hd)))
                ch.append(T(C('grp'), F('gl', b, st)))
                rd += un(un(u, 't')[3], 't') + un(un(u, 't')[4], 't')
            else:
                x, tops = s.obj(u)
                bs += [T(*y) for y in x]
                ch += [y[0] for y in tops]
                rd += [y[1] for y in tops]
        lg = T(C('nd'), S(ch), F('om', S(rd)))
        return T(C('obj'), S(bs), S([T(lg, prove(T(C('top'), s.lab(lg), s.leak(rd)), True, 0))]))

    def merge(s, L, ups, coin=None):
        try:
            return (s.node if s.two else s.seal)(ups) if ups else None
        except Bad:
            return None

    def unmerge(s, L, x, y, coin):  # cut the bundles of y out of x; labels stay
        try:
            bs, tops = s.obj(x)
            gone = {F('gl', *z) for z in s.items(y)}

            def cut(t):
                k = un(t, 't')
                if not set(s.live(t)) - gone:
                    return T(C('cut'), s.lab(t))
                return T(k[0], S(map(cut, un(k[1], 's'))), k[2]) if k[0] == C('nd') else t

            return T(
                C('obj'),
                S(T(*z) for z in bs if F('gl', *z[:2]) not in gone),
                S(T(cut(lg), pf) for lg, pf in tops if set(s.live(lg)) - gone),
            )
        except Bad:
            return None

    # carriers test validity and rivals at their tip
    def build(s, L, kind, ups, coin):
        if kind == 'merge' and not s.mg or s.valid(L, T(*ups)) is None:
            return None
        if kind == 'merge':
            return s.merge(L, ups)
        done = [u for u in ups if s.kind(u) in ('seal', 'mint')]
        rest = [u for u in ups if u not in done]
        return T(*([s.seal(rest)] if rest else []), *([T(C('set'), S(done))] if done else []))

    def parts(s, blk):
        return [y for x in un(blk, 't') for y in (un(un(x, 't', 2)[1], 's') if s.kind(x) == 'set' else [x])]

    def valid(s, L, blk):
        h = L['h'] + 1
        x = (h + s.off) // s.Ed
        cm, nf, ids, young, pool = dict(L['cm']), dict(L['nf']), dict(L['ids']), dict(L['young']), L['pool']
        for c, y in young.pop(h, ()):
            cm.setdefault(c, y)
        try:
            for it in s.parts(blk):
                if s.kind(it) == 'mint' and not s.flat:
                    _, ow, iv, v = un(it, 't', 4)
                    j = C(len(young.get(h + s.delay, ())))
                    ps = F('mint', C(h))
                    if val(v) not in range(game.VMAX + 1):
                        return None
                    young[h + s.delay] = young.get(h + s.delay, ()) + (
                        (F('cm', ow, ps, j, v), (h + s.delay, ps, None, j, None, 0)),
                    )
                    pool += val(v)
                    continue
                for b, st in s.items(it):
                    n, R, vb, info, a, O, l, fee, Nf = s.form(b)
                    e = s.e(l)
                    if not l <= h + s.off < l + s.life:
                        return None
                    for _, y in (z for o in Nf for z in o):
                        if any(e + d in nf.get(t, ()) for d, t in enumerate(y)):
                            return None
                        nf[y[x - e]] = nf.get(y[x - e], ()) + (x,)
                    for g, o in enumerate(O):
                        for j, c, part in o:
                            cm.setdefault(c, (h, s.psi(a, g), g, j, part, fee))
                    if info != Z:
                        if info in ids:
                            return None
                        ids[info] = h
                    pool -= vb + fee
        except Bad:
            return None
        return None if pool < 0 else {'h': h, 'cm': cm, 'nf': nf, 'ids': ids, 'young': young, 'pool': pool, 'M': L['M']}

    def has(s, blk, up):
        return un(up, 't')[1] in [y[0] for it in s.parts(blk) if s.kind(it) != 'mint' for y in s.items(it)]

    def serve(s, L, req, coin):
        return None

    def ask(s, w, L, n, rng, coin):
        return None  # no sync service

    def hear(s, w, L, st, ans, coin):
        return T(C('-'), Z), None

    # empty unless resend is on: held live releases, sorted
    def wake(s, w, L, coin):
        m = {
            x
            for x, l, I, info in w.get('sent', ())
            if L['h'] + 1 + s.off < l + s.life
            and info not in L['ids']
            and not any(F('nm', s.y(y, t)) in L['nf'] for y in I for t in range((L['h'] + s.off) // s.Ed + 2))
        }
        return [('U', S(m), None)] * bool(m)

    def cQ(s, w, m):
        if m[0] != 'wake':
            return True
        h = s.height(w.L)
        out = []
        for d in (0, 1):
            z = {
                (u,) + y[:2]: any((u, j) in w.pairs[d] for j, x in enumerate(w.vers[d][u]) if x == y[:2])
                for u, q in w.plan[d].items()
                if q[0] == m[1 + d]
                for k, y in enumerate(w.hist(d, u))
                if s.ok(w, d, q, w.hist(d, u, k))
                and h + 1 + s.off < s.anc(y[0]) + s.life
                and w.ref(q[5]) not in w.L['ids']
                and not any(w.K[d][x][3] for x in ins(q))
            }
            if not all(z.values()):
                return False
            out.append(set(z))
        return out[0] == out[1]

    # ---- wallet
    def new(s, coin):
        vr, vk = coin('vr'), F('vk', coin('ask'))
        return {'vr': vr, 'vk': vk, 'kd': F('kd', vk, F('hv', vr)), 'addr': {}}

    def keysof(s, w, lb):
        if s.x == 'addr_static':
            lb = Z
        be, nk = F('be', w['vr'], lb), F('nk', w['vr'], lb)
        return be, nk, F('pk', F('ak', be, w['kd']), F('hn', nk))

    def dk(s, w, i):
        return F('dk', w['vr'], C(i))

    def addr(s, w, coin):
        # addresses 1..J, by a counter; own KEM key each
        if s.flat:
            u = len(w['addr']) + 1
            a = T(s.keysof(w, C(u))[2], F('pub', s.dk(w, u)), Z, Z) if s.W else T(s.keysof(w, C(u))[2], Z)
            if u > s.J:
                return s.no('no address left')
            w['addr'][a] = (C(u), u)
            return a
        lb = coin('lb')
        pk = s.keysof(w, lb)[2]
        if not s.W:
            a = T(pk, lb)
            w['addr'][a] = (lb, 0)
            return a
        i = choose(coin, s.keys, 'key') if w['addr'] else 0  # the first index is 0 by symmetry of the keys
        a = T(pk, F('pub', s.dk(w, i)), lb, F('sa', w['vr'], lb))
        w['addr'][a] = (lb, i)
        return a

    def y(s, n, f):
        c = Z if s.x == 'mk_no_c' else n['cm']
        mk_ = F(
            'mk',
            F('k1', n['pk'] if s.x == 'mk_no_nk' else n['nk'], c),
            F('k2', Z if s.x == 'mk_no_rcm' else n['rcm'], c),
        )
        return mk_ if f is None else F('y', mk_, c, C(0 if s.x == 'nf_const' else f))

    def yd(s, sd, f, e):
        return sd if s.x == 'dm_raw' and f == e else F('dm', sd, C(0 if s.x in ('dummy_no_epoch', 'nf_const') else f))

    # k1 is the KEM's shared secret (kappa' in the design). Addresses share KEM keys, so the digest binds it to one
    # address
    def kap(s, k1, ct, a):
        pk, ek, lb, sa = un(a, 't', 4)
        ga = F('ga', sa, ct, F('he', ek), pk, lb)
        return F('ka', Z if s.x == 'kappa_no_k1' else k1, ga)

    def lpad(s, k1, ek, ps, J):
        return Z if s.x == 'lb_clear' else F('lp', k1, F('he', ek), ps, J)

    def chg(s, w, iv, wv, sr):
        return F('ch0', F('ok', w['vr']), F('eta', iv, C(wv), sr))

    def pay(s, ws, L, plan, vb, f, r, info, memo, coin, k=None):
        w, x, adv, G = ws[0], s.x, coin.adv, s.G
        I = [y for y in plan if isinstance(y, dict)]
        O = [(j,) + tuple(y) for j, y in enumerate(plan) if not isinstance(y, dict)]
        wv = sum(n['v'] for n in I) - sum(o[2] for o in O) - vb
        n = s.size(len(I), len(O), k or 0)
        Cn = -(-n // G)
        if adv and 'n3' in coin.over:
            n, Cn = 3, -(-3 // G)
        cap, lmax = (wv, 99) if adv else (s.capof(wv), s.lmax(r))
        # one account; distinct
        if any(y['kd'] != w['kd'] for y in I) or len({y['cm'] for y in I}) < len(I):
            return s.no('inputs of another account')
        if any(not 0 <= y <= game.VMAX for y in [o[2] for o in O] + [wv]) or abs(vb) > game.VMAX or n > s.nmax:
            return s.no('range')
        if info == Z and (vb < 0 or s.strict_tp and vb):
            return s.no('v != 0, empty info')
        if not cap <= wv or not adv and not s.flat and s.floor(1) > cap:
            return s.no('rest + f under the cap or floor')
        try:
            for o in O:
                a = un(o[1], 't', 4 if s.W else 2)
                if sort(a[0]) not in 'Fc' or s.W and (sort(a[1]) != 'key' or any(sort(z) not in 'Fc' for z in a[2:])):
                    return None
        except (Bad, TypeError):
            return None
        # skip: the pick rule as a refusal
        if s.skip and any(y['cm'] in w.get('busy', ()) for y in I):
            return s.no('note in a held release')
        if not adv and any(o[3] == s.badtext for o in O):
            return s.no('text not showable')
        vk, kd = w['vk'], w['kd']
        if not I:
            vk = F('vk', coin('task'))
            kd = F('kd', vk, coin('thv'))
        R = 0 if x == 'no_input_no_approval' and not I or s.flat else min(Cn, 2)
        # orders: inputs over n places, outputs over places 1..n-1.  Inside a group an input's place is a fresh public name.
        gi = (
            spread(coin, [tuple(j // G for j in q[: len(I)]) for q in itertools.permutations(range(n))], 'in')
            if Cn > 1 and x != 'in_order'
            else [j // G for j in range(len(I))]
        )
        In = [[y for y, g_ in zip(I, gi) if g_ == g] for g in range(Cn)]
        In = [
            [
                (C(j) if x == 'in_order' else coin('ip'), y)
                for j, y in enumerate(l + [None] * (min(G, n - g * G) - len(l)))
            ]
            for g, l in enumerate(In)
        ]
        exact = G == 2 or x == 'out_order'
        po = (
            spread(coin, [q[: len(O)] for q in itertools.permutations(range(1, n))], 'out')
            if (Cn > 1 or exact) and x != 'out_order'
            else range(1, n)
        )
        at = dict(zip(po, O))
        pos = {J: C(J % G) if exact or J == 0 else coin('op') for J in range(n)}
        Jn = lambda J: T(C(J // G), pos[J])
        val_ = lambda J: wv if J == 0 else at[J][2] if J in at else 0
        iv = Z if s.flat else coin('iv')
        be, nk, cpk = s.keysof(w, T(iv))
        kem = {}
        sr = Z
        # entries Enc(ek; v, rcm, text), bound to no place
        if s.W and s.flat:
            for J in sorted(range(1, n), key=lambda J: J not in at):
                a = at[J][1] if J in at else T(coin('fpk'), F('pub', coin('fdk')), Z, Z)
                rc = coin('rcm')
                pt = T(dv(coin, 'pv', C(val_(J))), rc, C(at[J][3] if J in at else 0))
                ec = F('og', w['vr']) if x == 'coin_no_iv' else coin('ec')
                kem[J] = (
                    a,
                    rc,
                    (
                        Z
                        if x == 'filler_no_ct' and J not in at
                        else dv(coin, 'part', enc(un(a, 't')[1], pt, F('kr', ec, un(a, 't')[1], pt), 1))
                    ),
                )
            sr = S(y[2] for y in kem.values())  # eta: hashes all entries (a simplification)
        elif s.W:
            for J in sorted(range(1, n), key=lambda J: J not in at):
                a = at[J][1] if J in at else T(coin('fpk'), F('pub', coin('fdk')), coin('flb'), coin('fsa'))
                c = dv(coin, 'ec', F('ec', F('og', w['vr']), a, *(() if x == 'coin_no_iv' else (iv, Jn(J)))))
                k1 = F('kk', c)
                ct = dv(coin, 'ct', enc(dv(coin, 'ek', un(a, 't')[1], 'key'), k1, F('kr', c), 1))
                kem[J] = (a, k1, Z if x == 'filler_no_ct' and J not in at else ct)
            sr = S(
                T(
                    Jn(J),
                    mask(
                        T(C(J in at), C(val_(J)), F('fp', kem[J][0]), C(at[J][3] if J in at else 0)),
                        F('sr', w['vr'], *(() if x == 'sr_no_iv' else (iv, Jn(J)))),
                    ),
                )
                for J in kem
            )
        crcm = s.chg(w, iv, wv, sr) if s.W else coin('crcm')
        ow0 = F('ow', crcm, cpk)
        th = [F('th', w['vr'], C(g)) if x == 'theta_reuse' else coin('theta') for g in range(Cn)]
        B = []
        sg = 0
        for g in range(Cn):
            sg += (
                sum(y['v'] for _, y in In[g] if y)
                - sum(val_(J) for J in range(g * G, min(n, g * G + G)))
                - vb * (g == 0)
            )
            Ds = F(
                'Ds',
                ow0 if g == 0 else Z,
                C(val_(g * G) if exact or g == 0 else 0),
                C(cap * (g == 0)),
                C(lmax),
                info,
                S(T(Z if y is None else q, y['cm'] if y else Z) for q, y in In[g]),
            )
            B.append(F('B', th[g], C(sg), F('D', Ds, kd), C(n), C(g)))
        a_ = T(*[F('nm', b) for b in B])
        out, op, cell = {}, {}, {}
        for J in sorted(range(1, n), key=lambda J: J not in at):
            ps = s.psi(a_, J // G)
            v = C(val_(J))
            part = Z
            more = ()
            if s.W and s.flat:
                a, rcm, part = kem[J]
                pk = un(a, 't')[0]
                more = (T(C(at[J][3] if J in at else 0), Z, Z),)
            elif s.W:
                a, k1, ct = kem[J]
                ka = s.kap(k1, ct, a)
                pk, ek, lb, _ = un(a, 't')
                tx = C(at[J][3] if J in at else 0)
                part = dv(
                    coin,
                    'part',
                    T(mask(T(dv(coin, 'pv', v), tx), F('pd', ka, ps, Jn(J))), ct, mask(lb, s.lpad(k1, ek, ps, Jn(J)))),
                )
                # text, kappa, the KEM's coin
                rcm = dv(coin, 'rcm', F('ch', ka, ps, part, Jn(J)))
                more = (T(tx, ka, TAB[k1][2][0]),)
            else:
                pk, rcm = un(at[J][1], 't')[0] if J in at else coin('fpk'), coin('rcm')
            if x == 'rcm_public':
                rcm = F('ch', ps, Jn(J))
            ow = Z if x == 'filler_zero' and J not in at else dv(coin, 'ow', F('ow', rcm, pk))
            out[J] = (pos[J], F('cm', ow, ps, pos[J], v), part)
            if J in at:
                op[at[J][0]] = T(pk, v, rcm, ps, pos[J], *more)
                cell[at[J][0]] = out[J][1]
        ps0 = s.psi(a_, 0)
        part0 = dv(coin, 'part0', T(sr, mask(C(wv), F('pw', F('ok', w['vr']), ps0, iv)), iv)) if s.W else memo
        vks = [vk if g == 0 else F('vk', coin('task')) if g < R else Z for g in range(Cn)]
        rk = (
            [
                F('mask', y, F('P', F('al', w['vr'], C(g)) if x == 'alpha_reuse' else coin('alpha')))
                for g, y in enumerate(vks)
            ]
            if not s.flat
            else [Z]
        )
        st = dict(
            n=n,
            R=R,
            vb=vb,
            info=info,
            a=a_,
            B=B,
            In=In,
            out=out,
            ow0=ow0,
            part0=part0,
            w=wv,
            cap=cap,
            lmax=lmax,
            rk=rk,
            op=op,
            cell=cell,
            th=th,
            rest=(iv, crcm, ps0),
            sd={(g, q): coin('s') for g, l in enumerate(In) for q, y in l if y is None},
            ak=[coin('akey') for _ in range(R)],
            vr=w['vr'],
            vk=vk,
        )
        st['held'] = {}
        z = s.redo(ws, L, st, r, f, coin)
        return z + (st,) if z else (None, None, None, st) if s.keep else None

    def redo(s, ws, L, st, r, f, coin):
        x, G, n = s.x, s.G, st['n']
        l = s.anc(r)
        e, p = s.e(l), s.p(l)
        h = L['h'] + 1 + s.off
        be = lambda y: (y['born'] + s.off) // s.Ed
        nm = lambda y: F('nm', y)
        for bad, why in (
            (s.tipdeep and not coin.adv and r != L['h'] - s.tipdeep, 'r is not the default'),
            (not 1 <= l <= h < l + s.life, 'dead anchor'),
            (l > st['lmax'], 'past lmax'),
            (f < s.floor(p), 'f under the floor'),
            (f > st['cap'], 'f over the cap'),
            (e > s.kmax, 'no type'),
        ):
            if bad and (why in ('no type', 'f over the cap') or coin.adv or not s.P):
                return s.no(why)
        # tip test, coin
        if not coin.adv and not s.P and st['info'] in L['ids']:
            return s.no('coin spent')
        Y = []
        for g, li in enumerate(st['In']):
            Y.append([])
            for q, y in li:
                if y:
                    # a leaf born before the anchor
                    if y['cm'] not in L['cm'] or y['born'] + s.off >= l or not y['ok']:
                        return s.no('no leaf')
                    # not filed before, tip test
                    if any(
                        t in L['nf'].get(nm(s.y(y, t)), ())
                        for t in range(be(y), e if coin.adv or s.P else h // s.Ed + 1)
                    ):
                        return s.no('filed')
                    Y[g].append((q, [s.y(y, e + d) for d in range(p + 1)]))
                else:
                    sd = coin('redraw') if x == 'dummy_redraw' else st['sd'][(g, q)]
                    while (
                        not coin.adv
                        and not s.P
                        and any(e + d in L['nf'].get(nm(s.yd(sd, e + d, e)), ()) for d in range(p + 1))
                    ):
                        sd = F('try', sd)
                    Y[g].append((q, [s.yd(sd, e + d, e) for d in range(p + 1)]))
        # a held release is re-sent
        if (r, f) in st['held'] and not s.fresh:
            return st['held'][(r, f)]
        iv, crcm, ps0 = st['rest']
        c0 = F('cm', st['ow0'], ps0, Z, C(st['w'] - f))
        out = {**st['out'], 0: (Z, c0, st['part0'])}
        b = T(
            C(n),
            C(st['R']),
            C(st['vb']),
            st['info'],
            st['a'],
            T(*[S(T(*out[J]) for J in range(g * G, min(n, g * G + G))) for g in range(len(Y))]),
            C(l),
            C(f),
            T(*[S(T(q, T(*map(nm, ys))) for q, ys in o) for o in Y]),
        )
        nx, m = s.ids(b)
        hd, col = [], []
        for g, o in enumerate(Y):
            cw = Z
            if not s.two:  # the witness, sealed under ke
                ke, nu = (
                    (F('ke', st['vr']), F('nu', st['vr']))
                    if x == 'ke_reuse'
                    else (F('ke', nx) if x == 'ke_public' else coin('ke'), coin('nu'))
                )
                wit = T(
                    st['th'][g],
                    C(st['w'] * (g == 0)),
                    S(T(q, C(y['v'] if y else -1), C(be(y) if y else e), y['nk'] if y else Z) for q, y in st['In'][g]),
                )
                cw = T(nu, F('tg', ke, nu), enc(F('pub', ke), wit, nu, 2))
                if s.flat:
                    cw = T(
                        nu,
                        mask(T(st['vk'], m), F('st', ke)),
                        S(
                            T(q, mask(ke, F('wr', s.y(y, None), y['be'], nu, q)) if y else coin('wr'))
                            for q, y in st['In'][g]
                        ),
                    )
            col.append(coin('col'))
            hd.append(
                T(
                    coin('key'),
                    S(T(q, T(*ys)) for q, ys in o),
                    st['B'][g],
                    st['B'][g - 1],
                    cw,
                    F('cr', st['rk'][g], col[g]),
                )
            )
        gs = F('d', T(*[F('chi', nx, y) for y in hd]))
        As = [F('ad', k_, m, C(g), st['rk'][g]) for g, k_ in enumerate(st['ak'])]
        ty = lambda g: C(min([be(y) for _, y in st['In'][g] if y] + [e]) if x == 'type_by_age' else 0)
        gb = [prove(T(C('g'), C(g), nx, gs, y, st['rk'][g], col[g], ty(g)), True, 0) for g, y in enumerate(hd)]
        ab = [prove(T(C('a'), C(g), m, y, st['ak'][g], st['rk'][g]), True, 0) for g, y in enumerate(As)]
        # None: the fresh change address, named by iv
        rest = (None, T(iv, C(st['w'] - f), crcm, ps0, Z))
        if s.lastonly:
            st['held'].clear()  # only the last release is kept
        if s.skip:
            ws[0].setdefault('busy', set()).update(y['cm'] for li in st['In'] for _, y in li if y)
        z = st['held'][(r, f)] = (
            T(C('rel'), b, T(gs, T(*As)), T(*gb), T(*ab)),
            {**st['op'], 'rest': rest},
            {**st['cell'], 'rest': rest},
        )
        if s.resend:
            ws[0].setdefault('sent', []).append((z[0], l, [y for li in st['In'] for _, y in li if y], st['info']))
        return z

    # the leaf that a string names: an opening, or (W) a place
    def cmof(s, w, a, o):
        if s.W and TAB[o][0] != 't':
            return o
        k = un(o, 't')
        if len(k) not in (5, 6):
            raise Bad()
        return F('cm', F('ow', k[2], k[0] if a else s.keysof(w, T(k[0]))[2]), k[3], k[4], k[1])

    def take(s, w, a, L, o):
        x = s.x
        try:
            cm = s.cmof(w, a, o)
            if cm not in L['cm'] or x != 'retake_ok' and any(s.cmof(w, b, y) == cm for b, y in w.get('took', ())):
                return None
            born, ps, g, j, part, fee = L['cm'][cm]
            ok = True
            if not s.W:
                pk, v, rcm = un(o, 't')[:3]
                if a and x == 'take_any_addr':
                    a = ([b for b in w['addr'] if un(b, 't')[0] == pk] + [a])[0]
                if a and pk != un(a, 't')[0]:
                    return None
                lb = w['addr'][a][0] if a else T(pk)
            elif part is None:
                return None  # mints pay handles only
            elif a is None:
                sr, mw, iv = un(part, 't', 3)
                wv = val(unmask(mw, F('pw', F('ok', w['vr']), ps, iv)))
                lb = T(iv)
                rcm = s.chg(w, iv, wv, sr)
                v = C(wv - fee)
            elif s.flat:
                got = [
                    (b, y[0], dec(s.dk(w, y[1]), part))
                    for b, y in w['addr'].items()
                    if dec(s.dk(w, y[1]), part) is not None
                ]
                if not got or got[0][0] != a and x != 'take_any_addr':
                    return None
                lb = got[0][1]
                v, rcm, _ = un(got[0][2], 't', 3)
                rcm = F('ch', ps, T(C(g), j)) if x == 'rcm_public' else rcm
            else:
                mv, ct, ml = un(part, 't', 3)
                J = T(C(g), j)
                got = None
                for b, (lb, i) in w['addr'].items():  # all keys; zeros, lb gives i
                    for i_ in {y[1] for y in w['addr'].values()} if x == 'scan_no_i' else (i,):
                        k1 = dec(s.dk(w, i_), ct)
                        b_ = T(un(b, 't')[0], F('pub', s.dk(w, i_)), *un(b, 't')[2:])
                        if k1 is not None and ml == mask(lb, s.lpad(k1, un(b_, 't')[1], ps, J)):
                            got = b, lb, s.kap(k1, ct, b_)
                if not got or got[0] != a and x != 'take_any_addr':
                    return None
                _, lb, ka = got
                v = un(unmask(mv, F('pd', ka, ps, J)), 't', 2)[0]
                rcm = F('ch', ps, J) if x == 'rcm_public' else F('ch', ka, ps, part, J)
            be, nk, pk = s.keysof(w, lb)
            ok = cm == F('cm', F('ow', rcm, pk), ps, j, v)
            if val(v) not in range(game.VMAX + 1) or not ok and x != 'scan_no_cm':
                return None
        except Bad:
            return None
        return {'kd': w['kd'], 'pk': pk, 'nk': nk, 'be': be, 'rcm': rcm, 'cm': cm, 'v': val(v), 'born': born, 'ok': ok}

    # ---- A's own moves
    # a block that lists a mint to ow = H(rcm, pk of 'to'), or to a seen term
    def x_mint(s, w, coin, to, v, src=None):
        rcm = w.owncoins[src].get('rcm', Z) if isinstance(src, int) else coin('rcm')
        pk = un(w.ref(to), 't')[0]
        h = s.height(w.L) + 1
        ow = w.ref(src) if isinstance(src, tuple) else F('ow', rcm, pk)
        w.opens.append(T(pk, C(v), rcm, F('mint', C(h)), Z))
        w.owncoins.append({'rcm': rcm})
        w.block(coin, T(T(C('mint'), ow, Z, C(v))))

    # field k of string j put into string i (k = 5: approvals only)
    def x_mix(s, w, coin, i, j, k):
        try:
            a, b = list(un(w.pool[i], 't', 5)), un(w.pool[j], 't', 5)
        except (Bad, TypeError):
            return w.pool.append(Z)
        if k == 5:
            try:
                a[2], a[4] = T(un(a[2], 't')[0], un(b[2], 't')[1]), b[4]
            except (Bad, IndexError):
                pass
        else:
            a[k] = b[k]
        w.pool.append(T(*a))

    # an address string with field k from another
    def x_str(s, w, coin, i, j, k):
        a = list(un(w.ref(i), 't'))
        a[k % len(a)] = un(w.ref(j), 't')[k % len(a)]
        w.picked.append(T(*a))

    def x_blank(s, w, coin, i):  # every memo part of string i replaced
        try:
            a = list(un(w.pool[i], 't', 5))
            b = list(un(a[1], 't', 9))
            b[5] = T(*[S(T(*un(y, 't')[:2], C(7)) for y in un(o, 's')) for o in un(b[5], 't')])
            a[1] = T(*b)
            w.pool.append(T(*a))
        except (Bad, TypeError):
            w.pool.append(Z)

    XFREE = ('str',)

    # ---- further clauses: functions of the books and of L
    def N(s, w, q):
        return s.size(len(ins(q)), len(outs(q)), cells(q) if w.inband else 0)

    def ok(s, w, d, q, hist, skip=''):
        K = w.K[d]
        wv = sum(K[h][1] for h in ins(q)) - sum(o[2] for o in outs(q)) - q[2]
        cap = s.capof(wv)
        info = w.ref(q[5])
        t = {'own': all(K[h][0] == q[0] for h in ins(q)), 'cap': s.floor(1) * (not s.flat) <= cap <= wv}
        for r, f, tip in hist[-1:] + hist[: not s.keep]:
            l = s.anc(r)
            for k, y in (
                ('lmax', l <= s.lmax(hist[0][0])),
                ('live', tip + 1 + s.off < l + s.life and l >= 1),
                ('fee', s.floor(s.p(l)) <= f <= cap),
                ('type', s.e(l) <= s.kmax),
                ('coin', w.L['ids'].get(info, tip + 1) > tip),
                ('deep', all(K[h][2] + s.off < l for h in ins(q)) and (not s.tipdeep or r == tip - s.tipdeep)),
            ):
                t[k] = t.get(k, True) and y
        return all(y for k, y in t.items() if k not in skip.split())

    def cE(s, w, m):
        W = w.neww(m)

        def comps(d):
            use = {}
            out = Counter()
            for u, (q, z) in W[d].items():
                for h in ins(q):
                    use.setdefault(h, []).append((u, z))
            for left in use.values():
                while left:
                    c = [left.pop()]
                    for x in c:
                        for y in [y for y in left if x[1] & y[1]]:
                            left.remove(y)
                            c.append(y)
                    if len(c) > 1:
                        out[frozenset(x[0] for x in c)] += 1
            return out

        return W is w.windows or comps(0) == comps(1)

    @property
    def CL(s):
        if 'cl' not in s.__dict__:
            s.cl = {
                'N': ('P', lambda w, d, u, q, h, how: s.N(w, q)),
                'N-none': ('P', lambda w, d, u, q, h, how: how != 'none' and s.N(w, q)),
                'B': ('P', lambda w, d, u, q, h, how: how != 'none' and h[-1][0]),
                'V': ('P', lambda w, d, u, q, h, how: how != 'none' and w.pairs[d].get((u, len(h) - 1))),
                'E': ('G', s.cE),
                'K': (
                    'G',
                    lambda w, m: m[0] != 'addr' or [x == m[1] for x in w.owner[0]] == [x == m[2] for x in w.owner[1]],
                ),
            }
            rel = 'lmax live fee type coin deep '
            for k, z in [('O', rel + 'cap'), ('C', rel + 'own'), ('Y', 'own cap')] + [
                ('Y-' + k, 'own cap ' + k) for k in rel.split()
            ]:
                s.cl[k] = ('P', lambda w, d, u, q, h, how, z=z: s.ok(w, d, q, h, z))
            s.cl['Q'] = ('G', s.cQ)
            s.cl['Fit'] = ('P', lambda w, d, u, q, h, how: s.N(w, q) > 99)
            s.cl['T'] = ('P', lambda w, d, u, q, h, how: how == 'none' and s.e(s.anc(h[-1][0])) > s.kmax and d + 1)
            s.cl['X'] = ('P', lambda w, d, u, q, h, how: any(game.text(o) == s.badtext for o in outs(q)))
            cnt = lambda w, d, x: (w.owner[d] + w.qowner[d]).count(x) < s.J
            s.cl['Jn'] = (
                'G',
                lambda w, m: (
                    cnt(w, 0, m[1]) and cnt(w, 1, m[2]) if m[0] == 'addr' else m[0] != 'qaddr' or cnt(w, m[1], m[2])
                ),
            )
        return s.cl


class LoggedWorld(extension.XWorld):
    """Records the epochs and versions shown so far, which the added clauses E (Long window) and V (same version) read."""

    def __init__(s, *a, **k):
        super().__init__(*a, **k)
        s.windows = ({}, {})
        s.pairs = ({}, {})
        s.np = 0

    def ref(s, r):
        return C(r[1]) if isinstance(r, tuple) and r[0] == 'c' else super().ref(r)

    def neww(s, m):
        sh, how = s.parts(m)[1:]
        if not sh or how == 'none':
            return s.windows
        W = tuple(dict(x) for x in s.windows)
        for d in (0, 1):
            for u, q, h in sh[d]:
                W[d][u] = (q, W[d].get(u, (0, set()))[1] | s.P.win(h[-1][0]))
        return W

    def one(s, m):
        s.pw = None
        if s.allowed(m):
            sh, how = s.parts(m)[1:]
            s.pw = sh and how != 'none' and (s.neww(m), [[(u, len(h) - 1) for u, q, h in l] for l in sh])
        return super().one(m)

    def shown(s, u, e, *fs):
        super().shown(u, e, *fs)
        if s.pw:
            s.windows = s.pw[0]
            s.np += 1
            for d in (0, 1):
                for x in s.pw[1][d]:
                    s.pairs[d].setdefault(x, s.np)
            s.pw = None


extension.XWorld = LoggedWorld
PLANTS = '''mk_no_nk mk_no_c nf_const theta_reuse alpha_reuse in_order out_order dummy_redraw dummy_no_epoch dm_raw unbound_memo ke_public ke_reuse
no_input_no_approval type_by_age retake_ok take_any_addr addr_static filler_zero rcm_public seal_order'''.split()
PLANTS_W = 'filler_no_ct coin_no_iv lb_clear kappa_no_k1 sr_no_iv scan_no_cm'.split()
# alterations that the searches do not catch; searched in slack.out
SLACK = 'mk_no_rcm approval_unbound scan_no_i'.split()


def cases():
    H, AD = (lambda i: ('h', i)), (lambda i: ('a', i))
    A, B, R, Y = (('in', h) for h in ((0, 1), (0, 2), (0, 0), (1, 1)))
    SL, OP = (lambda a, v, *t: ('sl', a, v) + t), (lambda a, v: ('op', a, v))
    Z1 = SL(H(0), 1)
    OA = OP(AD(0), 1)
    P = lambda r, x, y, w=(0, 0), v=0, f=2, i=0, k=1: (
        'pay',
        (w[0], tuple(x), v, f, r, i, k),
        (w[1], tuple(y), v, f, r, i, k),
    )
    U = lambda d, r, x, u=2, w=0, v=0, f=2, i=0, k=1: ('qpay', d, u, (w, tuple(x), v, f, r, i, k))
    Bd = lambda k, x, y: ('build', k, tuple(x), tuple(y))
    wt = lambda k: ('wait', k)
    L = [
        ('O', 'two owners', {}, [P(4, [A, R], [A, Y])]),
        ('O', 'payer is not the owner', {}, [P(4, [A], [A], (0, 1))]),
        ('N', 'split', {}, [P(4, [A, R, B], [A, R, Z1])]),
        (
            'N-none',
            'place in an opening',
            {},
            [U(0, 4, [A, R, OA]), U(1, 4, [A, SL(H(0), 0), OA], k=1), Bd('none', [(2, 0)], [(2, 0)])],
        ),
        ('C', 'rest under the cap', {}, [P(4, [A], [B])]),
        ('C', 'cap = min(c, w): rest under the floor at p = 1', {'cap': 'min'}, [wt(2), P(6, [B, Z1], [A, Z1], f=1)]),
        ('C', 'cap = w: the same', {'cap': 'w'}, [wt(2), P(6, [B, Z1], [A, Z1], f=1)]),
        ('Y-lmax', 'planned earlier', {}, [U(0, 4, [A]), wt(5), U(1, 9, [A]), ('redo', 2, 9, 2)]),
        ('Y-fee', 'f under the floor, unseen', {}, [U(0, 4, [A], f=0), U(1, 4, [A]), Bd('none', [(2, 0)], [(2, 0)])]),
        ('Y-fee', 'f over the cap, unseen', {}, [U(0, 4, [A], f=4), U(1, 4, [A]), Bd('none', [(2, 0)], [(2, 0)])]),
        ('Y-live', 'dead r, unseen', {}, [U(0, 1, [A]), U(1, 4, [A]), Bd('none', [(2, 0)], [(2, 0)])]),
        (
            'Y-coin',
            'coin spent between',
            {},
            [
                U(0, 4, [A], i=42),
                ('own', (), AD(0), 1, (), 0, 42),
                ('block', (2,)),
                U(1, 4, [A], i=42),
                Bd('none', [(2, 0)], [(2, 0)]),
            ],
        ),
        ('Y-type', 'no type', {'kmax': 0}, [U(0, 4, [A]), wt(2), U(1, 6, [A]), Bd('none', [(2, 0)], [(2, 0)])]),
        ('Y-fee', 'plan not kept', {'keep': False}, [U(0, 4, [A], f=0), U(1, 4, [A]), ('redo', 2, 4, 2)]),
        ('Y-deep', 'anchor = r less the depth: old | young', {'deep': 1}, [P(4, [A], [Y], (0, 1))]),
        (
            'Y-deep',
            'only r = tip less the depth',
            {'tipdeep': 1},
            [U(0, 4, [A]), U(1, 5, [A]), Bd('none', [(2, 0)], [(2, 0)])],
        ),
        ('B', 'anchor kept', {}, [U(0, 3, [A]), U(1, 4, [A]), Bd('block', [(2, 0)], [(2, 0)])]),
        ('B', 'anchor kept, merged', {'mg': 'node'}, [U(0, 3, [A]), U(1, 4, [A]), Bd('merge', [(2, 0)], [(2, 0)])]),
        (
            'V',
            'stub kept',
            {'fresh': True, 'shows': False},
            [P(4, [A], [A]), ('qredo', 1, 2, 4, 2), Bd('block', [(2, 0)], [(2, 1)])],
        ),
        ('E', 'longer epoch', {}, [P(4, [A], [A]), wt(5), P(9, [A], [R])]),
        ('E', 'own E, heights not shifted', {'E': 6, 'off': 0}, [wt(4), P(11, [A], [A]), wt(7), P(18, [A], [R])]),
        ('K', 'shared KEM key', {'W': True}, [('addr', 0, 2)]),
        ('N', 'inputs above k + 1', {'W': True}, [P(4, [A, R, B], [A, R, Z1])]),
        ('N', 'k ignored', {'W': True, 'pad': 'least'}, [P(4, [A, Z1], [Z1, Z1], v=-5, i=60, k=2)]),
        ('X', 'text', {'W': True, 'badtext': 1}, [P(4, [A, Z1], [A, SL(H(0), 1, 1)])]),
        ('Jn', 'flat: addresses run out', {'flat': True}, [('qaddr', 0, 0), ('addr', 0, 0)]),
        (
            'Fit',
            'flat, plain wallet: largest class',
            {'flat': True, 'P': True, 'cls': (2, 3)},
            [P(4, [A, R, B], [Z1, Z1, Z1], v=-5, i=60)],
        ),
        (
            'Q',
            'Wake re-sends held live releases',
            {'resend': True, 'W': True},
            [P(4, [A], [Y], (0, 1)), ('wake', 0, 0)],
        ),
        ('Q', 'the same, unseen Pay', {'resend': True}, [U(0, 4, [A]), ('wake', 0, 0)]),
        ('N', 'flat: class', {'flat': True}, [P(4, [A, R, B], [A, R, Z1])]),
    ]
    L += [
        (c, 'plain wallet: ' + n, {**p, 'P': True}, ms) for c, n, p, ms in L if c in 'OBEKX' or p.get('cap') == 'w'
    ] + [('T', 'plain wallet: ' + n, {**p, 'P': True}, ms) for c, n, p, ms in L if c == 'Y-type']
    out = []
    for c, name, p, ms in L:
        al = Logged(**p).ALL
        out += [
            (
                c + ' out: ' + name,
                {'p': p, 'extra': [c if x == c.split('-')[0] else x for x in al if x != c]},
                ms,
                'won',
            ),
            (c + ' in', {'p': p, 'extra': 'all'}, ms, 'refused'),
        ]
    j = ('J3', 'J2paypay', 'J2askask', 'J2askpay')
    al = {'extra': 'all'}
    return (
        out
        + [
            (
                'Wake under Q',
                {'p': {'resend': True}, **al},
                [P(4, [A], [Y], (0, 1)), ('wake', 0, 1), ('block', (2,)), ('wake', 0, 0)],
                'same',
            ),
            (
                'U, D, N off, bare game, plain wallet: owners',
                {'p': {'P': True}, 'level': ''},
                [P(4, [A, R], [A, Y]), ('block', (2,))],
                'won',
            ),
            (
                'U, D, N off, bare game, plain wallet: floor',
                {'p': {'P': True}, 'level': ''},
                [wt(2), P(6, [B, Z1], [A, Z1], f=1), ('block', (2,))],
                'won',
            ),
            (
                'U, D, N off, bare game, plain wallet: window',
                {'p': {'P': True, 'shows': False}, 'level': ''},
                [
                    P(4, [A], [A]),
                    Bd('block', [(2, 0)], [(2, 0)]),
                    wt(5),
                    P(9, [A], [R]),
                    Bd('block', [(3, 0)], [(3, 0)]),
                ],
                'won',
            ),
            (
                'only the last release kept',
                {'p': {'lastonly': True}, **al},
                [P(4, [A], [A]), ('qredo', 0, 2, 4, 3), ('redo', 2, 4, 2)],
                'won',
            ),
            ('notes in held releases refused', {'p': {'skip': True}, **al}, [U(0, 4, [A]), P(4, [A], [A])], 'won'),
            (
                'own E, heights shifted by the lag',
                {'p': {'E': 6}, **al},
                [wt(4), P(11, [A], [A]), wt(7), P(18, [A], [R])],
                'same',
            ),
            (
                'J2, J3 deleted',
                {'off': j, **al},
                [P(4, [A, R], [A, Z1]), wt(2), ('redo', 2, 6, 3), ('block', (3,))],
                'same',
            ),
            ('unequal n at equal N', {'off': ('Pn',), **al}, [P(4, [A], [A, Z1]), ('block', (2,))], 'same'),
            (
                'held release: seen | new version',
                al,
                [P(4, [A], [A]), ('qredo', 1, 2, 4, 2), Bd('block', [(2, 0)], [(2, 1)]), ('mine', 0)],
                'same',
            ),
            (
                'order in Build',
                al,
                [P(4, [A], [A]), P(4, [R], [R]), Bd('block', [(2, 0), (3, 0)], [(3, 0), (2, 0)]), ('mine', 0)],
                'same',
            ),
            ('no input | spend', al, [P(4, [Z1], [A], v=-4, i=60), ('block', (2,))], 'same'),
            ('old | young', al, [wt(8), P(12, [A], [Y], (0, 1)), ('block', (2,))], 'same'),
        ]
        + [
            ('plain wallet: ' + name, {'p': {**p, 'P': True}, **al}, ms, 'same')
            for c, name, p, ms in L
            if c[0] in 'NCY' and not set(p) & {'deep', 'flat', 'cap', 'pad', 'kmax'}
        ]
    )


Logged.CASES = property(lambda s: cases())
