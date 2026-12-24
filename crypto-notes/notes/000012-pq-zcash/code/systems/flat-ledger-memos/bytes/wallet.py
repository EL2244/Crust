# wallet.py: the light wallet's sender rules on the bytes of funds.py. A true scan is the reader; servers may omit rows.
# Words in FL cut one rule each (controls): nowin onein selfinh pinh loanpath nofinal reuse0 lastl farlast nopair0
# notrig; grid puts reads on a public grid.
import random, collections, funds as F
from funds import *

F.E, F.LAG, F.LIFE, F.I, F.DT, F.DB = 32, 2, 9, 24, 7, 6
for d in (12, 13):
    F.EM.append(h('nd', d, F.EM[-1], F.EM[-1]))
# anchor lag, window on numbers, finality, least lent input, span, session period, file lag, tag bytes
K_, g, FIN, V0, SPN, GD, LQ, TG = 1, 2, 3, 10, 3, 4, 1, 6
FL = set()


def on(x):
    FL.clear()
    FL.update(x.split(','))


class Wd:
    def __init__(s, sd):
        s.r = random.Random(sd)
        KT.clear()
        s.SG = set()
        s.LOG = {}
        s.c = Ch()
        s.pool = []
        s.id = 0
        s.w = [Wl(s, i, sd) for i in range(4)]

    def mine(s, fs=(), par=None, n=1):
        b = post(par or s.c, [f for f in fs if f])
        assert b, 'blk'
        s.c = b
        for _ in range(n - 1):
            s.c = post(s.c, [])

    def fork(s, d, fs=()):
        L = s.c.t
        z = s.w[3].pay(None, 0, dep=9, at=s.c.anc[L - d], q=1)
        s.mine(list(fs) + [z], s.c.anc[L - d], d + 1)

    def view(s, k=0):
        S = {}
        o = []
        for i, (t, f) in enumerate(s.pool):
            if type(f) is str:
                o.append((t, f))
                continue
            ws = (
                [y for Y in f['Y'] for y in Y]
                + f['cm']
                + [f['a'], f['pt'][0][:12]]
                + [p[:16] if len(p) == FA else p[:TG] for p in f['pt'][1:]]
            )
            o.append(
                (
                    t,
                    f['n'],
                    len(f['pt'][0]),
                    sorted(map(len, f['pt'][1:])),
                    f['l'],
                    f['fee'],
                    sorted(collections.Counter(S[w] for w in ws if w in S).items()),
                )
            )
            for w in ws:
                S.setdefault(w, i)
        return o[k:]


def born(c, o):
    return next(b.t for b in c.anc if o['c'] in b.cm)


def onchain(s, p, c):
    return any(f['a'] == p['f']['a'] and f['pt'] == p['f']['pt'] for b in c.anc for f in b.fs)


def spender(s, o, c):  # (form, slot) that listed a name of o, as the index shows it
    for b in c.anc[1:]:
        for f in b.fs:
            for j, y in enumerate(f['Y']):
                if y[(b.t - 1) // F.E - ix(f['l'])] == name(o, (b.t - 1) // F.E) and not s.om(f['a']):
                    return f, j


# a row that is read shows the name beside another a, or a listed spender has pair 0
def spent(s, o, c, a=None):
    x = not c.live(o) and spender(s, o, c)
    if not x or x[0]['a'] == a:
        return False
    m = [p for p in s.P if p['f']['a'] == x[0]['a']]
    return not m or x[1] == 0 or bool(m[0]['q']['out'][x[1] - 1]) or 'nopair0' not in FL


er = lambda s, p: not p['lent'] and p['stop'] and (p.get('er') or s.W.c.t >= p.get('st_t', 999) + 6)


def files(c, lo, hi, bad):  # span files over blocks lo .. hi-1, all under c
    e = ((hi - 1) // SPN + 1) * SPN
    return e + LQ + 1 <= c.t and not any(bad(f, b.t - 1) for b in c.anc[lo // SPN * SPN + 1 : e + 1] for f in b.fs)


class Wl:
    def __init__(s, W, i, sd):
        s.W = W
        s.A = Acct(h('sd', i, sd))
        s.P = []
        s.nu = 0
        s.cr = {}
        s.omit = {}
        s.trig = 0
        s.ph = None
        s.far = s.vd = 0
        s.shown = set()

    def issue(s):
        s.nu += 1
        return s.A.addr(s.nu)

    def ses(s):
        t = s.W.c.t
        return t - (t - s.ph) % GD  # height of the last session

    def kt(s):
        return 999 if s.ph is None else (s.W.c.t // GD - 1) * GD if 'grid' in FL else s.ses()

    def ls(s):
        return s.W.c.t - K_ if s.ph is None else s.kt()

    def om(s, a):
        return s.omit.get(a, 0) > s.W.c.t

    def mined(s, p, c):
        return not s.om(p['f']['a']) and onchain(s, p, c.anc[min(c.t, s.kt())])

    def live(s, o):
        return s.W.c.live(o) or bool(s.omit) and not spender(s, o, s.W.c)

    def anc(s, ins):
        o = []
        st = list(ins)
        while st:
            x = st.pop()
            m = [p for p in s.P if p['f']['a'] == x['a'] and x['j'] == 0]
            if m:
                o.append(m[0])
                st += m[0]['ins']
        return o

    def dead(s, p, c):  # from facts only: rows read, roots, span files
        a = p['f']['a']
        shut = s.P.index(p) < s.trig and 'notrig' not in FL
        e = er(s, p) and not shut
        if any(spent(s, o, c, a) for o in p['ins']):
            return True
        if e and all(c.anc[min(x.t, c.t)].rt != x.anc[min(x.t, c.t)].rt for x in p['rc']):
            return True
        if any(
            o['j'] == 0
            and any(m['f']['a'] == o['a'] and (s.mined(m, c) and o['c'] not in c.cm or s.dead(m, c)) for m in s.P)
            for o in p['ins']
        ):
            return True
        if e and p['lm'] == 99 and p.get('far'):
            return all(
                files(c, l, l + F.LIFE, lambda f, t: f['a'] == a)
                for l, _ in (p['rel'] if 'farlast' not in FL else p['rel'][-1:])
            )
        v = p['view']
        lo = (
            p['rel'][0][0]
            if p['rel'] and not p['lent'] and not shut
            else max(k for k in range(min(v.t, c.t) + 1) if v.anc[k].rt == c.anc[k].rt)
        )
        hi = (p['rel'][-1][0] if e and p['rel'] and 'lastl' in FL else p['lm']) + F.LIFE
        return files(c, lo, hi, lambda f, t: f['a'] == a)

    # k = ('m',ch,i) mined; ('d',p) a named plan is off; ('P',p) a plan on the channel is off
    def goal(s, k, c, lent, ins):
        if k[0] in 'dP':
            p = s.P[k[1]]
            if any(
                any(x['c'] == y['c'] for x in m['ins'] for y in p['ins']) and (m is not p or 'selfinh' in FL)
                for m in s.anc(ins)
            ):
                return True
            # control: a goal read as final at a loan is handed on
            if 'pinh' in FL and any(('P', k[1]) in m['goals'] for m in s.anc(ins)):
                return True
            if lent:
                return any(('d', k[1]) in m['goals'] for m in s.anc(ins))
            return s.dead(p, c)
        # loans hand on only what they make or inherit
        if lent:
            return any(k in m['goals'] and not m['lent'] or m['ins'] and (m['ch'], m['i']) == k[1:] for m in s.anc(ins))
        return any((p['ch'], p['i']) == k[1:] and s.mined(p, c) for p in s.P)

    def pay(s, st, v, debt=None, lent=False, dep=0, post=0, ins=None, at=None, q=0, fee=1, persona=False, zi=None):
        W = s.W
        c = at or W.c.anc[max(W.c.t - K_, 0)]
        x = s.plan(st, v, debt, lent, dep, post, ins, c, persona, zi)
        f = x if type(x) is str else s.form(x, fee, c)
        if not q:
            W.pool.append((W.c.t, f))
        return f

    def plan(s, st, v, debt, lent, dep, post_, ins, c, persona, zi):
        W = s.W
        r = W.r
        gg = 9 if 'nowin' in FL else g
        for p in s.P:
            if (debt and p['debt'] == debt) or W.c.t > p['lm'] + F.LIFE:
                p['stop'] = True
            if p['stop']:
                p.setdefault('st_t', W.c.t)
            if debt and p['debt'] == debt:
                p['er'] = 1
        # unsent: erased
        s.P[:] = [
            p if p['rel'] or not p['stop'] or p['lent'] else dict(p, ch=None, st=None, ins=[], debt=None, gone=1)
            for p in s.P
        ]
        um = [p for p in s.P if not p.get('gone') and not s.mined(p, c)]
        op = [p for p in um if not s.dead(p, c)]
        lock = {o['c'] for p in op if not p['stop'] for o in p['ins']}
        named = [p for p in s.P if not p.get('gone') and debt and p['debt'] == debt]
        held = {o['c'] for p in op if p['stop'] and p not in named and W.c.t <= p['lm'] + F.LIFE for o in p['ins']}
        last = {o['c'] for p in um if (p['stop'] or p not in op) and p not in named for o in p['ins']}
        byc = {o['c']: o for o in c.sync(s.A).values() if not s.om(o['a'])}
        for p in um:
            for o in p['ins']:
                if o['c'] in c.cm:
                    byc.setdefault(o['c'], o)  # committed inputs spend by path
        N = [o for o in byc.values() if s.live(o) and o['v'] > 0 and o['c'] not in lock and born(c, o) <= s.kt()]
        fin = lambda o: W.c.t - born(c, o) >= FIN
        sh = lambda p: any(o['c'] == y['c'] for o in p['ins'] for y in ins)
        if ins is None:
            ins = []
            for p in named:  # all free inputs of named plans
                y = [o for o in N if o not in ins and any(o['c'] == u['c'] for u in p['ins'])]
                if not sh(p) or 'onein' not in FL and y:
                    if y:
                        ins += y if 'onein' not in FL else [max(y, key=lambda o: (fin(o), o['v']))]
                    elif p in op:
                        return 'wait:meet'
            for o in sorted(N, key=lambda o: (o['c'] in last, not fin(o), -o['v'], o['c'])):
                if dep + sum(y['v'] for y in ins) < v + 3 and o not in ins and o['c'] not in held:
                    ins.append(o)
        G = [('d', s.P.index(p)) for p in named if not sh(p)]
        z = i = None
        if st and zi:
            z, i = zi
        elif st:
            at = lambda y: [p for p in s.P if p['ch'] == (id(st), y)]
            off = lambda p: not s.mined(p, c) and (sh(p) or s.dead(p, c))
            fat = [y for y in range(4) if any(p['i'] == 0 and (s.mined(p, c) or not p['stop']) for p in at(y))]
            same = [p for p in named if p['st'] is st]

            def ok(y, m):
                ps = at(y)
                t = 0
                if m:
                    if not s.goal(('m', (id(st), y), 0), c, False, ins):
                        return None
                    for k in sorted({p['i'] for p in ps}):
                        if k <= t + gg and s.goal(('m', (id(st), y), k), c, False, ins):
                            t = k
                    if m > t + gg:
                        return None
                if not all(off(p) for p in ps if p['i'] == m):
                    return None
                if 'nowin' not in FL and not (
                    all(s.mined(p, c) or s.dead(p, c) for p in ps if p['i'] <= m - 8)
                    and all(s.dead(p, c) for p in ps if p['i'] >= m + 8)
                ):
                    return None
                return (
                    y,
                    m,
                    (
                        min(
                            k
                            for k in [0] + [p['i'] for p in ps]
                            if k >= m - gg and k <= t and (k == 0 or s.goal(('m', (id(st), y), k), c, False, ins))
                        )
                        if m
                        else 0
                    ),
                )

            ch = None
            fresh = [y for y in range(4) if not at(y) and (id(st), y) not in s.shown]
            if persona:
                ch = (r.randrange(4), 0, 0)
            if not ch and same:
                ch = ok(same[-1]['ch'][1], same[-1]['i'])
            if not ch and fat:
                for y in fat:
                    u = max(p['i'] for p in at(y)) + 1
                    ch = ch or ok(y, u) or next((x for x in (ok(y, m) for m in range(1, u)) if x), None)
            elif not ch and not fresh and 'reuse0' not in FL:
                return 'wait:addr'
            elif not ch:
                ch = (r.choice(fresh), 0, 0) if fresh else next((x for x in (ok(y, 0) for y in range(4)) if x), None)
            if not ch:
                return 'wait:parent'
            z, i, t = ch
            if i:
                G += [('m', (id(st), z), 0), ('m', (id(st), z), t)]
            if not persona:
                G += [
                    ('P', s.P.index(p))
                    for p in at(z)
                    if p not in named and (p['i'] == i and not sh(p) or p['i'] >= i + 8 and 'nowin' not in FL)
                ]
        if not all(s.goal(k, c, False, ins) for k in G):
            return 'wait:goal'
        # a loan needs final inputs and goals inherited or final; else the plan is proved at home
        if lent:
            cf = W.c.anc[max(min(W.c.t, s.ls() + K_) - FIN * ('loanpath' not in FL), 0)]
            if not (
                all(
                    s.goal(k, c, True, ins)
                    or k[0] != 'd'
                    and 'nofinal' not in FL
                    and s.goal(k, cf if cf.t <= c.t else c, False, ins)
                    for k in G
                )
                and all(map(fin, ins))
                and any(o['v'] >= V0 for o in ins)
            ):
                lent = False
        n = 2 if len(ins) <= 2 else 4
        if len(ins) > 4:
            return 'wait:funds'
        I_ = ins + [None] * (n - len(ins))
        O = [dict(st=st, z=z, i=i, v=v, tx=b'text')] if st else []
        O += [None] * (n - 1 - len(O))
        r.shuffle(I_)
        r.shuffle(O)
        W.id += 1
        q = dict(
            n=n,
            out=O,
            w=sum(o['v'] for o in ins) + dep - v,
            cap=2,
            lm=99 if s.far else c.t // SPN * SPN + 6,
            vbal=-dep,
            id=W.id if dep else 0,
            r=r.randbytes(12),
            th=r.randbytes(32),
            post=bytes(post_),
            **{'in': I_},
        )
        # fillers of a named plan keep their tags; a void draws fresh ones
        if named and not s.vd:
            q['ft'] = [t[:TG] for t, o in zip(named[-1]['f']['pt'][1:], named[-1]['q']['out']) if not o]
        x = device(s.A, q, W.SG, W.LOG)
        if not x:
            return 'wait:funds'
        p = dict(
            f=x[0],
            w=x[1],
            q=q,
            ins=ins,
            st=st,
            ch=(id(st), z),
            i=i,
            debt=debt,
            lent=lent,
            stop=False,
            rel=[],
            rc=[],
            view=c,
            lm=q['lm'],
            goals=G,
        )
        s.P.append(p)
        return p

    def form(s, p, fee, c=None, tr=b''):
        c = c or s.W.c.anc[s.W.c.t - K_]
        if er(s, p) or p['rel'] and c.t < p['rel'][0][0]:
            return 'no'
        if not all(s.goal(k, c, False, p['ins']) or s.goal(k, c, True, p['ins']) for k in p['goals']):
            return 'no'
        f = prove(c, p['f'], p['w'], c.t, fee, s.W.SG, p['q']['th'] + tr)
        if f:
            p['rel'].append((c.t, c.rt))
            p['rc'].append(c)
            f['P'] = p
        return f or 'no'

    def re(s, p, fee=1):
        f = s.form(p, fee)
        s.W.pool.append((s.W.c.t, f))
        return f

    # one session reads every need; returns the count of rows and pages that the server sees
    def sess(s, k):
        c = s.W.c
        T = collections.Counter(f['pt'][j][:TG] for pl, f, j, cm in c.rows() if j)
        R = {pl: f for pl, f, j, cm in c.rows()}
        n = 0
        for pl, o in c.sync(s.A).items():
            if o['c'] not in s.cr:
                s.cr[o['c']] = k
                n += 1 + ((T[R[pl]['pt'][o['j']][:TG]] + 14) // 16 if o['j'] else 0)
        return n


def start(sd, nn):
    W = Wd(sd)
    A, B, C, Z = W.w
    W.mine([x.pay(None, 0, dep=100 + i, q=1) for x in (A, B, C) for i in range(nn)], n=2)
    b, c = B.issue(), C.issue()
    for a in (b, c):
        W.mine([A.pay(a, 5)], n=2)
    return W, A, B, C, Z, b, c


def base(sd, nn=5):
    W, A, B, C, Z, b, c = start(sd, nn)
    W.mine(n=FIN + 1)
    W.mine([A.pay(None, 0)], n=FIN + 1)
    return W, A, B, C, Z, b, c


lab = lambda f: [p[:16] for p in f['pt'][1:] if len(p) == FA]


def wipe(A, W, rows):  # rows: own rows give number 0 and numbers; else keyed post: labels shown only
    m = [p for p in A.P if not p.get('gone') and A.mined(p, W.c)]
    if rows:
        A.P[:] = [dict(p, goals=[], debt=None) for p in m]
    else:
        A.shown = {p['ch'] for p in m if p['st']}
        A.P[:] = []


vals = lambda A, c: sorted(o['v'] for o in c.sync(A.A).values() if c.live(o) and o['v'])


def borrow(W, p, c):  # a borrower proves at any anchor that the plan allows
    for l in range(min(c.t, p['lm']), max(c.t - F.LIFE, -1), -1):
        f = prove(c, p['f'], p['w'], l, 1, W.SG, p['q']['th'])
        if f and post(c, [f]):
            f['P'] = p
            return f


free = lambda A, W, *P: [
    o
    for o in W.c.anc[W.c.t - K_].sync(A.A).values()
    if W.c.live(o) and o['v'] >= V0 and not A.om(o['a']) and all(o['c'] != y['c'] for p in P for y in p['ins'])
]
