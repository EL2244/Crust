# funds.py N [mutants]: hash-level model of the flat ledger with channel memos. Ideal proofs, signatures, KEM. Checks:
# lost outputs, false credits, copies, rescue, sweep.
import os, sys, random, hashlib, collections, multiprocessing as mp

MU = set(sys.argv[2:]) if __name__ in ('__main__', '__mp_main__') else set()
NP = int(os.environ.get('J', 4))
E, LAG, LIFE, I, FIN, TX, DB, DT = 4, 1, 3, 6, 2, 4, 5, 5


def h(t, *p, n=32):
    s = hashlib.shake_256(t.encode())
    for x in p:
        if isinstance(x, int):
            x = x.to_bytes(9, 'little', signed=True)
        s.update(len(x).to_bytes(4, 'little') + x)
    return s.digest(n)


X = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
le = lambda v, n: v.to_bytes(n, 'little')
un = lambda b: int.from_bytes(b, 'little')
ix = lambda l: max(l - LAG, 0) // E
pb = lambda l: int((l + LIFE - 1) // E > ix(l))
KT = {}


def encaps(ek, c):
    ct = h('ct', ek, c, n=48)
    KT[ek, ct] = k = h('K', ek, c)
    return ct, k


def decaps(dk, ct):
    return KT.get((h('ek', dk), ct)) or h('rej', dk, ct)


cmf = lambda rcm, pk, a, j, v: h('cm', h('ow', rcm, pk), a, j, v)
pkf = lambda bl, nk, kd: h('pk', h('ak', bl, kd), h('nk', nk))
lam = lambda p: h('fm', p)
name = lambda o, f: h('nf', X(h('k1', o['nk'], o['c']), h('k2', o['rcm'], o['c'])), o['c'], f)
A_ = lambda a: a if 'noa' not in MU else b''
# eta reads w
lm = lambda p: lam(p) if 'rcmnolam' not in MU else p[:7]
eta = lambda r, po, w: h('en', r, w, po if 'etanopost' not in MU else b'')
TH = 16 + TX
FA = TH + 10 + 48
sa = lambda t: h('sa', t['ek'])  # a digest of ek
dgs = lambda t: h('dgs', sa(t), t['pk'], t['ek'], *t['lb'])
# out records inside the seal of part 0
sl = (
    lambda q: b''.join(
        bytes([128 + 4 * j + o['z'] % 4 * ('sealnoz' not in MU)])
        + le(o['z'] // 4 * ('sealnosalt' not in MU), 2)
        + sa(o['st'])
        + (dgs(o['st']) if 'sealnodg' not in MU else b'')
        for j, o in enumerate(q['out'])
        if o and not o['i']
    )
    + b'\0'
    + q['post']
)


# the KEM key, bound to address, label and ct
def chan(st, z, ct, k):
    return h('kc', k, h('en', sa(st), st['pk'], st['ek'], st['lb'][z % 4], ct, n=64))


tag = lambda K, i: h('tg', K, i, n=6)


def seal(K, hd, a, j, v, tx, tail=b'', k=None):
    p = hd + h('ck', k or K, A_(a)[:8], hd, j, n=3) + X(le(v, 7) + tx, h('pd', K, A_(a), j, n=7 + TX)) + tail
    return p, h('ch', K, A_(a), lm(p), j)


def unseal(K, p, a, j, k=None):
    o = 16 if len(p) == FA else 6
    if p[o : o + 3] != h('ck', k or K, A_(a)[:8], p[:o], j, n=3):
        return
    x = X(p[o + 3 : o + 10 + TX], h('pd', K, A_(a), j, n=7 + TX))
    v = un(x[:7])
    if v < 2**51:
        return v, x[7:], h('ch', K, A_(a), lm(p), j)


def kp(t):  # parse the seal; a keyed post lists (K, u)
    while t and t[0] >= 128:
        t = t[67:]
    return [(t[2:34], (1, un(t[34:38])))] if len(t) == 38 and t[1] == 75 else []


class Acct:
    def __init__(s, sd):
        s.vk = h('vk', sd)
        s.kd = h('kd', s.vk)
        s.vr = h('vr', sd)
        s.ok = h('ok', s.vr)
        s.og = h('og', s.vr)
        s.c = {}

    def keys(s, u):
        return h('bl', s.vr, *u), h('nk', s.vr, *u)  # u = (1, index) or (0, r)

    def label(s, y):
        t = h('l1', s.vr, y, n=12)
        return t + X(le(y, 4), h('l2', s.vr, t, n=4))

    def addr(s, u):
        if u not in s.c:
            s.c[u] = dict(
                pk=pkf(*s.keys((1, u)), s.kd), ek=h('ek', h('dk', s.vr, u)), lb=[s.label(4 * u + z) for z in range(4)]
            )
        return s.c[u]

    def out(s, st, z):
        ct, k = encaps(st['ek'], h('coin', s.og, st['pk'], st['ek'], *st['lb'], z))
        return ct, chan(st, z, ct, k)

    def fatp(s, st, z, a, j, v, tx, tamper={}):  # the mask hides ct, which repeats on a channel
        ct, K = s.out(st, z)
        return seal(
            K,
            tamper.get('lb', st['lb'][z % 4]),
            a,
            j,
            v,
            tx,
            tamper.get('ct', X(ct, h('mk', sa(st), a, j, n=48))),
            sa(st),
        )

    def note(s, u, rcm, v, a, j, **k):
        bl, nk = s.keys(u)
        return dict(u=u, bl=bl, nk=nk, rcm=rcm, v=v, a=a, j=j, c=cmf(rcm, pkf(bl, nk, s.kd), a, j, v), **k)

    def own(s, p, a, fee):
        if len(p) < 23 or p[12:16] != h('chk', s.vr, a[:12], n=4):
            return
        w = un(X(p[16:23], h('pw', s.ok, a, p[:12], n=7)))
        if fee <= w < 2**51:
            return s.note(
                (0, p[:12]),
                h('c0', s.ok, eta(p[:12], p[23:], w)),
                w - fee,
                a,
                0,
                tx=X(p[23:], h('pp', s.vr, p[:12], n=len(p) - 23)),
            )

    def fat(s, p, a, j):
        if len(p) != FA:
            return
        y = un(X(p[12:16], h('l2', s.vr, p[:12], n=4)))
        if s.label(y) != p[:16]:
            return
        u, z = divmod(y, 4)
        st = s.addr(u)
        ct = X(p[-48:], h('mk', sa(st), a, j, n=48))
        K = chan(st, z, ct, decaps(h('dk', s.vr, u), ct))
        d = unseal(K, p, a, j, sa(st))
        return d and s.note((1, u), d[2], d[0], a, j, tx=d[1], K=K)

    def thin(s, K, u, p, a, j):
        if len(p) == TH and any(p[:6] == tag(K, i) for i in range(1, I)):
            d = unseal(K, p, a, j)
            return d and s.note(u, d[2], d[0], a, j, tx=d[1], K=K)

    def resync(s, c):
        N = {}
        Ks = {}
        rows = list(c.rows())
        for pl, f, j, cm in rows:
            p = f['pt'][j]
            o = s.own(p, f['a'], f['fee']) if j == 0 else s.fat(p, f['a'], j)
            if o and o['c'] == cm:
                N[pl] = o
                if j:
                    Ks.setdefault(o['K'], (o['u'], pl))
                elif 'nokp' not in MU:
                    [Ks.setdefault(K, (u, pl)) for K, u in kp(o['tx'])]
        for pl, f, j, cm in rows:
            for K, (u, p0) in Ks.items():
                if j and pl not in N and ('ordered' not in MU or p0 < pl):
                    o = s.thin(K, u, f['pt'][j], f['a'], j)
                    if o and o['c'] == cm:
                        N[pl] = o
        return N


aof = lambda w, n, i: h(
    'a', w['th'], w['ow'][0], w['w'], w['cap'], w['lm'], i, n, *[o['c'] if o else b'' for o in w['in']]
)
txid = lambda f: h('tx', f['n'], f['vbal'], f['id'], *f['cm'][1:], *map(lam, f['pt']), f['a'])


def device(A, q, SG, LOG):  # function of seed and request
    n = q['n']
    hk = q.get('tamper', {})
    ins = [o and A.note(o['u'], o['rcm'], o['v'], o['a'], o['j']) for o in q['in']]
    if (
        sum(o['v'] for o in ins if o) != sum(o['v'] for o in q['out'] if o) + q['w'] + q['vbal']
        or not 0 < q['cap'] <= q['w']
    ):
        return
    r = q['r']
    po = X(sl(q), h('pp', A.vr, r, n=len(sl(q))))
    r0 = h('c0', A.ok, eta(r, po, q['w']))
    w = dict(
        th=q['th'],
        w=q['w'],
        cap=q['cap'],
        lm=q['lm'],
        ow=[h('ow', r0, pkf(*A.keys((0, r)), A.kd))],
        vo=[0],
        kd=A.kd,
        vk=A.vk,
        **{'in': ins},
    )
    a = aof(w, n, q['id'])
    g = lambda k, d: hk[k] if k in hk and 'dv' + k in MU else d
    pt = [r + g('chk', h('chk', A.vr, a[:12], n=4)) + g('pw', X(le(q['w'], 7), h('pw', A.ok, a, r, n=7))) + po]
    cm = [None]
    rc = [r0]
    for j, o in enumerate(q['out'], 1):
        if not o:
            p = h('fl', q['th'], j, n=TH)
            p = (q['ft'].pop() + p[6:]) if q.get('ft') else p
            ow = h('fo', q['th'], j)
            v = 0
            rcm = None
        else:
            if not 0 <= o['z'] < 8 or not (0 <= o['i'] < I or 'dvtag' in MU):
                return
            v = o['v']
            if o['i']:
                K = A.out(o['st'], o['z'])[1]
                p, rcm = seal(K, tag(K, o['i']), a, j, v, o['tx'])
            else:
                p, rcm = A.fatp(
                    o['st'], o['z'], a, j, v, o['tx'], {k: hk[k] for k in ('lb', 'ct') if k in hk and 'dv' + k in MU}
                )
            ow = h('ow', rcm, o['st']['pk'])
        pt.append(p)
        w['ow'].append(ow)
        w['vo'].append(v)
        cm.append(h('cm', ow, a, j, v))
        rc.append(rcm)
    f = dict(n=n, vbal=q['vbal'], id=q['id'], cm=cm, pt=pt, a=a)
    m = txid(f)
    SG.add((A.vk, m))
    LOG[m] = (A, q, rc, a)
    return f, w


EM = [b'']
for d in range(12):
    EM.append(h('nd', d, EM[-1], EM[-1]))


def tree(L, d0, d):
    T = [list(L)]
    for k in range(d0, d0 + d):
        l = T[-1] + [EM[k]] * 2
        T.append([h('nd', k, l[2 * i], l[2 * i + 1]) for i in range((len(T[-1]) + 1) // 2)])
    return T


def sib(T, d0, i):
    return [(T[k][(i >> k) ^ 1] if (i >> k) ^ 1 < len(T[k]) else EM[d0 + k], (i >> k) & 1) for k in range(len(T) - 1)]


def pair(cm, p, b, a, fee, j):
    b, nf, hd = b
    return h(
        'nd',
        0,
        cm + le(b, 2) + b'1',
        (h('fl', lam(p) if j or 'nohead' in MU else h('fm0', p, *hd), a, nf, fee, j) if 'nolam' not in MU else b'')
        + le(b, 2)
        + b'2',
    )


# the filed name of slot j+1 is in mu
fil = lambda f, j, t: (t // E, f['Y'][j][t // E - ix(f['l'])], (f['n'], f['vbal'], f['id']))


def climb(x, path):
    for k, (s, b) in enumerate(path, 1):
        x = h('nd', k, s, x) if b else h('nd', k, x, s)
    return x


class Ch:
    def __init__(s, par=None, fs=()):
        s.par = par
        s.fs = list(fs)
        s.t = par.t + 1 if par else 0
        s.anc = (par.anc if par else []) + [s]
        s.F = {k: set(v) for k, v in par.F.items()} if par else {}
        s.ids = set(par.ids) if par else set()
        s.rs = {}
        s.lv = [(f, j) for f in s.fs for j in list(range(1, f['n'])) + [0]]
        s.bt = tree([pair(f['cm'][j], f['pt'][j], fil(f, j, s.t - 1), f['a'], f['fee'], j) for f, j in s.lv], 1, DB)
        s.tt = tree([(b.bt[-1] or [EM[1 + DB]])[0] for b in s.anc[1:]], 1 + DB, DT)
        s.rt = (s.tt[-1] or [EM[1 + DB + DT]])[0]
        s.cm = dict(par.cm) if par else {}
        for i, (f, j) in enumerate(s.lv):
            s.cm[f['cm'][j]] = (s.t - 1, i)

    def roots(s, l):
        a = s.anc[l]
        return a.rt, tuple(h('fl', *sorted(a.F.get(f, ()))) for f in range(ix(l)))

    def rows(s):
        for b in s.anc[1:]:
            for i, (f, j) in enumerate(b.lv):
                yield (b.t - 1, i), f, j, f['cm'][j]

    def path(s, cm):
        if cm in s.cm:
            t, i = s.cm[cm]
            return fil(*s.anc[t + 1].lv[i], t), sib(s.anc[t + 1].bt, 1, i) + sib(s.tt, 1 + DB, t)

    def sync(s, A):
        if A not in s.rs:
            s.rs[A] = A.resync(s)
        return s.rs[A]

    def live(s, o):
        return all(name(o, f) not in s.F.get(f, ()) for f in range(s.t // E + 2))


def shape(f, w, l, fee):  # h writes a number as 9 bytes and joins lists, so types and counts are tested here
    n = f['n']
    real = [o for o in w['in'] if o]
    numbers = [n, f['vbal'], f['id'], l, fee, w['w'], w['cap'], w['lm'], *w['vo']]
    numbers += [o[k] for o in real for k in ('v', 'j')]
    return (
        ('notype' in MU or all(type(x) is int for x in numbers))
        and ('nocount' in MU or len(w['vo']) == n)
        and len(w['in']) == len(w['ow']) == len(f['cm']) == len(f['pt']) == n >= 2
        and l >= 0
        and ('norange' in MU or all(0 <= v < 2**51 for v in w['vo'][:n] + [w['w'], abs(f['vbal'])]))
    )


def prove(c, f, w, l, fee, SG, s):  # the relation; returns a form with an ideal proof
    if not shape(f, w, l, fee):
        return
    a = c.anc[l]
    e = ix(l)
    p = pb(l)
    Y = []
    for i, o in enumerate(w['in']):
        if o:
            if o['c'] != cmf(o['rcm'], pkf(o['bl'], o['nk'], w['kd']), o['a'], o['j'], o['v']) or o['c'] not in a.cm:
                return
            if any(name(o, g) in a.F.get(g, ()) for g in range(a.cm[o['c']][0] // E, e)):
                return
        Y.append([name(o, e + d) if o else h('dm', s, i, e + d) for d in range(p + 1)])
    if not (
        0 < fee <= w['cap'] <= w['w']
        and l <= w['lm']
        and f['a'] == aof(w, f['n'], f['id'])
        and (w['vk'], txid(f)) in SG
        and w['kd'] == h('kd', w['vk'])
    ):
        return
    if sum(o['v'] for o in w['in'] if o) != sum(w['vo'][1:]) + w['w'] + f['vbal'] or any(
        f['cm'][j] != h('cm', w['ow'][j], f['a'], j, w['vo'][j]) for j in range(1, f['n'])
    ):
        return
    return dict(f, cm=[h('cm', w['ow'][0], f['a'], 0, w['w'] - fee)] + f['cm'][1:], l=l, fee=fee, Y=Y, pr=c.roots(l))


def post(par, fs):
    t = par.t
    if t >= 2**DT - 1 or sum(f['n'] for f in fs) > 2**DB:
        return
    F = {k: set(v) for k, v in par.F.items()}
    ids = set(par.ids)
    for f in fs:
        l = f['l']
        e = ix(l)
        if not (l <= t < l + LIFE) or f['pr'] != par.roots(l) or (f['vbal'] < 0 and not f['id']) or f['id'] in ids:
            return
        if f['id']:
            ids.add(f['id'])
        for y in f['Y']:
            if any(x in F.get(e + d, ()) for d, x in enumerate(y)):
                return
            F.setdefault(t // E, set()).add(y[t // E - e])
    c = Ch(par, fs)
    c.F = F
    c.ids = ids
    return c


def run(sd):
    r = random.Random(sd)
    KT.clear()
    ct = collections.Counter()
    rb = r.randbytes
    bound = sd % 2
    U = [Acct(rb(32)) for _ in range(3)]
    Z = Acct(rb(32))
    SG = set()
    LOG = {}
    tips = [Ch()]
    new = lambda: dict(out={}, keys={}, notes={}, plans=[], nu=0)
    H = [[new()] for _ in U]
    shown = []
    pool = []
    jobs = []
    off = []
    told = []
    nid = [0]
    hon = {}
    who = lambda st: next(
        ((A, u) for A, u, x in shown if x is st or 'fpshort' in MU and (x['pk'], x['ek']) == (st['pk'], st['ek'])), None
    )

    def req(A, ins, outs, n):
        ins = ins + [None] * (n - len(ins))
        outs = outs + [None] * (n - 1 - len(outs))
        r.shuffle(ins)
        r.shuffle(outs)
        w = r.choice((2, 3))
        vb = sum(o['v'] for o in ins if o) - sum(o['v'] for o in outs if o) - w
        if vb > 0:
            w += vb
            vb = 0
        nid[0] += 1
        return dict(
            n=n,
            out=outs,
            w=w,
            cap=2,
            lm=99,
            vbal=vb,
            id=nid[0] if vb < 0 else 0,
            r=rb(12),
            th=rb(32),
            post=rb(r.choice((0, 0, 8))),
            **{'in': ins},
        )

    def srv(c, cm):  # a path, true under c, or of another tip, or none
        x = r.random()
        return (c if x < 0.8 else r.choice(tips)).path(cm) if x < 0.95 else None

    byanc = {}

    # the opening's form (with a real input) is an ancestor of an input, by the host's files
    def desc(S, q, a0):
        P = {f['a']: y for y, f, w in S['plans']}
        up = lambda y: any(o and (o['a'] == a0 or o['a'] in P and up(P[o['a']])) for o in y['in'])
        return a0 in P and (any(P[a0]['in']) or 'ancdep' in MU) and up(q)

    # the opening rule: a thin output needs its channel's fat output under the anchor
    def opened(A, S, q, c, l, job):
        for o in q['out']:
            if o and o['i'] and 'noopen' not in MU:
                ok = False
                for g in S['out'].get((id(o['st']), o['z']), {}).get('op', []):
                    if g[5]:
                        continue
                    p, rcm = A.fatp(o['st'], o['z'], *g[:4])
                    cm = cmf(rcm, o['st']['pk'], g[0], g[1], g[2])
                    a = c.anc[l]
                    # lent plans go by descent alone
                    if job and desc(S, q, g[0]):
                        ok = True
                        byanc[id(o)] = g[0]
                        continue
                    if job and not MU & {'jobnofin', 'jobfin'}:
                        continue
                    if job and 'jobfin' in MU:
                        a = c.anc[max(0, min(l, c.t - FIN))]
                    if 'openother' in MU:
                        a = r.choice((c, r.choice(tips)))
                    x = srv(a, cm)
                    if x and any(climb(pair(cm, p, x[0], g[0], fe, g[1]), x[1]) == a.rt for fe in (1, 2)):
                        ok = True
                        g[4] = 1
                    if g[4] and 'openflag' in MU:
                        ok = True
                if not ok:
                    return False
        return True

    def mine(c, fs):
        b = post(c, fs)
        if not b:
            return
        tips.append(b)
        if bound and b.t > FIN:
            k = b.anc[b.t - FIN]
            tips[:] = [x for x in tips if x.t >= k.t and x.anc[k.t] is k]
        check(b)
        return b

    def check(c):
        op = {
            (id(LOG[m][0]), id(o['st']), o['z'])
            for b in c.anc
            for f in b.fs
            for m in [txid(f)]
            if m in LOG
            for o in LOG[m][1]['out']
            if o and not o['i']
        }
        hid = []
        for pl, f, j, cm in c.rows():
            m = txid(f)
            nw = pl[0] == c.t - 1
            if m in LOG:
                A, q, _, _ = LOG[m]
                k = f['by']
                if j == 0:
                    o = c.sync(A).get(pl)
                    ct['change ' + k] += nw
                    if A is not Z and not (o and o['v'] == q['w'] - f['fee'] and o['tx'] == sl(q)):
                        ct['LOST change'] += 1
                elif q['out'][j - 1] and who(q['out'][j - 1]['st']):
                    x = q['out'][j - 1]
                    o = c.sync(who(x['st'])[0]).get(pl)
                    hit = o and (o['v'], o['tx']) == (x['v'], x['tx'])
                    kd = 'thin' if x['i'] else 'fat'
                    ct[kd + ' ' + k] += nw
                    an = byanc.get(id(x))
                    ct['thin job by ancestor'] += nw and k == 'job' and bool(an)
                    must = not x['i'] or k == 'rel' or k == 'job' or (id(A), id(x['st']), x['z']) in op
                    if not hit:
                        if must:
                            ct['LOST ' + kd + ' ' + k] += 1
                        else:
                            hid.append((A, x, pl))
                            ct['hidden ' + k] += nw
            elif f.get('sp') == j:
                if any(pl in c.sync(A) for A in U):
                    ct['MAUL credited'] += 1
            elif j and f['pt'][j] in hon and hon[f['pt'][j]] != (f['a'], j):
                ct['copies'] += nw
                if any(pl in c.sync(A) for A in U):
                    ct['COPY credited'] += 1
        for A in U:  # every spend of a found note carries a found own record
            N = c.sync(A)
            nm = {name(o, g) for o in N.values() for g in range(c.t // E + 2)}
            for f in c.fs:
                if any(y[0] in nm for y in f['Y']):
                    ct['spends'] += 1
                    ct['UNSEEN spend'] += c.cm[f['cm'][0]] not in N
        return hid

    for step in range(170):
        c = r.choice(tips[-3:]) if r.random() < 0.8 else r.choice(tips)
        x = r.random()
        k = r.randrange(3)
        A = U[k]
        S = r.choice(H[k][-2:])
        l = r.randrange(max(0, c.t - LIFE + 1), c.t + 1) if r.random() < 0.5 else c.t
        if x < 0.06 or not shown:
            u = S['nu'] if r.random() < 0.7 else r.randrange(2**30)
            S['nu'] += 1
            shown.append((A, u, A.addr(u)))
        elif x < 0.12:  # wipe, rollback, clone
            y = r.randrange(3)
            cp = lambda s: dict(
                out={a: dict(i=b['i'], op=[list(g) for g in b['op']]) for a, b in s['out'].items()},
                keys=dict(s['keys']),
                notes=dict(s['notes']),
                plans=list(s['plans']),
                nu=s['nu'],
            )
            H[k].append(new() if y == 0 else cp(r.choice(H[k])))
            ct['load'] += 1
        elif x < 0.30:  # light sync, lying server: the credit rule
            R = (
                [(f['a'], j, f['pt'][j], f['fee']) for pl, f, j, cm in c.rows() if r.random() < 0.8]
                + r.sample(off, min(3, len(off)))
                + [(f['a'], j, f['pt'][j], f['fee']) for f in pool[-3:] for j in range(f['n'])]
            )
            for a, j, p, fee in R + R:
                if r.random() < 0.05:
                    i = r.randrange(len(p))
                    p = p[:i] + bytes([p[i] ^ 1]) + p[i + 1 :]
                    fee += r.randrange(2)
                os = (
                    [A.own(p, a, fee)]
                    if j == 0
                    else [A.fat(p, a, j)] + [A.thin(K, u, p, a, j) for K, (u, _, _) in S['keys'].items()]
                )
                for o in os:
                    y = o and srv(c, o['c'])
                    lie = y and not j and r.random() < 0.1
                    if lie:
                        y = (y[0][:2] + ((y[0][2][0] - 1, y[0][2][1] + 1, y[0][2][2]),), y[1])
                    if not y or climb(pair(o['c'], p, y[0], a, fee, j), y[1]) != c.rt:
                        continue
                    ct['FAKE head'] += bool(lie)
                    if not j:
                        for K, u in kp(o['tx']):
                            S['keys'].setdefault(K, (u, o['c'], (p, a, 0)))
                            ct['key from post'] += 1
                    if j and len(p) == TH and 'creditnoopen' not in MU:
                        _, c0, p0 = S['keys'][o['K']]
                        y = srv(c, c0)
                        if not y or all(climb(pair(c0, p0[0], y[0], p0[1], fe, p0[2]), y[1]) != c.rt for fe in (1, 2)):
                            continue
                    if j and len(p) == FA:
                        S['keys'][o['K']] = (o['u'], o['c'], (p, a, j))
                    ct['credit'] += o['c'] not in S['notes']
                    S['notes'][o['c']] = o
                    t = c.sync(A).get(c.cm.get(o['c']))
                    if not t or any(t[g] != o[g] for g in ('u', 'rcm', 'v', 'tx')):
                        ct['FAKE'] += 1
                    if j and r.random() < 0.2:
                        told.append((o, A.addr(o['u'][1])['pk'], p))
        elif x < 0.46:  # honest host plans
            n = r.choice((2, 2, 3))
            N = [o for o in S['notes'].values() if c.live(o) or r.random() < 0.2]
            N0 = [o for o in N if o['j'] == 0 and o['c'] in c.cm][-2:]
            N = N0 if N0 and r.random() < 0.6 else N
            ins = r.sample(N, min(len(N), r.choice((0, 1, 1, 2))))
            outs = []
            for _ in range(r.choice((1, 1, n - 1))):
                kn = [g for g in shown if (id(g[2]), 0) in S['out']]
                st = r.choice(kn if kn and r.random() < 0.75 else shown[-3:])[2]
                z = r.choice((0, 0, 0, 0, 1, 4))
                ch = S['out'].setdefault((id(st), z), dict(i=0, op=[]))
                i = 0 if not ch['op'] or r.random() < 0.1 else ch['i'] % (I - 1) + 1
                ch['i'] += i > 0
                outs.append(dict(st=st, z=z, i=i, v=r.randrange(1, 5), tx=rb(TX)))
            q = req(A, ins, outs, n)
            if S['keys'] and r.random() < 0.4:
                K = r.choice(list(S['keys']))
                q['post'] = b'K' + K + le(S['keys'][K][0][1], 4)
            P = device(A, q, SG, LOG)
            if P:
                S['plans'].append((q,) + P)
                for j, o in enumerate(q['out'], 1):
                    if o:
                        hon[P[0]['pt'][j]] = (P[0]['a'], j)
                    if o:
                        S['out'][id(o['st']), o['z']]['op'].append([P[0]['a'], j, o['v'], o['tx'], 0, o['i']])
        elif x < 0.64 and S['plans']:  # release or job
            q, f, w = r.choice(S['plans'][-4:])
            job = r.random() < 0.3
            if not opened(A, S, q, c, l, job):
                ct['waits'] += 1
                continue
            g = prove(c, f, w, l, r.choice((1, 2)), SG, q['th'])
            if g:
                if job:
                    jobs.append((f, w, 'job'))
                    # the prover re-anchors at once, as low as it can
                    if any(o and o['i'] for o in q['out']):
                        for b in sorted(r.sample(tips, min(8, len(tips))), key=lambda b: b.t):
                            g = prove(b, f, w, b.t, 1, SG, rb(8))
                            if g and mine(b, [dict(g, by='job')]):
                                break
                else:
                    pool.append(dict(g, by='rel'))
        elif x < 0.72:  # hostile host at an honest device: holds vr, any request
            N = list(c.sync(A).values())
            n = r.choice((2, 3))
            outs = [
                dict(
                    st=r.choice(shown[-4:])[2],
                    z=r.choice((0, 0, 1, 3, 4, 5, 8)),
                    i=r.choice((0, 1, 2, I - 1, I, I + 3)),
                    v=r.randrange(5),
                    tx=rb(TX),
                )
                for _ in range(r.choice((0, 1, n - 1)))
            ]
            q = req(A, r.sample(N, min(len(N), r.choice((0, 1, 2)))), outs, n)
            q['tamper'] = {g: rb(b) for g, b in (('chk', 4), ('pw', 7), ('lb', 16), ('ct', 48)) if r.random() < 0.5}
            if LOG and r.random() < 0.4:
                o = r.choice(list(LOG.values()))[1]
                g = r.choice(('r', 'th', 'post'))
                q[g] = o[g]
            o = [y[1] for y in LOG.values() if y[0] is A]
            if o and r.random() < 0.3:
                o = r.choice(o[-5:])
                q = dict(
                    o,
                    out=[
                        y
                        and dict(
                            y,
                            i=r.choice((0, 1, 2)),
                            z=r.choice((y['z'], 1, y['z'] ^ 4)),
                            tx=r.choice((y['tx'], rb(TX))),
                        )
                        for y in o['out']
                    ],
                )
                ct['second press on one a'] += 1
            # another string: the screen shows another fingerprint
            elif r.random() < 0.2:
                g = r.choice(('ek', 'lb'))
                q['out'] = [
                    y and dict(y, st=dict(y['st'], **{g: rb(32) if g == 'ek' else [rb(16)] * 4})) for y in q['out']
                ]
            P = device(A, q, SG, LOG)
            if P:
                jobs.append(P + ('host',))
        elif x < 0.80:  # hostile payer: own key, any parts; true rows go to the server
            st = r.choice(shown[-4:])[2]
            q = req(Z, [], [dict(st=st, z=r.choice((0, 1)), i=r.choice((0, 1, 2)), v=r.randrange(1, 5), tx=rb(TX))], 2)
            f, w = device(Z, q, set(), {})
            y = r.random()
            f['pt'] = list(f['pt'])
            if y < 0.35:
                off.append((f['a'], 1, f['pt'][1], 1))
                f['pt'][1] = rb(len(f['pt'][1]))
            elif y < 0.6 and told:
                o, pk, p = r.choice(told)
                f['vbal'] += w['vo'][1] - o['v']
                w['ow'][1] = h('ow', o['rcm'], pk)
                w['vo'][1] = o['v']
                f['cm'][1] = h('cm', w['ow'][1], f['a'], 1, o['v'])
                f['pt'][1] = p
            elif y < 0.7 and pool:
                g = r.choice(pool)
                f['pt'][0] = g['pt'][0]
            SG.add((Z.vk, txid(f)))
            jobs.append((f, w, 'z'))
        else:  # a miner: releases as they are, jobs at any anchor, twins of deposits
            fs = []
            for _ in range(r.choice((0, 1, 1, 2, 2))):
                if pool and r.random() < 0.55:
                    fs.append(
                        r.choice(
                            [g for g in pool if g['l'] <= c.t < g['l'] + LIFE and g['cm'][0] not in c.cm][-5:]
                            or pool[-2:]
                        )
                    )
                elif jobs:
                    f, w, by = r.choice(jobs[-6:])
                    if by != 'z' and not any(w['in']) and r.random() < 0.4:
                        j = r.randrange(f['n'])
                        off.append((f['a'], j, f['pt'][j], 1))
                        fl = lambda p, i: p[:i] + bytes([p[i] ^ 1]) + p[i + 1 :]
                        ml = lambda p: (
                            rb(len(p)) if r.random() < 0.5 else fl(p, len(p) - 1 if j == 0 or len(p) == TH else 25)
                        )
                        f = dict(f, pt=[ml(p) if i == j else p for i, p in enumerate(f['pt'])], sp=j)
                        w = dict(w, vk=Z.vk, kd=Z.kd)
                        SG.add((Z.vk, txid(f)))
                        by = 'twin'
                    g = prove(c, f, w, l, 1, SG, rb(8))
                    if g:
                        fs.append(dict(g, by=by))
            b = mine(c, fs)
            if b:
                ct['twins'] += sum(f['by'] == 'twin' for f in fs)
    for c in tips[-4:]:  # fair end: rescue from seed and string, sweep from seed
        for A, x, pl in check(c)[:2]:
            f, w = device(A, req(A, [], [dict(st=x['st'], z=x['z'], i=0, v=0, tx=rb(TX))], 2), SG, {})
            b = post(c, [dict(prove(c, f, w, c.t, 1, SG, rb(8)), by='rescue')])
            if b:
                ct['rescued' if pl in b.sync(who(x['st'])[0]) else 'RESCUE fails'] += 1
        for A in U:
            N = [o for o in c.sync(A).values() if c.live(o) and o['v'] > 1][:2]
            if N and c.t < 2**DT - 1:
                q = dict(req(A, N, [], 2), w=sum(y['v'] for y in N), vbal=0, id=0)
                f, w = device(A, q, SG, {})
                g = prove(c, f, w, c.t, 1, SG, rb(8))
                b = g and post(c, [g])
                ct[
                    (
                        'swept'
                        if b
                        and any(o['a'] == f['a'] and o['v'] == sum(y['v'] for y in N) - 1 for o in b.sync(A).values())
                        else 'SWEEP fails'
                    )
                ] += 1
    for k in list(ct):
        if k[:2].isupper() and ct[k]:
            ct['scripts with ' + k + (' (forks<=fin)' if bound else ' (any fork)')] = 1
    return ct


if __name__ == '__main__':
    with mp.Pool(NP) as p:
        R = p.map(run, range(int(sys.argv[1])), 8)
    t = sum(R, collections.Counter())
    bad = {k[13:]: v for k, v in sorted(t.items()) if k.startswith('scripts with')}
    print(sorted(MU), 'scripts', len(R), 'FAULTS (scripts):', bad, '' if MU else {k: v for k, v in sorted(t.items())})
