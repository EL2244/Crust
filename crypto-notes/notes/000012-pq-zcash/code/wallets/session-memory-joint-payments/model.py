# model of the cell relation with the session, ring and token rules. Real hashes; ideal signature, KEM, delivery and
# proof (= relation check).
import hashlib, random, copy, pickle

M = 1 << 64
V = 1 << 51
B = 5
W = 1152
HOST = dict(par='build 1', fmt=1)  # the parameters of the running host, and the note format of the branch


def H(d, *a):
    return hashlib.blake2s(repr((d,) + a).encode()).digest()


def F(k, *a, n=32):
    return hashlib.shake_256(k + repr(a).encode()).digest(n)


xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
I = lambda b: int.from_bytes(b[:8], 'little')


class No(Exception):
    pass


def need(c, s=''):
    if not c:
        raise No(s)


def fails(f):
    try:
        return not f()
    except (No, KeyError, IndexError, TypeError):
        return True


def edges(m, g):  # g=0 path; g=1 ring; 2,3 chords. edge (d,i): i -> i+d mod m
    if g == 0:
        return [(1, i) for i in range(m - 1)]
    return [(d, i) for d in range(1, g + 1) for i in range(m) if 2 * d < m or (2 * d == m and i < d)]


CT = {}
AK = {}


def kg(s):
    dk = F(s, 'dk')
    return H('ek', dk), dk


def enc(ek, co):
    c = H('ct', ek, co)
    CT[c] = (ek, co)
    return c, H('K', ek, co)


def dec(dk, c):
    x = CT.get(c)
    return H('K', *x) if x and x[0] == H('ek', dk) else F(dk, 'rej', c)


def sign(sd, msg, co):
    return (co, F(sd, 'sig', msg, co))


def vf(ak, msg, s):
    return ak in AK and sign(AK[ak], msg, s[0]) == s


def siv(k, x):
    b = pickle.dumps(x)
    iv = F(k, 'iv', b)
    return iv + xor(b, F(k, 'st', iv, n=len(b)))


def unsiv(k, c):
    iv = c[:32]
    b = xor(c[32:], F(k, 'st', iv, n=len(c) - 32))
    need(F(k, 'iv', b) == iv, 'siv')
    return pickle.loads(b)


def acct(rn, t=1, n=1):
    sd = sorted((rn.randbytes(32) for _ in range(n)), key=lambda s: H('ak', s))
    ak = [H('ak', s) for s in sd]
    AK.update(zip(ak, sd))
    vs = rn.randbytes(32)
    lv = [H('pl', a) for a in ak] + [H('plf', F(vs, 'fill', i)) for i in range(n, 16)]
    pol = H('pol', t, H('kr', lv))
    nk = H('nk', F(vs, 'nk'), pol)
    return dict(
        t=t,
        sd=sd,
        ak=ak,
        lv=lv,
        pol=pol,
        nk=nk,
        ow=H('ow', nk, pol),
        chg=F(vs, 'chg'),
        ovk=F(vs, 'ovk'),
        dk=F(vs, 'dk'),
    )


def addr(A, d):
    return (H('pk', A['ow'], F(A['dk'], 'bl', d)), d)


def lam(ow, n):
    return H('leaf', H('cm', n['v'], n['rho'], n['rcm'], H('pk', ow, n['bl'])), n['amt'])


def nf(nk, pol, n):
    return H('nf', nk, n['rcm'], lam(H('ow', nk, pol), n), n['bl'])


def z0(b):
    return dict(v=0, amt=0, rho=b[:32], rcm=b[32:64], bl=b[64:])


def dummy(A, N, j):
    return z0(F(A['chg'], 'dum', N, j, n=96))


# rid = (xp, identifier) in format 1, or (xp, identifier, format)
def token(A, adr, rid):
    return z0(F(A['ovk'], 'once', HOST['fmt'], adr, rid, n=96))


def code(adr, rid):
    return H('show', adr) if rid is None else H('req', adr, rid)


def outp(A, o, f, N, j, mu=None):  # o=(kind,v,adr,rid); returns (v,rcm,pk),cm,c,mu
    ad = H('ad', f, N, j)
    if o[0] == 'own':
        k = F(A['chg'], 'note', ad)
        pk = H('pk', A['ow'], F(k, 'bl'))
        c = None
    else:
        mu = mu or F(A['ovk'], 'seed', ad, o[2])
        pk = o[2][0]
        k = H('note', mu, ad, o[2])
        c = H('dkct', o[2], mu, ad)
    rcm = F(k, 'rcm', pk, o[1], f)
    return (o[1], rcm, pk), H('cm', o[1], f, rcm, pk), c, mu


CL = (0, 0, 0, 0, 0)


def R(x, w, tree, g, mu=()):
    i, m, h = x['i'], x['m'], x['h']
    L = x['L']
    words = [o[1] for o in w['op'].values()] + [z for a in w['act'] for z in (a['n']['v'], a['n']['amt'], a['o'][0])]
    words += [z for a in w['act'] for z in (a['t'], *(a['sc'] or ()), *(a['row'] or ())[:1])]
    if (len(w['act']) != 2 and 'acts' not in mu) or (any(type(z) is not int for z in words) and 'ints' not in mu):
        return False
    pe = (1, (i - 1) % m)
    ne = (1, i)
    if pe in L:
        s, u, st = w['op'][pe]
        if H('lk', s, u, st) != L[pe] or not 0 <= u < M:
            return False
        if i == 0 and st != CL and 'wrap' not in mu:
            return False
    else:
        u, st = (1 << 62 if g == 0 else 0), CL
    if i == 0:
        u -= x['pub']
    op, sc, pol, nd, la = st
    for j, a in enumerate(w['act']):
        ai = 2 * i + j
        n = a['n']
        pa = H('pol', a['t'], H('kr', a['lv']))
        if not (1 <= a['t'] <= 15 and 0 <= n['amt'] <= n['v'] < V) or nf(a['nk'], pa, n) != x['nf'][j]:
            return False
        val = n['v'] - n['amt']
        if val and tree.get(lam(H('ow', a['nk'], pa), n), 1 << 40) > h:
            return False
        v, rcm, pk = a['o']
        if not 0 <= v < V or H('cm', v, x['nf'][j], rcm, pk) != x['cm'][j]:
            return False
        if not op:
            sc = a['sc']
            if sc[0] != ai or not a['sw']:
                return False
        if ai > sc[1] or not h + 64 <= sc[2] <= h + 1216 or (ai == 0 and not x['phi'] <= sc[3] <= v):
            return False
        if a['sw']:
            if nd:
                return False
            pol, nd, la = pa, a['t'], 0
        elif pa != pol:
            return False
        if a['row']:
            ix, ak, sg = a['row']
            if not (nd > 0 and a['lv'][ix] == H('pl', ak) and ix + 1 > la and vf(ak, H('msg', x['sh'], sc), sg)):
                return False
            la, nd = ix + 1, nd - 1
        if ai == sc[1]:
            if nd:
                return False
            op, sc, pol, la = 0, 0, 0, 0
        else:
            op = 1
        u += val - v
        if g == 0 and not 0 <= u < 1 << 63:
            return False
    for e in L:
        if e[0] > 1:
            s, f = w['op'][e]
            if H('ch', s, f) != L[e]:
                return False
            u += -f if e[1] == i else f
    if g:
        u %= M
    if i == m - 1 and op and 'wrap' not in mu:
        return False
    if ne in L:
        s = w['op'][ne][0]
        return L[ne] == H('lk', s, u, (op, sc, pol, nd, la))
    return u == (1 << 62 if g == 0 else 0)


def sigh(dg, pub):
    return H('sh', len(dg), dg, pub)


def dig(c):
    return H('cell', c)


def pair(x):  # V1: two digests
    return type(x) in (list, tuple) and len(x) == 2 and all(type(y) is bytes and len(y) == 32 for y in x)


def valid(tx, ch, t, mu=()):
    m = len(tx['c'])
    g = ch['g']
    h = tx['h']
    if not 1 <= m <= 1 << 11 and 'cells' not in mu:
        return False
    if not all(len(c) == 4 and pair(c[0]) and pair(c[1]) for c in tx['c']) and 'fields' not in mu:
        return False
    if (type(tx['pub']), type(h)) != (int, int) and 'ints' not in mu:
        return False
    if sorted(tx['L']) != sorted(edges(m, g)) or h % 8 or not t - 64 <= h <= t - 11 or abs(tx['pub']) >= V:
        return False
    fs = [f for c in tx['c'] for f in c[0]]
    if len(set(fs)) < len(fs) or any(f in ch['nf'] for f in fs):
        return False
    sh = sigh([dig(c) for c in tx['c']], tx['pub'])
    return all(
        R(
            dict(
                i=i,
                m=m,
                h=h,
                phi=2 * m * B,
                pub=tx['pub'],
                sh=sh,
                nf=c[0],
                cm=c[1],
                L={e: l for e, l in tx['L'].items() if i in (e[1], (e[1] + e[0]) % m)},
            ),
            tx['w'][i],
            ch['tree'],
            g,
            mu,
        )
        for i, c in enumerate(tx['c'])
    )


def mine(tx, ch, t):
    if not valid(tx, ch, t):
        return False
    ch['nf'].update(f for c in tx['c'] for f in c[0])
    ch['txs'].append(tx)
    return True


def chain(g):
    return dict(g=g, tree={}, nf=set(), txs=[])


def coin(rn, ch, A, v, h=0):
    n = dict(v=v, amt=0, rho=rn.randbytes(32), rcm=rn.randbytes(32), bl=rn.randbytes(32))
    ch['tree'][lam(A['ow'], n)] = h
    return n


# ---------- session: write-once record S; every step is a pure function of (S, apr, messages, chain)
def own(lay, i):
    return [q for q, (a, b) in enumerate(lay['run']) if a <= i <= b][0]


def cross(lay):
    m = lay['m']
    o = {}
    for e in edges(m, lay['g']):
        p, q = own(lay, e[1]), own(lay, (e[1] + e[0]) % m)
        if p != q:
            o.setdefault(frozenset((p, q)), e)
    return o


def hello(A, hk, plan, lay, p, z, mu=(), tip=None):
    if tip is not None:
        hn = (tip - 10) // 8 * 8
        need(lay['h0'] in (hn, hn - 8), 'h0')
    k = len(lay['run'])
    if lay['mode'] == 'blind' and 'nostrict' not in mu:
        need(len(cross(lay)) == k * (k - 1) // 2, 'strict')
    V0 = H('plan', HOST['par'], lay, p, A['ow'], plan)
    r0 = xor(F(hk, 'hello', 1, F(z, 'id'), V0), F(z, 'hello', 2, F(hk, 'id'), V0))
    n = F(r0, 'n')
    return dict(A=A, plan=plan, lay=lay, p=p, r0=r0, par=HOST['par']), (
        n,
        kg(F(r0, 'kg'))[0] if lay['mode'] == 'blind' else 0,
    )


def order_ok(ins, outs):
    tk = lambda a: ins[a] if isinstance(ins[a], tuple) else None
    have = {tk(a) for a in range(len(ins))}
    return all(
        (tk(a) is None or o[0] != 'pay' or tuple(o[2:4]) == tk(a))
        and (o[0] != 'pay' or o[3] is None or tuple(o[2:4]) not in have or tuple(o[2:4]) in (tk(a), tk(a ^ 1)))
        for a, o in enumerate(outs)
    )


def sidof(lay, rho):
    return H('sid', HOST['par'], lay, [(F(a[0], 'id'), a[1]) for a in rho])


def encs(g, rho, p):
    return {q: enc(rho[q][1], F(g, 'enc', q)) for q in range(len(rho)) if q != p}


def build(S, rho, mu=()):
    need(S['par'] == HOST['par'] or 'anypar' in mu, 'par')
    if 'file' in S:
        D, cs, ops, g, sid, K = S['file']
        if 'anysid' not in mu:
            need(sidof(S['lay'], rho) == sid, 'sid')
            return S['file']
        K = encs(g, rho, S['p']) if K else K
        return dict(D, ct={q: K[q][0] for q in K}), cs, ops, g, sidof(S['lay'], rho), K
    A, plan, lay, p, r0 = (S[x] for x in ('A', 'plan', 'lay', 'p', 'r0'))
    bl = lay['mode'] == 'blind'
    need(
        len(rho) == len(lay['run'])
        and rho[p] == (F(r0, 'n'), kg(F(r0, 'kg'))[0] if bl else 0)
        and len({a[0] for a in rho}) == len(rho)
        and (not bl or len({a[1] for a in rho}) == len(rho)),
        'rho',
    )
    sid = sidof(lay, rho)
    r = F(r0, 'draft', 0 if 'nosid' in mu else sid)
    g = F(r, 'glue')
    lo, hi = lay['run'][p]
    ins = list(plan['ins']) + [None] * (2 * (hi - lo + 1) - len(plan['ins']))
    R_ = random.Random(F(r, 'ord'))
    R_.shuffle(ins)
    for _ in range(0 if 'badord' in mu else 2000):  # uniform order among those the token rules allow
        if order_ok(ins, plan['outs']):
            break
        R_.shuffle(ins)
    cs = []
    ops = []
    for i in range(lo, hi + 1):
        N = F(r, 'N', i, n=24)
        f = []
        cm = []
        c = F(r, 'fill', i)
        for j in (0, 1):
            x = ins[2 * (i - lo) + j]
            n = dummy(A, N, j) if x is None else token(A, *x) if isinstance(x, tuple) else x
            o = plan['outs'][2 * (i - lo) + j]
            f.append(nf(A['nk'], A['pol'], n))
            oo, cc, ct, m_ = outp(A, o, f[j], N, j)
            cm.append(cc)
            c = ct or c
            ops.append(dict(n=n, tok=x if isinstance(x, tuple) else None, out=o, o=oo, mu=m_))
        cs.append((f, cm, N, c))
    K = encs(g, rho, p) if bl else {}
    return dict(dg=[dig(c) for c in cs], pub=plan.get('pub', 0), ct={q: K[q][0] for q in K}), cs, ops, g, sid, K


def cache(S, rho):  # the cache file: no r0 and no r
    return dict({x: S[x] for x in ('A', 'plan', 'lay', 'p', 'par')}, file=build(S, rho), dk=kg(F(S['r0'], 'kg'))[1])


def draft(S, rho, mu=()):
    return build(S, rho, mu)[0]


def scope(S):
    lo, hi = S['lay']['run'][S['p']]
    return (2 * lo, 2 * hi + 1, S['lay']['D'], S['plan'].get('cap', 0))


def shof(Ds):
    return sigh([d for D in Ds for d in D['dg']], Ds[0]['pub'])


# approval with tokens and seen lines; A1: a second reference, used where an action has ref = 1
def device(A0, ix, dg, pub, cells, sc, ops, seen, co, mu=(), A1=None):
    lo, hi, D, cap = sc
    need(all(type(z) is int for z in sc) and 0 <= lo <= hi < 2 * len(dg) and (lo == 0 or cap == 0))
    inn = kept = 0
    named = []
    T = []
    G = []
    left = [0, 0]
    for a in range(lo, hi + 1):
        c = cells[a // 2]
        j = a % 2
        o = ops[a]
        ref = o.get('ref', 0)
        need(ref in (0, 1))
        A = (A0, A1)[ref]
        need(dig(c) == dg[a // 2] and nf(A['nk'], A['pol'], o['n']) == c[0][j])
        val = o['n']['v'] - o['n']['amt']
        inn += val
        left[ref] += val
        if o['tok']:
            need(o['n'] == token(A, *o['tok']) and ((*o['tok'][1], 1)[2] == HOST['fmt'] or 'anyfmt' in mu), 'format')
            T.append(o['tok'])
        elif val == 0 and 'anyzero' not in mu:
            need(o['n'] == dummy(A, c[2], j), 'zero')
        oo, cm, ct, _ = outp(A, o['out'], c[0][j], c[2], j)
        need(cm == c[1][j] and (ct is None or (j == 1 and ct == c[3])))
        if ct is None:
            kept += oo[0]
            left[ref] -= oo[0] - cap * (a == 0)
        else:
            named.append((code(*o['out'][2:4]), oo[0]))
            if o['out'][3] is not None:
                G.append(o['out'][2:4])
        if a == 0:
            need(o['out'][0] == 'own' and o['out'][1] >= cap)
            kept -= cap
    need(A1 is None or min(left) >= 0 and (not T or 'tworefs' in mu), 'refs')
    if 'freecode' not in mu:
        need(
            all(x in T for x in G)
            and len(set(G)) == len(G)
            and not any(ops[a]['out'][2] == x[0] for a in range(lo, hi + 1) for x in T if x not in G),
            'code',
        )
    need('nowindow' in mu or all(x[1][0] - W <= D <= x[1][0] for x in T if x in G), 'window')
    if 'freecode' not in mu:
        for a in range(lo, hi + 1):
            o = ops[a]['out']
            p_ = o[0] == 'pay'
            need(not (ops[a]['tok'] and p_) or tuple(o[2:4]) == tuple(ops[a]['tok']), 'token cell')
            need(
                not (p_ and o[3] is not None)
                or tuple(o[2:4]) in [tuple(ops[b]['tok']) for b in (a, a ^ 1) if b in ops and ops[b]['tok']],
                'code cell',
            )
    sn = []
    need(len({x[0] for x in seen}) == len(seen) or 'seentwice' in mu, 'seen')
    for a, c, o, m_ in seen:
        need((type(a) is int and a % 2 == 1 and 0 <= a < 2 * len(dg)) or 'seenplace' in mu, 'seen place')
        oo, cm, ct, _ = outp(None, o, c[0][1], c[2], 1, m_)
        need(dig(c) == dg[a // 2] and cm == c[1][1] and ct == c[3] and not lo <= a <= hi)
        sn.append((code(o[2], None), o[1]))
    scr = dict(
        ban=A0['pol'],
        named=sorted(named),
        cancel=sorted(code(*x) for x in T if x not in G),
        rest=inn - kept - sum(v for _, v in named) - cap - (pub if lo == 0 else 0),
        seen=sorted(sn),
        D=D,
    )
    msg = H('msg', sigh(dg, pub), sc)
    return (scr, sign(A0['sd'][ix], msg, co)) + ((sign(A1['sd'][0], msg, co),) if A1 else ())


def press(S, rho, Ds, rn, user=None, seen=(), mu=(), quo=None):
    D, cs, ops, *_ = build(S, rho, mu)
    lo = S['lay']['run'][S['p']][0]
    apr = {}
    for ix in quo or S['plan']['quo']:
        scr, s = device(
            S['A'],
            ix,
            [d for X in Ds for d in X['dg']],
            Ds[0]['pub'],
            {lo + i: c for i, c in enumerate(cs)},
            scope(S),
            {2 * lo + a: o for a, o in enumerate(ops)},
            seen,
            rn.randbytes(8),
            mu,
        )
        need(user is None or user(scr), 'user')
        apr[ix] = s
    return apr


def opn(S, apr, rho, Ds, mu=()):
    D, cs, ops, g, sid, K = build(S, rho, mu)
    p = S['p']
    lay = S['lay']
    need(len(Ds) == len(lay['run']) and D == Ds[p], 'draft')
    need(all(len(X['dg']) == b - a + 1 for X, (a, b) in zip(Ds, lay['run'])), 'draft')
    sh = shof(Ds)
    ctx = H('ctx', sid, Ds)
    if 'nogate' not in mu:
        need(
            ('freeq' in mu or sorted(apr) == S['plan']['quo'])
            and len(apr) == S['A']['t']
            and all(vf(S['A']['ak'][x], H('msg', sh, scope(S)), apr[x]) for x in apr),
            'gate',
        )
    dk = S.get('dk') or kg(F(S['r0'], 'kg'))[1]
    k = lambda q, *t: xor(F(K[q][1], ctx, p, q, *t), F(dec(dk, Ds[q]['ct'][p]), ctx, q, p, *t))
    v = sum(o['n']['v'] - o['n']['amt'] - o['o'][0] for o in ops) - (D['pub'] if p == 0 else 0)
    fl = {}
    z = v
    if lay['mode'] == 'blind':
        for pq, e in cross(lay).items():
            if p in pq:
                (q,) = pq - {p}
                fl[e] = I(k(q, 'r'))
                z += -fl[e] if own(lay, e[1]) == p else fl[e]
    return cs, ops, g, sh, ctx, k, z % M, fl


def mask(S, apr, rho, Ds, mu=()):
    *_, k, z, fl = opn(S, apr, rho, Ds, mu)
    p = S['p']
    return {q: siv(k(q, 'z', p), z) for q in range(len(rho)) if q != p}


def release(S, apr, rho, Ds, zs, h, ver, ch, tip, fresh=b'', mu=()):
    cs, ops, glue, sh, ctx, k, z, fl = opn(S, apr, rho, Ds, mu)
    p = S['p']
    lay = S['lay']
    A = S['A']
    m, g = lay['m'], lay['g']
    n = len(rho)
    bl = lay['mode'] == 'blind'
    Z = [z if q == p else unsiv(k(q, 'z', q), zs[q]) for q in range(n)] if bl else [a % M for a in lay['net']]
    need(Z[p] == z and sum(Z) % M == 0, 'sum')
    hn = (tip - 10) // 8 * 8
    need(
        h in (hn, hn - 8)
        and h >= lay['h0']
        and h + 64 <= lay['D']
        and not any(f in ch['nf'] for c in cs for f in c[0]),
        'h',
    )
    y = H('y', ctx, Z, h, ver)
    lo, hi = lay['run'][p]
    n0 = rho[0][0]
    E = edges(m, g)
    off = (1 << 62) if g == 0 else 0 if bl or m < 3 else I(F(n0, 'off', y))

    def salt(e):
        a, b = own(lay, e[1]), own(lay, (e[1] + e[0]) % m)
        return (
            F(glue, 'lk', y, e, fresh if 'freshown' in mu else 0)
            if a == b
            else k(a + b - p, 'salt', y, e) if bl else F(n0, 'salt', y, e)
        )

    pe = (1, (lo - 1) % m)
    u = (off + fl.get(pe, 0) + sum(Z[:p])) % M
    st = CL
    q = sorted(apr)
    sc = scope(S)
    L = {}
    w = {}
    nd, la = A['t'], 0
    for i in range(lo, hi + 1):
        op = {}
        e = (1, (i - 1) % m)
        if e in E:
            op[e] = (salt(e), u, st)
            L[e] = H('lk', *op[e])
        if i == 0:
            u -= Ds[0]['pub']
        act = []
        for j in (0, 1):
            o = ops[2 * (i - lo) + j]
            row = None
            if nd:
                ix = q[A['t'] - nd]
                row = (ix, A['ak'][ix], apr[ix])
                nd -= 1
                la = ix + 1
            act.append(
                dict(t=A['t'], lv=A['lv'], nk=A['nk'], n=o['n'], o=o['o'], sc=sc, sw=2 * i + j == sc[0], row=row)
            )
            u += o['n']['v'] - o['n']['amt'] - o['o'][0]
        for e in E:
            if e[0] > 1 and i in (e[1], (e[1] + e[0]) % m):
                f = fl.get(e, 0)
                op[e] = (salt(e), f)
                L[e] = H('ch', *op[e])
                u += -f if e[1] == i else f
        u %= M
        st = CL if i == hi else (1, sc, A['pol'], nd, la)
        e = (1, i)
        if e in E:
            op[e] = (salt(e), u, st)
            L[e] = H('lk', *op[e])
        w[i] = dict(act=act, op=op)
    return cs, L, w, F(n0, 's', ctx, h, ver, n=16)


def finish(rel, Ds, h):
    L = {}
    w = {}
    for c, l, x, s in rel:
        w.update(x)
        need(s == rel[0][3])
        for e in l:
            need(L.setdefault(e, l[e]) == l[e], 'tag')
    return dict(c=[c for r in rel for c in r[0]], L=L, w=w, h=h, s=rel[0][3], pub=Ds[0]['pub'])


def run(Ss, rho, rn, ch, tip, ver=b'', users=None, mu=(), seen=None, aprs=None):
    n = len(Ss)
    Ds = [draft(S, rho, mu) for S in Ss]
    ap = aprs or [press(S, rho, Ds, rn, users and users[p], (seen or {}).get(p, ()), mu) for p, S in enumerate(Ss)]
    ms = [mask(S, ap[p], rho, Ds, mu) if S['lay']['mode'] == 'blind' else {} for p, S in enumerate(Ss)]
    h = (tip - 10) // 8 * 8
    rel = [
        release(S, ap[p], rho, Ds, {q: ms[q].get(p) for q in range(n)}, h, ver, ch, tip, rn.randbytes(8), mu)
        for p, S in enumerate(Ss)
    ]
    return finish(rel, Ds, h), Ds, ap, ms


def mkplan(rn, ch, A, cells, net, first, m, pays=(), toks=(), nin=None, pub=0, ins=None):
    cap = 2 * m * B if first else 0
    outs = []
    tot = 0
    for i in range(cells):
        v = rn.randrange(cap, cap + 10**6) + max(0, -net - pub) * (i == 0)
        o = ('pay',) + tuple(pays[i]) if i < len(pays) else ('own', rn.randrange(1000), 0, None)
        outs += [('own', v, 0, None), o]
        tot += v + o[1]
    tot += net + pub
    if ins is None:
        nin = nin or rn.randint(1, 2 * cells - len(toks))
        c = [0] + sorted(rn.sample(range(1, tot), nin - 1)) + [tot]
        ins = [coin(rn, ch, A, c[x + 1] - c[x]) for x in range(nin)]
    else:
        outs[0] = ('own', outs[0][1] + sum(x['v'] for x in ins) - tot, 0, None)
    return dict(
        ins=list(ins) + list(toks), outs=outs, cap=cap, pub=pub, quo=sorted(rn.sample(range(len(A['ak'])), A['t']))
    )


def layout(g, run, mode, net=None, D=176, h0=80):
    return dict(g=g, m=run[-1][1] + 1, run=run, mode=mode, net=net if mode == 'open' else None, D=D, h0=h0)


def sess(rn, As, plans, lay, mu=(), tip=None):
    x = [hello(A, rn.randbytes(32), plans[p], lay, p, rn.randbytes(32), mu, tip) for p, A in enumerate(As)]
    return [a for a, _ in x], [b for _, b in x]
