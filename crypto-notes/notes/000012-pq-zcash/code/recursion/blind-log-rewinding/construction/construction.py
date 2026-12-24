# Toy of the construction: real Merkle trees, four rounds, characteristic 2; columns, gates and seal ideal; extractor by
# reruns.
# modes: honest, shared (two chains on shared ticks), rules (each format rule kept and deleted; 'free', that successors
# are not capped, is a completeness test, in which the honest proof should be accepted), fuzz, walk (hostile scripts)
import hashlib, sys, random


def H(*a):
    return hashlib.blake2b(repr(a).encode(), digest_size=12).hexdigest()


class F:
    def __init__(s, m):
        s.m = m
        s.q = 1 << m
        p = (1 << m) | 9
        s.e = [0] * (2 * s.q)
        s.l = [0] * s.q
        x = 1
        for i in range(s.q - 1):
            s.e[i] = x
            s.l[x] = i
            x <<= 1
            if x >> m:
                x ^= p
        for i in range(s.q - 1, 2 * s.q):
            s.e[i] = s.e[i - s.q + 1]

    def mul(s, a, b):
        return 0 if a == 0 or b == 0 else s.e[s.l[a] + s.l[b]]

    def div(s, a, b):
        return 0 if a == 0 else s.e[s.l[a] - s.l[b] + s.q - 1]

    def h(s, *a):
        return int(H(*a), 16) % s.q


K = None
MUT = set()  # deleted rules
STORE = {}
COMM = {}
B = 2
NP = 4  # places in a cohort, by default


def tree(L, d):
    L = [H('l', x) for x in L] + [H('e')] * ((1 << d) - len(L))
    T = [L]
    while len(L) > 1:
        L = [H(L[i], L[i + 1]) for i in range(0, len(L), 2)]
        T.append(L)
    return T


def path(T, j):
    return tuple(T[l][(j >> l) ^ 1] for l in range(len(T) - 1))


def climb(x, j, p):
    y = H('l', x)
    for l, s in enumerate(p):
        y = H(s, y) if (j >> l) & 1 else H(y, s)
    return y


def bil(a, W, b):
    r = 0
    for i in range(2):
        for j in range(3):
            r ^= K.mul(K.mul(a[i], W[3 * i + j]), b[j])
    return r


def gam(rid, lam):
    return (K.h('g0', rid, lam) or 1, K.h('g1', rid, lam) or 1)


def nat(rid, co):
    g = gam(rid, co[1][2])
    return K.mul(g[0], co[2]) ^ g[1]


VOID = {'id': 'void', 'ty': 'void'}


def dig(L):
    return H('z', tuple(sorted(L)))


def slice_ok(sl):
    R, j, b = sl[:3]
    if R['ty'] == 'void':
        return R['id'] == 'void'
    try:
        return Check(R, j, b)
    except (TypeError, KeyError, IndexError):
        return False


def phi(ty, z, wit):
    op, lst, cl, aux, sl = wit['op'], wit['lst'], wit['cl'], wit['aux'], wit['sl']
    if z != dig(lst):
        return False
    have = []
    for c, s in enumerate(sl):
        R, j, b = s[:3]
        if R['ty'] == 'N':
            if b['t1'][0] != dig(cl[c]):
                return False
            have += cl[c]
    if op == 'pay':
        have.append(('X', H('x', aux)))
    if op == 'fact':
        A, i, p, fl = aux
        if climb(dig(fl), i, p) != A:
            return False
        have += list(fl) + [('A', A)]
    if not set(lst) <= set(have):
        return False
    return 'export' in MUT or all(t in lst for t in have if t[0] == 'A')


def gates(ty, z, W, lam):  # ideal: S orthogonal to Gamma(declared row) iff slice and phi hold
    wit = STORE[W]
    key = (ty, z, W)
    if key not in wit['memo']:
        wit['memo'][key] = [phi(ty, z, wit) and slice_ok(s) for s in wit['sl']]
    o = []
    for c, s in enumerate(wit['sl']):
        if wit['memo'][key][c]:
            g = gam(H(sorted((k, repr(v)) for k, v in s[0].items())), lam)
            o.append((g[1], g[0]))
        else:
            o.append((K.h('j', W, c, lam) or 1, 0 if wit.get('flag') else K.h('k', W, c, lam) or 1))
    return o


def full(R):
    return H(sorted((k, repr(v)) for k, v in R.items()))


def Check(R, j, b):
    t = b['t1']
    tau = t
    co = R['co']
    for i in range(4):
        if i:
            tau = (tau, b['m'][i])
        ji = b['js'][i] if 'tie' in MUT else j
        if not (0 <= ji < R['n']) or climb(H(tau), R['off'][i] + ji, b['p'][i]) != R['k'][i]:
            return False
    jw = b['js'][4] if 'tie' in MUT else j
    if climb(b['om'], jw, b['pw']) != R['wr']:
        return False
    W = COMM[t[2]]
    if bil(co[1][0], W, co[1][1]) != b['om']:
        return False
    S = gates(R['ty'], t[0], W, co[1][2])
    xi = co[2]
    for c, (J, s) in enumerate(zip(b['m'][2], S)):
        nv, ix, p = b['nv'][c]
        if R['ty'] == 'N':
            if 'ptr' not in MUT:
                ix = t[1][c]
            if climb(nv, ix, p) != R['nu'] or ('range' not in MUT and ix >> len(p)):
                return False
        if J[1] != 0 or J[0] ^ K.mul(J[2], K.mul(xi, xi)) != K.mul(nv, s[0] ^ K.mul(s[1], xi)):
            return False
    return len(b['m'][2]) == len(S) == 2


class Run:
    def __init__(s, seed, pre=None, at=None, pt=None, ns=None):
        s.seeds = (pre.seeds if pre else [(-1, seed)])[:]
        if pre:
            s.seeds = [x for x in s.seeds if x[0] < at] + [(at, ns)]
        s.force = dict((k, v) for k, v in pre.force.items() if k < at) if pre else {}
        if pre:
            s.force[at] = pt
        s.nq = 0
        s.c = 0
        s.tab = {}
        s.T = {}
        s.acc = {}
        s.rows = {}
        s.nuT = {}
        s.wl = {}
        s.succ = {}
        s.anch = {}
        s.facts = []
        s.tops = []
        s.pub = []
        s.W = {}

    def sd(s, i):
        return [x[1] for x in s.seeds if x[0] <= i][-1]

    def rnd(s, n=1 << 60):
        s.c += 1
        return int(H(s.sd(s.nq - 1), 'r', s.c), 16) % n

    def G(s, q):
        if q not in s.tab:
            i = s.nq
            s.nq += 1
            sd = H(s.sd(i), i)
            g = 0 if i in s.force else int(sd, 16) % (1 << B)
            s.tab[q] = (g, sd, i)
        return s.tab[q]

    def coin(s, lk, ci, r):
        i = s.T[lk]['i']
        if r == 1:
            a = ([K.h(lk, ci, 'a', u) for u in range(2)], [K.h(lk, ci, 'b', u) for u in range(3)])
            if s.force.get(i) and s.force[i][0] == ci:
                a = s.force[i][1]
            return (tuple(a[0]), tuple(a[1]), K.h(lk, ci, 'l'))
        return K.h(lk, ci, 'c')

    def tick(s, hd, posts, w, sealed):  # hd: tuple of (ty,r,n,off,pred,adm,x)
        T = tree(posts, 3)
        wq = tuple((ci, tree(v, 2)[-1][0] if sealed else tuple(v)) for ci, v in w.items())
        n = 0
        while 1:
            q = (hd, T[-1][0], sealed, wq, n)
            g, lk, i = s.G(q)
            n += 1
            if g == 0:
                break
        s.T[lk] = dict(q=q, i=i)
        s.W[lk] = w
        return lk, T

    def row(s, key):  # key=(lk,ci) of last class
        if key in s.rows:
            return s.rows[key]
        ch = [key]
        for r in (3, 2, 1):
            ch.insert(0, s.T[ch[0][0]]['q'][0][ch[0][1]][4])
        cl = [s.T[a]['q'][0][b] for a, b in ch]
        co = tuple(s.coin(a, b, r) for r, (a, b) in enumerate(ch))
        q3 = s.T[ch[2][0]]['q']
        wv = dict(q3[3])[ch[2][1]]
        wr = wv if q3[2] else tree(wv, 2)[-1][0]
        adm = cl[3][5] if 'adm' in MUT and cl[3][5] else cl[0][5]
        L = [nat(full(VOID), co)] + [nat(full(s.row(k)), co) for k in adm]
        d = max(1, (len(L)).bit_length())
        L += [0 if 'pad' in MUT else L[0]] * ((1 << d) - len(L))
        nt = tree(L, d)
        s.nuT[key] = (L, nt, adm)
        R = dict(
            id=key,
            ty=cl[0][0],
            n=cl[0][2],
            off=tuple(c[3] for c in cl),
            k=tuple(s.T[a]['q'][1] for a, b in ch),
            co=co,
            wr=wr,
            nu=nt[-1][0],
            ch=tuple(ch),
        )
        s.rows[key] = R
        return R

    def block(s, tops, extra=(), hide=()):  # V
        new = {}
        st = [k for (k, j, b, l) in tops] + list(extra)
        st = [k[0] for k in st]
        while st:
            lk = st.pop()
            if lk in s.acc or lk in new:
                continue
            if lk not in s.T:
                return False
            new[lk] = 1
            for c in s.T[lk]['q'][0]:
                st += ([c[4][0]] if c[4] else []) + [a[0] for a in c[5]]
        su = {}
        wl = {}
        for lk in new:
            q = s.T[lk]['q']
            end = 0
            for ci, c in enumerate(q[0]):
                if c[3] < end:
                    return False
                end = c[3] + c[2]
                if c[1]:
                    p = s.T[c[4][0]]['q'][0][c[4][1]]
                    if (p[0], p[1] + 1, p[2]) != c[:3]:
                        return False
                if any(s.T[a]['q'][0][b][1] != 3 for a, b in c[5]):
                    return False
                if c[1] == 2:
                    su.setdefault(c[4], []).append((lk, ci))
                    # without free successors, one a class
                    if 'free' in MUT and len(su[c[4]]) + len(s.succ.get(c[4], [])) > 1:
                        return False
                    if q[2] and lk in hide:
                        if 'seal' not in MUT:
                            return False
                    else:
                        wl[(lk, ci)] = s.W[lk][ci]
        out = []
        for k, j, b, l in tops:
            R = s.row(k)
            if R['ty'] != 'N' or not Check(R, j, b) or b['t1'][0] != dig(l):
                return False
            for t in l:
                if t[0] == 'A' and t[1] not in s.anch:
                    return False
                if t[0] == 'X':
                    out.append(t[1])
        s.acc.update(new)
        s.wl.update(wl)
        for k, v in su.items():
            s.succ.setdefault(k, []).extend(v)
        s.tops += tops
        s.pub += out
        s.facts += [b['t1'][0] for k, j, b, l in tops]
        T = tree(s.facts, 4)
        s.anch[T[-1][0]] = T
        s.A = T
        return True

    def cohort(s, *a, **k):
        return s.pipe([(0, s.gco(*a, **k))], k.get('sealed', False))[0]

    def pipe(s, gs, sealed):
        out = {}
        cur = {}
        t = 0
        while len(out) < len(gs):
            for u, (st, g) in enumerate(gs):
                if st == t:
                    if callable(g):
                        g = g(out)
                        gs[u] = (st, g)
                    cur[u] = next(g)
            us = sorted(cur, key=lambda u: cur[u][0][3])
            posts = [s.rnd() for _ in range(8)]
            w = {}
            for ci, u in enumerate(us):
                cl, ps, ww = cur[u]
                posts[cl[3] : cl[3] + len(ps)] = ps
                if ww:
                    w[ci] = ww[0]
            lk, T = s.tick(tuple(cur[u][0] for u in us), posts, w, sealed)
            t += 1
            for ci, u in enumerate(us):
                try:
                    cur[u] = gs[u][1].send((lk, T, ci))
                except StopIteration as e:
                    out[u] = e.value
                    del cur[u]
        return out

    def gco(s, ty, jobs, adm, n=NP, sealed=False, x=None, off=0, rival=0, lateadm=None):
        # job: dict(op,lst,cl,aux,sl,chi,cheat)
        P = []
        for jb in jobs:
            W = tuple(s.rnd(K.q) for _ in range(6))
            jb['memo'] = {}
            STORE[W] = jb
            rt = H(W, s.rnd())
            COMM[rt] = W
            z = dig(jb['lst'])
            P.append(dict(W=W, t1=(z, tuple(jb['chi']), rt), m=[0, s.rnd(), 0, s.rnd()], p=[], jb=jb))
        pred = None
        co = []
        riv = []
        for r in range(4):
            w = {}
            if r == 2:
                wv = [s.rnd(K.q) for _ in range(n)]
                for j, p in enumerate(P):
                    p['om'] = bil(co[1][0], p['W'], co[1][1])
                    ch = p['jb'].get('cheat')
                    p['jw'] = j
                    if ch == 'move':
                        p['jw'] = len(P) + s.rnd(n - len(P))
                    wv[p['jw']] = p['om'] if ch != 'badw' else p['om'] ^ 1
                    S = gates(ty, p['t1'][0], p['W'], co[1][2])
                    Js = []
                    for c, sv in enumerate(S):
                        g = gam(full(p['jb']['sl'][c][0]), co[1][2])
                        J = [K.mul(g[1], sv[0]), K.mul(g[0], sv[0]) ^ K.mul(g[1], sv[1]), K.mul(g[0], sv[1])]
                        if J[1]:
                            if ch == 'zero':
                                J = [0, 0, 0]
                            elif ch == 'early':
                                J = [K.mul(p['jb']['nv0'], sv[0]), 0, 0]
                            else:
                                r1 = s.rnd(K.q - 1) + 1
                                r2 = s.rnd(K.q - 1) + 1
                                u = K.div(J[1], (r1 ^ r2) or 1)
                                J = [J[0] ^ K.mul(u, K.mul(r1, r2)), 0, J[2] ^ u]
                        Js.append(tuple(J))
                    p['m'][2] = tuple(Js)
                    p['S'] = S
                w = {0: wv}
                for _ in range(rival):
                    riv.append(
                        (
                            s.tick(
                                ((ty, 2, n, off, pred, (), x),), [s.rnd()], {0: [s.rnd(K.q) for _ in range(n)]}, sealed
                            )[0],
                            0,
                        )
                    )
            for p in P:
                p['tau'] = p['t1'] if r == 0 else (p['tau'], p['m'][r])
            a = tuple(adm) if r == 0 else ()
            if r == 3 and lateadm:
                p = P[0]
                sv = p['S'][0]
                J = p['m'][2][0]
                xi = co[2]
                den = sv[0] ^ K.mul(sv[1], xi)
                need = K.div(J[0] ^ K.mul(J[2], K.mul(xi, xi)), den or 1)
                a = tuple([k for k in lateadm if nat(full(s.row(k)), co) == need][:1])
            lk, T, ci = yield ((ty, r, n, off, pred, a, x), [H(p['tau']) for p in P], w)
            if r == 2:
                wT = tree(wv, 2)
                l3 = lk
            for j, p in enumerate(P):
                p['p'].append(path(T, off + j))
            pred = (lk, ci)
            co.append(s.coin(lk, ci, r))
        s.row(pred)
        L, nt, _ = s.nuT[pred]
        out = []  # row fills nuT
        for j, p in enumerate(P):
            nv = []
            for c, sv in enumerate(p['S']):
                ix = p['jb']['chi'][c] % len(L)
                # pick the pointer after the challenge; late0: in slot 0 only
                if p['jb'].get('cheat') == 'late' or (p['jb'].get('cheat') == 'late0' and c == 0):
                    J = p['m'][2][c]
                    xi = co[2]
                    for u, v in enumerate(L):
                        if J[0] ^ K.mul(J[2], K.mul(xi, xi)) == K.mul(v, sv[0] ^ K.mul(sv[1], xi)):
                            ix = u
                nv.append((L[ix], ix, path(nt, ix)))
            out.append(
                (
                    pred,
                    j,
                    dict(
                        t1=p['t1'],
                        m=tuple(p['m']),
                        p=tuple(p['p']),
                        js=(j, j, j, j, p['jw']),
                        om=p['om'],
                        pw=path(wT, p['jw']),
                        nv=tuple(nv),
                    ),
                    p['jb']['lst'],
                )
            )
        s.riv = riv
        s.l3 = l3
        return out


V0 = (VOID, 0, 0)


def job(s, op, ch, adm, aux=None, keep=None, **kw):
    sl = [(s.row(o[0]), o[1], o[2]) for o in ch] + [V0] * (2 - len(ch))
    cl = [o[3] for o in ch] + [[]] * (2 - len(ch))
    lst = []
    for o in ch:
        lst += o[3]
    if op == 'pay':
        lst.append(('X', H('x', aux)))
    if op == 'fact':
        lst += list(aux[3]) + [('A', aux[0])]
    lst = sorted(set(lst))
    if keep:
        lst = [t for t in lst if keep(t)]
    d = dict(op=op, lst=lst, cl=cl, aux=aux, sl=sl, chi=[adm.index(o[0]) + 1 for o in ch] + [0] * (2 - len(ch)))
    d.update(kw)
    return d


def Ext(prog, run, nu=12, cap=4000):
    seen = {}
    st = [(k, j, b) for k, j, b, l in run.tops]
    dr = 0
    while st:
        k, j, b = st.pop()
        R = run.row(k)
        u = (R['ch'][0], j)
        if u in seen:
            if seen[u] != b['t1']:
                return 'coll', dr, len(seen)
            continue
        seen[u] = b['t1']
        lk, ci = R['ch'][1]
        at = run.T[lk]['i']
        a0, b0, _ = R['co'][1]
        o1 = {}
        o2 = {}
        W = [0] * 6
        for i, l in [(0, None), (1, None), (None, 0), (None, 1), (None, 2)] + [
            (i, l) for i in range(2) for l in range(3)
        ]:
            votes = {}
            pl = {0}
            res = None
            while res is None:
                dr += 1
                if dr > cap:
                    return 'cap', dr, len(seen)
                eta = random.randrange(K.q)
                a = list(a0)
                bb = list(b0)
                if i is not None:
                    a[i] ^= eta
                if l is not None:
                    bb[l] ^= eta
                r2 = Run(0, run, at, (ci, (a, bb)), random.getrandbits(60))
                prog(r2)
                key = [x for x in r2.T if r2.T[x]['i'] == at]
                ws = [r2.wl[y][j] for y in r2.succ.get((key[0], ci), []) if y in r2.wl]
                if not ws:
                    continue
                if eta in pl or len(pl) > nu:
                    return 'miss', dr, len(seen)
                pl.add(eta)
                vs = set(
                    (
                        K.div(w ^ b['om'], eta)
                        if None in (i, l)
                        else K.div(w ^ b['om'] ^ K.mul(eta, o1[i] ^ o2[l]), K.mul(eta, eta))
                    )
                    for w in ws
                )
                for v in vs:
                    if v in votes:
                        res = v
                    votes[v] = 1
            if l is None:
                o1[i] = res
            elif i is None:
                o2[l] = res
            else:
                W[3 * i + l] = res
        wit = STORE.get(tuple(W))
        if not wit or not phi(R['ty'], b['t1'][0], wit):
            return 'invalid', dr, len(seen)
        for cc, sl in enumerate(wit['sl']):
            adm = run.nuT[k][2]
            ix = b['t1'][1][cc]
            tr = run.row(adm[ix - 1]) if 1 <= ix <= len(adm) else VOID
            if tr['ty'] == 'void':
                if sl[0] != VOID:
                    return 'invalid', dr, len(seen)
                continue
            if sl[0] != tr or not Check(tr, sl[1], sl[2]):
                return 'invalid', dr, len(seen)
            st.append((adm[ix - 1], sl[1], sl[2]))
    return 'ok', dr, len(seen)


def honest(depth):
    def prog(s):
        pool = s.cohort('N', [job(s, 'pay', [], [], s.rnd()) for _ in range(2)], [])
        win = [pool[0][0]]
        for d in range(depth):
            t = d % 6
            ex = []
            if t == 0:
                ex = s.cohort('N', [job(s, 'pay', [], [], s.rnd())], [], n=1, x=d)
            if t == 2:
                ex = s.cohort('N', [job(s, 'pay', [], [], s.rnd())], [], sealed=True, off=2)
            adm = win[-3:] + [o[0] for o in ex]
            a, b = pool
            if ex:
                jobs = [job(s, 'n', [a, ex[0]], adm), job(s, 'n', [b], adm)]
            elif t == 1:
                jobs = [job(s, 'n', [a, b], adm), job(s, 'n', [b, a], adm)]
            elif t == 3:
                dr = a[3][s.rnd(len(a[3]))]
                jobs = [job(s, 'n', [a], adm, keep=lambda x: x != dr or x[0] == 'A'), job(s, 'n', [b], adm)]
            elif t == 4 and d % 12 == 4:
                assert s.block([b])
                i = len(s.facts) - 1
                jobs = [
                    job(s, 'fact', [a], adm, (s.A[-1][0], i, path(s.A, i), tuple(b[3]))),
                    job(s, 'pay', [], adm, s.rnd()),
                ]
            else:
                jobs = [job(s, 'n', [a], adm), job(s, 'n', [b], adm)]
            pool = s.cohort('N', jobs, adm, sealed=d % 2 == 1, off=(d % 2) * 4, rival=1 if t == 5 else 0)
            win.append(pool[0][0])
            if t == 5:
                assert s.block([], extra=s.riv)
        s.ok = s.block([pool[0]])

    return prog


XS = 'target'


def wrap(s, o, k=1, **kw):
    for _ in range(k):
        o = s.cohort('N', [job(s, 'n', [o], [o[0]], **kw)], [o[0]])[0]
    return o


def bad(s, adm, chi, cheat, **kw):
    j = job(s, 'n', [], adm)
    j.update(lst=[('X', XS)], chi=chi, cheat=cheat, **kw)
    return j


def attack(name):
    def prog(s):
        hide = ()
        if name == 'pad':
            h = [s.cohort('N', [job(s, 'pay', [], [], 1)], [])[0][0] for _ in range(2)]
            o = wrap(s, s.cohort('N', [bad(s, h, [3, 3], 'zero')], h)[0])
        if name == 'tie':
            o = wrap(s, s.cohort('N', [job(s, 'pay', [], [], 1, cheat='move')], [])[0])
        if name in ('ptr', 'adm'):
            h = s.pre
            fk = dict(s.row(h[0]))
            bb = dict(t1=(dig([('X', XS)]), (0, 0), 0), m=(0, 0, (), 0), p=((),) * 4, js=(0,) * 5, om=0, pw=(), nv=())
            j = dict(
                op='n',
                lst=[('X', XS)],
                cl=[[('X', XS)], []],
                aux=None,
                sl=[(fk, 0, bb), V0],
                chi=[1, 0],
                cheat='late0' if name == 'ptr' else None,
            )
            o = s.cohort('N', [j], h if name == 'ptr' else h[:1], lateadm=h if name == 'adm' else None)[0]
        if name == 'export':
            fl = (('X', XS),)
            T = tree([dig(fl)], 4)
            c = s.cohort('N', [job(s, 'fact', [], [], (T[-1][0], 0, path(T, 0), fl))], [])[0]
            o = wrap(s, c, keep=lambda t: t[0] != 'A')
        if name == 'free':
            c = s.cohort('N', [job(s, 'pay', [], [], 1)], [], rival=1)[0]
            s.block([], extra=s.riv)
            o = wrap(s, c)
        if name == 'seal':
            c = s.cohort('N', [job(s, 'pay', [], [], 1)], [], sealed=True)[0]
            hide = (s.l3,)
            o = wrap(s, c)
        s.ok = s.block([o], hide=hide)

    return prog


def fuzz(seed):
    def prog(s):
        R = random.Random(seed)
        pool = s.cohort('N', [job(s, 'pay', [], [], s.rnd()) for _ in range(2)], [])
        s.ok = False
        for d in range(R.randrange(2, 6)):
            if R.random() < 0.6:
                kw = R.choice([{}, dict(cheat='zero'), dict(cheat='badw')])
                pool += s.cohort('N', [job(s, 'pay', [], [], s.rnd(), **kw)], [], sealed=R.random() < 0.5)
            adm = list(dict.fromkeys(o[0] for o in pool))
            jobs = []
            for _ in range(2):
                # draws 4, 8 and above 10 leave the job honest
                j = job(s, 'n', R.sample(pool, R.randrange(0, 3)), adm)
                ts = R.sample(range(16), R.choice([1, 1, 2, 3]))
                if 0 in ts:
                    j['lst'] = sorted(j['lst'] + [('X', XS)])
                if 1 in ts:
                    j['chi'] = [R.randrange(8), R.randrange(8)]
                if 2 in ts and j['sl'][0] != V0:
                    fk = dict(j['sl'][0][0])
                    fk[R.choice(['nu', 'wr', 'ty', 'n'])] = R.choice(['N', 'void', 1])
                    j['sl'][0] = (fk,) + j['sl'][0][1:]
                if 3 in ts:
                    j['cl'][0] = j['cl'][0] + [('X', XS)]
                    j['lst'] = sorted(j['lst'] + [('X', XS)])
                if 5 in ts:
                    fl = (('X', XS),)
                    T = tree([dig(fl)], 4)
                    j = job(s, 'fact', [], adm, (T[-1][0], 0, path(T, 0), fl))
                if 6 in ts:
                    j['lst'] = [x for x in j['lst'] if x[0] != 'A']
                if 7 in ts and j['sl'][0] != V0:
                    j['sl'][0] = (j['sl'][0][0], j['sl'][0][1] ^ 1, j['sl'][0][2])
                if 9 in ts and s.facts:
                    i = len(s.facts) - 1
                    j = job(
                        s,
                        'fact',
                        [],
                        adm,
                        (s.A[-1][0], i, path(s.A, i), tuple(s.tops[-1][3]) + R.choice([(), (('X', XS),)])),
                    )
                if 10 in ts:
                    o = s.cohort('N', [bad(s, [], [0, 0], 'zero')], [])[0]
                    T = tree([0, 0], 1)
                    fk = dict(s.row(o[0]), nu=T[-1][0])
                    b = dict(o[2], nv=((0, 0, path(T, 0)),) * 2)
                    adm.append(o[0])
                    j = job(s, 'n', [o], adm)
                    j['sl'][0] = (fk, 0, b)
                    assert slice_ok(j['sl'][0])
                j.update(
                    cheat=R.choice([None, None, 'zero', 'late', 'move', 'badw', 'early']),
                    nv0=s.rnd(K.q),
                    flag=R.random() < 0.5,
                )
                jobs.append(j)
            new = s.cohort(
                'N',
                jobs,
                adm,
                sealed=R.random() < 0.5,
                off=R.choice([0, 4]),
                rival=R.randrange(3),
                lateadm=adm if R.random() < 0.3 else None,
            )
            pool += new
            if R.random() < 0.5:
                s.block([], extra=s.riv)
            for o in new:
                if R.random() < 0.6:
                    s.ok |= s.block([o], hide=(s.l3,) if R.random() < 0.1 else ())

    return prog


def piped(depth, lag, theta=1.0, lie=False):
    # two chains share ticks at different rounds; each cohort merges the newest finished objects of both chains
    def prog(s):
        def mk(u):
            def f(out):
                ch = [out[v][0] for v in sorted(out)[-2:]]
                adm = [o[0] for o in ch]
                jb = job(s, 'pay', ch, adm, s.rnd())
                if lie and u == 2:
                    jb['lst'] = sorted(jb['lst'] + [('X', XS)])
                return s.gco('N', [jb, job(s, 'pay', [], adm, s.rnd(), cheat='badw')], adm, off=4 * (u % 2))

            return f

        out = s.pipe([(4 * (u // 2) + lag * (u % 2), mk(u)) for u in range(2 * depth)], depth % 2 == 1)
        o = out[2 * depth - 1][0]
        s.ok = s.block([o]) if s.rnd(100) < 100 * theta else (s.block([], extra=[o[0]]) and False)

    return prog


from collections import Counter

m = ' '.join(sys.argv[1:])
if m not in ('honest', 'shared', 'rules', 'fuzz', 'walk'):
    sys.exit('usage: construction.py honest | shared | rules | fuzz | walk')
random.seed(1)
if m == 'honest':
    K = F(20)
    for dp, n in ((6, 4), (30, 2)):
        for sd in range(n):
            p = honest(dp)
            r = Run(sd)
            p(r)
            print('honest', dp, r.ok, len(r.T), 'ticks', r.nq, 'calls', Ext(p, r), flush=True)
            STORE.clear()
            COMM.clear()
if m == 'shared':
    K = F(20)
    for dp, lag, th in ((4, 1, 1), (5, 2, 1), (5, 3, 1), (4, 0, 1), (8, 1, 0.3), (15, 2, 1)):
        C = Counter()
        sd = 0
        while sum(C.values()) < (3 if dp < 9 else 1):
            sd += 1
            p = piped(dp, lag, th)
            r = Run(sd)
            p(r)
            if r.ok:
                C[Ext(p, r)] += 1
            STORE.clear()
            COMM.clear()
        print('piped', dp, lag, th, dict(C), flush=True)
    # a false slot passes on a lucky challenge with probability about 3/2^7, so about 281 of 12000 runs should accept
    K = F(7)
    C = Counter()
    for sd in range(12000):
        p = piped(3, 1, 1, True)
        r = Run(sd)
        p(r)
        C['acc'] += bool(r.ok)
        C['n'] += 1
        STORE.clear()
        COMM.clear()
    print('false statement over a field of 2^7 elements', dict(C))
if m == 'walk':
    K = F(20)
    C = Counter()

    def walk(run):  # direct walk with the committed words: is every accepted object explained?
        st = [(k, j, b) for k, j, b, l in run.tops]
        while st:
            k, j, b = st.pop()
            R = run.row(k)
            wit = STORE[COMM[b['t1'][2]]]
            if not phi(R['ty'], b['t1'][0], wit):
                return 'phi'
            for cc, sl in enumerate(wit['sl']):
                L, _, adm = run.nuT[k]
                ix = b['t1'][1][cc]
                tr = run.row(adm[ix - 1]) if 1 <= ix <= len(adm) else VOID
                if sl[0] != tr:
                    return 'alias chi>=2^depth' if ix >= len(L) else 'row'
                if tr != VOID:
                    if not Check(tr, sl[1], sl[2]):
                        return 'check'
                    st.append((adm[ix - 1], sl[1], sl[2]))
        return 'ok'

    # 'range': a pointer has the width of its table
    for mu, cnt in (
        ((), 7000),
        (('range',), 2000),
        (('pad',), 2000),
        (('export',), 2000),
        (('ptr',), 2000),
        (('adm',), 2000),
    ):
        MUT = set(mu)
        C = Counter()
        n = 0
        while n < cnt:
            n += 1
            p = fuzz(10000 + n)
            r = Run(10000 + n)
            p(r)
            C['forged'] += XS in r.pub
            if r.ok:
                C[walk(r)] += 1
            STORE.clear()
            COMM.clear()
        print('deleted', mu, n, dict(C), flush=True)
if m == 'rules':
    K = F(20)
    for a in ('pad', 'tie', 'export', 'free', 'seal'):
        for on in (0, 1):
            MUT = set() if on else {a}
            C = Counter()
            for sd in range(20):
                p = attack(a)
                r = Run(sd)
                p(r)
                C[('forged' if XS in r.pub else 'acc') + ':' + Ext(p, r, cap=150)[0] if r.ok else 'refused'] += 1
            print(
                a,
                'rule' if on else 'deleted',
                dict(C),
                *(['(completeness: the proof is honest)'] if a == 'free' else []),
                flush=True,
            )
    K = F(10)
    for a in ('ptr', 'adm'):
        for on in (0, 1):
            MUT = set() if on else {a}
            r = Run(7)
            r.pre = [r.cohort('N', [], [], x=i) or (list(r.T)[-1], 0) for i in range(62)]
            w = 0
            n = 1500
            for i in range(n):
                r.pub = []
                r.facts = []
                attack(a)(r)
                w += XS in r.pub
            print(
                a,
                'rule' if on else 'deleted',
                w,
                n,
                *(['(expected from lucky challenges: %.1f)' % (3 * n / K.q)] if on else []),
                flush=True,
            )
if m == 'fuzz':
    K = F(20)
    C = Counter()
    n = 0
    while n < 4000:
        n += 1
        p = fuzz(n)
        r = Run(n)
        p(r)
        C['forged'] += XS in r.pub
        C['acc'] += r.ok
        if r.ok and n % 12 == 0:
            C['ext:' + Ext(p, r, cap=600)[0]] += 1
        STORE.clear()
        COMM.clear()
    print(n, dict(C))
    for a in ('pad', 'export'):
        MUT = {a}
        f = 0
        for n in range(1500):
            p = fuzz(n)
            r = Run(n)
            p(r)
            f += XS in r.pub
        print('fuzz control', a, f)
