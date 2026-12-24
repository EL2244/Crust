# toy batch protocol: verifier as a generator, table prover
import ctypes as ct, hashlib, os, heapq, math
from array import array

lib = ct.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'kernels.so'))
lib.init()
lib.wev.restype = ct.c_ushort
M = 16
EXP = [0] * 131072
LOG = [0] * 65536
x = 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = x
    LOG[x] = i
    x <<= 1
    if x & 65536:
        x ^= 0x1100B


def mul(a, b):
    return EXP[LOG[a] + LOG[b]] if a and b else 0


def inv(a):
    return EXP[65535 - LOG[a]]


def pw(a, n):
    return 1 if n == 0 else (EXP[LOG[a] * n % 65535] if a else 0)


def prod(l):
    r = 1
    for a in l:
        r = mul(r, a)
    return r


GP = [[pw(1 << i, 1 << c) for c in range(M)] for i in range(M)]


def tr(z):
    r = 0
    for c in range(M):
        r ^= z
        z = mul(z, z)
    return r


TRM = sum(tr(1 << i) << i for i in range(M))


def vadd(a, b):
    return [x ^ y for x, y in zip(a, b)]


def vs(c, a):
    return [mul(c, x) for x in a]


def H(a):
    return (ct.c_ushort * max(1, len(a)))(*a)


def I(a):
    return (ct.c_int * max(1, len(a)))(*a)


_bw = {}


def lag(n, r):
    if r < n:
        return [int(i == r) for i in range(n)]
    if n not in _bw:
        _bw[n] = [inv(prod(i ^ k for k in range(n) if k != i)) for i in range(n)]
    P = prod(r ^ k for k in range(n))
    return [mul(mul(P, inv(r ^ i)), _bw[n][i]) for i in range(n)]


def comb(cs, flat, w):
    o = [0] * w
    for k, c in enumerate(cs):
        if c:
            lc = LOG[c]
            b = k * w
            for i in range(w):
                v = flat[b + i]
                if v:
                    o[i] ^= EXP[lc + LOG[v]]
    return o


def tens(th):
    t = [1]
    for a, b in th:
        t = [mul(v, a) for v in t] + [mul(v, b) for v in t]
    return t


def eqt(r):
    return [(1 ^ a, a) for a in r]


# <y> = y in the basis 2^i
def syn(flat, w, Del):
    n = len(flat) // w
    return sum((comb([pw(y, b) for y in range(n)], flat, w) for b in range(Del)), [])


class Par:
    def __init__(s, lam, l, astar, Del, k1, k2, gates, outs):
        s.lam, s.L, s.l, s.astar, s.Del, s.k1, s.k2, s.G, s.outs = lam, 1 << lam, l, astar, Del, k1, k2, gates, outs
        s.s = len(gates)
        s.lgD = Del.bit_length() - 1
        s.D = l * lam * max((k1.bit_length() - 1) ** 2, k2.bit_length() - 1)
        s.Gc = I(sum(map(list, gates), []))
        s.enc = repr((lam, l, astar, Del, k1, k2, gates, outs)).encode()

    def at(s, l):
        return Par(s.lam, l, s.astar, s.Del, s.k1, s.k2, s.G, s.outs)

    def step(s, c):
        row = list(c)
        for a, b in s.G:
            row.append(1 ^ mul(row[a], row[b]))
        return row[s.s :]

    def run(s, c, n):
        t = [list(c)]
        for _ in range(n):
            t.append(s.step(t[-1]))
        return t

    def qt(s, G):
        return [mul(G[0], G[1 + s.s + g] ^ G[0]) ^ mul(G[1 + a], G[1 + b]) for g, (a, b) in enumerate(s.G)]

    def delstar(s):
        return (2 * s.l**2 + 2) * max(1, math.ceil(math.log2(math.log2(s.k2)))) + math.ceil(math.log2(s.l * s.lam)) + 5


# ---- shears on Boolean points (definition) ----
def hb(P, w, v):
    z = 0
    for c in reversed(P):
        z = mul(z, w) ^ c
    return sum((bin(mul(1 << i, z) & TRM).count('1') & 1) << i for i in range(v))


def fwd(mp, a, y, lam):  # ph on B^a (integer, coordinate 1 = bit 0); returns (dim, point)
    if mp[0] == 'b':
        off = a - mp[1]
        i = mp[3]
        u = y >> off
        return a, y ^ hb(mp[2], u & ((1 << i) - 1) | (u >> i + 1) << i, 1) << off + i
    if mp[0] == 'k':
        n = mp[1]
        off = a - n
        nl = (n - lam) // 2
        nr = n - lam - nl
        lo = y & ((1 << off) - 1)
        y >>= off
        j = y & ((1 << lam) - 1)
        yl = (y >> lam) & ((1 << nl) - 1)
        yr = y >> (lam + nl)
        xl = yl ^ hb(mp[3], j | yr << lam, nl)
        xr = yr ^ hb(mp[2], j | xl << lam, nr)
        return a, lo | (j | xl << lam | xr << (lam + nl)) << off
    n = mp[1] - lam
    off = a - n
    lo = y & ((1 << off) - 1)
    y >>= off
    return a + lam, lo | (hb(mp[2], y, lam) | y << lam) << off


def push(maps, a, y, lam):
    for mp in reversed(maps):
        a, y = fwd(mp, a, y, lam)
    return y


def frob(P):
    return [pw(p, 1 << c) for c in range(M) for p in P]


class Wt:  # sum of coef * (tensor | Syn_mu) at y or at the mapped point; dr 0: ph, 1: kap
    def __init__(s, par, a, mp, dr, terms):
        s.a, s.mp, s.dr, s.terms = a, mp, dr, terms
        A = mp[2] if mp else []
        B = mp[3] if mp and mp[0] == 'k' else []
        D = frob(A) + frob(B)
        ii = [
            a,
            0 if not mp else 1 if mp[0] == 'k' else 3 if mp[0] == 'b' else 2,
            dr,
            mp[1] if mp else 0,
            par.lam,
            len(A),
            mp[3] if mp and mp[0] == 'b' else len(B),
            len(terms),
        ]
        for c, kind, mapped, d in terms:
            if kind == 't':
                ii += [c, 0, mapped, len(d), len(D)]
                D += [v for p in d for v in p]
            else:
                ii += [c, 1, mapped, par.lgD, len(D)]
                D += [d]
        s.I, s.Dt = I(ii), H(D)

    def __call__(s, y):
        return lib.wev(s.I, s.Dt, H(y))


# ---- transcript ----
class Reject(Exception):
    pass


# programmed oracle, transcript digest -> challenge: cheating tests fill it to force a bad challenge
RIG = {}


class Ctx:
    def __init__(s, par, X, strict=True, hook=None):
        s.par = par
        s.h = hashlib.sha256(X)
        s.ok = True
        s.strict = strict
        s.st = {'base': 0, 'small': 0, 'gen': 0, 'rmax': 0, 'nmax': 0, 'coins': 0, 'down': 0}
        s.cid = 0
        s.hook = hook
        s.why = None

    def coin(s, n, tag=''):
        d = s.h.digest()
        s.st['coins'] += 1
        if s.hook:
            s.hook(d, n, tag)
        if d in RIG:
            v = RIG[d]
        else:
            b = b''.join(hashlib.sha256(d + bytes([i])).digest() for i in range((2 * n + 31) // 32))
            v = list(array('H', b[: 2 * n]))
        s.h.update(b'C' + array('H', v).tobytes())
        return v

    def chk(s, c, why):
        if not c:
            if s.ok:
                s.why = why
            s.ok = False
            if s.strict:
                raise Reject(why)


def recv(cx, d, n):
    m = yield d
    if len(m) != n:
        raise Reject('length')
    cx.h.update(b'M' + array('H', m).tobytes())
    return list(m)


def SC(cx, m, mk, last, q, nin, b, th, y, fixG=None):
    th = list(th)
    w = len(y)
    for i in range(b + 1, m + 1):
        t0, t1 = th[i - 1]

        def fix(p, t0=t0, t1=t1, y=y):
            e = vadd(y, vadd(vs(t0, p[:w]), vs(t1, p[w : 2 * w])))
            return (
                vadd(p[:w], vs(inv(t0), e)) + p[w:] if t0 else p[:w] + vadd(p[w : 2 * w], vs(inv(t1), e)) + p[2 * w :]
            )

        p = yield from recv(cx, dict(mk(i, tuple(th)), fix=fix), 3 * w)
        cx.chk(vadd(vs(t0, p[:w]), vs(t1, p[w : 2 * w])) == y, 'sc')
        (r,) = cx.coin(1, 'sc')
        th[i - 1] = (1 ^ r, r)
        y = comb(lag(3, r), p, w)
    G = yield from recv(cx, dict(last(tuple(th)), fix=(lambda g: fixG(g, y)) if fixG else None), nin)
    cx.chk(q(G) == y, 'scG')
    return th, G


def LIN(cx, tab, W, z):
    w = len(z)
    np_ = cx.par.D + 2
    r = []
    for i in range(W.a):
        p = yield from recv(
            cx,
            dict(t='lin', tab=tab, w=('round', W, tuple(r)), fix=lambda p, z=z: vadd(z, p[w : 2 * w]) + p[w:]),
            np_ * w,
        )
        cx.chk(vadd(p[:w], p[w : 2 * w]) == z, 'lin')
        (c,) = cx.coin(1, 'lin')
        r.append(c)
        z = comb(lag(np_, c), p, w)
    Wr = W(r)
    z2 = yield from recv(
        cx, dict(t='lin', tab=tab, w=('ten', tuple(eqt(r))), fix=lambda p: vs(inv(Wr), z) if Wr else p), w
    )
    cx.chk(vs(Wr, z2) == z, 'linz')
    return r, z2


def T(kind, j, a, maps, upto=None, folds=(), cid=None, ph=None):
    return dict(
        kind=kind,
        j=j,
        a=a,
        maps=tuple(maps),
        upto=len(maps) if upto is None else upto,
        folds=tuple(folds),
        cid=cid,
        ph=ph,
    )


def Batch(cx, m, j, a, maps, Phi, Gam, downs=0):
    P = cx.par
    s, lam, L, Del = P.s, P.lam, P.L, P.Del
    cx.cid += 1
    cid = cx.cid
    cx.st['down'] = max(cx.st['down'], downs)
    if j == 0:
        cx.st['base'] += 1
        cx.st['nmax'] = max(cx.st['nmax'], len(maps))
        rho = cx.coin(m, 'rho')
        t0 = T('xt', 0, a, maps, 0, cid=cid, ph='base')

        def fixG(G, y):
            G = list(G)
            for g, (u, v) in enumerate(P.G):
                G[1 + s + g] = mul(inv(G[0]), y[g] ^ mul(G[1 + u], G[1 + v])) ^ G[0]
            return G

        th, G = yield from SC(
            cx,
            m,
            lambda i, th: dict(t='scb', tab=t0, i=i, th=th),
            lambda th: dict(t='lin', tab=t0, w=('ten', th)),
            P.qt,
            1 + 2 * s,
            0,
            eqt(rho),
            [0] * s,
            fixG,
        )
        r = [b for _, b in th]
        if Gam:
            assert not maps
            (mu,) = cx.coin(1, 'mu')
            r, G = yield from LIN(
                cx,
                t0,
                Wt(P, m, None, 0, [(1, 't', 0, eqt(r)), (mu, 't', 0, Gam[0])]),
                vadd(G, vs(mu, [prod(u ^ v for u, v in Gam[0])] + Gam[1])),
            )
        ai = m
        for i, mp in enumerate(maps):
            if mp[0] == 'q':
                ai -= lam
            r, G = yield from LIN(
                cx, T('xt', 0, a, maps, i + 1, cid=cid, ph='base'), Wt(P, ai, mp, 0, [(1, 't', 1, eqt(r))]), G
            )
        cx.chk(G[0] == 1, 'one')
        return r, G[1:]
    w = (L + 1) * s
    tM = T('M', j, a, maps, cid=cid, ph='pre')
    bd = lambda v: v[:s] + v[L * s :]
    plus = lambda rp, Z: comb(tens(eqt(rp)), sum((Z[d * s : (d + 2) * s] for d in range(L)), []), 2 * s)
    if a <= P.astar:
        cx.st['small'] += 1
        N = yield from recv(cx, dict(t='lin', tab=tM, w=('all',), fix=None), w << a)
        if Phi:
            cx.chk(comb(tens(eqt(Phi[0])), N, w) == Phi[1], 'smallPhi')
        rr, z = yield from Batch(cx, m, j - 1, a + lam, maps, None, Gam, downs)
        cx.chk(plus(rr[:lam], comb(tens(eqt(rr[lam:])), N, w)) == z, 'smallsub')
        rho = cx.coin(a, 'rho2')
        return rho, bd(comb(tens(eqt(rho)), N, w))
    cx.st['gen'] += 1
    r_ = (a - P.astar) // lam
    cx.st['rmax'] = max(cx.st['rmax'], r_)
    chi = yield from recv(cx, dict(t='lin', tab=tM, w=('syn', 0), fix=None), Del * w)
    rr, z = yield from Batch(cx, m, j - 1, a + lam, maps, None, Gam, downs)

    def fixZ(Z):
        e = vadd(z, plus(rr[:lam], Z))
        E = tens(eqt(rr[:lam]))
        return vadd(Z[:s], vs(inv(E[0]), e[:s])) + Z[s : L * s] + vadd(Z[L * s :], vs(inv(E[-1]), e[s:]))

    Z = yield from recv(cx, dict(t='lin', tab=tM, w=('ten', tuple(eqt(rr[lam:]))), fix=fixZ), w)
    cx.chk(plus(rr[:lam], Z) == z, 'Z')
    Psi = [(rr[lam:], Z)] + ([Phi] if Phi else [])
    ch = chi
    new = []
    cs = []
    n = a
    for i in range(r_):
        co = cx.coin(2 * P.k1, 'kap')
        mp = ('k', n, tuple(co[: P.k1]), tuple(co[P.k1 :]))
        new.append(mp)
        tb = T('M', j, a, list(maps) + new, folds=cs, cid=cid, ph='ipp')
        chj = yield from recv(
            cx, dict(t='lin', tab=tb, w=('syn', lam), fix=None, stage=i, Psi=Psi, chi=ch), L * Del * w
        )
        (mu,) = cx.coin(1, 'mu')
        terms = [(pw(mu, k), 't', 1, eqt(p[0])) for k, p in enumerate(Psi)] + [(mul(mu, mu), 's', 1, mu)]
        val = comb([pw(mu, b + 2) for b in range(Del)], ch, w)
        for k, p in enumerate(Psi):
            val = vadd(val, vs(pw(mu, k), p[1]))
        pt, z = yield from LIN(cx, tb, Wt(P, n, mp, 0, terms), val)
        cs = cs + pt[:lam]
        ch = comb(tens(eqt(pt[:lam])), chj, Del * w)
        Psi = [(pt[lam:], z)]
        n -= lam
    f = yield from recv(
        cx,
        dict(
            t='lin',
            tab=T('M', j, a, list(maps) + new, folds=cs, cid=cid, ph='ipp'),
            w=('all',),
            fix=None,
            final=(ch, Psi),
        ),
        w << n,
    )
    for p, v in Psi:
        cx.chk(comb(tens(eqt(p)), f, w) == v, 'finPsi')
    (mu,) = cx.coin(1, 'mu')
    Sm = Wt(P, n, None, 0, [(1, 's', 0, mu)])
    cx.chk(
        comb([Sm([y >> i & 1 for i in range(n)]) for y in range(1 << n)], f, w)
        == comb([pw(mu, b) for b in range(Del)], ch, w),
        'finchi',
    )
    mp = ('q', n, tuple(cx.coin(P.k2, 'h')))
    new.append(mp)
    rho = cx.coin(n - lam, 'rho3')
    fq = sum((f[y * w : (y + 1) * w] for y in (fwd(mp, n - lam, y0, lam)[1] for y0 in range(1 << (n - lam)))), [])
    rho, z = yield from Batch(
        cx, m, j, a - lam, list(maps) + new, (cs + rho, comb(tens(eqt(rho)), fq, w)), None, downs + 1
    )
    rho = rho[: r_ * lam] + [0] * lam + rho[r_ * lam :]
    for i in range(r_ + 1, 0, -1):
        terms = [(1, 't', 1, eqt(rho))]
        if i == 1:
            (mu,) = cx.coin(1, 'mu')
            terms.append((mu, 's', 0, mu))
            z = vadd(z, bd(comb([pw(mu, b + 1) for b in range(Del)], chi, w)))
        rho, z = yield from LIN(
            cx, T('x', j, a, list(maps) + new[: i - 1], cid=cid, ph='un'), Wt(P, a, new[i - 1], 1, terms), z
        )
    return rho, z


def Root(cx, j, c, c2, Gam):
    r, z = yield from Batch(cx, j * cx.par.lam, j, 0, [], None, Gam)
    cx.chk(z == list(c) + list(c2), 'root')


# ---- table-holding prover (forward maps, definition of the tables) ----
class TabP:
    def __init__(s, par, trace):
        s.P, s.tr, s.key = par, trace, None
        s.delta = {}

    def table(s, tb):
        P = s.P
        lam, L = P.lam, P.L
        a, j, maps = tb['a'], tb['j'], tb['maps']
        tr = s.tr(tb) if callable(s.tr) else s.tr
        if tb['kind'] == 'xt':
            u = tb['upto']
            ai = a + lam * sum(mp[0] == 'q' for mp in maps[u:])
            w = 1 + 2 * P.s
            o = [0] * (w << ai)
            for y in range(1 << a):
                yi = push(maps[u:], a, y, lam)
                t = push(maps[:u], ai, yi, lam)
                o[yi * w : (yi + 1) * w] = [1] + tr[t] + tr[t + 1]
            return o, w
        tau = L**j
        o = []
        dl = s.delta.get(tb['cid']) if tb['ph'] == 'ipp' else None
        for y in range(1 << a):
            i = push(maps, a, y, lam)
            row = sum((tr[i * tau + d * tau // L] for d in (range(L + 1) if tb['kind'] == 'M' else (0, L))), [])
            if dl and i in dl:
                row = vadd(row, dl[i])
            o += row
        w = len(o) >> a
        if tb['folds']:
            A = H(o)
            n = 1 << a
            for c in tb['folds']:
                lib.fold(A, ct.c_long(n), w, c)
                n //= 2
            o = A[: n * w]
        return o, w

    def __call__(s, d):
        P = s.P
        tb = d['tab']
        if s.key is not tb:
            s.key = tb
            s.tab, s.w = s.table(tb)
        u, w = s.tab, s.w
        n = len(u) // w
        if d['t'] == 'scb':
            i, th = d['i'], list(d['th'])
            hi = tens(th[i:])
            o = []
            for X in range(3):
                lo = tens(th[: i - 1] + [(1 ^ X, X)])
                acc = [0] * P.s
                B = w << i
                for h, c in enumerate(hi):
                    acc = vadd(acc, vs(c, P.qt(comb(lo, u[h * B : (h + 1) * B], w))))
                o += acc
            return o
        k = d['w']
        if k[0] == 'all':
            return list(u)
        if k[0] == 'ten':
            return comb(tens(k[1]), u, w)
        if k[0] == 'syn':
            g = 1 << k[1]
            return sum((syn(sum((u[y * w : (y + 1) * w] for y in range(j, n, g)), []), w, P.Del) for j in range(g)), [])
        W, r = k[1], k[2]
        if not r:
            s.A = H(u)
        else:
            lib.fold(s.A, ct.c_long(n >> (len(r) - 1)), w, r[-1])
        out = H([0] * ((P.D + 2) * w))
        lib.lin_round(W.I, W.Dt, len(r), H(r), s.A, w, P.D + 2, out)
        return out[: (P.D + 2) * w]


def drive(g, prover):
    ms = []
    try:
        d = next(g)
        while True:
            m = prover(d)
            ms.append(m)
            d = g.send(m)
    except StopIteration:
        return True, ms
    except (Reject, OverflowError):  # OverflowError: a value outside the field
        return False, ms
