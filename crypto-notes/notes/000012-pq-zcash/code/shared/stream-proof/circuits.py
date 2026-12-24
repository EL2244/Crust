# layered degree-2 circuits built from the coins alone; queries, split, Pf_j
from batch import *

ONE = -1


# linear forms = dicts wire->coef (ONE = constant); zero coefficients are kept, so the shape never depends on coins
class Bld:
    def __init__(s, n0):
        s.n0 = n0
        s.dep = [0] * n0
        s.df = [None] * n0
        s.pn = []

    def d(s, f):
        return max((s.dep[w] for w in f if w != ONE), default=-1)

    def P(s, a, b):
        s.pn.append((a, b, 1 + max(s.d(a), s.d(b))))
        return len(s.pn) - 1

    def nat(s, e):
        return max([1 + max(0, s.d(e[1]))] + [s.pn[k][2] for k in e[0]])

    def mat(s, e):
        if not e[0]:
            return e[1]
        s.dep.append(s.nat(e))
        s.df.append(e)
        return {len(s.dep) - 1: 1}

    def tree(s, fs):  # expression ({product:coef}, form) for the product of forms
        c = 1
        h = []
        for i, f in enumerate(fs):
            if s.d(f) < 0:
                c = mul(c, f.get(ONE, 0))
            else:
                h.append((s.d(f), i, f))
        heapq.heapify(h)
        i = len(fs)
        while len(h) > 2:
            a = heapq.heappop(h)
            b = heapq.heappop(h)
            f = s.mat(({s.P(a[2], b[2]): 1}, {}))
            i += 1
            heapq.heappush(h, (s.d(f), i, f))
        if len(h) == 2:
            return ({s.P(h[0][2], h[1][2]): c}, {})
        return ({}, sc(c, h[0][2]) if h else {ONE: c})

    def lc(s, w, c):
        o = {}
        for i, f in enumerate(w):
            g = GP[i][c]
            for k, v in f.items():
                o[k] = o.get(k, 0) ^ mul(g, v)
        return o or {ONE: 0}

    def shear(s, Pc, w, x):
        l = [s.lc(w, c) for c in range(M)]
        kap = len(Pc)
        Pf = frob(Pc)
        Z = []
        for c in range(M):
            z = ({}, {})
            for n in range(kap):
                eadd(z, Pf[c * kap + n], s.tree([l[(c + b) % M] for b in range(n.bit_length()) if n >> b & 1]))
            Z.append(z)
        o = []
        for i, f in enumerate(x):
            e = ({}, dict(f))
            for c in range(M):
                eadd(e, GP[i][c], Z[c])
            o.append(s.mat(e))
        return o

    def amap(s, mp, dr, y, lam):
        n = mp[1]
        if mp[0] == 'b':
            i = len(y) - n + mp[3]
            return y[:i] + s.shear(mp[2], y[len(y) - n : i] + y[i + 1 :], [y[i]]) + y[i + 1 :]
        if mp[0] == 'k':
            off = len(y) - n
            nl = (n - lam) // 2
            j = y[off : off + lam]
            xl = y[off + lam : off + lam + nl]
            xr = y[off + lam + nl :]
            if dr:
                xr = s.shear(mp[2], j + xl, xr)
                xl = s.shear(mp[3], j + xr, xl)
            else:
                xl = s.shear(mp[3], j + xr, xl)
                xr = s.shear(mp[2], j + xl, xr)
            return y[:off] + j + xl + xr
        if dr:
            off = len(y) - n
            return y[:off] + s.shear(mp[2], y[off + lam :], y[off : off + lam]) + y[off + lam :]
        off = len(y) - (n - lam)
        return y[:off] + s.shear(mp[2], y[off:], [{ONE: 0}] * lam) + y[off:]

    def onehot(s, b):
        if not b:
            return [{ONE: 1}]
        if len(b) == 1:
            return [neg(b[0]), b[0]]
        h = len(b) // 2
        A = s.onehot(b[:h])
        B = s.onehot(b[h:])
        return [s.mat(s.tree([u, v])) for v in B for u in A]

    def layers(s, outs):
        dl = max(s.nat(e) for e in outs)
        sp = []
        cur = outs
        for i in range(dl, 0, -1):
            need = set()
            for e in cur:
                need.update(e[1])
            for k in {k for e in cur for k in e[0]}:
                need.update(s.pn[k][0])
                need.update(s.pn[k][1])
            need.discard(ONE)
            prev = sorted(need) if i > 1 else list(range(s.n0))
            sp.append((cur, prev))
            cur = [s.df[w] if s.dep[w] == i - 1 else ({}, {w: 1}) for w in prev]
        return [enc(s.pn, c, p) for c, p in reversed(sp)]


def sc(c, f):
    return {k: mul(c, v) for k, v in f.items()}


def neg(f):
    o = dict(f)
    o[ONE] = o.get(ONE, 0) ^ 1
    return o


def tf(t, f):
    o = sc(t[0] ^ t[1], f)
    o[ONE] = o.get(ONE, 0) ^ t[0]
    return o


def eadd(e, c, z):
    for h in (0, 1):
        o = e[h]
        for k, v in z[h].items():
            o[k] = o.get(k, 0) ^ mul(c, v)


def enc(pn, cur, prev):
    pos = {w: i for i, w in enumerate(prev)}
    nin = len(prev)
    pos[ONE] = nin
    fi = {}
    pi = {}
    fp = [0]
    fx = []
    fc = []
    pa = []
    pb = []
    op = [0]
    ox = []
    oc = []

    def form(f):
        if id(f) not in fi:
            fi[id(f)] = len(fi)
            fx.extend(pos[k] for k in f)
            fc.extend(f.values())
            fp.append(len(fx))
        return fi[id(f)]

    for e in cur:
        for k, v in e[0].items():
            if k not in pi:
                pi[k] = len(pi)
                pa.append(form(pn[k][0]))
                pb.append(form(pn[k][1]))
            ox.append(nin + 1 + pi[k])
            oc.append(v)
        ox.extend(pos[k] for k in e[1])
        oc.extend(e[1].values())
        op.append(len(ox))
    return array('i', [nin, len(fi), len(pa), len(cur)] + fp + op + pa + pb + fx + fc + ox + oc)


class Circ:
    def __init__(s, n0, ls):
        s.ls = ls
        s.n = [n0] + [l[3] for l in ls]
        s.ptr = (ct.c_void_p * len(ls))(*[l.buffer_info()[0] for l in ls])
        s.hs = [b'%d' % n0]
        # name of the explicit prefix circuit
        for l in ls:
            s.hs.append(hashlib.sha256(s.hs[-1] + l.tobytes()).digest())
        s.size = sum(len(l) for l in ls) // 2
        s.shape = tuple((l[0], l[2], l[3]) for l in ls)

    def ev(s, i, v):
        o = H([0] * s.n[i])
        lib.layer(ct.c_void_p(s.ptr[i - 1]), H(v), o)
        return o[: s.n[i]]


class Q:
    def __init__(s, C, dl, b, line, th):
        s.C, s.dl, s.b, s.line, s.th = C, dl, b, line, tuple(th)
        s.key = C.hs[dl] + bytes([dl, b, line]) + array('H', [v for p in th for v in p]).tobytes()
        s.len = C.n[dl] * (3 if line else 1)


_sc = {}


def query_of(P, d, m, mp):
    if d['t'] == 'q':
        return d['Q']
    tb = d['tab']
    s, lam, L = P.s, P.lam, P.L
    if d['t'] == 'scb' and _sc.get('k') == (P.enc, tb['maps'], m, mp):
        return Q(_sc['C'], len(_sc['C'].ls), d['i'], True, d['th'])
    n0 = m + mp + 2 * s
    B = Bld(n0)
    t = [{i: 1} for i in range(m)]
    row = [{m + mp + i: 1} for i in range(2 * s)]
    j = tb['j']
    cur = t[j * lam :]
    y = cur
    fl = []
    for i, mpp in enumerate(tb['maps']):
        cur = B.amap(mpp, 1, cur, lam)
        if mpp[0] == 'q':
            off = len(cur) - mpp[1]
            fl += [neg(f) for f in cur[off : off + lam]]
            cur = cur[:off] + cur[off + lam :]
        if i + 1 == tb['upto']:
            y = cur
    nf = len(tb['folds'])
    A = B.mat(B.tree(fl + [tf((1 ^ c, c), f) for c, f in zip(tb['folds'], y)]))
    y = y[nf:]
    if tb['kind'] == 'xt':
        cols = [{ONE: 1}] + row
    else:
        lo = t[: j * lam]
        sel = lambda v: B.mat(B.tree([f if v >> i & 1 else neg(f) for i, f in enumerate(lo)]))
        tau = L**j
        cols = []
        for dd in (range(L) if tb['kind'] == 'M' else (0,)):
            S = sel(dd * tau // L)
            cols += [B.mat(B.tree([S, f])) for f in row[:s]]
        S = sel(tau - 1)
        cols += [B.mat(B.tree([S, f])) for f in row[s:]]
    if d['t'] == 'scb':
        ls = B.layers([B.tree([A, f]) for f in cols])
        B2 = Bld(1 + 2 * s)
        ls += B2.layers(
            [
                ({B2.P({0: 1}, {0: 1, 1 + s + g: 1}): 1, B2.P({1 + a: 1}, {1 + b: 1}): 1}, {})
                for g, (a, b) in enumerate(P.G)
            ]
        )
        C = Circ(n0, ls)
        _sc['k'] = (P.enc, tb['maps'], m, mp)
        _sc['C'] = C
        return Q(C, len(ls), d['i'], True, d['th'])
    k = d['w']
    if k[0] == 'all':
        Ws = B.onehot(y)
    elif k[0] == 'ten':
        Ws = [B.mat(B.tree([tf(a, f) for a, f in zip(k[1], y)]))]
    elif k[0] == 'syn':
        g = k[1]
        l = [B.lc(y[g:], c) for c in range(P.lgD)]
        pws = [B.mat(B.tree([l[c] for c in range(P.lgD) if b >> c & 1])) for b in range(P.Del)]
        Ws = [B.mat(B.tree([o, p])) for o in B.onehot(y[:g]) for p in pws]
    else:
        W, r = k[1], k[2]
        i = len(r)
        E = B.mat(B.tree([tf((1 ^ c, c), f) for c, f in zip(r, y)]))
        Ws = []
        for X in range(P.D + 2):
            pt = [{ONE: c} for c in r] + [{ONE: X}] + y[i + 1 :]
            mpt = B.amap(W.mp, W.dr, pt, lam) if W.mp else pt
            e = ({}, {})
            for c, kind, mapped, dt in W.terms:
                p = mpt if mapped else pt
                if kind == 't':
                    eadd(e, c, B.tree([tf(a, f) for a, f in zip(dt, p)]))
                else:
                    eadd(e, c, B.tree([neg(sc(pw(dt, 1 << u), B.lc(p, u))) for u in range(P.lgD)]))
            Ws.append(B.mat(B.tree([B.mat(e) or {ONE: 0}, E, tf((1 ^ X, X), y[i])])))
    outs = []
    for Wk in Ws:
        WA = B.mat(B.tree([Wk, A]))
        outs += [B.tree([WA, f]) for f in cols]
    ls = B.layers(outs)
    return Q(Circ(n0, ls), len(ls), 0, False, [(1, 1)] * m)


def answer(P, m, p, c, q):  # one pass: (end configuration, answer)
    ce = H([0] * P.s)
    if q is None:
        lib.stream(None, -1, 0, 0, None, m, len(p), H(p), P.s, P.Gc, H(c), ce, None, 64)
        return ce[: P.s], []
    assert len(q.th) == m and q.b <= m and q.C.n[0] == m + len(p) + 2 * P.s
    o = H([0] * q.len)
    lib.stream(
        q.C.ptr,
        q.dl,
        q.b,
        int(q.line),
        H([v for t in q.th for v in t]),
        m,
        len(p),
        H(p),
        P.s,
        P.Gc,
        H(c),
        ce,
        o,
        max(q.C.n) + 8,
    )
    return ce[: P.s], o[: q.len]


def split(P, q, m):
    if q is None:
        return None
    m2 = m - P.lam
    return Q(q.C, q.dl, q.b, q.line, q.th[:m2]) if q.b <= m2 else Q(q.C, q.dl - 1, 0, False, q.th[:m2])


def assemble(P, q, m, ys):
    if q is None:
        return []
    m2 = m - P.lam
    hi = list(q.th[m2:])
    fl = sum(map(list, ys), [])
    if q.b <= m2:
        return comb(tens(hi), fl, q.len)
    b = q.b - m2
    n = q.C.n[q.dl - 1]
    o = []
    for X in (range(3) if q.line else (0,)):
        if q.line:
            hi[b - 1] = (1 ^ X, X)
        lo = tens(hi[:b])
        acc = [0] * q.C.n[q.dl]
        for h, c in enumerate(tens(hi[b:])):
            acc = vadd(acc, vs(c, q.C.ev(q.dl, comb(lo, fl[(h << b) * n : ((h + 1) << b) * n], n))))
        o += acc
    return o


def Xenc(P, j, p, c, q, c2, y):
    return (
        P.enc
        + b'|'
        + bytes([j, len(p)])
        + array('H', list(p) + list(c)).tobytes()
        + (q.key if q else b'-')
        + b'|'
        + array('H', list(c2) + list(y)).tobytes()
    )


def Pf(cx, j, p, c, q, c2, y):
    P = cx.par
    m = j * P.lam
    Gam = None
    if len(c2) != P.s or len(y) != (q.len if q else 0):
        raise Reject('length')
    if q:
        C, dl, b, th = q.C, q.dl, q.b, list(q.th)
        y = list(y)
        if q.line:
            (r,) = cx.coin(1, 'line')
            th[b - 1] = (1 ^ r, r)
            y = comb(lag(3, r), y, C.n[dl])
        while dl > 0:
            th, y = yield from SC(
                cx,
                m,
                lambda i, t, dl=dl: dict(t='q', Q=Q(C, dl, i, True, t)),
                lambda t, dl=dl: dict(t='q', Q=Q(C, dl - 1, 0, False, t)),
                lambda G, dl=dl: C.ev(dl, G),
                C.n[dl - 1],
                b,
                th,
                y,
            )
            dl -= 1
            b = 0
        S = [u ^ v for u, v in th]
        cx.chk(y[: m + len(p)] == [mul(th[i][1], prod(S[:i] + S[i + 1 :])) for i in range(m)] + vs(prod(S), p), 'index')
        Gam = (th, y[m + len(p) :])
    yield from Root(cx, j, c, c2, Gam)


def prove_native(P, j, p, c, q, log=None, hook=None, claim=None):
    m = j * P.lam
    c2, y = claim or answer(P, m, p, c, q)
    cx = Ctx(P, Xenc(P, j, p, c, q, c2, y), hook=hook)

    def pr(d):
        u = query_of(P, d, m, len(p))
        if log is not None:
            log.append(u)
        return answer(P, m, p, c, u)[1]

    ok, ms = drive(Pf(cx, j, p, c, q, c2, y), pr)
    return ok, (tuple(c2), tuple(y), tuple(map(tuple, ms)))


def verify(P, j, p, c, q, rec, R=None):
    c2, y, ms = rec
    i = 0
    try:
        g = Pf(Ctx(P, Xenc(P, j, p, c, q, c2, y)), j, p, c, q, c2, y)
        next(g)
        while True:
            if i >= len(ms):
                return False
            i += 1
            g.send(ms[i - 1])
    except StopIteration:
        return all(len(u) == 0 for u in ms[i:]) and len(ms) == (i if R is None else R)
    except (Reject, OverflowError):  # OverflowError: a value outside the field
        return False
