"""SPEC section 8: key proof. pub has body, A, B, U, V. E is the (ne, N) integer array of secret elements."""
import numpy as np
from .arith import conj, zmul
from .core import *

I64 = np.int64


def cls(d, i):
    return i % d if i % d < d // 2 else d - 1 - i % d


def certificate(P, E):
    """Per group (g, values, widths), or None unless (K1) holds."""
    K, out = P.key, []
    for gr in K.groups:
        g = sum(zmul(x, conj(x)) for x in E[gr.lo:gr.hi])[:K.Hf]
        vals, widths = [gr.F2 - int(g[0])], [gr.fb]
        if gr.spectral:
            vals += [gr.bd[cls(P.d, i)] - int(x) for i, x in enumerate(K.Tm @ g)]
            widths += [gr.nb] * K.Hf
        if not all(0 <= v < 1 << w for v, w in zip(vals, widths)):
            return None
        out.append((g, vals, widths))
    return out


def part1_order(N):
    return np.concatenate([np.arange(N // 2), np.arange(N - 1, N // 2 - 1, -1)])


def witness(P, E, cert, y):
    F, K = P.F, P.key
    parts = [F.ntt(F.of(E))[:, part1_order(P.N)].reshape(-1)]
    parts += [F.of(g) for gr, (g, _, _) in zip(K.groups, cert) if gr.spectral]
    parts += [y, np.zeros(K.bo - K.y_off - K.Jg, U64)]
    parts += [np.array([v >> u & 1 for _, vals, ws in cert for v, w in zip(vals, ws) for u in range(w)], U64)]
    W = np.concatenate(parts)
    return np.concatenate([W, np.zeros(K.nr * K.k - len(W), U64)])


def count(P):
    K, tm = P.key, P.tau * P.m
    return (K.Jg + P.tau * (P.N - P.d) + (P.n + P.m) * tm * P.N
            + sum(2 * K.Hf + 1 if g.spectral else 1 for g in K.groups) + K.nr * K.k - K.bo)


def pairs(P):
    K = P.key
    h = K.Hf // K.k
    return [(2 * h * el + i, 2 * h * el + h + i) for el in range(K.ne) for i in range(h)] + \
           [(i, i) for i in range(K.bo // K.k, K.nr)]


def gram_matrix(P):
    """Entry (c, j) is the coefficient of g_j in the value of Gr at pt_N(c)."""
    F, Hf = P.F, P.key.Hf
    pw = F.powers(np.array([F.pt(P.N, c) for c in range(P.N)], U64), Hf)
    M = F.add(pw[:, :Hf], pw[:, ::-1][:, :Hf]).T.copy()
    M[:, 0] = 1
    return M


def combine(P, pub, R, z, x):
    """a (rho, nr, k), delta (rho, pairs, k) and tv (rho) for x (rho, nc)."""
    F, K, N, n, m, tau, tm, Hf, rho = P.F, P.key, P.N, P.n, P.m, P.tau, P.tau * P.m, P.key.Hf, len(x)
    at = [0]

    def take(*shape):
        size = int(np.prod(shape))
        at[0] += size
        return x[:, at[0] - size:at[0]].reshape((rho,) + shape)

    def dot(u, v):
        return F.mm(u.reshape(rho, -1), np.asarray(v, U64).reshape(-1, 1))[:, 0]

    a = np.zeros((rho, K.nr * K.k), U64)
    x1 = take(K.Jg)
    tv = dot(x1, F.of(z))
    a[:, K.y_off:K.y_off + K.Jg] = x1
    coef = F.small_mm(R.T, x1.T).T.reshape(rho, K.ne, N).copy()  # weights on coef(E)
    off = np.array([j for j in range(N) if j % P.s], np.intp)
    kt = slice(K.ne - tau, K.ne)
    coef[:, kt, off] = F.add(coef[:, kt, off], take(tau, len(off)))
    hat = F.mul(F.ntt(coef)[..., ::-1], U64(pow(N, -1, P.q)))  # weights on E^: the adjoint of INTT_N
    x3, x4 = take(n, tm, N), take(m, tm, N)
    tv = F.add(tv, F.add(dot(x3, pub.U), dot(x4, pub.V)))
    pr = np.zeros((rho, n, tm, N), U64)
    for i in range(n):
        pr = F.add(pr, F.mul(pub.A[:, i, None], x3[:, None, i]))
    for i in range(m):
        pr = F.add(pr, F.mul(pub.B[:, i, None], x4[:, None, i]))
    kk = np.zeros((rho, tau, N), U64)
    for i in range(m):
        kk = F.add(kk, F.mul(P.tinv, x4[:, i, i::m]))
    hat = F.add(hat, np.concatenate([u.reshape(rho, -1, N) for u in (pr, x3, x4, kk)], axis=1))
    a[:, :K.g_off] = hat[..., part1_order(N)].reshape(rho, -1)

    delta = np.zeros((rho, K.ne, Hf), U64)
    go, bo = K.g_off, K.bo

    def bits(w, width):
        nonlocal bo
        two = np.array([pow(2, u, P.q) for u in range(width)], U64)
        v = F.mul(w[..., None], two).reshape(rho, -1)
        a[:, bo:bo + v.shape[1]] = v
        bo += v.shape[1]

    for gr in K.groups:
        if gr.spectral:
            xs, xf, xb = take(Hf), take(1), take(Hf)
            delta[:, gr.lo:gr.hi] = xs[:, None]
            ag = F.sub(F.mm(xb, F.of(K.Tm)), F.mm(xs, gram_matrix(P)))
            ag[:, :1] = F.add(ag[:, :1], xf)
            a[:, go:go + Hf] = ag
            go += Hf
            bits(xf, gr.fb)
            bits(xb, gr.nb)
            tv = F.add(tv, dot(xb, [gr.bd[cls(P.d, i)] % P.q for i in range(Hf)]))
        else:
            xf = take(1)
            delta[:, gr.lo:gr.hi] = F.mul(xf, U64(pow(Hf, -1, P.q)))[:, None]
            bits(xf, gr.fb)
        tv = F.add(tv, dot(xf, [gr.F2 % P.q]))
    x6 = take(K.nr * K.k - K.bo)
    a[:, K.bo:] = F.sub(a[:, K.bo:], x6)
    assert at[0] == x.shape[1]
    delta = np.concatenate([delta.reshape(rho, -1, K.k), x6.reshape(rho, -1, K.k)], axis=1)
    return a.reshape(rho, K.nr, K.k), delta, tv


def hs(F, f, k):
    """sum_i (-1)^i f[i k] along the last axis."""
    return F.sub(F.sum(f[..., 0::2 * k], axis=-1), F.sum(f[..., k::2 * k], axis=-1))


def init_hash(P, pub):
    return H(P.tg(SYS_KEY + INIT), P.pd + pub.body)


def quadratic(P, a, delta, vals, ev):
    """sum_i I(a_i) P_i + sum I(delta) P_i P_i' at the points where ev evaluates and vals holds the rows."""
    F, (i0, i1) = P.F, np.array(pairs(P)).T
    prod = F.mul(vals[i0], vals[i1])
    return np.array([F.add(F.sum(F.mul(ev(F.intt(aj)), vals), axis=0), F.sum(F.mul(ev(F.intt(dj)), prod), axis=0))
                     for aj, dj in zip(a, delta)])


def prove(P, pub, E, cert, y, sigma, trace, tamper=None):
    F, K, k, nr, rho, ex = P.F, P.key, P.key.k, P.key.nr, P.key.rho, P.key.ex
    W = witness(P, E, cert, y)
    if tamper:
        tamper(W)
    trace.update(W=digest(W))
    W = W.reshape(nr, k)
    cs = Stream(P.tg(K.sys + COINS), sigma, 0)
    b = Unif(cs, P.q, nr * (K.l + 1)).reshape(nr, -1)
    rows = np.zeros((K.nt, K.D1), U64)
    rows[:nr, :k] = F.intt(W)
    rows[:nr, :K.l + 1] = F.add(rows[:nr, :K.l + 1], b)
    rows[:nr, k:] = F.add(rows[:nr, k:], b)
    rows[nr:] = Unif(cs, P.q, (K.nt - nr) * K.D1).reshape(-1, K.D1)
    Bm, Am = rows[nr:K.no].reshape(rho, ex, K.D1), rows[K.no:K.nq]
    Tm = np.zeros((rho, K.DQ1), U64)
    Tm[:, :K.D1] = Am
    for u, sh in enumerate(K.sh):
        Tm[:, sh:sh + K.D1] = F.add(Tm[:, sh:sh + K.D1], Bm[:, u])
    fix = hs(F, Tm, k)
    Am[:, 0], Tm[:, 0] = F.sub(Am[:, 0], fix), F.sub(Tm[:, 0], fix)
    node = commit(P, K, rows)
    tr = Transcript(P, K, init_hash(P, pub), node[1])
    proof = node[1] + prove_round0(P, K, tr, rows)
    R, z, msg = prove_round1(P, tr, [F.of(E).reshape(-1)], [y], [K.Tg2], [K.zbg], trace)
    proof += msg
    a, delta, tv = combine(P, pub, R[0], z[0], Unif(tr.ch(2), P.q, rho * count(P)).reshape(rho, -1))
    trace.update(nc=count(P), a=digest(a), delta=digest(delta), tv=[int(v) for v in tv])
    M = 1 << (K.DQ1 - 1).bit_length()
    Q = F.intt(quadratic(P, a, delta, F.ntt(rows[:nr], M), lambda f: F.ntt(f, M)))
    assert not Q[:, K.DQ1:].any()
    Q = F.add(Q[:, :K.DQ1], Tm)
    assert tamper or (F.mul(hs(F, Q, k), U64(k)) == tv).all()
    msg = Pack(Q, P.qb)
    tr.absorb(2, msg)
    return proof + msg + prove_openings(P, K, tr, rows, node, trace)


def verify(P, pub, rd):
    F, K, k, nr, rho, ex = P.F, P.key, P.key.k, P.key.nr, P.key.rho, P.key.ex
    rt = rd.take(NH, "rt")
    tr = Transcript(P, K, init_hash(P, pub), rt)
    Cp, raw = rd.unpack(K.eta * K.D1, P.qb, "C", P.q)
    tr.absorb(0, raw)
    z, raw = read_round1(rd, [K.Jg], [K.Tg2], [K.zbg])
    tr.absorb(1, raw)
    Q, raw = rd.unpack(rho * K.DQ1, P.qb, "Q", P.q)
    tr.absorb(2, raw)
    Q = Q.reshape(rho, K.DQ1)
    check_norms(z, [K.Tg2])
    pos, cols = read_openings(P, K, tr, rd)
    R = Bin(tr.ch(1, 0), K.Jg, K.ne * P.N)
    a, delta, tv = combine(P, pub, R, z[0], Unif(tr.ch(2), P.q, rho * count(P)).reshape(rho, -1))
    if (F.mul(hs(F, Q, k), U64(k)) != tv).any():
        raise Reject("hs(Q)")
    pw = F.powers(points(P, K, pos), K.DQ1)
    Am = F.sub(F.mm(Q, pw), quadratic(P, a, delta, cols[:nr], lambda f: F.mm(f, pw[:k])))
    Bm = cols[nr:].reshape(rho, ex, K.l)
    for u, sh in enumerate(K.sh):
        Am = F.sub(Am, F.mul(Bm[:, u], pw[sh]))
    check_root(P, K, tr, rd, rt, Cp.reshape(K.eta, K.D1), pos, pw, np.concatenate([cols, Am]))
