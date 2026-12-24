"""SPEC section 7: client proof. pub has A, B, U, V (NTT domain), kid, tag, h, ht, ct, u, v."""
import numpy as np
from .core import *


def matvec(F, M, v):
    """M (a, b, N) times v (.., b, N), all in the NTT domain."""
    return F.sum(F.mul(M, v[..., None, :, :]), axis=-2)


def tr_(M):
    return np.swapaxes(M, 0, 1)


def init_hash(P, pub):
    return HF(P.tg(SYS_CLIENT + INIT), pub.kid, pub.tag, enc(pub.h) if P.tau == 2 else b"", pub.ct)


def projected(P, pub, r, beta):
    """s_0 and s_1 for r (G, n, N) and beta (G, tau m, N) over F."""
    F = P.F
    rh, bh = F.ntt(r), F.ntt(beta)
    e = F.sub(pub.u, F.intt(F.add(matvec(F, tr_(pub.A), rh), matvec(F, pub.U, bh))))
    wh = F.intt(F.mul(P.that, F.sub(F.ntt(pub.v), F.add(matvec(F, tr_(pub.B), rh), matvec(F, pub.V, bh)))))
    parts = [r, e, beta, F.mul(beta, U64(P.L))]
    if P.tau == 2:
        parts.append(F.intt(F.mul(P.tinv, F.sub(bh[:, P.m:], F.mul(F.ntt(F.of(pub.ht)), bh[:, :P.m])))))
    return np.concatenate([x.reshape(-1) for x in parts]), wh.reshape(-1)


def lengths(P):
    tm = P.tau * P.m
    return P.G * P.N * (2 * P.n + 2 * tm + (P.m if P.tau == 2 else 0)), P.G * P.N * P.m


def linear_form(P, pub, R, z, gamma):
    """a (e, nr k) and tv of step 2, plane by plane. The adjoint of multiplication by c(X) is
    multiplication by c(X^-1), which reverses the NTT of c."""
    F, C, e, G, N, n, m, tm = P.F, P.client, P.e, P.G, P.N, P.n, P.m, P.tau * P.m
    g0, g1 = gamma[:, :P.J[0]], gamma[:, P.J[0]:]
    al0, al1 = F.small_mm(R[0].T, g0.T).T, F.small_mm(R[1].T, g1.T).T
    cuts = np.cumsum([G * n * N, G * n * N, G * tm * N, G * tm * N])
    ar, ae, ab, aL, ax = np.split(al0, cuts, axis=1)
    rev = lambda x: x[..., ::-1]
    aeh = F.ntt(ae.reshape(e, G, n, N))
    awh = F.mul(F.ntt(al1.reshape(e, G, m, N)), rev(P.that))  # adjoint of t
    a_r = F.sub(ar.reshape(e, G, n, N), F.intt(F.add(matvec(F, rev(pub.A), aeh), matvec(F, rev(pub.B), awh))))
    bh = F.neg(F.add(matvec(F, tr_(rev(pub.U)), aeh), matvec(F, tr_(rev(pub.V)), awh)))
    if P.tau == 2:
        axh = F.mul(F.ntt(ax.reshape(e, G, m, N)), rev(P.tinv))
        extra = np.concatenate([F.neg(F.mul(axh, rev(F.ntt(F.of(pub.ht))))), axh], axis=2)
        bh = F.add(bh, extra)
    a_b = F.add(F.add(ab, F.mul(aL, U64(P.L))), F.intt(bh).reshape(e, -1))
    a = np.concatenate([a_r.reshape(e, -1), a_b, gamma], axis=1)
    a = np.concatenate([a, np.zeros((e, C.nr * C.k - a.shape[1]), U64)], axis=1)
    tv_ = F.intt(F.mul(P.that, F.ntt(pub.v)))
    const = F.add(F.mm(ae, pub.u.reshape(-1, 1)), F.mm(al1, tv_.reshape(-1, 1)))
    tv = F.sub(F.mm(gamma, F.of(np.concatenate(z)).reshape(-1, 1)), const)[:, 0]
    return a, tuple(int(x) for x in tv)


def reserved(mu):
    top = (1 << mu) - 1
    res = {0: 0, top: 1}
    for j in range(1, mu):
        res[1 << (mu - j)] = 2 * j
        res[top - (1 << (mu - j))] = 2 * j + 1
    assert len(res) == 2 * mu
    return res, [i for i in range(1 << mu) if i not in res]


def eq_table(F, r):
    t = [F.kconst(1)]
    for rj in r:  # r_1 goes with the top bit
        t = [F.kmul(x, y) for x in t for y in (F.ksub(F.kconst(1), rj), rj)]
    return t


def challenge(P, tr, j):
    return tuple(int(x) for x in Unif(tr.ch(2 + j), P.q, P.e))


def prove(P, pub, r, beta, y, sigma, trace, tamper=None):
    F, C, e, k, nr, mu = P.F, P.client, P.e, P.client.k, P.client.nr, P.client.mu
    W = np.concatenate([r.reshape(-1), beta.reshape(-1), y[0], y[1]])
    W = np.concatenate([W, np.zeros(nr * k - len(W), U64)]).reshape(nr, k)
    if tamper:
        tamper(W)
    cs = Stream(P.tg(C.sys + COINS), sigma, 0)
    rows = np.concatenate([np.concatenate([W, Unif(cs, P.q, nr * (C.l + 1)).reshape(nr, -1)], axis=1),
                           Unif(cs, P.q, (C.nt - nr) * C.D1).reshape(-1, C.D1)])
    U1, U0 = rows[nr:nr + e], rows[nr + e:nr + 2 * e]
    U0[:, 0] = F.neg(U1[:, 1])
    node = commit(P, C, rows)
    tr = Transcript(P, C, init_hash(P, pub), node[1])
    trace.update(h=[x.hex() for x in tr.h], rt=node[1].hex())
    proof = node[1] + prove_round0(P, C, tr, rows)
    R, z, msg = prove_round1(P, tr, projected(P, pub, r, beta), y, P.T2, P.zb, trace)
    proof += msg

    gamma = Unif(tr.ch(2), P.q, e * sum(P.J)).reshape(e, -1)
    a, tv = linear_form(P, pub, R, z, gamma)
    assert tamper or tuple(F.mm(a, W.reshape(-1, 1))[:, 0]) == tv
    trace.update(a=digest(a), tv=list(tv))
    res, free = reserved(mu)
    idx, top = free[:nr], (1 << mu) - 1
    ta, tw = np.zeros((e, 1 << mu, k), U64), np.zeros((e, 1 << mu, k), U64)
    ta[:, idx] = a.reshape(e, nr, k)
    for i, c in res.items():
        ta[0, i, c] = 1
    tw[0, idx], tw[:, 0], tw[:, top] = W, U0[:, :k], U1[:, :k]
    rs = []
    for j in range(1, mu + 1):
        half = 1 << (mu - j)
        da, dw = F.sub(ta[:, half:], ta[:, :half]), F.sub(tw[:, half:], tw[:, :half])
        msg = Pack(F.kdot(ta[:, :half], tw[:, :half]) + F.kdot(da, dw), P.qb)
        tr.absorb(1 + j, msg)
        proof += msg
        rj = challenge(P, tr, j)
        if rj in (F.kconst(0), F.kconst(1)):
            raise Restart("r_j")
        rs.append(rj)
        ta, tw = F.add(ta[:, :half], F.kscale(rj, da)), F.add(tw[:, :half], F.kscale(rj, dw))
    eq = eq_table(F, rs)
    eqi = np.array([eq[i] for i in idx], U64).T
    Vp = F.add(F.mm(eqi, rows[:nr]), F.add(F.kscale(eq[0], U0), F.kscale(eq[top], U1)))
    msg = Pack(Vp, P.qb)
    tr.absorb(2 + mu, msg)
    trace.update(sumcheck_r=[list(x) for x in rs])
    return proof + msg + prove_openings(P, C, tr, rows, node, trace)


def verify(P, pub, rd):
    """Raises DeserializeError, SampleFail or Reject."""
    F, C, e, k, nr, mu = P.F, P.client, P.e, P.client.k, P.client.nr, P.client.mu
    rt = rd.take(NH, "rt")
    tr = Transcript(P, C, init_hash(P, pub), rt)
    Cp, raw = rd.unpack(C.eta * C.D1, P.qb, "C", P.q)
    tr.absorb(0, raw)
    z, raw = read_round1(rd, P.J, P.T2, P.zb)
    tr.absorb(1, raw)
    sc, rs = [], []
    for j in range(1, mu + 1):
        v, raw = rd.unpack(2 * e, P.qb, "sumcheck_%d" % j, P.q)
        tr.absorb(1 + j, raw)
        sc.append((tuple(v[:e]), tuple(v[e:])))
        rs.append(challenge(P, tr, j))
    Vp, raw = rd.unpack(e * C.D1, P.qb, "Vp", P.q)
    tr.absorb(2 + mu, raw)
    Vp = Vp.reshape(e, C.D1)
    check_norms(z, P.T2)
    if any(r in (F.kconst(0), F.kconst(1)) for r in rs):
        raise Reject("r_j")
    pos, cols = read_openings(P, C, tr, rd)
    res, free = reserved(mu)
    idx, top, eq = free[:nr], (1 << mu) - 1, eq_table(F, rs)
    eqi = np.array([eq[i] for i in idx], U64).T
    pw = F.powers(points(P, C, pos), C.D1)
    rest = F.sub(F.mm(Vp, pw), F.add(F.mm(eqi, cols[:nr]), F.kscale(eq[top], cols[nr:])))
    U0 = F.kscale(F.kinv(eq[0]), rest)
    check_root(P, C, tr, rd, rt, Cp.reshape(C.eta, C.D1), pos, pw, np.concatenate([cols, U0]))

    c = lengths(P)
    R = [Bin(tr.ch(1, a), P.J[a], c[a]) for a in range(2)]
    a, cl = linear_form(P, pub, R, z, Unif(tr.ch(2), P.q, e * sum(P.J)).reshape(e, -1))
    for (c0, c2), r in zip(sc, rs):
        c1 = F.ksub(F.ksub(cl, F.kadd(c0, c0)), c2)
        cl = F.kadd(c0, F.kmul(r, F.kadd(c1, F.kmul(c2, r))))
    want = F.kconst(0)
    a = a.reshape(e, nr, k)
    for i in range(nr):
        want = F.kadd(want, F.kmul(eq[idx[i]], F.kdot(a[:, i], Vp[:, :k])))
    for i, c in res.items():
        want = F.kadd(want, F.kmul(eq[i], Vp[:, c]))
    if cl != want:
        raise Reject("sumcheck")
