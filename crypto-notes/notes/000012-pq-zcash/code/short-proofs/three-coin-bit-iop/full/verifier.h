// The two halves of the verifier (Section F): a validator derives the record, and Check reads the body without calling
// the oracle.
#pragma once
#include "protocol.h"

inline bool validate(const Params &p, const Hash &x, const Hash *stub, Record &q) {
    q.x = x;
    memcpy(q.d, stub, 96);
    return q.draw(p, 1) & q.draw(p, 2) & q.draw(p, 3);
}
enum {
    V1 = 1,
    V2 = 2,
    V3 = 4,
    V4E = 8,
    V4G = 16,
    D1 = 32,
    D2 = 64,
    D3 = 128,
    FORMAT = 256,
    GRIND = 512
}; // checks that a test may leave out
struct Counts {
    u64 hashing = 0, weights = 0, mu = 0, nu = 0, conj = 0, rest = 0;
};

inline bool read_column(K *o, const u8 *b, int R) {
    for (int i = 0; i < R; i++) o[i] = b[i] | b[R + i] << 8 | (b[2 * R + i / 4] >> 2 * (i % 4) & 3) << 16;
    return R % 4 == 0 || !(b[2 * R + R / 4] >> 2 * (R % 4));
}
inline F read_f(const K *v) {
    u128 a = 0;
    for (int j = 0; j < c; j++) a |= (u128)v[j] << s * j;
    return from_k(a);
}
inline Hash climb(u32 tag, const Shape &sh, int j, int i, Hash h, const u8 *&b) {
    auto up = [&](int d) {
        u8 t[64];
        memcpy(t + 32 * (i & 1), h.b, 32);
        memcpy(t + 32 * (~i & 1), b, 32);
        b += 32;
        i /= 2;
        h = b3(Params::key(tag, j, d, i), t, 64);
    };
    if (i < 2 * sh.extra)
        up(0);
    else
        i -= sh.extra;
    for (int d = 1; d <= sh.h; d++) up(d);
    return h;
}

inline bool check(const Params &p, const Record &q, const Bytes &body, int skip = 0, Counts *cnt = nullptr) {
    typedef Params T;
    const int o1 = p.eta - 1, k2 = p.k2, cB = T::col_bytes(p.nB), cS = T::col_bytes(p.nsym()), R2 = p.m2p * c,
              c2 = T::col_bytes(R2);
    const int n2 = vec_bytes(p.nS + p.e), n3 = vec_bytes(k2 + p.kp);
    const Shape s1(p.nfib / p.t1), s2(p.n2 / p.t2);
    size_t want = 41 + n2 + n3;
    for (int j = 0; j < p.t1; j++) want += 64 * p.eta + cB + cS + 32 * (o1 + s1.depth((q.p1[j] >> o1) - j * s1.n));
    for (int j = 0; j < p.t2; j++) want += c2 + 32 * s2.depth(q.p2[j] - j * s2.n);
    if (body.size() != want) return false;
    u64 h0 = compressions, mark = products;
    Counts unused;
    Counts &n = cnt ? *cnt : unused;
    auto lap = [&](u64 &v) {
        v += products - mark;
        mark = products;
    };

    // Roots, digests and formats
    const u8 *slt = body.data(), *nc1 = slt + 32, *m2 = nc1 + 3, *nc2 = m2 + n2, *m3 = nc2 + 3, *nc3 = m3 + n3,
             *b = nc3 + 3;
    std::vector<K> U((size_t)p.t1 * p.nB), Q((size_t)p.t1 * p.nsym()), y2(R2);
    Vec C2((size_t)p.t2 * p.m2p);
    std::vector<Hash> roots;
    bool format = true;
    for (int j = 0; j < p.t1; j++) {
        int pos = q.p1[j], fib = pos >> o1;
        Hash h = b3(T::key(T::BITS, fib), b, 64 + cB + (o1 ? 0 : cS));
        format &= read_column(&U[j * p.nB], b + 64, p.nB);
        format &= read_column(&Q[j * p.nsym()], b + 64 * p.eta + cB, p.nsym());
        if (o1) {
            u8 t[96];
            memcpy(t, h.b, 32);
            memcpy(t + 32 + 32 * (pos & 1), b3(T::key(T::SYMS, pos), b + 64 + cB, 64 + cS).b, 32);
            memcpy(t + 64 - 32 * (pos & 1), b + 128 + cB + cS, 32);
            h = b3(T::key(T::FIBER, fib), t, 96);
        }
        b += 64 * p.eta + cB + cS + 32 * o1;
        roots.push_back(climb(T::NODE1, s1, j, fib - j * s1.n, h, b));
    }
    Hash rt1 = b3(T::key(T::TOP1), roots.data(), 32 * p.t1);
    roots.clear();
    for (int j = 0; j < p.t2; j++) {
        Hash h = b3(T::key(T::COLUMN, q.p2[j]), b, c2);
        format &= read_column(y2.data(), b, R2);
        for (int i = 0; i < p.m2p; i++) C2[j * p.m2p + i] = read_f(&y2[i * c]);
        b += c2;
        roots.push_back(climb(T::NODE2, s2, j, q.p2[j] - j * s2.n, h, b));
    }
    Hash rt2 = b3(T::key(T::TOP2), roots.data(), 32 * p.t2);
    Bytes head(slt, slt + 32);
    head.insert(head.end(), rt1.b, rt1.b + 32);
    if (!(skip & D1) && !(digest(1, absorb(1, Hash{}, head, 0, 0), nc1) == q.d[0])) return false;
    if (!(skip & D2) && !(digest(2, absorb(2, q.d[0], Bytes(rt2.b, rt2.b + 32), m2, n2), nc2) == q.d[1])) return false;
    if (!(skip & D3) && !(digest(3, absorb(3, q.d[1], {}, m3, n3), nc3) == q.d[2])) return false;
    n.hashing = compressions - h0;
    Vec sr, eg;
    format &= unpack(sr, m2, p.nS + p.e);
    format &= unpack(eg, m3, k2 + p.kp);
    if (!(skip & FORMAT) && !format) return false;
    const F *S = sr.data(), *rem = S + p.nS, *Ev = eg.data(), *g = Ev + k2;

    Round1 R(p, q);
    Weights W(p, q.r2);
    Claims cl(p, q);
    lap(n.weights);
    F miss = rem[0], t = ONE, ta = fpow(q.tau, p.a0);
    for (int i = 0; i < p.m1; i++, t *= ta) miss += t * horner(S, p.nS, emb(i));
    if (!(skip & V1) && !miss.zero()) return false;
    if (!(skip & V2) &&
        !(horner(S, p.nS, emb(p.m2 + 2 * p.j0)) == R.xt.a && horner(S, p.nS, emb(p.m2 + 2 * p.j0 + 1)) == R.xt.b))
        return false;
    if (!(skip & V3) && !(horner(S, p.nS, q.r2) == Constraints(p, R)(W, Ev, g + p.Pb + k2, g))) return false;
    lap(n.rest);

    // The right sides of the claims
    Vec rhs(p.nc), pw((size_t)p.t1 * (p.P + 1)), u(p.nB), nv(p.t1);
    std::vector<E> gv(p.t1);
    for (int j = 0; j < p.t1; j++) {
        K x = p.x_at(q.p1[j]), y = 1, *v = &U[j * p.nB];
        for (int i = 0; i <= p.P; i++, y = kmul(y, x)) pw[j * (p.P + 1) + i] = emb(y);
        for (int r = 0; r < p.nB; r++) gv[j] += R.gam[r + 1] * emb(v[r]);
        lap(n.rest);
        for (int i = 0; i < s; i++) {
            for (int r = 0; r < p.nB; r++) u[r] = emb(v[r]), v[r] = kmul(v[r], v[r]);
            rhs[j * (s + 2) + i] = dot(R.omega.data(), u.data(), p.nB);
        }
        lap(n.conj);
    }
    std::vector<E> mq(p.t1);
    for (int r = 0; r < p.nQ; r++)
        for (int j = 0; j < p.t1; j++) {
            const F *x = &pw[j * (p.P + 1)];
            F v = emb(Q[j * p.nsym() + r]);
            nv[j] += dot(&R.nu[(size_t)r * p.e], x, p.e) * v;
            lap(n.nu);
            if (r < R.mu_rows)
                mq[j] += E{dot(&R.mu[0][(size_t)r * p.P], x, p.P), dot(&R.mu[1][(size_t)r * p.P], x, p.P)} * v;
            lap(n.mu);
            gv[j] += R.gam[p.nB + 1 + r] * v;
            lap(n.rest);
        }
    for (int j = 0; j < p.t1; j++) {
        const F *x = &pw[j * (p.P + 1)];
        const K *m = &Q[j * p.nsym() + p.nQ];
        F M2 = read_f(m);
        E br = gv[j] + R.gam[p.N0] * M2;
        br.a += (nv[j] + q.psi * M2 + dot(rem, x, p.e)) * finv(x[p.e] + q.tau);
        E v = mq[j] + br * x[p.P] + R.gam[p.N0 + 1] * E{read_f(m + c), read_f(m + 2 * c)};
        rhs[j * (s + 2) + s] = v.a;
        rhs[j * (s + 2) + s + 1] = v.b;
    }
    vmul(rhs.data(), rhs.data(), cl.zeta.data(), p.nc);

    // (V4)
    Vec gp(p.m2p, q.gamma2), yp(p.kp), Tq(s * p.a), blocks(2 * p.ap), num(p.nc), den(p.nc);
    for (int i = 1; i < p.m2p; i++) gp[i] = gp[i - 1] * q.gamma2;
    for (int j = 0; j < p.t2; j++) {
        F y = p.y_at(q.p2[j]);
        const F *col = &C2[j * p.m2p];
        yp[0] = ONE;
        for (int i = 1; i < p.kp; i++) yp[i] = yp[i - 1] * y;
        if (!(skip & V4E) && !(dot(Ev, yp.data(), k2) == dot(W.own.data(), col, p.m2p))) return false;
        for (int i = 0; i < s; i++)
            for (int r = 0; r < p.a; r++) Tq[i * p.a + r] = dot(&cl.frob_beta[i * s], col + r * s, s);
        for (int r = 0; r < 2 * p.ap; r++) blocks[r % 2 * p.ap + r / 2] = col[p.m2 + r];
        for (int k = 0; k < p.nc; k++) {
            int i = k % (s + 2);
            num[k] = rhs[k] + (i < s ? dot(&cl.w[k * cl.stride], &Tq[i * p.a], p.a)
                                     : dot(&cl.w[k * cl.stride], &blocks[(i - s) * p.ap], p.ap));
            den[k] = y + cl.pole[k];
        }
        batch_inv(den.data(), p.nc);
        F v = dot(num.data(), den.data(), p.nc) + dot(gp.data(), col, p.m2p) + yp[p.Pt] * dot(W.pv.data(), col, p.m2p);
        if (!(skip & V4G) && !(dot(g, yp.data(), p.kp) == v * yp[p.Pb] + dot(W.ms.data(), col, p.m2p)))
            return false; // both sides times y^Pb
    }
    lap(n.rest);
    return true;
}
