// Parameters, the relation, the challenges, and the formulas that prover and verifier share.
#pragma once
#include <algorithm>
#include <string>
#include "blake3.h"
inline int cdiv(long a, long b) { return (a + b - 1) / b; }
inline int lg_up(long n) {
    int k = 0;
    while ((1l << k) < n) k++;
    return k;
}
typedef std::vector<u8> Bytes;
typedef std::vector<F> Vec;

enum Type { IN, MSG, CV, STEP }; // STEP + j is round j (cells of 1,024 wires) or half-round j (cells of 512)
struct Params {
    int calls, a, m, k2, eta, a0, e, P, n1, t1, n2, t2, b[3];
    int tail, k0, nh, cpl, ncc, per, m1, m2, Pt, Pb, kp, S3, ps, sc, n3, nq, J2, J3, N2, N3, strands, nQ, k, ks, D, ap,
        m2p, nS, nB, N0, nc, nfib, j0, v0;
    std::vector<int> ty, pv, ms, off;
    std::vector<K> zinv,
        xden; // 1/Z'(h_l) for the lanes' points h_l = l, and the product of xi_i + xi_j over j other than i
    Hash id;
    void derive() {
        tail = cdiv(t1, a);
        k0 = k2 - tail;
        nh = k0 / 512;
        m2 = s * a;
        assert((k0 == 512 || k0 == 1024) && tail <= 64 && (eta == 1 || eta == 2));
        per = 14 / nh;
        cpl = (m2 - 1) / (16 / nh);
        ncc = cpl * (2 / nh) + 1;
        m1 = ncc + cpl * per;
        Pb = 512;
        Pt = nh == 2 ? 512 : k2;
        kp = k2 + Pt + Pb;
        S3 = cdiv(k0 / 2, s);
        ps = cdiv(30 * nh, a0);
        sc = cdiv(S3, a0);
        n3 = std::min(sc * a0, 2 * S3);
        nq = 2 * S3 - n3;
        J2 = 2 * c - 1;
        J3 = 3 * c - 2;
        N2 = m + J2;
        N3 = 2 * m + J3;
        strands = m * (ps + sc) + sc * J3 + (ps - sc) * J2;
        nQ = cdiv(strands, e - 1);
        k = a * k2;
        ks = std::max({eta * k, e * a0 * m1, e * (t1 + 1)});
        D = ks + P;
        ap = cdiv(D, k2);
        m2p = m2 + 2 * ap;
        nS = 4 * (m2p - 1) + 1;
        nB = m + f;
        N0 = nB + nQ + 1;
        nc = (s + 2) * t1;
        nfib = n1 / eta;
        j0 = (P - 1) / k2;
        v0 = (P - 1) % k2;
        assert(m * cpl == calls && P == ncc * a0 * e && nQ <= 256 && n1 % (eta * t1) == 0 && n1 <= (1 << s) - eta &&
               n2 % t2 == 0 && std::__gcd(e, (int)KM) == 1);
        for (int j = 0; j < ap; j++) off.push_back(j < ap - 1 ? j * k2 : D - k2);
        ty.resize(m1);
        pv.resize(m1);
        ms.resize(m1);
        for (int j = 0; j <= cpl; j++) {
            int o = out_cell(j - 1);
            ty[o] = nh == 2 ? IN : CV;
            ms[o] = o;
            pv[o] = j ? step_cell(j - 1, per - 1) : o;
            if (j == cpl) break;
            if (nh == 1) ty[2 * j] = MSG, pv[2 * j] = ms[2 * j] = 2 * j;
            for (int r = 0; r < per; r++) {
                int i = step_cell(j, r);
                ty[i] = STEP + r;
                pv[i] = r ? i - 1 : o;
                ms[i] = msg_cell(j);
            }
        }
        for (int l = 0; l < m; l++) {
            K p = 1;
            for (int j = 0; j < m; j++)
                if (j != l) p = kmul(p, l ^ j);
            zinv.push_back(kinv(p));
        }
        for (int i = 0; i < m2p; i++) {
            K p = 1;
            for (int j = 0; j < m2p; j++)
                if (j != i) p = kmul(p, i ^ j);
            xden.push_back(p);
        }
        int v[] = {s, c, calls, a, m, k2, eta, a0, e, P, n1, t1, n2, t2, b[0], b[1], b[2]};
        id = b3(key(ID), v, sizeof v);
    }
    // The cells that hold copies come first. Call j of a lane has its message in msg_cell(j) and its chaining value in
    // out_cell(j - 1), and out_cell(j) copies its output.
    int msg_cell(int j) const { return nh == 2 ? j : 2 * j; }
    int out_cell(int j) const { return nh == 2 ? j + 1 : std::min(2 * j + 3, 2 * cpl); }
    int step_cell(int j, int r) const { return ncc + j * per + r; }
    int cv_slot() const { return nh == 2 ? 30 : 0; }
    int wire(int half) const { return half ? 512 + tail : 0; } // the tail wires are 512, ..., 511 + tail
    // The strands: first all (p0, B_l), then (p0, Z B_l) for the slots p0 < sc that may hold cubic gates, then the
    // rest.
    int strand(int p0, int kind, int j) const {
        if (kind == 0) return p0 * m + j;
        if (kind == 1) return (ps + p0) * m + j;
        return (ps + sc) * m + (p0 < sc ? p0 * J3 : sc * J3 + (p0 - sc) * J2) + j;
    }
    int row(int st_) const { return st_ / (e - 1); }
    int expo(int st_, int cell, int slot) const { return e * (a0 * cell + slot % a0) + st_ % (e - 1); }
    K x_at(int p) const { return p + eta; } // position p of the first domain
    K pi(K x) const { return eta == 2 ? kmul(x, x) ^ x : x; }
    F coset(int j) const { return F(u128(2)) + emb(j); }            // t + j
    F y_at(int p) const { return coset(p / KM) * emb(p % KM + 1); } // position p of the second domain
    static int col_bytes(int R) { return 2 * R + cdiv(R, 4); }
    int nsym() const { return nQ + 3 * c; }
    enum Tag : u32 { ID, ORACLE, STATE, DIGEST, SEED, BITS, SYMS, FIBER, COLUMN, NODE1, NODE2, TOP1, TOP2 };
    static Key key(u32 tag, u32 x = 0, u32 y = 0, u32 z = 0) { return {{0x33636f69, tag, x, y, z, 0, 0, 0}}; }
};

// ---- The statement. Call j computes x_(j+1) = BLAKE3(x_j || x_(j-1)). The witness starts from x_0 and x_(-1), and the
// last output is public.
constexpr u32 FIXED[8] = {IV[0], IV[1], IV[2], IV[3], 0, 0, 64, START | END | ROOT};
inline K symbol(const u32 *w, int t) { // symbol t of 15 that pack 256 bits
    u64 v = w[s * t / 32] | (s * t / 32 < 7 ? (u64)w[s * t / 32 + 1] << 32 : 0);
    return v >> s * t % 32 & KM;
}
// Calls fn(iota, lane, cell, slot) for each copy symbol in constraint iota, and val(iota, value) for each nonzero right
// side.
template <class A, class B> int glue(const Params &p, const Hash &x, A fn, B val) {
    int n = 0, cv = p.cv_slot();
    u32 w[8];
    memcpy(w, x.b, 32);
    for (int j = 0; j < p.calls; j++) {
        int l = j / p.cpl, i = j % p.cpl, pl = (j - 1) / p.cpl, pi = (j - 1) % p.cpl;
        for (int t = 0; t < 15; t++) {
            fn(++n, l, p.out_cell(i - 1), cv + t);
            val(n, symbol(IV, t));
        }
        for (int t = 0; j && t < 15; t++) {
            fn(++n, l, p.msg_cell(i), t);
            fn(n, pl, p.out_cell(pi), cv + 15 + t);
        }
        for (int t = 0; j && t < 15; t++) {
            fn(++n, l, p.msg_cell(i), 15 + t);
            fn(n, pl, p.msg_cell(pi), t);
        }
    }
    for (int t = 0; t < 15; t++) {
        fn(++n, p.m - 1, p.out_cell(p.cpl - 1), cv + 15 + t);
        val(n, symbol(w, t));
    }
    return n;
}

// ---- Lemma 6 as tables over 16 words. A half-round commits to (d1, b1, d2, b2) for each quarter-round.
struct Half {
    int s1[16], r1[16], s2[16]; // state[i] = rotl(prev[s1], r1) + prev[s2], with s2 < 0 for no second term
    int nw[16];                 // new[i] = rotl(own[i], ROT[i % 4]) + (state | own)[nw]: the sums a1, c1, a2, c2
    int x[16], y[16], z[16],
        m[8]; // addition j is z = x + y (+ m for j < 8), with x in (state | new), y in (state | own), z in new
    explicit Half(int h) {
        for (int g = 0; g < 4; g++) {
            const int *q = IDX[(h + 1) % 2][g], *r = IDX[h % 2][g];
            int o = 4 * g;
            s1[q[0]] = o + 2, r1[q[0]] = 8, s2[q[0]] = o;
            s1[q[1]] = o + 3, r1[q[1]] = 0, s2[q[1]] = -1;
            s1[q[2]] = o + 3, r1[q[2]] = 7, s2[q[2]] = o + 1;
            s1[q[3]] = o + 2, r1[q[3]] = 0, s2[q[3]] = -1;
            nw[o] = r[3], nw[o + 1] = r[1], nw[o + 2] = 16 + o, nw[o + 3] = 16 + o + 1;
            x[2 * g] = r[0], y[2 * g] = r[1], z[2 * g] = o;
            x[2 * g + 1] = 16 + o, y[2 * g + 1] = 16 + o + 1, z[2 * g + 1] = o + 2;
            x[8 + 2 * g] = r[2], y[8 + 2 * g] = 16 + o, z[8 + 2 * g] = o + 1;
            x[9 + 2 * g] = 16 + o + 1, y[9 + 2 * g] = 16 + o + 2, z[9 + 2 * g] = o + 3;
        }
        for (int j = 0; j < 8; j++) m[j] = SCHED.v[h / 2 % 7][h % 2 * 8 + j];
    }
};
constexpr int ROT[4] = {16, 12, 8, 7};
// The gates of a cell are numbered so that those of three-operand additions come first. Within each group of k0 / 2,
// gate n has slot n mod S3 and weight beta_(n div S3), and the second group's slots follow the first's.

// ---- Challenges
struct Stream {
    Xof x;
    u8 buf[64];
    u64 n = 0;
    int pos = 64;
    explicit Stream(const Xof &x) : x(x) {}
    void read(void *o, int k) {
        for (int i = 0; i < k; i++) {
            if (pos == 64) x.block(n++, buf), pos = 0;
            ((u8 *)o)[i] = buf[pos++];
        }
    }
    u32 word() {
        u32 v;
        read(&v, 4);
        return v;
    }
    u32 below(u32 n_) {
        u32 v, lim = -(-n_ % n_);
        do v = word();
        while (lim && v >= lim);
        return v % n_;
    }
    template <class Ok> F elt(Ok ok) {
        for (;;) {
            u128 v;
            read(&v, 16);
            F r(v & (((u128)1 << f) - 1));
            if (ok(r)) return r;
        }
    }
    F elt() {
        return elt([](F) { return true; });
    }
    E nonzero_e() {
        for (;;) {
            E r;
            r.a = elt();
            r.b = elt();
            if (!r.zero()) return r;
        }
    }
};
inline Xof oracle(const Params &p, const Hash &x, const Hash *d, int i) {
    u8 q[160];
    memcpy(q, p.id.b, 32);
    memcpy(q + 32, x.b, 32);
    memcpy(q + 64, d, 32 * i);
    return xof(Params::key(Params::ORACLE), q, 64 + 32 * i);
}
struct Record {
    Hash x, d[3];
    F r, tau, kappa, psi, r2, zeta, gamma2;
    E theta, gamma;
    std::vector<int> p1, p2;            // the opened positions
    bool draw(const Params &p, int i) { // challenge i, and whether its grinding bits are zero
        Stream z(oracle(p, x, d, i));
        bool ok = !(z.word() & ((1u << p.b[i - 1]) - 1));
        auto nz = [](F v) { return !v.zero(); };
        if (i == 1) {
            r = z.elt([](F v) {
                for (int q = 1; q < c; q++)
                    if (c % q == 0 && in_subfield(v, q)) return false;
                return true;
            });
            tau = z.elt([](F v) { return !in_subfield(v, 1); });
            kappa = z.elt(nz);
            psi = z.elt(nz);
            theta = z.nonzero_e();
            gamma = z.nonzero_e();
        } else if (i == 2) {
            r2 = z.elt();
            zeta = z.elt();
            gamma2 = z.elt();
            p1.clear();
            for (int j = 0, n = p.n1 / p.t1; j < p.t1; j++) p1.push_back(j * n + z.below(n));
        } else {
            p2.clear();
            for (int j = 0, n = p.n2 / p.t2; j < p.t2; j++) p2.push_back(j * n + z.below(n));
        }
        return ok;
    }
};
// d_i = H(i, m_1, ..., m_i) is a chain: it absorbs d_(i-1) and m_i up to its nonce, and then the nonce.
inline Hash absorb(int i, const Hash &prev, const Bytes &head, const u8 *body, size_t n) {
    Bytes b;
    if (i > 1) b.assign(prev.b, prev.b + 32);
    b.insert(b.end(), head.begin(), head.end());
    b.insert(b.end(), body, body + n);
    return b3(Params::key(Params::STATE, i), b.data(), b.size());
}
inline Hash digest(int i, const Hash &state, const u8 *nonce) {
    u8 b[35];
    memcpy(b, state.b, 32);
    memcpy(b + 32, nonce, 3);
    return b3(Params::key(Params::DIGEST, i), b, 35);
}

// Elements of F take f bits each, and the last byte is padded with zeros.
inline int vec_bytes(int n) { return cdiv((long)n * f, 8); }
inline void pack(Bytes &o, const Vec &v) {
    size_t at = o.size();
    o.resize(at + vec_bytes(v.size()) + 17);
    for (size_t i = 0; i < v.size(); i++) {
        u128 a = v[i].canon(), lo;
        size_t bit = i * f;
        u8 *q = &o[at + bit / 8];
        memcpy(&lo, q, 16);
        lo |= a << bit % 8;
        memcpy(q, &lo, 16);
        if (bit % 8) q[16] |= a >> (128 - bit % 8);
    }
    o.resize(at + vec_bytes(v.size()));
}
inline bool unpack(Vec &v, const u8 *p, int n) {
    Bytes b(p, p + vec_bytes(n));
    b.resize(b.size() + 17);
    v.resize(n);
    for (int i = 0; i < n; i++) {
        size_t bit = (size_t)i * f;
        u128 a;
        memcpy(&a, &b[bit / 8], 16);
        a >>= bit % 8;
        if (bit % 8) a |= (u128)b[bit / 8 + 16] << (128 - bit % 8);
        v[i] = F(a & (((u128)1 << f) - 1));
    }
    return (long)n * f % 8 == 0 || !(p[vec_bytes(n) - 1] >> (long)n * f % 8);
}

// ---- What challenge 1 defines
struct Round1 {
    F Zr;
    Vec omega, wgate, wcopy, nu;
    std::vector<E> gam;
    Vec mu[2];
    int mu_rows;
    E xt;
    Round1(const Params &p, const Record &q) : Zr(ONE), omega(p.nB), nu((size_t)p.nQ * p.e), gam(p.N0 + 2) {
        for (int l = 0; l < p.m; l++) Zr *= omega[l] = q.r + emb(l);
        batch_inv(omega.data(), p.m);
        for (int l = 0; l < p.m; l++) omega[l] *= Zr * emb(p.zinv[l]);
        Vec rp(p.J3, ONE), kp(p.ps, q.kappa);
        for (int j = 1; j < p.J3; j++) rp[j] = rp[j - 1] * q.r;
        for (int j = 1; j < p.ps; j++) kp[j] = kp[j - 1] * q.kappa;
        for (int j = 0; j < f; j++) omega[p.m + j] = Zr * rp[j / s] * emb(1 << j % s);
        F ti = finv(q.tau);
        for (int p0 = 0; p0 < p.ps; p0++) {
            F w = Zr * kp[p0];
            for (int kind = 0; kind < 3; kind++) {
                if (kind == 1 && p0 >= p.sc) continue;
                if (kind) w *= Zr;
                F wt = w * ti;
                for (int j = 0, n = kind < 2 ? p.m : p0 < p.sc ? p.J3 : p.J2; j < n; j++) {
                    int st_ = p.strand(p0, kind, j), i = st_ % (p.e - 1);
                    nu[(size_t)p.row(st_) * p.e + (i ? p.e - i : 0)] = (kind < 2 ? omega[j] : rp[j]) * (i ? wt : w);
                }
            }
        }
        Vec slot(p.ps * p.a0);
        for (int n = 0; n < p.ps * p.a0; n++) slot[n] = kp[n / p.a0] * fpow(q.tau, n % p.a0);
        for (int g = 0; g < p.k0; g++) {
            int n = g % (p.k0 / 2);
            wgate.push_back(slot[g / (p.k0 / 2) * p.S3 + n % p.S3] * emb(1 << n / p.S3));
        }
        for (int g = 0; g < 512 * p.nh; g++)
            wcopy.push_back(Zr * slot[g / 256 * 15 + g % 256 / s] * emb(1 << g % 256 % s));
        gam[0] = {ONE, F()};
        for (int n = 1; n <= p.N0 + 1; n++) gam[n] = gam[n - 1] * q.gamma;
        mu_rows = p.row(p.ps * p.m - 1) + 1;
        for (auto &v : mu) v.resize((size_t)mu_rows * p.P);
        E th = {ONE, F()};
        int at = 0;
        glue(
            p, q.x,
            [&](int n, int l, int cell, int sl) {
                if (n > at) th = th * q.theta, at = n;
                int st_ = p.strand(sl / p.a0, 0, l);
                size_t i = (size_t)p.row(st_) * p.P + p.P - 1 - p.expo(st_, cell, sl);
                mu[0][i] += th.a;
                mu[1][i] += th.b;
            },
            [&](int, K v) { xt += th * emb(v); });
    }
};

// The Lagrange polynomials B'_i of the points xi_i = i, at a point of F, and their sums over neighbors.
struct Weights {
    Vec own, pv, ms;
    Weights(const Params &p, F x) : own(p.m2p), pv(p.m2p), ms(p.m2p) {
        int hit = -1;
        F M = ONE;
        for (int i = 0; i < p.m2p; i++) {
            own[i] = x + emb(i);
            if (own[i].zero()) hit = i;
        }
        if (hit >= 0) {
            own.assign(p.m2p, F());
            own[hit] = ONE;
        } else {
            for (int i = 0; i < p.m2p; i++) M *= own[i], own[i] *= emb(p.xden[i]);
            batch_inv(own.data(), p.m2p);
            for (auto &v : own) v *= M;
        }
        for (int i = 0; i < p.m1; i++) pv[p.pv[i]] += own[i], ms[p.ms[i]] += own[i];
    }
};

// Formula (2), on a row Ev, a top piece and a bottom piece.
struct Constraints {
    const Params &p;
    const Round1 &R;
    Buf<F> st_, nw, A, B, G, U;
    Constraints(const Params &p, const Round1 &R) : p(p), R(R), st_(512), nw(512), A(512), B(512), G(1024), U(256) {}
    static void rot(F *o, const F *a, int r, const F *b) { // rotl(a, r) + b on words of 32 elements
        for (int i = 0; i < 32; i++) o[i] = b ? a[(i - r) & 31] + b[i] : a[(i - r) & 31];
    }
    void state(const Half &H, const F *prev) {
        for (int i = 0; i < 16; i++)
            rot(st_ + 32 * i, prev + 32 * H.s1[i], H.r1[i], H.s2[i] < 0 ? 0 : prev + 32 * H.s2[i]);
    }
    void half(int h, const F *own, const F *prev, const F *msg, F *g3, F *g2) {
        Half H(h);
        if (h)
            state(H, prev);
        else
            for (int i = 0; i < 256; i++) st_[i] = prev[i], st_[256 + i] = FIXED[i / 32] >> i % 32 & 1 ? ONE : F();
        auto pick = [&](int i, const F *other) { return i < 16 ? st_ + 32 * i : other + 32 * (i - 16); };
        for (int i = 0; i < 16; i++) rot(nw + 32 * i, own + 32 * i, ROT[i % 4], pick(H.nw[i], own));
        for (int j = 0; j < 16; j++) {
            const F *x = pick(H.x[j], nw), *y = pick(H.y[j], own), *z = nw + 32 * H.z[j],
                    *t = j < 8 ? msg + 32 * H.m[j] : z;
            for (int i = 0; i < 32; i++) A[32 * j + i] = x[i] + t[i], B[32 * j + i] = y[i] + t[i];
            if (j < 8)
                for (int i = 0; i < 32; i++) U[32 * j + i] = x[i] + y[i] + t[i];
            else
                for (int i = 0; i < 32; i++) g2[32 * (j - 8) + i] = x[i] + y[i] + z[i]; // the carries
        }
        vmul(A, A, B, 512);
        for (int j = 0; j < 8; j++) {
            const F *z = nw + 32 * H.z[j], *t = msg + 32 * H.m[j];
            F *a = A + 32 * j, *b = B + 32 * j, *u = U + 32 * j, *g = g2 + 32 * j;
            for (int i = 31; i > 0; i--) g[i] += A[256 + 32 * j + i - 1] + g[i - 1];
            for (int i = 31; i >= 0; i--) {
                F v = i ? a[i - 1] + t[i - 1] : F();
                a[i] = u[i] + v;
                b[i] = u[i] + z[i];
                g3[32 * j + i] = a[i] + z[i];
                u[i] = v;
            }
        }
        vmul(A, A, B, 256);
        for (int i = 0; i < 256; i++)
            if (i % 32) g3[i] += A[i - 1] + U[i - 1];
    }
    F operator()(const Weights &W, const F *Ev, const F *top, const F *bot) {
        Vec sel(STEP + p.per);
        for (int i = 0; i < p.m1; i++) sel[p.ty[i]] += W.own[i];
        F o = (W.own[p.m2 + 2 * p.j0] + W.own[p.m2 + 2 * p.j0 + 1]) * Ev[p.v0];
        const F *wc = R.wcopy.data();
        for (int t = 0; t < STEP + p.per; t++) {
            if (sel[t].zero()) continue;
            F v;
            if (t >= STEP) {
                for (int j = 0; j < p.nh; j++)
                    half(p.nh * (t - STEP) + j, Ev + p.wire(j), j ? Ev : top, bot, G + 256 * j, G + 256 * (p.nh + j));
                v = dot(G, R.wgate.data(), p.k0);
            } else {
                if (t != CV) v = dot(Ev, wc, 512);
                if (t != MSG) {
                    int o_ = t == IN ? 512 : 0;
                    state(Half(14), top);
                    for (int i = 0; i < 256; i++) A[i] = st_[i] + st_[256 + i];
                    v += dot(Ev + p.wire(t == IN), wc + o_, 256) + dot(A, wc + o_ + 256, 256);
                }
            }
            o += sel[t] * v;
        }
        return o;
    }
};

// The claims at the opened columns. With T[q][i'] = sum over u of beta_u^(2^q) F_(u,i'), claim n is zeta^n times a
// combination of the a rows T[q][.] (conjugate claims) or of the blocks of G.
struct Claims {
    Vec frob_beta, w, pole, zeta; // w has max(a, ap) weights for each claim, times zeta^n
    int stride;
    Claims(const Params &p, const Record &q) : stride(std::max(p.a, p.ap)) {
        for (int j = 0; j < s; j++)
            for (int u = 0; u < s; u++) frob_beta.push_back(emb(kpow(1 << u, 1u << j)));
        w.resize((size_t)p.nc * stride);
        F zt = ONE;
        for (int j = 0, n = 0; j < p.t1; j++) {
            K x = p.x_at(q.p1[j]), z = p.pi(x);
            for (int i = 0; i < s + 2; i++, n++, z = kmul(z, z)) {
                zeta.push_back(zt *= q.zeta);
                pole.push_back(emb(i < s ? kpow(z, p.a) : x));
                for (int r = 0; r < (i < s ? p.a : p.ap); r++)
                    w[n * stride + r] = zt * emb(i < s ? kpow(z, r) : kpow(x, p.off[r]));
            }
        }
    }
};

// A subtree of n leaves pairs its first 2 (n - 2^h) leaves, and is then a full tree of height h.
struct Shape {
    int n, h, extra;
    explicit Shape(int n) : n(n), h(lg_up(n + 1) - 1), extra(n - (1 << h)) {}
    int depth(int i) const { return h + (i < 2 * extra); }
};
