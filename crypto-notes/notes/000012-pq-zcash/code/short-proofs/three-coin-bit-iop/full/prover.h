// The prover of the wallet proof (Sections B and F).
#pragma once
#include <chrono>
#include <memory>
#include "quotient.h"

// A column is its low bytes, its middle bytes, and its top two bits, four to a byte. Zeros follow up to the next block.
inline void column(u8 *d, const u8 *v, int G, int R) {
    for (int j = 0; j < 2; j++)
        for (int g = 0; g < G; g++) st(d + j * R + 64 * g, ld(v + 64 * (G * j + g)));
    for (int g = 0; g < G; g++) {
        Z x = _mm512_madd_epi16(_mm512_maddubs_epi16(ld(v + 64 * (2 * G + g)), _mm512_set1_epi16(0x0401)),
                                bc(0x00100001));
        _mm_storeu_si128((__m128i *)(d + 2 * R + 16 * g), _mm512_cvtepi32_epi8(x));
    }
    st(d + 2 * R + 16 * G, bc(0));
}
inline void keys16(Z *k, const Key &base, int word, Z idx) {
    for (int i = 0; i < 8; i++) k[i] = bc(base.w[i]);
    k[word] = idx;
}
const Z LANE = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);

struct Tree {
    int t;
    Shape sh;
    Buf<Hash> leaf, node;
    Hash root; // node: for each stratum, 2^h values, then 2^(h-1), and so on
    Tree(int n, int t) : t(t), sh(n / t), leaf(n + 32), node(((size_t)t << (sh.h + 1)) + 32) {}
    Hash *level(int j, int d) const { return node + ((size_t)j << (sh.h + 1)) + (2 << sh.h) - (2 << (sh.h - d)); }
    void build(u32 tag, u32 top) {
        std::vector<Hash> roots;
        auto pairs = [&](Hash *o, const Hash *in, int n, int j, int d) {
            for (int i = 0; i < n; i += 16) {
                Z k[8], h[8];
                keys16(k, Params::key(tag, j, d), 4, add(LANE, bc(i)));
                hash16(h, k, 0, in[2 * i].b, 64, 64);
                store16(o + i, h, 0, n - i);
            }
        };
        for (int j = 0; j < t; j++) {
            const Hash *L = leaf + (size_t)j * sh.n;
            pairs(level(j, 0), L, sh.extra, j, 0);
            memcpy(level(j, 0) + sh.extra, L + 2 * sh.extra, 32 * (sh.n - 2 * sh.extra));
            for (int d = 1; d <= sh.h; d++) pairs(level(j, d), level(j, d - 1), 1 << (sh.h - d), j, d);
            roots.push_back(*level(j, sh.h));
        }
        root = b3(Params::key(top), roots.data(), 32 * t);
    }
    void path(Bytes &o, int j, int i) const {
        auto put_ = [&](const Hash &h) { o.insert(o.end(), h.b, h.b + 32); };
        if (i < 2 * sh.extra)
            put_(leaf[(size_t)j * sh.n + (i ^ 1)]), i /= 2;
        else
            i -= sh.extra;
        for (int d = 0; d < sh.h; d++, i /= 2) put_(level(j, d)[i ^ 1]);
    }
};

// The least nonce whose challenge has zero grinding bits, 16 tries at a time.
inline bool grind(const Params &p, Record &q, int i, const Hash &state, u8 *nonce) {
    q.d[i - 1] = Hash{};
    Xof o = oracle(p, q.x, q.d, i);
    Z kd[8], m[16], n[16], cv[8], h[8], zero = bc(0);
    u32 sw[8];
    memcpy(sw, state.b, 32);
    keys16(kd, Params::key(Params::DIGEST, i), 7, zero);
    for (int j = 0; j < 16; j++) m[j] = j < 8 ? bc(sw[j]) : zero, n[j] = bc(o.m[j]);
    for (int j = 0; j < 8; j++) cv[j] = bc(o.cv[j]);
    for (u32 x = 0; x < 1u << 24; x += 16) {
        m[8] = add(LANE, bc(x));
        compress16(n + (i == 2 ? 8 : 0), kd, m, zero, zero, 35, KEYED | START | END | ROOT);
        compress16(h, cv, n, zero, zero, o.len, o.fl | ROOT);
        if (__mmask16 k = _mm512_testn_epi32_mask(h[0], bc((1u << p.b[i - 1]) - 1))) {
            x += __builtin_ctz(k);
            memcpy(nonce, &x, 3);
            q.d[i - 1] = digest(i, state, nonce);
            return q.draw(p, i);
        }
    }
    return false;
}
// Two sums of products in K: lanes of a and of b, each times the lanes of q.
struct PairDot {
    Z acc = bc(0);
    void add(Z a, Z b, Z q) {
        Z ae = _mm512_maskz_mov_epi32(0x5555, a) | _mm512_slli_epi64(b, 36),
          ao = _mm512_srli_epi64(a, 32) | _mm512_slli_epi64(_mm512_srli_epi64(b, 32), 36);
        Z qe = _mm512_maskz_mov_epi32(0x5555, q), qo = _mm512_srli_epi64(q, 32);
        acc = x3(acc, _mm512_clmulepi64_epi128(ae, qe, 0), _mm512_clmulepi64_epi128(ae, qe, 0x11)) ^
              _mm512_clmulepi64_epi128(ao, qo, 0) ^ _mm512_clmulepi64_epi128(ao, qo, 0x11);
    }
    void get(K &a, K &b) const {
        u128 v;
        F r = fold4(acc);
        memcpy(&v, &r.v, 16);
        a = kred((u64)v & ((1ull << 36) - 1));
        b = kred(v >> 36);
    }
};

enum Cheat {
    HONEST,
    FIX_S,
    FIX_REM,
    FIX_G,
    BEND_U,
    BEND_E,
    BEND_G,
    BEND_TOP,
    IDLE1,
    IDLE2,
    IDLE3,
    PAD_U,
    PAD_Q,
    PAD_F,
    PAD_M2,
    PAD_M3
}; // departures from the protocol, for the tests
struct Proof {
    Hash stub[3];
    Bytes body;
};
struct Clock {
    std::vector<std::pair<const char *, double>> laps;
    std::chrono::steady_clock::time_point t = std::chrono::steady_clock::now();
    void lap(const char *n) {
        auto u = std::chrono::steady_clock::now();
        laps.push_back({n, std::chrono::duration<double>(u - t).count()});
        t = u;
    }
};

// w holds the assignment in its lane rows. The prover adds the masks.
inline bool prove(const Params &p, const Setup &S, const Key &seed, const Hash &x, Bits &w, Proof &pf, Clock &ck,
                  Cheat cheat = HONEST) {
    typedef Params T;
    const int KD = lg_up(p.D), GB = cdiv(p.nB, 64), GS = cdiv(p.nsym(), 64), o1 = p.eta - 1, k2 = p.k2;
    const size_t wB = 192 * GB, wS = 192 * GS, ND = (size_t)1 << KD;
    const int padded = cheat == PAD_U ? p.nB : cheat == PAD_Q ? p.nsym() : cheat == PAD_F ? p.m2p * c : 0;
    auto column = [&](u8 *d, const u8 *v, int G, int R) {
        ::column(d, v, G, R);
        if (R == padded) d[T::col_bytes(R) - 1] |= 0x80;
    };
    auto grind = [&](Record &q, int i, const Hash &state, u8 *nonce) {
        if (cheat != IDLE1 + i - 1) return ::grind(p, q, i, state, nonce);
        for (u32 x = 0;; x++) {
            memcpy(nonce, &x, 3);
            q.d[i - 1] = digest(i, state, nonce);
            if (!q.draw(p, i)) return true;
        }
    };
    // All randomness comes from the seed, the tag, the identifier, the statement and the assignment (Proposition 7).
    for (int i = 0; i < p.m2 * p.nh; i++) memset((void *)(w.block(i / p.nh, i % p.nh) + p.m), 0, 64 * (w.rs - p.m));
    memset((void *)w.z.p, 0, 128);
    strcpy((char *)w.z.p, "three-challenge wallet proof, version 1");
    memcpy(w.z + 1, p.id.b, 32);
    memcpy((u8 *)(w.z + 1) + 32, x.b, 32);
    Hash kh = b3(seed, w.z, 64 * w.z.n);
    Key kk;
    memcpy(kk.w, kh.b, 32);
    const Xof rnd = xof(kk, "", 0);
    u32 ctr = 0;
    auto fill = [&](void *d, size_t n) {
        for (size_t i = 0; i < n; i += 1024, ctr += 16) {
            Z o[16];
            rnd.block16(o, add(LANE, bc(ctr)), 2);
            memcpy((u8 *)d + i, o, std::min<size_t>(1024, n - i));
        }
    };
    for (int i = 0; i < p.m2 * p.nh; i++) fill(w.block(i / p.nh, i % p.nh) + p.m, 64 * f);
    for (int i = 0; i < p.m2; i++) fill(w.tails + (size_t)i * w.rs, 8 * p.nB);
    u8 slt[32];
    fill(slt, 32);

    // Round 1
    Buf<u8> sy(ND * wS), ub((ND >> o1) * wB);
    Vec M2(p.ks);
    std::vector<E> M1(p.D);
    quotients(p, S, w, sy, GS);
    ck.lap("quotients");
    {
        std::vector<K> r(p.nQ + 3 * c);
        for (int n = 0; n < p.D; n++) {
            bool last = n < p.ks && n % p.e == p.e - 1;
            int from = last ? 0 : p.nQ;
            u128 a[3] = {};
            fill(&r[from], 4 * (r.size() - from));
            for (int i = from; i < p.nsym(); i++) {
                int j = i - p.nQ;
                K v = (j >= 0 && (j < c ? n >= p.ks || n % p.e == 0 : n == p.P - 1)) ? 0 : r[i] & KM;
                put(sy + n * wS, GS, i, v);
                if (j >= 0) a[j / c] |= (u128)v << s * (j % c);
            }
            if (n < p.ks) M2[n] = from_k(a[0]);
            M1[n] = {from_k(a[1]), from_k(a[2])};
        }
    }
    for (int i = 0; i < p.a; i++) {
        for (int h = 0; h < p.nh; h++)
            for (int wd = 0; wd < 16; wd++)
                for (int r = 0; r < p.nB; r += 16) {
                    Z X[s];
                    for (int u = 0; u < s; u++)
                        X[u] = _mm512_i32gather_epi32(_mm512_slli_epi32(LANE, 4), w.words(i * s + u, h, r) + wd, 4);
                    for (int b = 0; b < 32; b++) {
                        Z v = bc(0);
                        for (int u = 0; u < s; u++)
                            v = _mm512_mask_or_epi32(v, _mm512_test_epi32_mask(X[u], bc(1u << b)), v, bc(1 << u));
                        put16(ub + (size_t)(p.a * (p.wire(h) + 32 * wd + b) + i) * wB, GB, r, v);
                    }
                }
        for (int t = 0; t < p.tail; t++)
            for (int r = 0; r < p.nB; r++) {
                K v = 0;
                for (int u = 0; u < s; u++) v |= (w.tails[(size_t)(i * s + u) * w.rs + r] >> t & 1) << u;
                put(ub + (size_t)(p.a * (512 + t) + i) * wB, GB, r, v);
            }
    }
    if (cheat == BEND_U) ub[5 * p.a * wB] ^= 1;
    Fft fs(KD, GS), fb(KD - o1, GB, o1);
    fs.from_monomial(sy, p.D);
    fb.from_monomial(ub, p.k);
    ck.lap("rows of the first matrix");
    const int LQ = cdiv(p.nQ, 16) * 16, cB = T::col_bytes(p.nB), cS = T::col_bytes(p.nsym()),
              stride = (cB + cS + 191) / 64 * 64;
    Tree t1(p.nfib, p.t1);
    Buf<K> Qe(ND * LQ);
    Buf<u8> es(ND * wS), eb((ND >> o1) * wB), col(16 * stride);
    for (u32 x0 = 0; x0 < u32(p.n1 + p.eta); x0 += ND) {
        fs.forward(es, sy, p.D, KD, x0);
        fb.forward(eb, ub, p.k, KD - o1, x0 >> o1);
        if (!x0)
            for (size_t i = 0; i < ND; i++)
                for (int l = 0; l < LQ; l += 16) st(Qe + i * LQ + l, get16(es + i * wS, GS, l));
        for (u32 i = 0; i < ND >> o1; i += 16) {
            int fib = (x0 >> o1) + i - 1;
            if (fib >= p.nfib) break;
            Z idx = add(LANE, bc(fib)), k[8], salt[16], h[16], h1[16];
            for (int l = 0; l < 16; l++) {
                column(col + l * stride, eb + (i + l) * wB, GB, p.nB);
                if (!o1) column(col + l * stride + cB, es + (i + l) * wS, GS, p.nsym());
            }
            rnd.block16(salt, idx, 0);
            keys16(k, T::key(T::BITS), 2, idx);
            hash16(h, k, salt, col, stride, o1 ? cB : cB + cS);
            if (o1) {
                for (int j = 0; j < 2; j++) {
                    Z pos = add(add(idx, idx), bc(j));
                    for (int l = 0; l < 16; l++) column(col + l * stride, es + (2 * (i + l) + j) * wS, GS, p.nsym());
                    rnd.block16(salt, pos, 1);
                    keys16(k, T::key(T::SYMS), 2, pos);
                    hash16(j ? h1 : h + 8, k, salt, col, stride, cS);
                }
                keys16(k, T::key(T::FIBER), 2, idx);
                for (int j = 8; j < 16; j++) h1[j] = bc(0);
                compress16(h, k, h, bc(0), bc(0), 64, KEYED | START);
                compress16(h, h, h1, bc(0), bc(0), 32, KEYED | END | ROOT);
            }
            store16(t1.leaf + fib, h, -fib, p.nfib - fib);
        }
    }
    t1.build(T::NODE1, T::TOP1);
    ck.lap("encoding and hashing the first matrix");
    Record q;
    q.x = x;
    u8 nonce[3][3];
    Bytes head(slt, slt + 32);
    head.insert(head.end(), t1.root.b, t1.root.b + 32);
    Hash state = absorb(1, Hash{}, head, 0, 0);
    if (!grind(q, 1, state, nonce[0])) return false;
    ck.lap("grinding 1");

    // Round 2. The sums of mu_Q Q and nu_Q Q are found from their values at 2^KD points of K, two K-coordinates at a
    // time.
    Round1 R(p, q);
    Buf<u8> O(ND * 192);
    {
        int H = cdiv(p.nQ, 64) * 64, G = H / 32;
        size_t wv = 192 * G;
        Vec nu = R.nu, mu[2] = {R.mu[0], R.mu[1]};
        for (Vec *v : {&nu, &mu[0], &mu[1]})
            for (F &a : *v) a = F(to_k(a));
        auto raw = [](F a) {
            u128 v;
            memcpy(&v, &a.v, 16);
            return v;
        };
        for (int pr = 0; pr < c + cdiv(c, 2); pr++) {
            bool isnu = pr >= c;
            int len = isnu ? p.e : p.P + 1;
            Fft ft(lg_up(len), G);
            Buf<u8> cf(wv << ft.lg);
            for (int j = 0; j < 2; j++) {
                int cd = 2 * (pr - isnu * c) + j;
                if (isnu && cd >= c) break;
                for (int r = 0; r < p.nQ; r++) {
                    if (isnu) {
                        for (int n = 0; n < p.e; n++)
                            put(cf + n * wv, G, H * j + r, coord(raw(nu[(size_t)r * p.e + n]), cd));
                        continue;
                    }
                    for (int n = 0; r < R.mu_rows && n < p.P; n++)
                        put(cf + n * wv, G, H * j + r, coord(raw(mu[cd / c][(size_t)r * p.P + n]), cd % c));
                    E g = R.gam[p.nB + 1 + r];
                    put(cf + p.P * wv, G, H * j + r, coord(to_k(cd < c ? g.a : g.b), cd % c));
                }
            }
            ft.from_monomial(cf, len);
            Buf<u8> ev(wv << ft.lg);
            for (size_t x0 = 0; x0 < ND; x0 += 1 << ft.lg) {
                ft.forward(ev, cf, len, ft.lg, x0);
                for (size_t i = 0; i < 1u << ft.lg; i++) {
                    PairDot d;
                    K a, b;
                    for (int l = 0; l < LQ; l += 16)
                        d.add(get16(ev + i * wv, G, l), get16(ev + i * wv, G, H + l), ld(Qe + (x0 + i) * LQ + l));
                    d.get(a, b);
                    put(O + (x0 + i) * 192, 1, 2 * pr, a);
                    put(O + (x0 + i) * 192, 1, 2 * pr + 1, b);
                }
            }
        }
        Qe.reset(0);
        Fft f1(KD, 1);
        f1.inverse(O, KD, 0);
        Buf<K> gk((size_t)2 * c * 64 * GB);
        for (int r = 0; r < p.nB; r++)
            for (int j = 0; j < 2 * c; j++)
                gk[j * 64 * GB + r] = coord(to_k(j < c ? R.gam[r + 1].a : R.gam[r + 1].b), j % c);
        for (int n = 0; n < p.k; n++)
            for (int pr = 0; pr < c; pr++) {
                PairDot d;
                K a, b;
                for (int l = 0; l < p.nB; l += 16)
                    d.add(ld(gk + 2 * pr * 64 * GB + l), ld(gk + (2 * pr + 1) * 64 * GB + l),
                          get16(ub + n * wB, GB, l));
                d.get(a, b);
                put(O + ((size_t)n << o1) * 192, 1, 32 + 2 * pr, a);
                put(O + ((size_t)n << o1) * 192, 1, 33 + 2 * pr, b);
            }
        f1.to_monomial(O, p.D);
    }
    auto lanes = [&](int n, int at) {
        u128 a = 0;
        for (int j = 0; j < c; j++) a |= (u128)get(O + (size_t)n * 192, 1, at + j) << s * j;
        return from_k(a);
    };
    Vec N(p.D), rem;
    std::vector<E> G(p.D);
    for (int n = 0; n < p.D; n++) {
        N[n] = lanes(n, 2 * c);
        if (n < p.ks) N[n] += q.psi * M2[n];
        G[n] = E{lanes(n, 0), lanes(n, c)} + R.gam[p.N0 + 1] * M1[n];
    }
    for (int n = p.ks + p.e - 2; n >= p.e; n--) {
        G[p.P + n - p.e].a += N[n];
        N[n - p.e] += q.tau * N[n];
    }
    for (int n = 0; n < p.ks; n++) G[p.P + n] += E{lanes(n, 32), lanes(n, 32 + c)} + R.gam[p.N0] * M2[n];
    rem.assign(N.begin(), N.begin() + p.e);
    O.reset(0);
    if (cheat == FIX_G) G[p.P - 1] = R.xt;
    ck.lap("G and the remainder");
    Buf<F> Fm((size_t)p.m2p * k2);
    {
        std::vector<u128> om;
        for (F v : R.omega) om.push_back(v.canon());
        RowSums fold(p.nB, f, [&](int o, int r) { return int(om[r] >> o & 1); });
        Z X[128] = {};
        for (int i = 0; i < p.m2; i++) {
            for (int h = 0; h < p.nh; h++) {
                fold(X, w.block(i, h));
                for (int g = 0; g < 4; g++)
                    for (int b = 0; b < 32; b++) {
                        Z v = bc(0);
                        for (int t = 0; t < 32; t++)
                            v = _mm512_mask_or_epi32(v, _mm512_test_epi32_mask(X[32 * g + t], bc(1u << b)), v,
                                                     bc(1u << t));
                        _mm512_i32scatter_epi32((u32 *)(Fm + (size_t)i * k2 + p.wire(h) + b) + g,
                                                _mm512_slli_epi32(LANE, 7), v, 4);
                    }
            }
            for (int t = 0; t < p.tail; t++) {
                u128 v = 0;
                for (int r = 0; r < p.nB; r++) v ^= om[r] & -(u128)(w.tails[(size_t)i * w.rs + r] >> t & 1);
                Fm[(size_t)i * k2 + 512 + t] = F(v);
            }
        }
    }
    for (int j = 0; j < p.ap; j++)
        for (int v = j < p.ap - 1 ? 0 : j * k2 - p.off[j]; v < k2; v++)
            Fm[(size_t)(p.m2 + 2 * j) * k2 + v] = G[p.off[j] + v].a,
                                             Fm[(size_t)(p.m2 + 2 * j + 1) * k2 + v] = G[p.off[j] + v].b;
    Vec Sv(p.nS), Sr(p.nS), Ev(k2), top(p.Pt), bot(p.Pb);
    Constraints phi(p, R);
    for (int i = 0; i < p.nS; i++) {
        Weights W(p, emb(i));
        lincomb(Ev.data(), Fm, k2, W.own.data(), p.m2p, k2);
        lincomb(top.data(), Fm + k2 - p.Pt, k2, W.pv.data(), p.m2p, p.Pt);
        lincomb(bot.data(), Fm, k2, W.ms.data(), p.m2p, p.Pb);
        Sv[i] = phi(W, Ev.data(), top.data(), bot.data());
    }
    if (cheat == FIX_S || cheat == FIX_REM) {
        F miss = rem[0], t = ONE, ta = fpow(q.tau, p.a0);
        for (int i = 0; i < p.m1; i++, t *= ta) miss += t * Sv[i];
        (cheat == FIX_S ? Sv[0] : rem[0]) += miss;
    }
    for (int i = 0; i < p.nS; i++) Sr[i] = dot(&S.vinv[(size_t)i * p.nS], Sv.data(), p.nS);
    ck.lap("the fold and S");
    const int R2 = p.m2p * c, G2 = cdiv(R2, 64), c2 = T::col_bytes(R2), stride2 = (c2 + 191) / 64 * 64;
    const size_t w2 = 192 * G2;
    auto put_f = [&](u8 *v, int i, F a) {
        u128 t = to_k(a);
        for (int j = 0; j < c; j++) put(v, G2, i * c + j, coord(t, j));
    };
    Tree t2(p.n2, p.t2);
    Fft f2(lg_up(k2), G2);
    es.reset(w2 << f2.lg);
    eb.reset(0);
    col.reset(16 * stride2);
    for (int j = 0; (long)j * KM < p.n2; j++) { // F_i(y0 x) is a polynomial in x, with c coordinates over K
        Buf<u8> cf(w2 << f2.lg);
        F y0 = p.coset(j), y = ONE;
        for (int v = 0; v < k2; v++, y *= y0)
            for (int i = 0; i < p.m2p; i++) put_f(cf + v * w2, i, Fm[(size_t)i * k2 + v] * y);
        f2.from_monomial(cf, k2);
        int base = j * KM - 1, end = std::min<long>(p.n2, (long)(j + 1) * KM);
        for (int x0 = 0; base + x0 < end; x0 += 1 << f2.lg) {
            f2.forward(es, cf, k2, f2.lg, x0);
            for (int i = 0; i < 1 << f2.lg && base + x0 + i < end; i += 16) {
                int pos = base + x0 + i;
                Z k[8], h[8];
                for (int l = 0; l < 16; l++) column(col + l * stride2, es + (i + l) * w2, G2, R2);
                keys16(k, T::key(T::COLUMN), 2, add(LANE, bc(pos)));
                hash16(h, k, 0, col, stride2, c2);
                store16(t2.leaf + pos, h, !(x0 + i), end - pos);
            }
        }
    }
    t2.build(T::NODE2, T::TOP2);
    ck.lap("encoding and hashing the second matrix");
    Bytes m2, m3;
    Vec sr = Sr;
    sr.insert(sr.end(), rem.begin(), rem.end());
    pack(m2, sr);
    if (cheat == PAD_M2) m2.back() |= 0x80;
    state = absorb(2, q.d[0], Bytes(t2.root.b, t2.root.b + 32), m2.data(), m2.size());
    if (!grind(q, 2, state, nonce[1])) return false;
    ck.lap("grinding 2");

    // Round 3
    Weights W(p, q.r2);
    Claims cl(p, q);
    Vec g(p.kp), t(k2), gp(p.m2p, q.gamma2);
    Buf<F> Tq((size_t)s * p.a * k2);
    lincomb(Ev.data(), Fm, k2, W.own.data(), p.m2p, k2);
    for (int i = 1; i < p.m2p; i++) gp[i] = gp[i - 1] * q.gamma2;
    auto add_at = [&](const Vec &wt, int at) {
        lincomb(t.data(), Fm, k2, wt.data(), p.m2p, k2);
        for (int v = 0; v < k2; v++) g[at + v] += t[v];
    };
    add_at(gp, p.Pb);
    add_at(W.pv, p.Pb + p.Pt);
    add_at(W.ms, 0);
    for (int j = 0; j < s; j++)
        for (int i = 0; i < p.a; i++)
            lincomb(Tq + (size_t)(j * p.a + i) * k2, Fm + (size_t)i * s * k2, k2, &cl.frob_beta[j * s], s, k2);
    {
        Buf<F> L((size_t)(s + 2) * k2);
        for (int j = 0; j < p.t1; j++) {
            const int n = j * (s + 2);
            F cy[s + 2];
            for (int i = 0; i < s + 2; i++)
                if (i < s)
                    lincomb(L + i * k2, Tq + (size_t)i * p.a * k2, k2, &cl.w[(n + i) * cl.stride], p.a, k2);
                else
                    lincomb(L + i * k2, Fm + (size_t)(p.m2 + i - s) * k2, 2 * k2, &cl.w[(n + i) * cl.stride], p.ap, k2);
            for (int v = k2 - 1; v > 0; v--)
                for (int i = 0; i < s + 2; i++) g[p.Pb + v - 1] += cy[i] = L[i * k2 + v] + cy[i] * cl.pole[n + i];
        }
    }
    if (cheat == BEND_E) Ev[512 + (p.v0 == 512)] += ONE;
    if (cheat == BEND_G) g[p.Pb + 5] += ONE;
    if (cheat == BEND_TOP) g[p.Pb + k2 + 5] += ONE;
    Vec eg = Ev;
    eg.insert(eg.end(), g.begin(), g.end());
    pack(m3, eg);
    if (cheat == PAD_M3) m3.back() |= 0x80;
    state = absorb(3, q.d[1], {}, m3.data(), m3.size());
    ck.lap("the last message");
    if (!grind(q, 3, state, nonce[2])) return false;
    ck.lap("grinding 3");

    // The body. Opened columns are computed again from the rows.
    Bytes &b = pf.body;
    b.clear();
    auto app = [&](const void *d, size_t n) { b.insert(b.end(), (const u8 *)d, (const u8 *)d + n); };
    app(slt, 32);
    app(nonce[0], 3);
    app(m2.data(), m2.size());
    app(nonce[1], 3);
    app(m3.data(), m3.size());
    app(nonce[2], 3);
    es.reset(ND / 2 * wS);
    eb.reset(ND / 2 * wB);
    col.reset(std::max(stride, stride2) + 64);
    for (int j = 0; j < p.t1; j++) {
        int pos = q.p1[j], fib = pos >> o1;
        u8 salt[64];
        fb.at(eb, ub, p.k, fib + 1, 0);
        fs.at(es, sy, p.D, pos + p.eta, o1);
        rnd.block(fib, salt);
        app(salt, 64);
        column(col, eb, GB, p.nB);
        app(col, cB);
        if (o1) {
            rnd.block(1ull << 32 | pos, salt);
            app(salt, 64);
        }
        column(col, es + (pos & o1) * wS, GS, p.nsym());
        app(col, cS);
        if (o1) {
            rnd.block(1ull << 32 | (pos ^ 1), col);
            column(col + 64, es + (~pos & 1) * wS, GS, p.nsym());
            app(b3(T::key(T::SYMS, pos ^ 1), col, 64 + cS).b, 32);
        }
        t1.path(b, j, fib - j * t1.sh.n);
    }
    for (int j = 0; j < p.t2; j++) {
        F y = p.y_at(q.p2[j]);
        t[0] = ONE;
        for (int v = 1; v < k2; v++) t[v] = t[v - 1] * y;
        Buf<u8> v(w2);
        for (int i = 0; i < p.m2p; i++) put_f(v, i, dot(Fm + (size_t)i * k2, t.data(), k2));
        column(col, v, G2, R2);
        app(col, c2);
        t2.path(b, j, q.p2[j] - j * t2.sh.n);
    }
    memcpy(pf.stub, q.d, 96);
    ck.lap("openings");
    return true;
}
