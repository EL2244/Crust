// relation.h: binary R1CS for a BLAKE2s-256 preimage of nb blocks. The witness has, for each block, its 512 message
// bits and the 31 AND outputs of each of its 480 additions. A constraint is (a_i + c_i)(b_i + c_i) = g_i, with carries
// c_0 = 0 and c_(i+1) = c_i + g_i. The last 256 constraints say (h_i + digest_i) * 1 = 0.
#pragma once
#include "hash.h"
struct Bits {
    vec<u64> w;
    explicit Bits(size_t n) : w(n / 64 + 2, 0) {}
    void put(size_t o, u32 x) {
        w[o >> 6] ^= (u64)x << (o & 63);
        if (o & 63) w[(o >> 6) + 1] ^= (u64)x >> (64 - (o & 63));
    }
    u32 get(size_t o, int n) const {
        u128 x;
        memcpy(&x, &w[o >> 6], 16);
        return (u32)(x >> (o & 63)) & (u32)((1ULL << n) - 1);
    }
};
struct Relation {
    int nu;
    size_t W, nb;
    static constexpr size_t CON = 14880, WIT = 15392;
    static constexpr u8 SG[10][16] = {
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
        {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
        {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
        {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
        {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
    static constexpr u8 GI[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                                    {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
    Relation(int nu_, size_t W_) : nu(nu_), W(W_), nb(std::min((((size_t)1 << nu_) - 256) / CON, W_ / WIT)) {
        assert(nb);
    }
    void consts(size_t b, u32 *v) const {
        memcpy(v, IV, 32);
        v[4] ^= (u32)(64 * (b + 1));
        if (b + 1 == nb) v[6] = ~v[6];
    }
    // With solve set, fills in the AND outputs from the message bits of w and returns the digest. Otherwise it reads
    // them, and writes the three vectors u_g = A_g w + o_g.
    Digest run(Bits &w, bool solve, const Digest &st = {}, Bits *u = nullptr) const {
        Digest h;
        memcpy(h.data(), IV, 32);
        h[0] ^= 0x01010020;
        for (size_t b = 0; b < nb; b++) {
            u32 v[16], m[16];
            size_t wo = b * WIT + 512, co = b * CON;
            for (int i = 0; i < 16; i++) m[i] = w.get(b * WIT + 32 * i, 32);
            memcpy(v, h.data(), 32);
            consts(b, v + 8);
            auto ad = [&](u32 &a, u32 x) {
                u32 c, g;
                if (solve)
                    c = (a + x) ^ a ^ x, g = (a ^ c) & (x ^ c) & 0x7fffffff, w.put(wo, g);
                else {
                    g = w.get(wo, 31);
                    c = g << 1;
                    for (int s = 1; s < 32; s *= 2) c ^= c << s;
                    u[0].put(co, (a ^ c) & 0x7fffffff);
                    u[1].put(co, (x ^ c) & 0x7fffffff);
                    u[2].put(co, g);
                }
                a ^= x ^ c;
                wo += 31;
                co += 31;
            };
            for (int r = 0; r < 10; r++)
                for (int g = 0; g < 8; g++) {
                    u32 &A = v[GI[g][0]], &B = v[GI[g][1]], &C = v[GI[g][2]], &D = v[GI[g][3]];
                    ad(A, B);
                    ad(A, m[SG[r][2 * g]]);
                    D = xror<16>(D, A);
                    ad(C, D);
                    B = xror<12>(B, C);
                    ad(A, B);
                    ad(A, m[SG[r][2 * g + 1]]);
                    D = xror<8>(D, A);
                    ad(C, D);
                    B = xror<7>(B, C);
                }
            for (int i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
        }
        if (u)
            for (int i = 0; i < 8; i++) u[0].put(nb * CON + 32 * i, h[i] ^ st[i]), u[1].put(nb * CON + 32 * i, ~0u);
        return h;
    }
    // The transpose. Calls sink(first bit, weights) for each block with its part of sum_g beta_g A_g^T eq(omega, .),
    // and returns sum_g beta_g o_g(omega). Variable i of the cube is bit i of a constraint's index.
    template <class S> K transpose(const vec<K> &om, const K *beta, const Digest &st, S sink) const {
        int lo = std::min(nu, 10);
        auto eq = [&](int a, int b, K s) {
            vec<K> e{s};
            for (int i = a; i < b; i++) {
                size_t n = e.size();
                e.resize(2 * n);
                for (size_t j = 0; j < n; j++) e[n + j] = e[j] * om[i], e[j] += e[n + j];
            }
            return e;
        };
        vec<K> el = eq(0, lo, fl->one), eh[3];
        for (int g = 0; g < 3; g++) eh[g] = eq(lo, nu, beta[g]);
        auto e = [&](int g, size_t c) { return eh[g][c >> lo] * el[c & ((1 << lo) - 1)]; };
        using Wd = std::array<K, 32>;
        K off;
        vec<Wd> h(8), v(16);
        vec<K> out(WIT);
        auto cst = [&](const Wd &a, u32 c) {
            for (int i = 0; i < 32; i++)
                if (c >> i & 1) off += a[i];
        };
        for (int i = 0; i < 256; i++) {
            h[i / 32][i % 32] = e(0, nb * CON + i);
            off += e(1, nb * CON + i);
        }
        for (int i = 0; i < 8; i++) cst(h[i], st[i]);
        for (size_t b = nb; b--;) {
            size_t n = 480;
            std::fill(out.begin(), out.begin() + 512, K());
            for (int i = 0; i < 8; i++) v[i] = v[i + 8] = h[i];
            auto ad = [&](Wd &a, K *x) {
                n--;
                size_t co = b * CON + 31 * n;
                K *g = &out[512 + 31 * n];
                K suf = a[31];
                x[31] += a[31];
                for (int i = 30; i >= 0; i--) {
                    K e1 = e(0, co + i), e2 = e(1, co + i), s = a[i];
                    g[i] = e(2, co + i) + suf;
                    suf += s + e1 + e2;
                    a[i] = s + e1;
                    x[i] += s + e2;
                }
            };
            auto rx = [&](Wd &d, Wd &a, int r) {
                Wd t;
                for (int i = 0; i < 32; i++) t[(i + r) & 31] = d[i];
                d = t;
                for (int i = 0; i < 32; i++) a[i] += t[i];
            };
            for (int r = 9; r >= 0; r--)
                for (int g = 7; g >= 0; g--) {
                    Wd &A = v[GI[g][0]], &B = v[GI[g][1]], &C = v[GI[g][2]], &D = v[GI[g][3]];
                    rx(B, C, 7);
                    ad(C, D.data());
                    rx(D, A, 8);
                    ad(A, &out[32 * SG[r][2 * g + 1]]);
                    ad(A, B.data());
                    rx(B, C, 12);
                    ad(C, D.data());
                    rx(D, A, 16);
                    ad(A, &out[32 * SG[r][2 * g]]);
                    ad(A, B.data());
                }
            u32 c[8];
            consts(b, c);
            for (int i = 0; i < 8; i++) {
                cst(v[8 + i], c[i]);
                for (int j = 0; j < 32; j++) h[i][j] += v[i][j];
            }
            sink(b * WIT, out);
        }
        for (int i = 0; i < 8; i++) cst(h[i], IV[i] ^ (i ? 0 : 0x01010020));
        return off;
    }
};
