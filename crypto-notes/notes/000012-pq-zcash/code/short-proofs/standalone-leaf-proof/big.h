// big.h: the pin's field K0 = F[T]/m(T), where m is a binary polynomial of degree PT prime to L.
// An element is kept as L polynomials over GF(2), one for each bit of its coefficients.
#pragma once
#include "field.h"

#define NW ((PT + 63) / 64)
#define LV ((L + 7) / 8)
#define TP (64 * NW)
typedef struct { V w[NW][LV]; } Big;          // lane l of w[i] holds bit l of coefficients 64i..64i+63
typedef struct { Big s[L]; } BigTable;        // x^l b for l < L
typedef struct { u8 p[NP][TP]; } __attribute__((aligned(64))) BigBytes;   // the same element in byte planes
static const int TAP[] = TAPS;
#define NTAP ((int)(sizeof TAP / sizeof *TAP))
#define LANE(a, i, l) (((u64 *)(a)->w[i])[l])

AI void big_add(Big *y, const Big *a) {
    UNROLL for (int i = 0; i < NW; i++) UNROLL for (int v = 0; v < LV; v++) y->w[i][v] = vx(y->w[i][v], a->w[i][v]);
}
static void big_table(BigTable *t, const Big *b) {
    t->s[0] = *b;
    for (int l = 1; l < L; l++)
        for (int i = 0; i < NW; i++) {
            V top = vq(LANE(&t->s[l - 1], i, L - 1)), prev = vz();
            UNROLL for (int v = 0; v < LV; v++) {
                V cur = t->s[l - 1].w[i][v], sh = _mm512_alignr_epi64(cur, prev, 7);
                t->s[l].w[i][v] = _mm512_mask_xor_epi64(sh, FT.poly >> 8 * v, sh, top);   // lane L cancels
                prev = cur;
            }
        }
}
AI V shr2(V lo, V hi, int s) { return s ? vx(_mm512_srli_epi64(lo, s), _mm512_slli_epi64(hi, 64 - s)) : lo; }
static void big_mul(Big *y, const Big *a, const BigTable *t) {
    V w[2 * NW + 1][LV];
    UNROLL for (int v = 0; v < LV; v++) w[0][v] = w[2 * NW][v] = vz();
    for (int s = 0; s < 2 * NW - 1; s++) {
        V e[LV], o[LV];
        UNROLL for (int v = 0; v < LV; v++) e[v] = o[v] = vz();
        for (int i = s < NW ? 0 : s - NW + 1; i <= s && i < NW; i++)
            for (int l = 0; l < L; l++) {
                V c = vq(LANE(a, i, l));
                UNROLL for (int v = 0; v < LV; v++) {
                    V b = t->s[l].w[s - i][v];
                    e[v] = vx(e[v], CL(c, b, 0x00)), o[v] = vx(o[v], CL(c, b, 0x10));
                }
            }
        UNROLL for (int v = 0; v < LV; v++)
            w[s][v] = vx(w[s][v], _mm512_unpacklo_epi64(e[v], o[v])), w[s + 1][v] = _mm512_unpackhi_epi64(e[v], o[v]);
    }
    V top = vq(PT % 64 ? (1ull << PT % 64) - 1 : ~0ull);
    for (int v = 0; v < LV; v++)
        for (int pass = 0; pass < 2; pass++) {   // T^PT = 1 + sum of T^tap, twice
            V h[NW + 1];
            int n = pass ? 1 : NW;
            for (int i = 0; i < n; i++) h[i] = shr2(w[PT / 64 + i][v], w[PT / 64 + i + 1][v], PT % 64);
            w[NW - 1][v] = _mm512_and_si512(w[NW - 1][v], top);
            for (int i = NW; i <= 2 * NW; i++) w[i][v] = vz();
            for (int i = 0; i < n; i++) {
                w[i][v] = vx(w[i][v], h[i]);
                UNROLL for (int j = 0; j < NTAP; j++) {
                    w[i][v] = vx(w[i][v], _mm512_slli_epi64(h[i], TAP[j]));
                    w[i + 1][v] = vx(w[i + 1][v], _mm512_srli_epi64(h[i], 64 - TAP[j]));
                }
            }
        }
    memcpy(y, w, sizeof *y);
}
static void big_scale_add(Big *y, u32 c, const BigTable *t) {   // y += c b
    for (; c; c &= c - 1) big_add(y, &t->s[__builtin_ctz(c)]);
}
static u32 big_dot(const Big *u, const BigTable *g) {   // sum of u_j g_j over the coefficients
    V s[LV];
    UNROLL for (int v = 0; v < LV; v++) s[v] = vz();
    for (int l = 0; l < L; l++)
        UNROLL for (int i = 0; i < NW; i++) {
            V c = vq(LANE(u, i, l));
            UNROLL for (int v = 0; v < LV; v++) s[v] = _mm512_ternarylogic_epi64(s[v], c, g->s[l].w[i][v], 0x78);
        }
    u32 r = 0;
    UNROLL for (int v = 0; v < LV; v++) r |= (u32)_mm512_test_epi64_mask(_mm512_popcnt_epi64(s[v]), vq(1)) << 8 * v;
    return r;
}
static void big_from_bytes(Big *y, const BigBytes *a) {
    memset(y, 0, sizeof *y);
    for (int i = 0; i < NW; i++)
        UNROLL for (int l = 0; l < L; l++)
            LANE(y, i, l) = _mm512_test_epi8_mask(vld(a->p[l / 8] + 64 * i), _mm512_set1_epi8(1 << l % 8));
}
static void big_to_bytes(BigBytes *y, const Big *a) {
    for (int i = 0; i < NW; i++)
        UNROLL for (int p = 0; p < NP; p++) {
            V s = vz();
            UNROLL for (int u = 0; u < 8; u++)
                if (8 * p + u < L) s = vx(s, _mm512_maskz_set1_epi8(LANE(a, i, 8 * p + u), 1 << u));
            vst(y->p[p] + 64 * i, s);
        }
}
static int big_in_base_field(const Big *a) {
    u64 s = 0;
    for (int i = 0; i < NW; i++)
        for (int l = 0; l < L; l++) s |= i ? LANE(a, i, l) : LANE(a, i, l) >> 1;
    return !s;
}
// Inverse of a nonzero element, by Euclid's algorithm without divisions. Invariant: r_i = s_i a modulo m.
static void big_inv(Big *y, const Big *a) {
    enum { W = 3 * TP + 128, O = TP + 64 };   // each polynomial starts at O, with zeros before it
    static _Thread_local u8 buf[4][NP][W];
    memset(buf, 0, sizeof buf);
    u8 *r0 = buf[0][0] + O, *r1 = buf[1][0] + O, *s0 = buf[2][0] + O, *s1 = buf[3][0] + O, *t;
    BigBytes b;
    big_to_bytes(&b, a);
    for (int p = 0; p < NP; p++) memcpy(r1 + p * W, b.p[p], TP);
    r0[0] = r0[PT] = s1[0] = 1;
    for (int j = 0; j < NTAP; j++) r0[TAP[j]] = 1;
    int d0 = PT, d1 = PT - 1;
    while (!pget(r1, W, d1)) d1--;
    while (d1 > 0) {
        FMat m0 = fmat(pget(r0, W, d0)), m1 = fmat(pget(r1, W, d1));
        int sh = d0 - d1;
        for (int k = 0; k < 2; k++) {
            u8 *u = k ? s0 : r0, *v = (k ? s1 : r1) - sh;
            for (int i = 0; i <= (k ? PT : d0); i += 64) {
                V x[NP], z[NP], o[NP];
                UNROLL for (int p = 0; p < NP; p++) x[p] = vld(u + p * W + i), z[p] = vld(v + p * W + i), o[p] = vz();
                fmac(o, &m1, x), fmac(o, &m0, z);
                UNROLL for (int p = 0; p < NP; p++) vst(u + p * W + i, o[p]);
            }
        }
        while (d0 > 0 && !pget(r0, W, d0)) d0--;
        if (d0 < d1) t = r0, r0 = r1, r1 = t, t = s0, s0 = s1, s1 = t, sh = d0, d0 = d1, d1 = sh;
    }
    memset(&b, 0, sizeof b);
    paxpy(b.p[0], TP, finv(pget(r1, W, 0)), s1, W, NW);
    big_from_bytes(y, &b);
}
// Rank over F of n vectors in K0. The vectors are overwritten.
static int big_rank(BigBytes *v, int n) {
    int rank = 0;
    for (int c = 0; c < PT && rank < n; c++) {
        int p = rank;
        while (p < n && !pget(v[p].p[0], TP, c)) p++;
        if (p == n) continue;
        BigBytes piv = {0};
        int o = c / 64 * 64;
        paxpy(piv.p[0] + o, TP, finv(pget(v[p].p[0], TP, c)), v[p].p[0] + o, TP, NW - c / 64);
        v[p] = v[rank++];
        for (int i = rank; i < n; i++)
            paxpy(v[i].p[0] + o, TP, pget(v[i].p[0], TP, c), piv.p[0] + o, TP, NW - c / 64);
    }
    return rank;
}
