// Hashed columns: fields, FFT, hashes. KR selects the hash: 12 (TurboSHAKE), 24 (SHAKE) or 0 (BLAKE3 compression). RT
// is the rate and DW the digest length, in 64-bit words.
#include "../../../shared/simd/primitives.h"
#include <math.h>
#ifndef KR
#define KR 0
#endif
#if KR
#define LN 8
#ifndef DW
#define DW 4
#endif
#ifndef RT
#define RT 21
#endif
#define DB (8 * DW)
#else
#define LN 16
#define DW 8
#define DB 32
#define RT 0
#endif
#define MX 2048
static u64 AL TW[MX][4];
static uint16_t LG[65536], EX[131072], oc[MX];
static u128 EMB[16];
static u8 NU;
static uint16_t m16(uint16_t a, uint16_t b) {
    u8 a0 = a, a1 = a >> 8, b0 = b, b1 = b >> 8, t = gm(a1, b1);
    return (gm(a0, b0) ^ gm(t, NU)) | (gm(a0, b1) ^ gm(a1, b0) ^ t) << 8;
}
static uint16_t f16(uint16_t a, uint16_t b) { return a && b ? EX[LG[a] + LG[b]] : 0; }
static u128 emb(uint16_t a) {
    u128 r = 0;
    for (int i = 0; i < 16; i++)
        if (a >> i & 1) r ^= EMB[i];
    return r;
}
static void fields2(void) {
    fields();
    u8 be[8] = {1};
    for (int i = 1; i < 8; i++) {
        int c = 2;
        while ((gm(c, c) ^ c) != be[i - 1]) c++;
        be[i] = c;
    }
    NU = be[7];
    u128 nu = 0;
    for (int i = 0; i < 8; i++) {
        EMB[i] = FW[i];
        if (NU >> i & 1) nu ^= FW[i];
    }
    u128 A[128], Bv[128];
    for (int i = 0; i < 128; i++) {
        u128 x = (u128)1 << i;
        A[i] = km(x, x) ^ x;
        Bv[i] = x;
    }
    u128 ga = 0, tt = nu;
    for (int c = 127, r = 0; c >= 0; c--) {
        int p = r;
        while (p < 128 && !(A[p] >> c & 1)) p++;
        if (p == 128) continue;
        u128 s = A[p];
        A[p] = A[r];
        A[r] = s;
        s = Bv[p];
        Bv[p] = Bv[r];
        Bv[r] = s;
        for (int q = r + 1; q < 128; q++)
            if (A[q] >> c & 1) A[q] ^= A[r], Bv[q] ^= Bv[r];
        if (tt >> c & 1) tt ^= A[r], ga ^= Bv[r];
        r++;
    }
    if ((km(ga, ga) ^ ga) != nu) abort();
    for (int i = 0; i < 8; i++) EMB[8 + i] = km(EMB[i], ga);
    for (int i = 0; i < 128; i++) {
        int p = i / 8;
        A[i] = FW[i] = km(EMB[i % 8 + 8 * (p / 8)], (u128)1 << (p % 8));
        BW[i] = (u128)1 << i;
    }
    for (int c = 0; c < 128; c++) {
        int p = c;
        while (!(A[p] >> c & 1)) p++;
        u128 s = A[p];
        A[p] = A[c];
        A[c] = s;
        s = BW[p];
        BW[p] = BW[c];
        BW[c] = s;
        for (int r = 0; r < 128; r++)
            if (r != c && (A[r] >> c & 1)) A[r] ^= A[c], BW[r] ^= BW[c];
    }
    for (int o = 0; o < 16; o++)
        for (int i = 0; i < 16; i++) {
            u8 c1[8], c2[8];
            for (int b = 0; b < 8; b++) c1[b] = FW[8 * i + b] >> (8 * o), c2[b] = BW[8 * i + b] >> (8 * o);
            FM[o][i] = mat(c1);
            BM[o][i] = mat(c2);
        }
    for (int g = 256;; g++) {
        uint16_t x = 1;
        int e = 0;
        do {
            EX[e] = x;
            LG[x] = e;
            x = m16(x, g);
            e++;
        } while (x != 1);
        if (e == 65535) break;
    }
    for (int e = 65535; e < 131072; e++) EX[e] = EX[e - 65535];
    uint16_t cb[11];
    for (int i = 0; i < 8; i++) cb[i] = be[i];
    cb[8] = 256;
    for (int i = 9; i < 11; i++) {
        int c = 256;
        while ((f16(c, c) ^ c) != cb[i - 1]) c++;
        cb[i] = c;
    }
    for (int m = 0; m < MX; m++) {
        uint16_t x = 0;
        for (int i = 0; i < 11; i++)
            if (m >> i & 1) x ^= cb[i];
        oc[m] = x;
        u8 c0 = x, c1 = x >> 8;
        TW[m][0] = MT[c0];
        TW[m][1] = MT[c0 ^ c1];
        TW[m][2] = MT[gm(c1, NU)];
        TW[m][3] = MT[c1];
    }
}
static uint16_t Xj(int j, int m) {
    uint16_t r = 1;
    for (int i = 0; j >> i; i++)
        if (j >> i & 1) r = f16(r, oc[m >> i]);
    return r;
}
#define B128(p) _mm512_broadcast_i32x4(_mm_load_si128((__m128i *)(p)))
#define BF(a, b, m, big)                                                                       \
    {                                                                                          \
        if (big)                                                                               \
            a = X3(a, AF(b, B128(TW[m])), AF(_mm512_shuffle_epi32(b, 0x4e), B128(TW[m] + 2))); \
        else                                                                                   \
            a = X(a, AF(b, B64(TW[m][0])));                                                    \
        b = X(a, b);                                                                           \
    }
// 4 layers on 16 registers; base = point index of x[0] >> lowest layer; nbig = number of lowest layers with twiddles
// outside GF(256)
INL void f16x(Z *x, int base, const int nbig) {
    _Pragma("unroll") for (int l = 3; l >= 0; l--) {
        _Pragma("unroll") for (int i = 0; i < 16; i++) if (!(i >> l & 1)) {
            int m = (base >> l) + ((i >> l + 1) << 1);
            BF(x[i], x[i + (1 << l)], m, l < nbig)
        }
    }
}
INL void tr4(Z *a) {
    Z p = _mm512_shuffle_i64x2(a[0], a[1], 0x44), q = _mm512_shuffle_i64x2(a[0], a[1], 0xee),
      r = _mm512_shuffle_i64x2(a[2], a[3], 0x44), s = _mm512_shuffle_i64x2(a[2], a[3], 0xee);
    a[0] = _mm512_shuffle_i64x2(p, r, 0x88);
    a[1] = _mm512_shuffle_i64x2(p, r, 0xdd);
    a[2] = _mm512_shuffle_i64x2(q, s, 0x88);
    a[3] = _mm512_shuffle_i64x2(q, s, 0xdd);
}
INL void trd(const Z *x, Z *m) {
    Z t[16];
    _Pragma("unroll") for (int g = 0; g < 4; g++) {
        const Z *s = x + 4 * g;
        Z a = _mm512_unpacklo_epi32(s[0], s[1]), b = _mm512_unpackhi_epi32(s[0], s[1]),
          c = _mm512_unpacklo_epi32(s[2], s[3]), d = _mm512_unpackhi_epi32(s[2], s[3]);
        t[g] = _mm512_unpacklo_epi64(a, c);
        t[4 + g] = _mm512_unpackhi_epi64(a, c);
        t[8 + g] = _mm512_unpacklo_epi64(b, d);
        t[12 + g] = _mm512_unpackhi_epi64(b, d);
    }
    _Pragma("unroll") for (int w = 0; w < 4; w++) {
        tr4(t + 4 * w);
        _Pragma("unroll") for (int a = 0; a < 4; a++) m[4 * a + w] = t[4 * w + a];
    }
}
INL void trq(const Z *x, Z *m) {
    Z t[8];
    _Pragma("unroll") for (int g = 0; g < 4; g++) {
        t[g] = _mm512_unpacklo_epi64(x[2 * g], x[2 * g + 1]);
        t[4 + g] = _mm512_unpackhi_epi64(x[2 * g], x[2 * g + 1]);
    }
    tr4(t);
    tr4(t + 4);
    _Pragma("unroll") for (int a = 0; a < 4; a++) m[2 * a] = t[a], m[2 * a + 1] = t[4 + a];
}
#if KR
static const u64 RC[24] = {0x1,
                           0x8082,
                           0x800000000000808a,
                           0x8000000080008000,
                           0x808b,
                           0x80000001,
                           0x8000000080008081,
                           0x8000000000008009,
                           0x8a,
                           0x88,
                           0x80008009,
                           0x8000000a,
                           0x8000808b,
                           0x800000000000008b,
                           0x8000000000008089,
                           0x8000000000008003,
                           0x8000000000008002,
                           0x8000000000000080,
                           0x800a,
                           0x800000008000000a,
                           0x8000000080008081,
                           0x8000000000008080,
                           0x80000001,
                           0x8000000080008008};
#define RL _mm512_rol_epi64
#define TH(i, r) RL(X3(a[i], c[((i) + 4) % 5], d[((i) + 1) % 5]), r)
#define CH(o, i0, r0, i1, r1, i2, r2, i3, r3, i4, r4)                                     \
    {                                                                                     \
        Z p = TH(i0, r0), q = TH(i1, r1), r = TH(i2, r2), s = TH(i3, r3), t = TH(i4, r4); \
        e[o] = _mm512_ternarylogic_epi64(p, q, r, 0xd2);                                  \
        e[o + 1] = _mm512_ternarylogic_epi64(q, r, s, 0xd2);                              \
        e[o + 2] = _mm512_ternarylogic_epi64(r, s, t, 0xd2);                              \
        e[o + 3] = _mm512_ternarylogic_epi64(s, t, p, 0xd2);                              \
        e[o + 4] = _mm512_ternarylogic_epi64(t, p, q, 0xd2);                              \
    }
INL void krd(const Z *a, Z *e, u64 rc) {
    Z c[5], d[5];
    _Pragma("unroll") for (int i = 0; i < 5; i++) c[i] = X3(X3(a[i], a[i + 5], a[i + 10]), a[i + 15], a[i + 20]),
                                                  d[i] = RL(c[i], 1);
    CH(0, 0, 0, 6, 44, 12, 43, 18, 21, 24, 14)
    CH(5, 3, 28, 9, 20, 10, 3, 16, 45, 22, 61)
    CH(10, 1, 1, 7, 6, 13, 25, 19, 8, 20, 18)
    CH(15, 4, 27, 5, 36, 11, 10, 17, 15, 23, 56) CH(20, 2, 62, 8, 55, 14, 39, 15, 41, 21, 2) e[0] = X(e[0], B64(rc));
}
static __attribute__((noinline)) void kp(Z *s) {
    Z a[25], e[25];
    for (int i = 0; i < 25; i++) a[i] = s[i];
    for (int r = 24 - KR; r < 24; r += 2) {
        krd(a, e, RC[r]);
        krd(e, a, RC[r + 1]);
    }
    for (int i = 0; i < 25; i++) s[i] = a[i];
}
#ifdef ABSORB
// sponge laid out for the block proof, 8 lanes: NW message words a block; word NW holds a leaf salt half, zero, or the
// tag (index, domain, iv) and pad
#define NW (RT - 1)
#define SALTW 0
static void spg(const Z *w, int nw, const uint32_t *iv, int idx, int dom, Z *o) {
    Z s[25];
    for (int i = 0; i < 25; i++) s[i] = _mm512_setzero_si512();
    int p = 0;
    for (; nw - p > NW; p += NW) {
        for (int i = 0; i < NW; i++) s[i] = X(s[i], w[p + i]);
        if (dom == 1 && p < 2 * NW) s[NW] = X(s[NW], w[nw + p / NW]);
        kp(s);
    }
    int r = nw - p;
    for (int i = 0; i < r; i++) s[i] = X(s[i], w[p + i]);
    s[NW] = X(s[NW], _mm512_add_epi64(B64((u64)0x1f << 56 | (u64)iv[0] << 24 | dom << 16 | idx * 8),
                                      _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)));
    s[RT - 1] = X(s[RT - 1], B64(1ULL << 63));
    kp(s);
    memcpy(o, s, 64 * DW);
}
#define CALLS(nw) (((nw) + NW - 3) / NW)
static void top(uint32_t *st, const Z *d, const uint32_t *iv, int dom) {
    Z w[128], o[8];
    int n = dom > 50 ? 16 * DW : 8 * DW;
    for (int i = 0; i < n; i++) w[i] = B64(((u64 *)d)[i / (8 * DW) * 8 * DW + i % DW * 8 + i / DW % 8]);
    spg(w, n, iv, 0, dom, o);
    for (int i = 0; i < DW; i++) ((u64 *)st)[i] = ((u64 *)(o + i))[0];
}
static int bigh(uint32_t *st, const Z *d, int nz, const uint32_t *iv, int dom) {
    Z o[16];
    static Z a[320];
    for (int g = 0; g < nz; g += 16) {
        Z x[16], y[16];
        for (int i = 0; i < 16; i++) x[i] = g + i < nz ? d[g + i] : _mm512_setzero_si512();
        tr16(x);
        conv(x, 1, BM, y);
        for (int i = 0; i < 16; i += 2)
            a[g + i] = _mm512_unpacklo_epi64(y[i], y[i + 1]), a[g + i + 1] = _mm512_unpackhi_epi64(y[i], y[i + 1]);
    }
    if (dom == 50)
        spg(a, 16, iv, 0, dom, o), spg(a + 16, 16, iv, 1, dom, o + DW);
    else
        spg(a, nz + 1 & ~1, iv, 0, dom, o);
    top(st, o, iv, dom + 1);
    return 8 * CALLS(nz) + CALLS(8 * DW);
}
#else
// sponge, rate RT words, 8 lanes: nw words, then tag word (index, domain, iv), pad
#define SALTW 2
static void spg(const Z *w, int nw, const uint32_t *iv, int idx, int dom, Z *o) {
    Z s[25];
    for (int i = 0; i < 25; i++) s[i] = _mm512_setzero_si512();
    int p = 0;
    for (; nw - p >= RT; p += RT) {
        for (int i = 0; i < RT; i++) s[i] = X(s[i], w[p + i]);
        kp(s);
    }
    int r = nw - p;
    for (int i = 0; i < r; i++) s[i] = X(s[i], w[p + i]);
    s[r] = X(s[r], _mm512_add_epi64(B64((u64)0x1f << 56 | (u64)iv[0] << 24 | dom << 16 | idx * 8),
                                    _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)));
    s[RT - 1] = X(s[RT - 1], B64(1ULL << 63));
    kp(s);
    memcpy(o, s, 64 * DW);
}
#define CALLS(nw) ((nw) / RT + 1)
static void top(uint32_t *st, const Z *d, const uint32_t *iv, int dom) {
    Z w[64], o[8];
    for (int i = 0; i < 8 * DW; i++) w[i] = B64(((u64 *)d)[i]);
    spg(w, 8 * DW, iv, 0, dom, o);
    for (int i = 0; i < DW; i++) ((u64 *)st)[i] = ((u64 *)(o + i))[0];
}
static int bigh(uint32_t *st, const Z *d, int nz, const uint32_t *iv, int dom) {
    Z o[8];
    spg(d, nz, iv, 0, dom, o);
    top(st, o, iv, dom + 1);
    return 8 * CALLS(nz) + CALLS(8 * DW);
}
#endif
static void nodeh(const Z *c, int a, const uint32_t *iv, int idx, int dom, Z *o) { spg(c, DW * a, iv, idx, dom, o); }
#define NC_(a) CALLS(DW *(a))
#define TOPC CALLS(8 * DW)
#else
#define CALLS(nw) (((nw) + 7) / 8)
static void top(uint32_t *st, const Z *d, const uint32_t *iv, int dom) {
    memcpy(st, iv, 32);
    st[0] ^= dom;
    for (int i = 0; i < 8; i++) sx_sha(st, d + i);
}
static int bigh(uint32_t *st, const Z *d, int nz, const uint32_t *iv, int dom) {
    memcpy(st, iv, 32);
    hash(st, d, nz, dom);
    return (nz + 15) / 16 * 16 + 8;
}
static void nodeh(const Z *c, int a, const uint32_t *iv, int idx, int dom, Z *o) {
    Z k[8];
    for (int i = 0; i < 8; i++) k[i] = _mm512_set1_epi32(iv[i]);
    for (int j = 0; j < a; j += 2) b3(j ? o : k, c + 8 * j, idx, dom << 8 | j, o);
}
#define NC_(a) ((a) / 2)
#define TOPC 8
#endif
