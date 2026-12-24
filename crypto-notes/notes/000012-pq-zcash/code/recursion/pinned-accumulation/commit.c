// gcc -O3 -march=native -mprefer-vector-width=512 -DLG=17 commit.c   (LG = 17 or 18)
// Commit kernel: additive NTT over GF(2^32) on 40 rows, 160-byte leaves and ternary BLAKE3 nodes; grinding step.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m512i Z;
#include <time.h>
#ifndef LG
#define LG 17
#endif
#define NT (LG - 9)
#define RW (1 << NT)
#define N (1 << LG)
static u32 gm(u32 a, u32 b) {
    u32 r = 0;
    while (b) {
        if (b & 1) r ^= a;
        b >>= 1;
        a = (a << 1) ^ ((a >> 31) ? 0x400007u : 0);
    }
    return r;
}
static u32 ginv(u32 a) {
    u32 r = 1;
    for (int i = 1; i < 32; i++) {
        a = gm(a, a);
        r = gm(r, a);
    }
    return r;
}
u32 W[LG][32]; // normalised W_i(beta_j)
// lane j of a vector holds byte j of 16 elements; nibble tables, q[2r+h] lane j = byte (j-r)&3 of t*(nibble h of byte
// j)
typedef struct {
    Z q[8];
} __attribute__((aligned(64))) M;
static void mat(M *m, u32 t) {
    for (int r = 0; r < 4; r++)
        for (int h = 0; h < 2; h++) {
            uint8_t *b = (uint8_t *)&m->q[2 * r + h];
            for (int j = 0; j < 4; j++)
                for (u32 v = 0; v < 16; v++) b[16 * j + v] = gm(t, v << (8 * j + 4 * h)) >> (8 * ((j - r) & 3));
        }
}
M MB[LG][32];
M *T[LG];
static inline void mx(M *a, const M *b) {
    for (int i = 0; i < 8; i++) a->q[i] = _mm512_xor_si512(a->q[i], b->q[i]);
}
typedef M R;
static inline R ld(const M *t, const M *h) {
    R r;
    for (int i = 0; i < 8; i++) r.q[i] = _mm512_xor_si512(t->q[i], h->q[i]);
    return r;
}
#define SH _mm512_shuffle_epi8
#define XO _mm512_xor_si512
static inline Z mulc(Z u, Z x, const R *m) {
    Z k = _mm512_set1_epi8(15), lo = _mm512_and_si512(x, k), hi = _mm512_and_si512(_mm512_srli_epi16(x, 4), k);
    Z a = _mm512_ternarylogic_epi64(u, SH(m->q[0], lo), SH(m->q[1], hi), 0x96),
      b = XO(SH(m->q[2], lo), SH(m->q[3], hi)), c = XO(SH(m->q[4], lo), SH(m->q[5], hi)),
      d = XO(SH(m->q[6], lo), SH(m->q[7], hi));
    return XO(_mm512_ternarylogic_epi64(a, _mm512_shuffle_i64x2(b, b, 0x39), _mm512_shuffle_i64x2(c, c, 0x4e), 0x96),
              _mm512_shuffle_i64x2(d, d, 0x93));
}
#define bf(u, v, m)                             \
    do {                                        \
        Z x_ = *(v), s_ = mulc(*(u), x_, &(m)); \
        *(u) = s_;                              \
        *(v) = XO(x_, s_);                      \
    } while (0)
static inline void bft(Z *p, const R *m) {
    Z x = *p, v = _mm512_unpackhi_epi64(x, x), u = _mm512_unpacklo_epi64(x, x), s = mulc(u, v, m);
    *p = _mm512_mask_xor_epi64(s, 0xAA, s, v);
}
// layout: pair of positions = 5 Z: [p0a p0b p1a p1b (t0|t1)]
// generic: rows of w Z's, 2^n rows, layers l0+n-1..l0 ; H offsets
static inline void layers(Z *x, int w, int n, int l0, M *H) {
    int i = n - 1;
    for (; i >= 1; i -= 2) {
        int q = (1 << (i - 1)) * w, nb = 1 << (n - 1 - i);
        for (int b = 0; b < nb; b++) {
            R m = ld(T[l0 + i] + b, H + l0 + i), m0 = ld(T[l0 + i - 1] + 2 * b, H + l0 + i - 1),
              m1 = ld(T[l0 + i - 1] + 2 * b + 1, H + l0 + i - 1);
            Z *p = x + 4 * q * b;
            for (int j = 0; j < q; j++) {
                Z a = p[j], bb = p[j + q], c = p[j + 2 * q], d = p[j + 3 * q];
                bf(&a, &c, m);
                bf(&bb, &d, m);
                bf(&a, &bb, m0);
                bf(&c, &d, m1);
                p[j] = a;
                p[j + q] = bb;
                p[j + 2 * q] = c;
                p[j + 3 * q] = d;
            }
        }
    }
    if (i == 0) {
        for (int b = 0; b < 1 << (n - 1); b++) {
            R m = ld(T[l0] + b, H + l0);
            Z *p = x + 2 * w * b;
            for (int j = 0; j < w; j++) bf(p + j, p + j + w, m);
        }
    }
}
static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
#define A _mm512_add_epi32
#define X _mm512_xor_si512
#define G(a, b, c, d, x, y)                     \
    v[a] = A(A(v[a], x), v[b]);                 \
    v[d] = _mm512_ror_epi32(X(v[d], v[a]), 16); \
    v[c] = A(v[c], v[d]);                       \
    v[b] = _mm512_ror_epi32(X(v[b], v[c]), 12); \
    v[a] = A(A(v[a], y), v[b]);                 \
    v[d] = _mm512_ror_epi32(X(v[d], v[a]), 8);  \
    v[c] = A(v[c], v[d]);                       \
    v[b] = _mm512_ror_epi32(X(v[b], v[c]), 7);
static const int S[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
static __attribute__((noinline)) void cmp(Z *o, const Z *h, const Z *m, Z ctr, u32 len, u32 fl) {
    Z v[16];
    for (int i = 0; i < 8; i++) v[i] = h[i];
    for (int i = 0; i < 4; i++) v[8 + i] = _mm512_set1_epi32(IV[i]);
    v[12] = ctr;
    v[13] = _mm512_setzero_si512();
    v[14] = _mm512_set1_epi32(len);
    v[15] = _mm512_set1_epi32(fl);
#pragma GCC unroll 7
    for (int r = 0; r < 7; r++) {
        const int *s = S[r];
        G(0, 4, 8, 12, m[s[0]], m[s[1]])
        G(1, 5, 9, 13, m[s[2]], m[s[3]])
        G(2, 6, 10, 14, m[s[4]], m[s[5]])
        G(3, 7, 11, 15, m[s[6]], m[s[7]])
        G(0, 5, 10, 15, m[s[8]], m[s[9]])
        G(1, 6, 11, 12, m[s[10]], m[s[11]]) G(2, 7, 8, 13, m[s[12]], m[s[13]]) G(3, 4, 9, 14, m[s[14]], m[s[15]])
    }
    for (int i = 0; i < 8; i++) o[i] = X(v[i], v[i + 8]);
}
static inline void tr(Z *o, Z *r) {
    Z t[16], u[16];
    for (int i = 0; i < 16; i += 2) {
        t[i] = _mm512_unpacklo_epi32(r[i], r[i + 1]);
        t[i + 1] = _mm512_unpackhi_epi32(r[i], r[i + 1]);
    }
    for (int i = 0; i < 16; i += 4) {
        u[i] = _mm512_unpacklo_epi64(t[i], t[i + 2]);
        u[i + 1] = _mm512_unpackhi_epi64(t[i], t[i + 2]);
        u[i + 2] = _mm512_unpacklo_epi64(t[i + 1], t[i + 3]);
        u[i + 3] = _mm512_unpackhi_epi64(t[i + 1], t[i + 3]);
    }
    for (int i = 0; i < 4; i++) {
        Z a = _mm512_shuffle_i32x4(u[i], u[i + 4], 0x88), b = _mm512_shuffle_i32x4(u[i], u[i + 4], 0xdd),
          c = _mm512_shuffle_i32x4(u[i + 8], u[i + 12], 0x88), d = _mm512_shuffle_i32x4(u[i + 8], u[i + 12], 0xdd);
        o[i] = _mm512_shuffle_i32x4(a, c, 0x88);
        o[i + 8] = _mm512_shuffle_i32x4(a, c, 0xdd);
        o[i + 4] = _mm512_shuffle_i32x4(b, d, 0x88);
        o[i + 12] = _mm512_shuffle_i32x4(b, d, 0xdd);
    }
}
static Z hash512(Z *x, u32 base) {
    static Z D[48 * 8 + 16];
    Z r[16], k[16], m[16], h[8];
    Z c = _mm512_set1_epi32(base);
    for (int g = 0; g < 16; g++) {
        Z *p = x + 80 * g;
        for (int i = 0; i < 16; i++) r[i] = p[5 * i + 4];
        tr(m, r);
        for (int i = 0; i < 16; i++) k[(i >> 1 & 1) * 8 + (i >> 2) * 2 + (i & 1)] = m[i];
        for (int e = 0; e < 2; e++) {
            for (int i = 0; i < 16; i++) r[i] = p[5 * i + 2 * e];
            tr(m, r);
            cmp(h, k + 8 * e, m, c, 64, 27);
            for (int i = 0; i < 16; i++) r[i] = p[5 * i + 2 * e + 1];
            tr(m, r);
            cmp(D + (2 * g + e) * 8, h, m, c, 64, 27);
        }
    }
    for (int i = 0; i < 16; i++) {
        int s = i < 15 ? i : 14;
        cmp(D + (32 + i) * 8, D + s * 24, D + s * 24 + 8, c, 64, 27);
    }
    return D[47 * 8];
}
#define CH 10
static Z coset(const Z *co, Z *buf, Z *tmp, u32 off, int doN, int doH) {
    M H[LG], H2[LG];
    Z acc = _mm512_setzero_si512();
    for (int i = 0; i < LG; i++) {
        memset(H + i, 0, sizeof(M));
        for (int j = LG; j < 32; j++)
            if (off >> j & 1) mx(H + i, &MB[i][j]);
    }
    if (doN)
        for (int c = 0; c < 1280; c += CH) {
            for (int r = 0; r < RW; r++) {
                const Z *s = co + (size_t)c * RW + r * CH;
                for (int j = 0; j < CH; j++) tmp[r * CH + j] = s[j];
            }
            layers(tmp, CH, NT, 9, H);
            for (int r = 0; r < RW; r++)
                for (int j = 0; j < CH; j++) _mm512_stream_si512(buf + (size_t)r * 1280 + c + j, tmp[r * CH + j]);
        }
    _mm_sfence();
    for (int r = 0; r < RW; r++) {
        Z *x = buf + (size_t)r * 1280;
        if (doN) {
            for (int i = 0; i < 9; i++) {
                H2[i] = H[i];
                for (int j = 0; j < NT; j++)
                    if (r >> j & 1) mx(H2 + i, &MB[i][9 + j]);
            }
            if (doN == 1) {
                memcpy(tmp, x, 1280 * 64);
                x = tmp;
            }
            layers(x, 5, 8, 1, H2);
            for (int b = 0; b < 256; b++) {
                R m = ld(T[0] + b, H2);
                Z *p = x + 5 * b;
                bf(p, p + 2, m);
                bf(p + 1, p + 3, m);
                bft(p + 4, &m);
            }
        } else
            x = tmp;
        if (doH)
            acc = X(acc, hash512(x, r));
        else
            acc = X(acc, x[3]);
    }
    return acc;
}
static u32 get(const Z *zp, int tail, int odd) {
    const uint8_t *b = (const uint8_t *)zp + (tail && odd ? 8 : 0);
    return b[3] | b[19] << 8 | b[35] << 16 | (u32)b[51] << 24;
}
static void *al(size_t n) {
    void *p = aligned_alloc(1 << 21, (n + (1 << 21)) & ~((1ul << 21) - 1));
    madvise(p, n, MADV_HUGEPAGE);
    memset(p, 1, n);
    return p;
}
static double ct() {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
int main() {
    u32 w[32];
    for (int j = 0; j < 32; j++) w[j] = 1u << j;
    for (int i = 0; i < LG; i++) {
        u32 iv = ginv(w[i]);
        for (int j = 0; j < 32; j++) {
            W[i][j] = gm(w[j], iv);
            mat(&MB[i][j], W[i][j]);
        }
        u32 a = w[i];
        for (int j = 0; j < 32; j++) w[j] = gm(w[j], w[j] ^ a);
        int n = 1 << (8 - i % 9);
        T[i] = al(n * sizeof(M));
        for (int b = 0; b < n; b++) {
            memset(T[i] + b, 0, sizeof(M));
            for (int j = 0; j < 8; j++)
                if (b >> j & 1) mx(T[i] + b, &MB[i][i + 1 + j]);
        }
    }
    size_t sz = (size_t)N * 160;
    Z *co = al(sz);
    u64 s = 88172645463325252ull;
    for (size_t i = 0; i < sz / 8; i++) {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        ((u64 *)co)[i] = s;
    }
    Z *buf = al(sz), *tm = al(512 * CH * 64);
    u32 off = (1u << 26) | (5u << LG);
    coset(co, buf, tm, off, 2, 0);
    u32 *f = malloc(N * 4);
    int ok = 1;
    for (int tl = 0; tl < 2; tl++)
        for (int t = 0; t < 3; t++) {
            u32 p = (t * 99991 + 12345) % N, x = off | p;
            for (int i = 0; i < N; i++) {
                int r = i >> 9, z = ((i & 511) >> 1) * 5 + (tl ? 4 : 2 * (i & 1));
                f[i] = get(co + (size_t)(z / CH * CH) * RW + r * CH + z % CH, tl, i & 1);
            }
            for (int i = LG - 1; i >= 0; i--) {
                u32 e = 0;
                for (int j = 0; j < 32; j++)
                    if (x >> j & 1) e ^= W[i][j];
                for (int j = 0; j < 1 << i; j++) f[j] ^= gm(e, f[j + (1 << i)]);
            }
            ok &= f[0] == get(buf + (size_t)(p >> 1) * 5 + (tl ? 4 : 2 * (p & 1)), tl, p & 1);
        }
    printf("ntt ok=%d\n", ok);
    if (!ok) return 1;
    {
        Z h[8], m[16], o[8];
        u32 iv[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
        for (int i = 0; i < 8; i++) h[i] = _mm512_set1_epi32(iv[i]);
        memset(m, 0, sizeof m);
        cmp(o, h, m, m[0], 0, 11);
        printf("blake3(empty)[0]=%08x want b94913af\n", ((u32 *)o)[0]);
        if (((u32 *)o)[0] != 0xb94913af) return 1;
    }
    for (int it = 0; it < 5; it++) {
        for (int mode = 1; mode < 4; mode++) {
            int reps = 16;
            double t0 = ct();
            Z a = _mm512_setzero_si512();
            for (int r = 0; r < reps; r++) a = X(a, coset(co, buf, tm, (1u << 26) | (r << LG), mode & 1, mode >> 1));
            buf[0] = a;
            printf("%s %.1f ns/pos  ",
                   mode == 1   ? "ntt"
                   : mode == 2 ? "hash"
                               : "both",
                   (ct() - t0) * 1e9 / ((double)reps * N));
        }
        double t0 = ct();
        int R_ = 2000000;
        Z o[8], a = _mm512_setzero_si512();
        for (int r = 0; r < R_; r++) {
            cmp(o, tm, tm + 8, _mm512_set1_epi32(r), 64, 27);
            a = X(a, o[0]);
        }
        buf[0] = a;
        printf("grind %.2f ns (LG=%d)\n", (ct() - t0) * 1e9 / (16.0 * R_), LG);
    }
}
