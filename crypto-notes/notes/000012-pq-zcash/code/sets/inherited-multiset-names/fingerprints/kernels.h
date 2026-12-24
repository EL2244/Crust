#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <sys/mman.h>
typedef __m512i V;
typedef __m512d Dv;
typedef uint8_t u8;
typedef int8_t s8;
typedef uint32_t u32;
typedef int32_t i32;
typedef uint64_t u64;
typedef int64_t i64;
#define Q 4294967197ULL
#define KR 13 // rank over degree 128
#define NR (KR * 128)
#define NE (12 * KR)
#define NB (NE * 32)
#define M0 8
static double now() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static u64 sd = 88172645463325252ULL;
static u64 rnd() {
    sd ^= sd << 13;
    sd ^= sd >> 7;
    sd ^= sd << 17;
    return sd;
}
static void *al(size_t n) {
    void *p = aligned_alloc(n > 65536 ? 1 << 21 : 64, (n + (1 << 21)) >> 21 << 21);
    if (n > 65536) madvise(p, (n + (1 << 21)) >> 21 << 21, MADV_HUGEPAGE);
    memset(p, 0, n);
    return p;
}
static inline u32 md(i64 x) {
    x %= (i64)Q;
    return x < 0 ? x + Q : x;
}
// BLAKE3 compression, 16 interleaved lanes (not bit-compatible tree mode)
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                          0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static const u8 SG[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
#define AD _mm512_add_epi32
#define GG(a, b, c, d, x, y)         \
    a = AD(AD(a, b), x);             \
    d = _mm512_ror_epi32(d ^ a, 16); \
    c = AD(c, d);                    \
    b = _mm512_ror_epi32(b ^ c, 12); \
    a = AD(AD(a, b), y);             \
    d = _mm512_ror_epi32(d ^ a, 8);  \
    c = AD(c, d);                    \
    b = _mm512_ror_epi32(b ^ c, 7);
static void cmp(V *h, const V *m, u32 ctr, u32 len, u32 fl, V *o) {
    V v[16];
    for (int i = 0; i < 8; i++) v[i] = h[i];
    for (int i = 0; i < 4; i++) v[8 + i] = _mm512_set1_epi32(IV[i]);
    v[12] = _mm512_set1_epi32(ctr);
    v[13] = _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
    v[14] = _mm512_set1_epi32(len);
    v[15] = _mm512_set1_epi32(fl);
    _Pragma("GCC unroll 7") for (int r = 0; r < 7; r++) {
        const u8 *s = SG[r];
        GG(v[0], v[4], v[8], v[12], m[s[0]], m[s[1]])
        GG(v[1], v[5], v[9], v[13], m[s[2]], m[s[3]])
        GG(v[2], v[6], v[10], v[14], m[s[4]], m[s[5]])
        GG(v[3], v[7], v[11], v[15], m[s[6]], m[s[7]])
        GG(v[0], v[5], v[10], v[15], m[s[8]], m[s[9]])
        GG(v[1], v[6], v[11], v[12], m[s[10]], m[s[11]])
        GG(v[2], v[7], v[8], v[13], m[s[12]], m[s[13]]) GG(v[3], v[4], v[9], v[14], m[s[14]], m[s[15]])
    }
    if (o)
        for (int i = 0; i < 8; i++) {
            o[i] = v[i] ^ v[i + 8];
            o[i + 8] = v[i + 8] ^ h[i];
        }
    else
        for (int i = 0; i < 8; i++) h[i] = v[i] ^ v[i + 8];
}
typedef struct {
    u32 st[8];
    V h[8];
    u32 c;
} FS;
static void fs_b(FS *f) {
    for (int i = 0; i < 8; i++) f->h[i] = _mm512_set1_epi32(f->st[i]);
    f->c = 0;
}
static void fs_u(FS *f, const void *p, size_t n) {
    V m[16];
    const u8 *b = p;
    for (; n >= 1024; n -= 1024, b += 1024) {
        for (int i = 0; i < 16; i++) m[i] = _mm512_loadu_si512(b + 64 * i);
        cmp(f->h, m, f->c++, 1024, 1, 0);
    }
    if (n) {
        memset(m, 0, 1024);
        memcpy(m, b, n);
        cmp(f->h, m, f->c++, n, 1, 0);
    }
}
static void fs_e(FS *f) {
    V g[8], m[16];
    for (int i = 0; i < 8; i++) g[i] = _mm512_set1_epi32(f->st[i]);
    for (int b = 0; b < 8; b++) {
        for (int i = 0; i < 16; i++) m[i] = _mm512_set1_epi32(((u32 *)&f->h[b])[i]);
        cmp(g, m, b, f->c, 2, 0);
    }
    for (int i = 0; i < 8; i++) f->st[i] = ((u32 *)&g[i])[0];
}
static void xof(FS *f, u32 tag, u8 *o, size_t n) {
    V h[8], m[16];
    for (int i = 0; i < 8; i++) h[i] = _mm512_set1_epi32(f->st[i]);
    for (int i = 0; i < 16; i++) m[i] = _mm512_set1_epi32(tag);
    for (size_t i = 0; i * 1024 < n; i++) cmp(h, m, i, 64, 4, (V *)(o + 1024 * i));
}
static void coins(FS *f, u32 tag, s8 *r, size_t n) {
    size_t ex = n / 64 + 1024;
    u8 *o = (u8 *)r;
    xof(f, tag, o, n + ex);
    size_t p = n;
    for (size_t i = 0; i < n; i += 64) {
        u64 k = _mm512_cmpeq_epi8_mask(_mm512_load_si512(o + i), _mm512_set1_epi8(-1));
        while (k) {
            int b = __builtin_ctzll(k);
            k &= k - 1;
            if (i + b >= n) break;
            while (o[p] == 255) p++;
            o[i + b] = o[p++];
        }
    }
    for (size_t i = 0; i < n; i++) {
        unsigned short b = o[i];
        r[i] = b - 17 * ((unsigned short)(b * 241) >> 12) - 8;
    }
}
// Toeplitz table: T[n], M[g][t]=T[28+t-4g] for r, T+1 for r/Y
static inline void mk(u32 *T, const s8 *r) {
    s8 rv[72];
    rv[0] = -r[0];
    for (int p = 0; p < 32; p++) rv[1 + p] = r[31 - p];
    for (int p = 32; p < 63; p++) rv[1 + p] = -r[63 - p];
    for (int n = 0; n < 61; n++) memcpy(T + n, rv + 60 - n, 4);
}
#define DP _mm512_dpbusd_epi32
#define BC(p) _mm512_set1_epi32(*(const i32 *)(p))
static void fold(i32 *acc, const u8 *x, int n, const u32 *T, const u8 *nx) {
    V M[12];
    for (int i = 0; i < 12; i++) M[i] = _mm512_loadu_si512(T + 4 * i);
    V *a = (V *)acc;
    for (int e = 0; e + 3 < n; e += 4, a += 8, x += 128, nx += 128) {
        _mm_prefetch(nx, _MM_HINT_T0);
        _mm_prefetch(nx + 64, _MM_HINT_T0);
        V c[8];
        _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) c[i] = a[i];
        _Pragma("GCC unroll 8") for (int g = 0; g < 8; g++) {
            _Pragma("GCC unroll 4") for (int i = 0; i < 4; i++) {
                V b = BC(x + 32 * i + 4 * g);
                c[2 * i] = DP(c[2 * i], b, M[7 - g]);
                c[2 * i + 1] = DP(c[2 * i + 1], b, M[11 - g]);
            }
        }
        _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) a[i] = c[i];
    }
    if (n & 3) {
        _mm_prefetch(nx, _MM_HINT_T0);
        _mm_prefetch(nx + 32 * (n & 3) - 1, _MM_HINT_T0);
        for (int i = 0; i < (n & 3); i++) {
            V c = a[2 * i], d = a[2 * i + 1];
            _Pragma("GCC unroll 8") for (int g = 0; g < 8; g++) {
                V b = BC(x + 32 * i + 4 * g);
                c = DP(c, b, M[7 - g]);
                d = DP(d, b, M[11 - g]);
            }
            a[2 * i] = c;
            a[2 * i + 1] = d;
        }
    }
}
static void mulq(u32 *o, const u32 *a, const u32 *b) {
    u32 t[32];
    for (int i = 0; i < 32; i++) {
        unsigned __int128 s = 0;
        for (int k = 0; k < 32; k++) s += k <= i ? (u64)a[k] * b[i - k] : (u64)a[k] * (Q - b[32 + i - k]);
        t[i] = s % Q;
    }
    memcpy(o, t, 128);
}
static u32 pw(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = a * a % Q)
        if (e & 1) r = r * a % Q;
    return r;
}
static void divq(u32 *o, const u32 *b, const u32 *a) {
    static u64 m[32][33];
    for (int i = 0; i < 32; i++) {
        for (int k = 0; k < 32; k++) m[i][k] = k <= i ? a[i - k] : (Q - a[32 + i - k]) % Q;
        m[i][32] = b[i];
    }
    for (int c = 0; c < 32; c++) {
        int p = c;
        while (!m[p][c]) p++;
        for (int k = 0; k < 33; k++) {
            u64 t = m[p][k];
            m[p][k] = m[c][k];
            m[c][k] = t;
        }
        u64 iv = pw(m[c][c], Q - 2);
        for (int k = 0; k < 33; k++) m[c][k] = m[c][k] * iv % Q;
        for (int i = 0; i < 32; i++)
            if (i != c && m[i][c]) {
                u64 f = Q - m[i][c];
                for (int k = 0; k < 33; k++) m[i][k] = (m[i][k] + f * m[c][k] % Q) % Q;
            }
    }
    for (int i = 0; i < 32; i++) o[i] = m[i][32];
}
// fingerprint
typedef struct {
    s8 g[KR * 32 + 2112] __attribute__((aligned(64)));
    V G[KR][12];
    u32 gq[KR][32], xp[5][32];
    u64 xl[3][64], xh[3][64];
    i32 off[32];
} PH;
static void phmk(PH *p, FS *f) {
    coins(f, 7, p->g, KR * 32);
    u32 T[64];
    static u8 o[1024] __attribute__((aligned(64))), c[128];
    static i32 a[128] __attribute__((aligned(64)));
    memset(c, 128, 128);
    memset(a, 0, 512);
    for (int r = 0; r < KR; r++) {
        mk(T, p->g + 32 * r);
        for (int i = 0; i < 12; i++) p->G[r][i] = _mm512_loadu_si512(T + 4 * i);
        for (int t = 0; t < 32; t++) p->gq[r][t] = md(p->g[32 * r + t]);
        fold(a, c, 4, T, c);
    }
    memcpy(p->off, a, 128);
    xof(f, 8, o, 1024);
    memset(p->xp[0], 0, 128);
    p->xp[0][0] = 1;
    for (int t = 0; t < 32; t++) p->xp[1][t] = ((unsigned __int128 *)o)[t] % Q;
    for (int i = 2; i < 5; i++) mulq(p->xp[i], p->xp[i - 1], p->xp[1]);
    for (int i = 0; i < 3; i++)
        for (int n = 0; n < 64; n++) {
            u64 v = n >= 32 ? p->xp[i + 1][n - 32] : (Q - p->xp[i + 1][n]) % Q;
            p->xl[i][n] = v & 65535;
            p->xh[i][n] = v >> 16;
        }
}
static inline V rq(V x) {
    V m = _mm512_set1_epi64(0xffffffff), c = _mm512_set1_epi64(99);
    x = _mm512_add_epi64(x & m, _mm512_mul_epu32(_mm512_srli_epi64(x, 32), c));
    x = _mm512_add_epi64(x & m, _mm512_mul_epu32(_mm512_srli_epi64(x, 32), c));
    return _mm512_min_epu64(x, _mm512_sub_epi64(x, _mm512_set1_epi64(Q)));
}
static void phiname(u32 *y, const PH *p, const u8 *x, const u8 *nx) {
    static i32 w[12][32] __attribute__((aligned(64)));
    static u64 z[4][32] __attribute__((aligned(64)));
    for (int h = 0; h < 2; h++) {
        V c[12];
        for (int i = 0; i < 12; i++) c[i] = _mm512_setzero_si512();
        const u8 *b = x + h * 6 * KR * 32;
        for (int r = 0; r < KR; r++) {
            for (int i = 0; i < 3; i++) _mm_prefetch(nx + (h * KR + r) * 192 + 64 * i, _MM_HINT_T0);
            _Pragma("GCC unroll 8") for (int g = 0; g < 8; g++) {
                V m0 = p->G[r][7 - g], m1 = p->G[r][11 - g];
                _Pragma("GCC unroll 6") for (int i = 0; i < 6; i++) {
                    V v = BC(b + (i * KR + r) * 32 + 4 * g);
                    c[2 * i] = DP(c[2 * i], v, m0);
                    c[2 * i + 1] = DP(c[2 * i + 1], v, m1);
                }
            }
        }
        for (int i = 0; i < 12; i++) ((V *)w)[h * 12 + i] = c[i];
    }
    for (int c = 0; c < 4; c++) {
        for (int t = 0; t < 32; t++)
            z[c][t] = ((i64)(w[3 * c][t] - p->off[t]) << 8) + ((i64)(w[3 * c + 1][t] - p->off[t]) << 16) +
                      ((i64)(w[3 * c + 2][t] - p->off[t]) << 24) + (Q << 16);
        for (int i = 0; i < 4; i++) ((V *)z[c])[i] = rq(((V *)z[c])[i]);
    }
    V lo[4], hi[4];
    for (int i = 0; i < 4; i++) {
        lo[i] = ((V *)z[0])[i];
        hi[i] = _mm512_setzero_si512();
    }
    for (int c = 0; c < 3; c++)
        for (int s = 0; s < 32; s++) {
            V b = _mm512_set1_epi64(z[c + 1][s]);
            _Pragma("GCC unroll 4") for (int i = 0; i < 4; i++) {
                lo[i] = _mm512_add_epi64(lo[i], _mm512_mul_epu32(b, _mm512_loadu_si512(p->xl[c] + 32 - s + 8 * i)));
                hi[i] = _mm512_add_epi64(hi[i], _mm512_mul_epu32(b, _mm512_loadu_si512(p->xh[c] + 32 - s + 8 * i)));
            }
        }
    for (int i = 0; i < 4; i++)
        _mm256_storeu_si256((__m256i *)(y + 8 * i),
                            _mm512_cvtepi64_epi32(rq(_mm512_add_epi64(lo[i], _mm512_slli_epi64(rq(hi[i]), 16)))));
}
// phi on u32 vector u[4][KR][32]
static void phiq(u32 *y, const PH *p, const u32 *u) {
    memset(y, 0, 128);
    for (int c = 0; c < 4; c++) {
        i64 s[64] = {0};
        u32 z[32];
        for (int r = 0; r < KR; r++)
            for (int k = 0; k < 32; k++) {
                i64 g = p->g[32 * r + k];
                const u32 *v = u + (c * KR + r) * 32;
                for (int t = 0; t < 32; t++) s[k + t] += g * v[t];
            }
        for (int t = 0; t < 32; t++) z[t] = md(s[t] - s[t + 32]);
        if (c) mulq(z, z, p->xp[c]);
        for (int t = 0; t < 32; t++) y[t] = ((u64)y[t] + z[t]) % Q;
    }
}
// A*s, 8 lanes, f64
static double wr[64], wi[64];
static void fft(Dv *re, Dv *im) {
    int k = 1;
    for (int l = 32; l; l >>= 1)
        for (int s = 0; s < 64; s += 2 * l, k++) {
            Dv a = _mm512_set1_pd(wr[k]), b = _mm512_set1_pd(wi[k]);
            for (int j = s; j < s + l; j++) {
                Dv x = re[j + l] * a - im[j + l] * b, y = re[j + l] * b + im[j + l] * a;
                re[j + l] = re[j] - x;
                im[j + l] = im[j] - y;
                re[j] += x;
                im[j] += y;
            }
        }
}
static void ifft(Dv *re, Dv *im) {
    for (int l = 1; l < 64; l <<= 1) {
        int k = 32 / l;
        for (int s = 0; s < 64; s += 2 * l, k++) {
            Dv a = _mm512_set1_pd(wr[k]), b = _mm512_set1_pd(wi[k]);
            for (int j = s; j < s + l; j++) {
                Dv x = re[j] - re[j + l], y = im[j] - im[j + l];
                re[j] += re[j + l];
                im[j] += im[j + l];
                re[j + l] = x * a + y * b;
                im[j + l] = y * a - x * b;
            }
        }
    }
}
static double *mkA(int nc) {
    static double an[128];
    an[1] = M_PI / 2;
    for (int k = 1; k < 64; k++) {
        wr[k] = cos(an[k] / 2);
        wi[k] = sin(an[k] / 2);
        an[2 * k] = an[k] / 2;
        an[2 * k + 1] = an[k] / 2 + M_PI;
    }
    double *A = al((size_t)64 * nc * KR * 16);
    Dv f[128];
    for (int c = 0; c < nc; c++)
        for (int r = 0; r < KR; r++) {
            for (int n = 0; n < 128; n++) f[n] = _mm512_set1_pd((double)((i64)(rnd() % Q) - (i64)(Q / 2)));
            fft(f, f + 64);
            int ch = nc < 12 ? nc : 12;
            for (int n = 0; n < 64; n++) {
                size_t ix = (((size_t)(c / ch * ch) * 64 + n * ch + c % ch) * KR + r) * 2;
                A[ix] = f[n][0] / 64;
                A[ix + 1] = f[64 + n][0] / 64;
            }
        }
    return A;
}
static Dv *FD, *FO;
static double maxerr;
// out[r][n] lanes: centred residues mod q; blocks at base+off[lane], layout [slot][col][32], digits b-128
#define CH 12
static void fft2(Dv *f, Dv *o, int st) {
    Dv *re = f, *im = f + 64;
    int k = 1;
    for (int l = 32; l >= 2; l >>= 2) {
        int h = l / 2;
        for (int s = 0, kk = k; s < 64; s += 2 * l, kk++) {
            Dv a = _mm512_set1_pd(wr[kk]), b = _mm512_set1_pd(wi[kk]), c = _mm512_set1_pd(wr[2 * kk]),
               d = _mm512_set1_pd(wi[2 * kk]);
            for (int j = s; j < s + h; j++) {
                Dv r0 = re[j], i0 = im[j], r1 = re[j + h], i1 = im[j + h], r2 = re[j + l], i2 = im[j + l],
                   r3 = re[j + l + h], i3 = im[j + l + h];
                Dv x = r2 * a - i2 * b, y = r2 * b + i2 * a, z = r3 * a - i3 * b, w = r3 * b + i3 * a;
                r2 = r0 - x;
                i2 = i0 - y;
                r0 += x;
                i0 += y;
                r3 = r1 - z;
                i3 = i1 - w;
                r1 += z;
                i1 += w;
                x = r1 * c - i1 * d;
                y = r1 * d + i1 * c;
                w = r3 * c - i3 * d;
                z = r3 * d + i3 * c;
                if (l > 2) {
                    re[j] = r0 + x;
                    im[j] = i0 + y;
                    re[j + h] = r0 - x;
                    im[j + h] = i0 - y;
                    re[j + l] = r2 - z;
                    im[j + l] = i2 + w;
                    re[j + l + h] = r2 + z;
                    im[j + l + h] = i2 - w;
                } else {
                    Dv *p = o + j * st;
                    p[0] = r0 + x;
                    p[1] = i0 + y;
                    p += st;
                    p[0] = r0 - x;
                    p[1] = i0 - y;
                    p += st;
                    p[0] = r2 - z;
                    p[1] = i2 + w;
                    p += st;
                    p[0] = r2 + z;
                    p[1] = i2 - w;
                }
            }
        }
        k *= 4;
    }
}
static Dv *FA;
static double tq1, tq2;
static __attribute__((noinline)) void prodn(const double *A, int nc, const u8 *base, const i64 *off, int nb) {
    V m = _mm512_set1_epi64(255);
    Dv f[128], c8 = _mm512_set1_pd(128);
    memset(FA, 0, nb * 64 * KR * 128);
    int ch = nc < CH ? nc : CH;
    for (int c0 = 0; c0 < nc; c0 += ch)
        for (int bt = 0; bt < nb; bt++) {
            double t0 = now();
            for (int c = 0; c < ch; c++) {
                for (int s = 0; s < 4; s++) {
                    const u8 *bp = base + (s * nc + c0 + c) * 32;
                    const i64 *oo = off + 8 * bt;
                    V w[4], z[4];
                    for (int k = 0; k < 4; k++)
                        w[k] =
                            _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu_si256((__m256i *)(bp + oo[2 * k]))),
                                               _mm256_loadu_si256((__m256i *)(bp + oo[2 * k + 1])), 1);
                    for (int k = 0; k < 2; k++) {
                        V ix = _mm512_setr_epi64(2 * k, 2 * k + 4, 2 * k + 8, 2 * k + 12, 2 * k + 1, 2 * k + 5,
                                                 2 * k + 9, 2 * k + 13),
                          a = _mm512_permutex2var_epi64(w[0], ix, w[1]), b = _mm512_permutex2var_epi64(w[2], ix, w[3]);
                        z[2 * k] = _mm512_shuffle_i64x2(a, b, 0x44);
                        z[2 * k + 1] = _mm512_shuffle_i64x2(a, b, 0xEE);
                    }
                    for (int g = 0; g < 4; g++) {
                        V v = z[g];
                        _Pragma("GCC unroll 8") for (int b = 0; b < 8; b++) f[s + 4 * (8 * g + b)] =
                            _mm512_cvtepi64_pd(_mm512_srli_epi64(v, 8 * b) & m) - c8;
                    }
                }
                fft2(f, FD + 2 * c, 2 * ch + 2);
            }
            double t1 = now();
            tq1 += t1 - t0;
            for (int n = 0; n < 64; n++) {
                Dv x[2 * KR], *ac = FA + (bt * 64 + n) * 2 * KR, *d = FD + n * (2 * ch + 2);
                _Pragma("GCC unroll 26") for (int r = 0; r < 2 * KR; r++) x[r] = ac[r];
                const double *a = A + ((size_t)c0 * 64 + n * ch) * KR * 2;
                for (int c = 0; c < ch; c++, a += 2 * KR, d += 2) {
                    Dv p = d[0], t = d[1];
                    _Pragma("GCC unroll 13") for (int r = 0; r < KR; r++) {
                        Dv u = _mm512_set1_pd(a[2 * r]);
                        x[2 * r] = _mm512_fmadd_pd(p, u, x[2 * r]);
                        x[2 * r + 1] = _mm512_fmadd_pd(t, u, x[2 * r + 1]);
                        u = _mm512_set1_pd(a[2 * r + 1]);
                        x[2 * r] = _mm512_fnmadd_pd(t, u, x[2 * r]);
                        x[2 * r + 1] = _mm512_fmadd_pd(p, u, x[2 * r + 1]);
                        __asm__ volatile("" : "+v"(x[2 * r]), "+v"(x[2 * r + 1]));
                    }
                }
                _Pragma("GCC unroll 26") for (int r = 0; r < 2 * KR; r++) ac[r] = x[r];
            }
            tq2 += now() - t1;
        }
}
static void fin(int bt) {
    for (int n = 0; n < 64; n++)
        for (int r = 0; r < KR; r++) {
            FO[r * 128 + n] = FA[(bt * 64 + n) * 2 * KR + 2 * r];
            FO[r * 128 + 64 + n] = FA[(bt * 64 + n) * 2 * KR + 2 * r + 1];
        }
    Dv q = _mm512_set1_pd(Q), iq = _mm512_set1_pd(1.0 / Q), me = _mm512_setzero_pd();
    for (int r = 0; r < KR; r++) {
        ifft(FO + r * 128, FO + r * 128 + 64);
        for (int n = 0; n < 128; n++) {
            Dv v = FO[r * 128 + n], w = _mm512_roundscale_pd(v, 0);
            me = _mm512_max_pd(me, _mm512_abs_pd(v - w));
            FO[r * 128 + n] = _mm512_fnmadd_pd(_mm512_roundscale_pd(w * iq, 0), q, w);
        }
    }
    double e = _mm512_reduce_max_pd(me);
    if (e > maxerr) maxerr = e;
}
static void prod(const double *A, int nc, const u8 *base, const i64 *off) {
    prodn(A, nc, base, off, 1);
    fin(0);
}
static void split(u8 *base, const i64 *off, const i64 *eo) {
    V o = _mm512_loadu_si512(off), o2 = _mm512_loadu_si512(eo), m = _mm512_set1_epi64(255),
      F = _mm512_set1_epi64(0x80808080ULL), q = _mm512_set1_epi64(Q);
    for (int r = 0; r < KR; r++)
        for (int c = 0; c < 4; c++)
            for (int g = 0; g < 4; g++) {
                V d[4] = {0};
                for (int b = 0; b < 8; b++) {
                    V w = _mm512_add_epi64(_mm512_cvtpd_epi64(FO[r * 128 + c + 4 * (8 * g + b)]), F);
                    w = _mm512_min_epu64(w, _mm512_sub_epi64(w, q));
                    for (int l = 0; l < 4; l++)
                        d[l] |= _mm512_slli_epi64(_mm512_srli_epi64(w, (8 * l + 8) & 31) & m, 8 * b);
                }
                _mm512_i64scatter_epi64(base + (c * KR + r) * 32 + 8 * g, o2, d[3], 1);
                for (int l = 0; l < 3; l++)
                    _mm512_i64scatter_epi64(base + ((c * 3 + l) * KR + r) * 32 + 8 * g, o, d[l], 1);
            }
}
// u[4][KR][32]=A*S mod q, S int32 [4][nc][32], |S|<2^23
static void prodS(u32 *u, const double *A, int nc, const i32 *S) {
    static u8 pl[3 * 4 * NB];
    int n = 4 * nc * 32;
    for (int i = 0; i < n; i++) {
        u32 w = S[i] + 0x808080;
        pl[i] = w;
        pl[n + i] = w >> 8;
        pl[2 * n + i] = w >> 16;
    }
    i64 off[8] = {0, n, 2 * n, 0, 0, 0, 0, 0};
    prod(A, nc, pl, off);
    for (int r = 0; r < KR; r++)
        for (int k = 0; k < 128; k++) {
            Dv v = FO[r * 128 + k];
            u[((k & 3) * KR + r) * 32 + (k >> 2)] = md((i64)v[0] + ((i64)v[1] * 256) + ((i64)v[2] * 65536));
        }
}
