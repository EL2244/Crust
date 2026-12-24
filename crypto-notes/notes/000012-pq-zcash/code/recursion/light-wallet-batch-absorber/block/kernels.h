// Kernels of the batch Keccak-p layer prover.
#define sx_sha sx_b3
#include "../../../shared/simd/primitives.h"
#include <sys/mman.h>
// V: rounds of each layer computed from a grid of 3^V points
#define V 6
#define H (1 << V)
#define ZE _mm512_setzero_si512()
// sx_sha is the transcript compression that primitives.h calls: BLAKE3 here, SHA-256 in the wallet
void sx_sha(uint32_t *st, const void *d) {
    Z k[8], m[16], o[8];
    for (int i = 0; i < 8; i++) k[i] = _mm512_set1_epi32(st[i]);
    for (int i = 0; i < 16; i++) m[i] = _mm512_set1_epi32(((uint32_t *)d)[i]);
    b3(k, m, 0, 99, o);
    for (int i = 0; i < 8; i++) st[i] = _mm_cvtsi128_si32(_mm512_castsi512_si128(o[i]));
}
static inline u128 mu(u128 a, u128 b) {
    __m128i x = _mm_loadu_si128((__m128i *)&a), y = _mm_loadu_si128((__m128i *)&b), p = _mm_set1_epi64x(0x87),
            l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 17),
            m = _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 16);
    m ^= _mm_clmulepi64_si128(h, p, 1) ^ _mm_bslli_si128(h, 8);
    l ^= _mm_clmulepi64_si128(m, p, 1) ^ _mm_bslli_si128(m, 8);
    u128 r;
    _mm_storeu_si128((__m128i *)&r, l);
    return r;
}
static u128 sq(u128 a, int n) {
    while (n--) a = mu(a, a);
    return a;
}
static u128 inv(u128 a) {
    u128 b = a;
    for (int k = 1; k < 64; k = 2 * k + 1) {
        b = mu(sq(b, k), b);
        b = mu(mu(b, b), a);
    }
    return mu(b, b);
}
static void eqt(u128 *e, const u128 *t, int n) {
    e[0] = 1;
    for (int i = 0; i < n; i++)
        for (long j = 0; j < 1L << i; j++) {
            u128 x = mu(e[j], t[i]);
            e[j + (1L << i)] = x;
            e[j] ^= x;
        }
}
static const u64 RC[24] = {1,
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
static const int RO[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                           25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
#define PI(w) ((w) / 5 + 5 * ((2 * ((w) % 5) + 3 * ((w) / 5)) % 5))
#define CHI(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0xD2)
INL void rnd8(Z *s, Z *a, u64 rc, u64 fl) {
    Z c[5], b[25];
    _Pragma("unroll") for (int x = 0; x < 5; x++) c[x] = X3(X3(s[x], s[x + 5], s[x + 10]), s[x + 15], s[x + 20]);
    _Pragma("unroll") for (int x = 0; x < 5; x++) {
        Z r = _mm512_rol_epi64(c[(x + 1) % 5], 1);
        _Pragma("unroll") for (int y = 0; y < 5; y++) b[PI(x + 5 * y)] =
            _mm512_rolv_epi64(X3(s[x + 5 * y], c[(x + 4) % 5], r), B64(RO[x + 5 * y]));
    }
    if (fl) ((u64 *)b)[fl >> 6 & 255] ^= 1ULL << (fl & 63);
    _Pragma("unroll") for (int w = 0; w < 25; w++) {
        _mm512_stream_si512(a + w, b[w]);
        s[w] = CHI(b[w], b[w / 5 * 5 + (w % 5 + 1) % 5], b[w / 5 * 5 + (w % 5 + 2) % 5]);
    }
    s[0] = X(s[0], B64(rc));
}
// head
static Z W[39], *TT;
#define MAC(c, d, e) c = X3(c, CL(d, e, 0), CL(d, e, 17))
#define BAR(c) asm volatile("" : "+v"(c[0]), "+v"(c[1]), "+v"(c[2])::"memory");
#define PR(c, d0, d1, p)               \
    {                                  \
        MAC(c[0], d0, W[3 * (p)]);     \
        MAC(c[1], d1, W[3 * (p) + 1]); \
        Z t_ = X(d0, d1);              \
        MAC(c[2], t_, W[3 * (p) + 2]); \
        BAR(c)                         \
    }
#define GT(a, x, f) (f ? _mm512_and_si512(a[(x + 1) % 5], a[(x + 2) % 5]) : CHI(a[x], a[(x + 1) % 5], a[(x + 2) % 5]))
#define PT(c, a, f, k)                             \
    {                                              \
        Z d0 = GT(a, 0, f), d1 = GT(a, 1, f);      \
        PR(c, d0, d1, 2 * y) d0 = GT(a, 2, f);     \
        d1 = GT(a, 3, f);                          \
        PR(c, d0, d1, 2 * y + 1) d1 = GT(a, 4, f); \
        if (y == 4) {                              \
            MAC(c[0], d1, W[36]);                  \
            MAC(c[2], d1, W[38]);                  \
        } else if (y & 1)                          \
            PR(c, k, d1, 10 + y / 2) else k = d1;  \
    }
static Z tmpb[25 * H], dum[50];
static int P3[10], jn[10];
static const char *pfp;
static const Z *jp[10];
static Z *jd[10];
#define LD(i)                         \
    (m == 0   ? s[i]                  \
     : m == 1 ? X(s[i], s[50 + (i)])  \
     : m == 2 ? X(s[i], s[100 + (i)]) \
              : X(X3(s[i], s[50 + (i)], s[100 + (i)]), s[150 + (i)]))
INL void leaf(const Z *s, Z *t, const int f, const int m) {
    const Z *p = dum, *q = dum;
    Z *o = dum + 25;
    for (int l = 4; l <= V; l++)
        if (jn[l]) {
            jn[l]--;
            p = jp[l];
            q = p + (25 << (l - 1));
            o = jd[l];
            jp[l] += 25;
            jd[l] += 25;
            break;
        }
    Z c0[3] = {t[0], t[1], t[2]}, c1[3] = {t[3], t[4], t[5]}, c2[3] = {t[6], t[7], t[8]}, k0, k1, k2;
    const char *pp = pfp;
    pfp += 64 * 7;
    _Pragma("unroll") for (int y = 0; y < 5; y++) {
        Z a[5], b[5];
        _Pragma("unroll") for (int x = 0; x < 5; x++) a[x] = LD(5 * y + x);
        _mm_prefetch(pp + 128 * y, _MM_HINT_T1);
        _mm_prefetch(pp + 128 * y + 64, _MM_HINT_T1);
        _mm_prefetch((char *)(t + 9 + 2 * y), _MM_HINT_T0);
        _mm_prefetch((char *)(t + 10 + 2 * y), _MM_HINT_T0);
        PT(c0, a, f, k0) _Pragma("unroll") for (int x = 0; x < 5; x++) b[x] = LD(25 + 5 * y + x);
        PT(c1, b, f, k1)
        _Pragma("unroll") for (int x = 0; x < 5; x++) a[x] = X(a[x], b[x]),
                                                      o[5 * y + x] = X(p[5 * y + x], q[5 * y + x]);
        PT(c2, a, 1, k2)
    }
    for (int i = 0; i < 3; i++) t[i] = c0[i], t[3 + i] = c1[i], t[6 + i] = c2[i];
}
#define LF(n, f, m) \
    static __attribute__((noinline)) void n(const Z *s, Z *t) { leaf(s, t, f, m); }
LF(lf0, 0, 0)
LF(lf1, 1, 0) LF(lfa, 1, 1) LF(lfb, 1, 2) LF(lfc, 1, 3) static void grid(const Z *s, int l, int p, int f) {
    if (l == 3) {
        Z *t = TT + 3 * p;
        void (*g)(const Z *, Z *) = f ? lf1 : lf0;
        g(s, t);
        g(s + 50, t + 9);
        lfa(s, t + 18);
        g(s + 100, t + 27);
        g(s + 150, t + 36);
        lfa(s + 100, t + 45);
        lfb(s, t + 54);
        lfb(s + 50, t + 63);
        lfc(s, t + 72);
        return;
    }
    int n = 25 << (l - 1);
    Z *t = tmpb + n;
    jn[l] = n / 25;
    jp[l] = s;
    jd[l] = t;
    grid(s, l - 1, p, f);
    grid(s + n, l - 1, p + P3[l - 1], f);
    for (int i = n - 25 * jn[l]; i < n; i++) t[i] = X(s[i], s[n + i]);
    jn[l] = 0;
    grid(t, l - 1, p + 2 * P3[l - 1], 1);
}
// 8 regs -> qwords of 8 bytes, one from each reg
INL void t8(const Z *a, Z *o) {
    Z b[8], c[8];
    _Pragma("unroll") for (int i = 0; i < 4; i++) b[i] = _mm512_unpacklo_epi8(a[2 * i], a[2 * i + 1]),
                                                  b[4 + i] = _mm512_unpackhi_epi8(a[2 * i], a[2 * i + 1]);
    _Pragma("unroll") for (int j = 0; j < 2; j++) _Pragma("unroll") for (int i = 0; i < 2; i++)
        c[4 * j + i] = _mm512_unpacklo_epi16(b[4 * j + 2 * i], b[4 * j + 2 * i + 1]),
                  c[4 * j + 2 + i] = _mm512_unpackhi_epi16(b[4 * j + 2 * i], b[4 * j + 2 * i + 1]);
    _Pragma("unroll") for (int j = 0; j < 4; j++) o[2 * j] = _mm512_unpacklo_epi32(c[2 * j], c[2 * j + 1]),
                                                        o[2 * j + 1] = _mm512_unpackhi_epi32(c[2 * j], c[2 * j + 1]);
}
static u64 FMx[25][H / 2][16];
static u128 off[25];
INL void foldg(const Z *s, Z *o, const int mg) {
    Z t[8][H / 4];
    const int n = mg ? H / 2 : H / 8;
    for (int w = 0; w < 25; w++) {
        for (int b = 0; b < (mg ? H / 4 : H / 8); b++) {
            Z a[8], q[8];
            _Pragma("unroll") for (int i = 0; i < 8; i++) a[i] = s[25 * (8 * b + i) + w];
            t8(a, q);
            _Pragma("unroll") for (int i = 0; i < 8; i++) t[mg ? (i & 3) * 2 + i / 4 : i][b] =
                AF(B64(0x8040201008040201ULL), q[i]);
        }
        for (int i = 0; i < (mg ? 4 : 8); i++) {
            Z c[16], q[8], *u = t[mg ? 2 * i : i];
            _Pragma("unroll") for (int j = 0; j < 16; j++) c[j] = _mm512_set1_epi8(((u8 *)(off + w))[j]);
            for (int b = 0; b < n; b += 2) {
                Z x = u[b], y = u[b + 1];
                _Pragma("unroll") for (int j = 0; j < 16; j++) c[j] =
                    X3(c[j], AF(x, B64(FMx[w][b][j])), AF(y, B64(FMx[w][b + 1][j])));
                _mm_prefetch(pfp, _MM_HINT_T1);
                _mm_prefetch(pfp + 64, _MM_HINT_T1);
                pfp += 128;
                _mm_prefetch((char *)(s + 25 * (i * n + b) + w + 1), _MM_HINT_T0);
                _mm_prefetch((char *)(s + 25 * (i * n + b + 1) + w + 1), _MM_HINT_T0);
            }
            Z *d = o + (i >> 2) * 1600 + (i & 3) * 400 + 2 * w;
            t8(c, q);
            _Pragma("unroll") for (int j = 0; j < 8; j++) d[50 * j] = q[j];
            t8(c + 8, q);
            _Pragma("unroll") for (int j = 0; j < 8; j++) d[50 * j + 1] = q[j];
        }
    }
}
static __attribute__((noinline)) void fold(const Z *s, Z *o) { foldg(s, o, 0); }
static __attribute__((noinline)) void fold2(const Z *s, Z *o) { foldg(s, o, 1); }
static Z ZT[64][2], ET[5][2];
#define M2(i, a, b, c, d)                      \
    A[i] = X3(A[i], CL(a, b, 0), CL(c, d, 0)); \
    A[i + 3] = X3(A[i + 3], CL(a, b, 17), CL(c, d, 17));
#define ROW                                                                                               \
    Z x0 = X(a[0], a[4]), x1 = X(a[1], a[5]), y0 = X(a[2], a[8]), y1 = X(a[3], a[9]), u0 = X(a[4], a[8]), \
      u1 = X(a[5], a[9]), v0 = X(a[6], a[8]), v1 = X(a[7], a[9]);                                         \
    M2(0, x0, y0, u0, v0) M2(1, x1, y1, u1, v1) x0 = X(x0, x1);                                           \
    y0 = X(y0, y1);                                                                                       \
    u0 = X(u0, u1);                                                                                       \
    v0 = X(v0, v1);                                                                                       \
    M2(2, x0, y0, u0, v0) BAR(A) BAR((A + 3))
#define M1(i, a, b)              \
    A[i] = X(A[i], CL(a, b, 0)); \
    A[i + 3] = X(A[i + 3], CL(a, b, 17));
#define FIN(k)                                                                               \
    _Pragma("unroll") for (int e = 0; e < 2; e++) {                                          \
        Z s = red(A[3 * e], A[3 * e + 2], A[3 * e + 1]);                                     \
        R[k] = X3(R[k], CL(s, ZT[2 * zp + e][0], 0), CL(s, ZT[2 * zp + e][1], 1));           \
        R[k + 1] = X3(R[k + 1], CL(s, ZT[2 * zp + e][0], 16), CL(s, ZT[2 * zp + e][1], 17)); \
    }
static __attribute__((noinline)) void msg(const Z *lo, const Z *hi, int zp, Z *R) {
    Z A[6] = {ZE, ZE, ZE, ZE, ZE, ZE};
    _Pragma("unroll") for (int y = 0; y < 5; y++) {
        const Z *a = lo + 10 * y;
        ROW Z p = X(a[8], ET[y][0]), q = X(a[9], ET[y][1]);
        M1(0, a[8], p) M1(1, a[9], q) p = X(p, q);
        q = X(a[8], a[9]);
        M1(2, p, q) BAR(A) BAR((A + 3))
    }
    A[2] = X3(A[2], A[0], A[1]);
    A[5] = X3(A[5], A[3], A[4]);
    FIN(0)
    for (int i = 0; i < 6; i++) A[i] = ZE;
    Z s0 = ZE, s1 = ZE;
    _Pragma("unroll") for (int y = 0; y < 5; y++) {
        Z a[10];
        _Pragma("unroll") for (int i = 0; i < 10; i++) a[i] = X(lo[10 * y + i], hi[10 * y + i]);
        ROW s0 = X(s0, a[8]);
        s1 = X(s1, a[9]);
    }
    A[2] = X3(A[2], A[0], A[1]);
    A[5] = X3(A[5], A[3], A[4]);
    M1(0, s0, s0) M1(1, s1, s1) FIN(2)
}
static __attribute__((noinline)) void msgI(const Z *p, int zp, Z *R) {
    _Pragma("unroll") for (int k = 0; k < 2; k++) {
        Z A[6] = {ZE, ZE, ZE, ZE, ZE, ZE}, s0 = ZE, s1 = ZE;
        _Pragma("unroll") for (int y = 0; y < 5; y++) {
            Z a[10];
            _Pragma("unroll") for (int i = 0; i < 10; i++) {
                a[i] = X(p[10 * y + i], p[3200 + 10 * y + i]);
                if (k) a[i] = X3(a[i], p[1600 + 10 * y + i], p[4800 + 10 * y + i]);
            }
            ROW s0 = X(s0, a[8]);
            s1 = X(s1, a[9]);
        }
        A[2] = X3(A[2], A[0], A[1]);
        A[5] = X3(A[5], A[3], A[4]);
        M1(0, s0, s0) M1(1, s1, s1) FIN(2 * k)
    }
}
INL void kfold(const Z *lo, const Z *hi, Z *o, Z r0, Z r1) {
    for (int i = 0; i < 50; i += 2) {
        for (int k = 0; k < 4; k++) _mm_prefetch(pfp + 64 * k, _MM_HINT_T1);
        pfp += 256;
        Z l0 = lo[i], l1 = lo[i + 1], d0 = X(l0, hi[i]), d1 = X(l1, hi[i + 1]);
        Z a = X(CL(d0, r0, 0), CL(d1, r1, 0)), b = X(CL(d0, r0, 1), CL(d1, r1, 1)),
          c = X(CL(d0, r0, 16), CL(d1, r1, 16)), d = X(CL(d0, r0, 17), CL(d1, r1, 17)), t = _mm512_unpackhi_epi64(c, d);
        o[i] = X(X3(l0, _mm512_unpacklo_epi64(a, b), t),
                 X3(_mm512_slli_epi64(t, 1), _mm512_slli_epi64(t, 2), _mm512_slli_epi64(t, 7)));
        o[i + 1] = X3(X3(l1, _mm512_unpackhi_epi64(a, b), _mm512_unpacklo_epi64(c, d)), _mm512_srli_epi64(t, 62),
                      _mm512_srli_epi64(t, 57));
    }
}
INL void wadd(Z *R, const u128 *e, u128 *q) {
    Z E = _mm512_loadu_si512(e);
    for (int k = 0; k < 2; k++) {
        Z s = X3(R[2 * k], CL(R[2 * k + 1], B64(0x87), 1), _mm512_bslli_epi128(R[2 * k + 1], 8));
        q[k] ^= hx(red(CL(s, E, 0), X(CL(s, E, 1), CL(s, E, 16)), CL(s, E, 17)));
    }
}
