// GF(2^192) (tower), scalar + 8-lane SoA, BLAKE3 transcript with counters, F_P, P=2^152-17
#include <immintrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef __m512i V;
typedef unsigned long long u64;
typedef unsigned __int128 u128;
typedef unsigned u32;
typedef unsigned char u8;
typedef struct {
    V a, b, c;
} W;
typedef struct {
    u64 a, b, c;
} F;
static double now() {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
static u64 s0 = 88172645463325252ULL;
static u64 rnd() {
    s0 ^= s0 << 13;
    s0 ^= s0 >> 7;
    s0 ^= s0 << 17;
    return s0;
}
#ifdef NOV
#define EX(a, k) _mm512_extracti64x2_epi64(a, k)
#define C1(a, b, i, k) _mm_clmulepi64_si128(EX(a, k), EX(b, k), i)
#define CL(a, b, i)                                                                              \
    _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_set_m128i(C1(a, b, i, 1), C1(a, b, i, 0))), \
                       _mm256_set_m128i(C1(a, b, i, 3), C1(a, b, i, 2)), 1)
#else
#define CL(a, b, i) _mm512_clmulepi64_epi128(a, b, i)
#endif
#define X3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define I static inline __attribute__((always_inline))
I W ad(W x, W y) { return (W){x.a ^ y.a, x.b ^ y.b, x.c ^ y.c}; }
I W ad3(W x, W y, W z) { return (W){X3(x.a, y.a, z.a), X3(x.b, y.b, z.b), X3(x.c, y.c, z.c)}; }
I V rk(V e, V o) {
    V l = _mm512_unpacklo_epi64(e, o), h = _mm512_unpackhi_epi64(e, o);
    V t = X3(h, _mm512_srli_epi64(h, 63), _mm512_srli_epi64(h, 61)) ^ _mm512_srli_epi64(h, 60);
    return X3(X3(l, t, _mm512_slli_epi64(t, 1)), _mm512_slli_epi64(t, 3), _mm512_slli_epi64(t, 4));
}
#define PR(i, r0, r1, r2)                                                                         \
    {                                                                                             \
        V p0 = CL(x.a, y.a, i), p1 = CL(x.b, y.b, i), p2 = CL(x.c, y.c, i), p3 = CL(xab, yab, i), \
          p4 = CL(xac, yac, i), p5 = CL(xbc, ybc, i), q = p0 ^ p1;                                \
        r0 = X3(q, p2, p5);                                                                       \
        r1 = X3(p0, p3, p5);                                                                      \
        r2 = q ^ p4;                                                                              \
    }
typedef struct {
    V e0, e1, e2, o0, o1, o2;
} U;
I U um(W x, W y) {
    V xab = x.a ^ x.b, xac = x.a ^ x.c, xbc = x.b ^ x.c, yab = y.a ^ y.b, yac = y.a ^ y.c, ybc = y.b ^ y.c;
    U u;
    PR(0, u.e0, u.e1, u.e2) PR(0x11, u.o0, u.o1, u.o2) return u;
}
I W ru(U u) { return (W){rk(u.e0, u.o0), rk(u.e1, u.o1), rk(u.e2, u.o2)}; }
I W mul(W x, W y) { return ru(um(x, y)); }
I void mac(W *c, W x, W y) {
    U u = um(x, y);
    c->a = X3(c->a, u.e0, u.o0);
    c->b = X3(c->b, u.e1, u.o1);
    c->c = X3(c->c, u.e2, u.o2);
} // lanes merged
I void macl(U *c, W x, W y) {
    U u = um(x, y);
    c->e0 ^= u.e0;
    c->e1 ^= u.e1;
    c->e2 ^= u.e2;
    c->o0 ^= u.o0;
    c->o1 ^= u.o1;
    c->o2 ^= u.o2;
} // lanes kept
I W bc(F x) { return (W){_mm512_set1_epi64(x.a), _mm512_set1_epi64(x.b), _mm512_set1_epi64(x.c)}; }
I F hs(W x) {
    F r = {0, 0, 0};
    for (int i = 0; i < 8; i++) r.a ^= x.a[i], r.b ^= x.b[i], r.c ^= x.c[i];
    return r;
}
I W rm(W c) {
    V z = _mm512_setzero_si512();
    return (W){rk(c.a, z), rk(c.b, z), rk(c.c, z)};
}
I F get(const W *p, long i) {
    const u64 *q = (const u64 *)(p + (i >> 3));
    return (F){q[i & 7], q[8 + (i & 7)], q[16 + (i & 7)]};
}
I void put(W *p, long i, F x) {
    u64 *q = (u64 *)(p + (i >> 3));
    q[i & 7] = x.a;
    q[8 + (i & 7)] = x.b;
    q[16 + (i & 7)] = x.c;
}
I F fa(F x, F y) { return (F){x.a ^ y.a, x.b ^ y.b, x.c ^ y.c}; }
I __m128i c1(u64 a, u64 b) { return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0); }
I u64 r1(__m128i x) {
    u64 l = x[0], h = x[1], t = h ^ h >> 63 ^ h >> 61 ^ h >> 60;
    return l ^ t ^ t << 1 ^ t << 3 ^ t << 4;
}
static long nGF, nP, nCall, nByte, nRound;
I F fm(F x, F y) {
    nGF++;
    __m128i p0 = c1(x.a, y.a), p1 = c1(x.b, y.b), p2 = c1(x.c, y.c), p3 = c1(x.a ^ x.b, y.a ^ y.b),
            p4 = c1(x.a ^ x.c, y.a ^ y.c), p5 = c1(x.b ^ x.c, y.b ^ y.c);
    return (F){r1(p0 ^ p1 ^ p2 ^ p5), r1(p0 ^ p3 ^ p5), r1(p0 ^ p1 ^ p4)};
}
static const F ONE = {1, 0, 0}, ZERO = {0, 0, 0};
I int fe(F x, F y) { return x.a == y.a && x.b == y.b && x.c == y.c; }
static F fi(F x) {
    F r = x;
    for (int i = 0; i < 190; i++) r = fm(fm(r, r), x);
    return fm(r, r);
}
static void binv(F *x, int n, F *o) {
    F p = ONE;
    for (int i = 0; i < n; i++) {
        o[i] = p;
        p = fm(p, x[i]);
    }
    p = fi(p);
    for (int i = n - 1; i >= 0; i--) {
        o[i] = fm(o[i], p);
        p = fm(p, x[i]);
    }
}
static void eqs(const F *r, int n, F *o) {
    o[0] = ONE;
    for (int b = 0; b < n; b++) {
        long h = 1L << b;
        for (long i = 0; i < h; i++) {
            o[i + h] = fm(o[i], r[b]);
            o[i] = fa(o[i], o[i + h]);
        }
    }
}
static void eqv(const F *r, int n, W *o) {
    F t[8];
    eqs(r, 3, t);
    for (int i = 0; i < 8; i++) put(o, i, t[i]);
    for (int b = 3; b < n; b++) {
        long h = 1L << (b - 3);
        W x = bc(r[b]);
        for (long i = 0; i < h; i++) {
            o[i + h] = mul(o[i], x);
            o[i] = ad(o[i], o[i + h]);
        }
    }
}
// transcript: state=h(state,64 B block), keyed BLAKE3 compression
typedef struct {
    u32 k[8];
    u8 buf[64];
    int n;
    u8 *pf;
    long pos;
    int rd;
} T;
#define RO(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define G_(a, b, c, d, x, y)    \
    v[a] += v[b] + x;           \
    v[d] = RO(v[d] ^ v[a], 16); \
    v[c] += v[d];               \
    v[b] = RO(v[b] ^ v[c], 12); \
    v[a] += v[b] + y;           \
    v[d] = RO(v[d] ^ v[a], 8);  \
    v[c] += v[d];               \
    v[b] = RO(v[b] ^ v[c], 7);
static void cmp(T *t) {
    static const u8 pm[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    u32 m[16], v[16], u[16];
    memset(t->buf + t->n, 0, 64 - t->n);
    memcpy(m, t->buf, 64);
    memcpy(v, t->k, 32);
    v[8] = 0x6A09E667;
    v[9] = 0xBB67AE85;
    v[10] = 0x3C6EF372;
    v[11] = 0xA54FF53A;
    v[12] = nCall;
    v[13] = 0;
    v[14] = 64;
    v[15] = 27;
    for (int r = 0; r < 7; r++) {
        G_(0, 4, 8, 12, m[0], m[1])
        G_(1, 5, 9, 13, m[2], m[3])
        G_(2, 6, 10, 14, m[4], m[5])
        G_(3, 7, 11, 15, m[6], m[7])
        G_(0, 5, 10, 15, m[8], m[9])
        G_(1, 6, 11, 12, m[10], m[11])
        G_(2, 7, 8, 13, m[12], m[13]) G_(3, 4, 9, 14, m[14], m[15]) for (int i = 0; i < 16; i++) u[i] = m[pm[i]];
        memcpy(m, u, 64);
    }
    for (int i = 0; i < 8; i++) t->k[i] = v[i] ^ v[i + 8];
    t->n = 0;
    nCall++;
}
static void msg(T *t, void *p, long n) {
    if (t->rd)
        memcpy(p, t->pf + t->pos, n);
    else
        memcpy(t->pf + t->pos, p, n);
    t->pos += n;
    nByte += n;
    u8 *q = p;
    while (n) {
        if (t->n == 64) cmp(t);
        long m = 64 - t->n;
        if (m > n) m = n;
        memcpy(t->buf + t->n, q, m);
        t->n += m;
        q += m;
        n -= m;
    }
}
static F coin(T *t) {
    cmp(t);
    nRound++;
    F r;
    memcpy(&r, t->k, 24);
    return r;
}
// F_P
#define PC 17
typedef F Z;
I Z pr(u64 a, u64 b, u64 c, u64 d, u64 e) {
    u64 h0 = c >> 24 | d << 40, h1 = d >> 24 | e << 40, h2 = e >> 24;
    c &= 0xffffff;
    u128 t = (u128)h0 * PC + a;
    a = t;
    t = (t >> 64) + (u128)h1 * PC + b;
    b = t;
    c += (u64)(t >> 64) + h2 * PC;
    for (int i = 0; i < 2; i++) {
        t = (u128)(c >> 24) * PC + a;
        c &= 0xffffff;
        a = t;
        t = (t >> 64) + b;
        b = t;
        c += t >> 64;
    }
    if (c == 0xffffff && b == ~0ULL && a >= -(u64)PC) {
        a += PC;
        b = c = 0;
    }
    return (Z){a, b, c};
}
I Z pm_(Z x, Z y) {
    nP++;
    u128 t = (u128)x.a * y.a;
    u64 a = t, b, c, d;
    u128 p = (u128)x.a * y.b, q = (u128)x.b * y.a;
    t = (t >> 64) + (u64)p + (u64)q;
    b = t;
    t = (t >> 64) + (p >> 64) + (q >> 64);
    p = (u128)x.b * y.b;
    t += (u128)x.a * y.c + (u128)x.c * y.a + (u64)p;
    c = t;
    t = (t >> 64) + (p >> 64) + (u128)x.b * y.c + (u128)x.c * y.b;
    d = t;
    return pr(a, b, c, d, (u64)(t >> 64) + x.c * y.c);
}
I Z pa(Z x, Z y) {
    u128 t = (u128)x.a + y.a;
    u64 a = t;
    t = (t >> 64) + x.b + y.b;
    return pr(a, t, (u64)(t >> 64) + x.c + y.c, 0, 0);
}
I Z pn(Z x) {
    u128 t = (u128)(-(u64)PC) - x.a;
    u64 a = t, bo = (t >> 64) & 1;
    return pr(a, ~x.b - bo, 0xffffff - x.c - (bo && x.b == ~0ULL), 0, 0);
}
I Z ps(Z x, Z y) { return pa(x, pn(y)); }
I Z pi_(__int128 x) {
    return x < 0 ? pn((Z){(u64)(u128)-x, (u64)((u128)-x >> 64), 0}) : (Z){(u64)x, (u64)((u128)x >> 64), 0};
}
static Z pcoin(T *t) {
    F r = coin(t);
    return pr(r.a, r.b, r.c & 0xffffff, 0, 0);
}
static void pmsg(T *t, Z *x) {
    if (t->rd) *x = ZERO;
    msg(t, x, 19);
}
static void peq(const Z *r, int n, Z *o) {
    o[0] = ONE;
    for (int b = 0; b < n; b++) {
        long h = 1L << b;
        for (long i = 0; i < h; i++) {
            o[i + h] = pm_(o[i], r[b]);
            o[i] = ps(o[i], o[i + h]);
        }
    }
}
