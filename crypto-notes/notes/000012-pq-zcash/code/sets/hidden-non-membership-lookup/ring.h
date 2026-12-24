// Ring arithmetic modulo q: transforms, products, and sampling from a seed.
#include "sets.h"
#define IN static inline __attribute__((always_inline))
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64
#define MIN _mm512_min_epu64
#define B _mm512_set1_epi64
#define Z _mm512_setzero_si512()
static u64 pw(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = mm(a, a))
        if (e & 1) r = mm(r, a);
    return r;
}
static u64 sh(u64 w) { return ((u128)w << 52) / Q; }
IN V rq(V a) { return MIN(a, a - B(Q)); }
IN V mul(V a, V w, V ws) {
    return rq((LO(Z, a, w) - LO(Z, HI(Z, a, ws), B(Q))) & B((1ULL << 52) - 1));
} // a < 2^52, result < q
IN V fold(V a) { return LO(a & B((1ULL << 51) - 1), _mm512_srli_epi64(a, 51), B(QC)); }
static int d;
static u64 zt[2][1024], zs[2][1024], ni;
static V tw[2][256];
static void mk(void) {
    int lg = __builtin_ctz(d);
    u64 g[2];
    for (u64 x = 2;; x++) {
        g[0] = pw(x, (Q - 1) / (2 * d));
        if (pw(g[0], d) == Q - 1) break;
    }
    g[1] = pw(g[0], Q - 2);
    ni = pw(d, Q - 2);
    for (int t = 0; t < 2; t++) {
        for (int k = 0; k < d; k++) {
            int r = 0;
            for (int b = 0; b < lg; b++)
                if (k >> b & 1) r |= 1 << (lg - 1 - b);
            zt[t][k] = pw(g[t], r);
            zs[t][k] = sh(zt[t][k]);
        }
        for (int b = 0; b < d / 64; b++)
            for (int m = 1; m < 8; m *= 2)
                for (int j = 0; j < m; j++)
                    for (int l = 0; l < 8; l++) {
                        int k = (d / 8 + b * 8 + l) * m + j, o = (b * 8 + m + j) * 2;
                        tw[t][o][l] = zt[t][k];
                        tw[t][o + 1][l] = zs[t][k];
                    }
    }
}
IN void tr(V *x) {
#pragma GCC unroll 4
    for (int s = 1; s < 8; s *= 2) {
        V lo, hi;
#pragma GCC unroll 8
        for (int l = 0; l < 8; l++) {
            lo[l] = (l & s) ? 8 + l - s : l;
            hi[l] = (l & s) ? 8 + l : l + s;
        }
#pragma GCC unroll 8
        for (int i = 0; i < 8; i++)
            if (!(i & s)) {
                V a = x[i], b = x[i + s];
                x[i] = __builtin_shuffle(a, b, lo);
                x[i + s] = __builtin_shuffle(a, b, hi);
            }
    }
}
#define CT(a, b, w, ws)             \
    {                               \
        V u = a, t = mul(b, w, ws); \
        a = rq(u + t);              \
        b = rq(u - t + B(Q));       \
    }
#define GS(a, b, w, ws)                \
    {                                  \
        V u = a + b, t = a - b + B(Q); \
        a = rq(u);                     \
        b = mul(t, w, ws);             \
    }
static void ntt(u64 *A) {
    V *a = (V *)A;
    int nv = d / 8;
    for (int m = 1, l = nv / 2; l; m *= 2, l /= 2)
        for (int i = 0; i < m; i++) {
            V w = B(zt[0][m + i]), ws = B(zs[0][m + i]), *b = a + 2 * i * l;
            for (int j = 0; j < l; j++) CT(b[j], b[j + l], w, ws);
        }
    for (int b = 0; b < nv / 8; b++) {
        V x[8], *t0 = tw[0] + b * 16;
        for (int i = 0; i < 8; i++) x[i] = a[b * 8 + i];
        tr(x);
#pragma GCC unroll 4
        for (int m = 1; m < 8; m *= 2) {
            int l = 4 / m;
#pragma GCC unroll 8
            for (int i = 0; i < 8; i++)
                if (!(i & l)) CT(x[i], x[i + l], t0[2 * (m + i / (2 * l))], t0[2 * (m + i / (2 * l)) + 1]);
        }
        for (int i = 0; i < 8; i++) a[b * 8 + i] = x[i];
    }
}
// Inverse transform without the factor 1/d.
static void intt(u64 *A) {
    V *a = (V *)A;
    int nv = d / 8;
    for (int b = 0; b < nv / 8; b++) {
        V x[8], *t0 = tw[1] + b * 16;
        for (int i = 0; i < 8; i++) x[i] = a[b * 8 + i];
#pragma GCC unroll 4
        for (int m = 4; m; m /= 2) {
            int l = 4 / m;
#pragma GCC unroll 8
            for (int i = 0; i < 8; i++)
                if (!(i & l)) GS(x[i], x[i + l], t0[2 * (m + i / (2 * l))], t0[2 * (m + i / (2 * l)) + 1]);
        }
        tr(x);
        for (int i = 0; i < 8; i++) a[b * 8 + i] = x[i];
    }
    for (int m = nv / 2, l = 1; m; m /= 2, l *= 2)
        for (int i = 0; i < m; i++) {
            V w = B(zt[1][m + i]), ws = B(zs[1][m + i]), *b = a + 2 * i * l;
            for (int j = 0; j < l; j++) GS(b[j], b[j + l], w, ws);
        }
}
// Randomness: 14 AES rounds in counter mode, n a multiple of 128 words.
static __m128i key[15];
static void xof(u64 *o, size_t n, u64 id, size_t at) {
    V k[15];
    for (int r = 0; r < 15; r++) k[r] = _mm512_broadcast_i32x4(key[r]);
    for (size_t i = 0; i < n / 8; i += 8) {
        V x[8];
        for (int j = 0; j < 8; j++) {
            u64 c = at / 2 + 4 * (i + j);
            x[j] = _mm512_set_epi64(id, c + 3, id, c + 2, id, c + 1, id, c) ^ k[14];
        }
        for (int r = 0; r < 14; r++)
            for (int j = 0; j < 8; j++) x[j] = _mm512_aesenc_epi128(x[j], k[r]);
        for (int j = 0; j < 8; j++) ((V *)o)[i + j] = x[j];
    }
}
static void unif(u64 *o, size_t n, u64 id, size_t at) {
    xof(o, n, id, at);
    for (size_t i = 0; i < n; i += 8) {
        V x = _mm512_srli_epi64(*(V *)(o + i), 13);
        *(V *)(o + i) = x;
        if (_mm512_cmpge_epu64_mask(x, B(Q)))
            for (int j = 0; j < 8; j++)
                for (u64 t = 1; o[i + j] >= Q; t++) {
                    _Alignas(64) u64 y[128];
                    xof(y, 128, id + (t << 48), (at + i + j) * 128);
                    o[i + j] = y[0] >> 13;
                }
    }
}
// Discrete Gaussian by a scan of a 63-bit table of the distribution of |x|; one more bit gives the sign.
static u64 cdt[128];
static int nc;
static void table(double sx) {
    long double p[200], t = 0, a = 0;
    for (int i = 0; i < 200; i++) t += p[i] = (i ? 2 : 1) * expl(-i * i / (2.L * sx * sx));
    nc = 0;
    for (int i = 199; i > 0; i--) {
        a += p[i] / t;
        u64 v = roundl(ldexpl(a, 63));
        if (v) {
            cdt[i - 1] = v;
            if (!nc) nc = i;
        }
    }
}
static void gauss(u64 *o, size_t n, u64 id) {
    xof(o, n, id, 0);
    for (size_t i = 0; i < n; i += 32) {
        V x[4], u[4], a[4];
        for (int j = 0; j < 4; j++) {
            x[j] = ((V *)(o + i))[j];
            u[j] = _mm512_srli_epi64(x[j], 1);
            a[j] = Z;
        }
        for (int t = 0; t < nc; t++) {
            V c = B(cdt[t]);
            for (int j = 0; j < 4; j++) a[j] += _mm512_srli_epi64(u[j] - c, 63);
        }
        for (int j = 0; j < 4; j++) {
            V m = -(x[j] & B(1));
            ((V *)(o + i))[j] = (a[j] ^ m) - m;
        }
    }
}
