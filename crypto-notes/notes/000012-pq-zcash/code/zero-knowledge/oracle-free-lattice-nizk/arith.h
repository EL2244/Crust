// double-FMA NTT / RNS helpers
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <vector>
typedef __int128 i128;
typedef unsigned __int128 u128;
typedef int64_t i64;
typedef uint64_t u64;
typedef __m512d V;
typedef __m512i VI;
#define D 8192
static inline double now() {
    timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static u64 mm(u64 a, u64 b, u64 p) { return (u128)a * b % p; }
static u64 pw(u64 a, u64 e, u64 p) {
    u64 r = 1;
    a %= p;
    for (; e; e >>= 1, a = mm(a, a, p))
        if (e & 1) r = mm(r, a, p);
    return r;
}
static bool isp(u64 n) {
    u64 d = n - 1;
    int s = 0;
    while (!(d & 1)) d >>= 1, s++;
    for (u64 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        u64 x = pw(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int i;
        for (i = 1; i < s; i++) {
            x = mm(x, x, n);
            if (x == n - 1) break;
        }
        if (i >= s) return 0;
    }
    return 1;
}
static inline double cenp(i128 x, u64 p) {
    i128 r = x % (i128)p;
    if (r < 0) r += p;
    if (r > (i128)(p / 2)) r -= p;
    return (double)(i64)r;
}
#define S1 _mm512_set1_pd
#define LD _mm512_load_pd
#define ST _mm512_store_pd
#define MG S1(6755399441055744.0)
static inline V rnd(V x) { return _mm512_roundscale_pd(x, 8); }
static inline V mulm(V a, V b, V p, V pi) {
    V h = a * b;
    V k = _mm512_fmadd_pd(h, pi, MG) - MG;
    return _mm512_fnmadd_pd(k, p, h) + _mm512_fmsub_pd(a, b, h);
}
static inline V red(V a, V p, V pi) {
    V k = _mm512_fmadd_pd(a, pi, MG) - MG;
    return _mm512_fnmadd_pd(k, p, a);
}
static void *al(size_t n) {
    void *r = aligned_alloc(64, (n + 63) / 64 * 64);
    memset(r, 0, n);
    return r;
}
static inline void tr8(V *r) {
    V t[8], u[8];
    for (int i = 0; i < 8; i += 2) {
        t[i] = _mm512_unpacklo_pd(r[i], r[i + 1]);
        t[i + 1] = _mm512_unpackhi_pd(r[i], r[i + 1]);
    }
    for (int i = 0; i < 8; i += 4)
        for (int j = 0; j < 2; j++) {
            u[i + j] = _mm512_shuffle_f64x2(t[i + j], t[i + j + 2], 0x88);
            u[i + j + 2] = _mm512_shuffle_f64x2(t[i + j], t[i + j + 2], 0xdd);
        }
    for (int j = 0; j < 4; j++) {
        r[j] = _mm512_shuffle_f64x2(u[j], u[j + 4], 0x88);
        r[j + 4] = _mm512_shuffle_f64x2(u[j], u[j + 4], 0xdd);
    }
}
struct NT {
    int n, lg;
    u64 P;
    double p, pi, ni;
    double *w, *iw, *wt, *iwt;
    void init(int n_, u64 P_) {
        n = n_;
        P = P_;
        p = P;
        pi = 1 / p;
        lg = __builtin_ctz(n);
        u64 g = 2, ps;
        for (;; g++) {
            ps = pw(g, (P - 1) / (2 * n), P);
            if (pw(ps, n, P) == P - 1) break;
        }
        w = (double *)al(8 * n);
        iw = (double *)al(8 * n);
        wt = (double *)al(8 * n);
        iwt = (double *)al(8 * n);
        u64 ips = pw(ps, P - 2, P);
        for (int i = 0; i < n; i++) {
            int b = 0;
            for (int k = 0; k < lg; k++)
                if (i >> k & 1) b |= 1 << (lg - 1 - k);
            w[i] = cenp(pw(ps, b, P), P);
            iw[i] = cenp(pw(ips, b, P), P);
        }
        for (int c = 0; c < n / 64; c++)
            for (int l = 0; l < 8; l++) {
                int b = c * 8 + l;
                int id[7] = {n / 8 + b,         n / 4 + 2 * b,     n / 4 + 2 * b + 1, n / 2 + 4 * b,
                             n / 2 + 4 * b + 1, n / 2 + 4 * b + 2, n / 2 + 4 * b + 3};
                for (int k = 0; k < 7; k++) {
                    wt[c * 56 + k * 8 + l] = w[id[k]];
                    iwt[c * 56 + k * 8 + l] = iw[id[k]];
                }
            }
        ni = cenp(pw(n, P - 2, P), P);
    }
#define BF(a, b, W)                \
    {                              \
        V t_ = mulm(b, W, vp, vi); \
        b = a - t_;                \
        a = a + t_;                \
    }
#define GS(a, b, W)              \
    {                            \
        V t_ = a - b;            \
        a = a + b;               \
        b = mulm(t_, W, vp, vi); \
    }

    struct W2 {
        V a, b;
    };
#define AI __attribute__((always_inline)) inline
    static AI W2 ld2(const double *p, const double *q) { return {LD(p), LD(q)}; }
    static AI W2 mu2(W2 x, V w0, V w1, V vp, V vi) {
        V h0 = x.a * w0, h1 = x.b * w1, k0 = _mm512_fmadd_pd(h0, vi, MG), k1 = _mm512_fmadd_pd(h1, vi, MG),
          l0 = _mm512_fmsub_pd(x.a, w0, h0), l1 = _mm512_fmsub_pd(x.b, w1, h1);
        k0 -= MG;
        k1 -= MG;
        h0 = _mm512_fnmadd_pd(k0, vp, h0);
        h1 = _mm512_fnmadd_pd(k1, vp, h1);
        return {h0 + l0, h1 + l1};
    }
#define BF2(x, y, w0, w1)               \
    {                                   \
        W2 t_ = mu2(y, w0, w1, vp, vi); \
        y = {x.a - t_.a, x.b - t_.b};   \
        x = {x.a + t_.a, x.b + t_.b};   \
    }
#define GS2(x, y, w0, w1)               \
    {                                   \
        W2 t_ = {x.a - y.a, x.b - y.b}; \
        x = {x.a + y.a, x.b + y.b};     \
        y = mu2(t_, w0, w1, vp, vi);    \
    }
#define RD2(x) x = {red(x.a, vp, vi), red(x.b, vp, vi)};
#define ST2(p, q, x) \
    ST(p, x.a);      \
    ST(q, x.b);
    template <int inv_> AI void r4(double *x, int h, int m, int i0, int i1) const {
        V vp = S1(p), vi = S1(pi);
        const double *w_ = inv_ ? iw : w;
        int st = h == 8 && m > 1 ? 2 : 1;
        for (int i = i0; i < i1; i += st) {
            int i2 = i + st - 1;
            V A = S1(w_[m + i]), A0 = S1(w_[2 * m + 2 * i]), A1 = S1(w_[2 * m + 2 * i + 1]), B = S1(w_[m + i2]),
              B0 = S1(w_[2 * m + 2 * i2]), B1 = S1(w_[2 * m + 2 * i2 + 1]);
            double *y = x + 4 * h * i, *z = h == 8 ? x + 4 * h * i2 : y + 8;
            for (int j = 0; j < h; j += 16) {
                W2 a = ld2(y + j, z + j), b = ld2(y + j + h, z + j + h), c = ld2(y + j + 2 * h, z + j + 2 * h),
                   e = ld2(y + j + 3 * h, z + j + 3 * h);
                if (!inv_) {
                    RD2(a) BF2(a, c, A, B) BF2(b, e, A, B) BF2(a, b, A0, B0) BF2(c, e, A1, B1)
                } else {
                    GS2(a, b, A0, B0) GS2(c, e, A1, B1) GS2(a, c, A, B) GS2(b, e, A, B) RD2(a) RD2(b)
                }
                ST2(y + j, z + j, a)
                ST2(y + j + h, z + j + h, b) ST2(y + j + 2 * h, z + j + 2 * h, c) ST2(y + j + 3 * h, z + j + 3 * h, e)
            }
        }
    }
    // input |x|<=1.7p; F(i,v) receives |v|<=2.6p
    template <class F> AI void fwdf(double *x, F f) const {
        V vp = S1(p), vi = S1(pi);
        int len = n / 2, m = 1, nb = 1;
        if ((lg - 3) & 1) {
            V W = S1(w[1]);
            for (int j = 0; j < len; j += 8) {
                V a = red(LD(x + j), vp, vi), b = LD(x + j + len);
                BF(a, b, W);
                ST(x + j, a);
                ST(x + j + len, b);
            }
            len /= 2;
            m = 2;
        }
        if (n == D) {
            r4<0>(x, len / 2, 1, 0, 1);
            len /= 4;
            m = 4;
            nb = 4;
        }
        for (int q = 0; q < nb; q++) {
            for (int l = len, u = m; l >= 16; l /= 4, u *= 4) r4<0>(x, l / 2, u, u / nb * q, u / nb * (q + 1));
            for (int c = n / 64 / nb * q; c < n / 64 / nb * (q + 1); c++) {
                V r[8];
                double *y = x + 64 * c, *t = wt + 56 * c;
                for (int k = 0; k < 8; k++) r[k] = LD(y + 8 * k);
                tr8(r);
                for (int k = 0; k < 4; k++) {
                    r[k] = red(r[k], vp, vi);
                    BF(r[k], r[k + 4], LD(t));
                }
                for (int k = 0; k < 2; k++) {
                    BF(r[k], r[k + 2], LD(t + 8));
                    BF(r[k + 4], r[k + 6], LD(t + 16));
                }
                for (int k = 0; k < 4; k++) {
                    BF(r[2 * k], r[2 * k + 1], LD(t + 24 + 8 * k));
                }
                for (int k = 0; k < 8; k++) f(64 * c + 8 * k, r[k]);
            }
        }
    }
    void fwd(double *x) const {
        V vp = S1(p), vi = S1(pi);
        fwdf(x, [&](int i, V v) { ST(x + i, red(v, vp, vi)); });
    }
    // F(i) supplies |v|<=.7p; output |x|<=.7p, NOT scaled by 1/n
    template <class F> AI void invf(double *x, F f) const {
        V vp = S1(p), vi = S1(pi);
        int nb = n == D ? 4 : 1;
        for (int q = 0; q < nb; q++) {
            for (int c = n / 64 / nb * q; c < n / 64 / nb * (q + 1); c++) {
                V r[8];
                double *y = x + 64 * c, *t = iwt + 56 * c;
                for (int k = 0; k < 8; k++) r[k] = f(64 * c + 8 * k);
                for (int k = 0; k < 4; k++) {
                    GS(r[2 * k], r[2 * k + 1], LD(t + 24 + 8 * k));
                }
                for (int k = 0; k < 2; k++) {
                    GS(r[k], r[k + 2], LD(t + 8));
                    GS(r[k + 4], r[k + 6], LD(t + 16));
                }
                r[0] = red(r[0], vp, vi);
                r[4] = red(r[4], vp, vi);
                for (int k = 0; k < 4; k++) {
                    GS(r[k], r[k + 4], LD(t));
                    r[k] = red(r[k], vp, vi);
                }
                tr8(r);
                for (int k = 0; k < 8; k++) ST(y + 8 * k, r[k]);
            }
            for (int h = 8, m = n / 32; 4 * h <= n / nb; h *= 4, m /= 4) r4<1>(x, h, m, m / nb * q, m / nb * (q + 1));
        }
        if (nb > 1) r4<1>(x, n / 4, 1, 0, 1);
        if ((lg - 3) & 1) {
            int len = n / 2;
            V W = S1(iw[1]);
            for (int j = 0; j < len; j += 8) {
                V a = LD(x + j), b = LD(x + j + len);
                GS(a, b, W);
                ST(x + j, red(a, vp, vi));
                ST(x + j + len, b);
            }
        }
    }
    void inv(double *x) const {
        invf(x, [&](int i) { return LD(x + i); });
    }
};
static u64 PR[3];
static NT N[3];
static double i01, i02, i12, p1m0, p1m2;
static void zq_init() {
    PR[0] = 782500436525057;
    PR[1] = 782500443652097;
    PR[2] = 782500449189889;
    for (int k = 0; k < 3; k++)
        if (!isp(PR[k]) || PR[k] % (2 * D) != 1) abort();
    for (int k = 0; k < 3; k++) N[k].init(D, PR[k]);
    i01 = cenp(pw(PR[0], PR[1] - 2, PR[1]), PR[1]);
    i02 = cenp(pw(PR[0], PR[2] - 2, PR[2]), PR[2]);
    i12 = cenp(pw(PR[1], PR[2] - 2, PR[2]), PR[2]);
    p1m0 = cenp(PR[1], PR[0]);
    p1m2 = cenp(PR[1], PR[2]);
}
#define VP(k) S1(N[k].p), S1(N[k].pi)
// balanced Garner digits: A = x0+p0(x1+p1 x2)
static inline void garner(V a0, V a1, V a2, V &x0, V &x1, V &x2) {
    x0 = red(a0, VP(0));
    x1 = red(mulm(a1 - x0, S1(i01), VP(1)), VP(1));
    x2 = red(mulm(mulm(a2 - x0, S1(i02), VP(2)) - x1, S1(i12), VP(2)), VP(2));
}
static inline VI ci(V x) { return _mm512_cvtpd_epi64(x); }
static inline V cd(VI x) { return _mm512_cvtepi64_pd(x); }
static inline VI cmod(VI x, int k) { return _mm512_srai_epi64(_mm512_slli_epi64(x, 64 - k), 64 - k); }
static inline VI Ylo(V x1, V x2) {
    return _mm512_add_epi64(ci(x1), _mm512_mullo_epi64(ci(x2), _mm512_set1_epi64(PR[1])));
}
static inline VI Alo(V x0, V x1, V x2) {
    return _mm512_add_epi64(ci(x0), _mm512_mullo_epi64(Ylo(x1, x2), _mm512_set1_epi64(PR[0])));
}
// Test generator: ten AES rounds in counter mode, with round keys drawn from a 64-bit seed by SplitMix64.
// It costs what AES-128 costs and makes runs repeatable. It is not for real use.
extern "C" {
V _ZGVeN8v_log(V);
V _ZGVeN8v_sin(V);
V _ZGVeN8v_cos(V);
}
struct RG {
    __m128i k[11];
    u64 c = 0, id;
    RG(u64 s, u64 id_ = 0) {
        id = id_;
        for (int i = 0; i < 11; i++) {
            u64 a[2];
            for (int j = 0; j < 2; j++) {
                s += 0x9e3779b97f4a7c15;
                u64 z = s;
                z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
                z = (z ^ z >> 27) * 0x94d049bb133111eb;
                a[j] = z ^ z >> 31;
            }
            k[i] = _mm_set_epi64x(a[0], a[1]);
        }
    }
    inline void two(VI &a, VI &b) {
        __m128i x[8];
        for (int i = 0; i < 8; i++) x[i] = _mm_xor_si128(_mm_set_epi64x(id, c++), k[0]);
        for (int r = 1; r < 10; r++)
            for (int i = 0; i < 8; i++) x[i] = _mm_aesenc_si128(x[i], k[r]);
        alignas(64) __m128i o[8];
        for (int i = 0; i < 8; i++) o[i] = _mm_aesenclast_si128(x[i], k[10]);
        a = _mm512_load_si512(o);
        b = _mm512_load_si512(o + 4);
    }
    u64 u() {
        VI a, b;
        two(a, b);
        return a[0];
    }
    // a 64-bit word mod p: relative bias about 2^-14 for the 49.5-bit primes, where the theorems take exactly uniform
    // values
    void uni(double *x, int n, double p) {
        V vp = S1(p), vi = S1(1 / p), t = S1(4294967296.0);
        VI m = _mm512_set1_epi64(0xffffffff);
        for (int i = 0; i < n; i += 16) {
            VI a, b;
            two(a, b);
            ST(x + i, red(mulm(cd(_mm512_srli_epi64(a, 32)), t, vp, vi) + cd(a & m), vp, vi));
            ST(x + i + 8, red(mulm(cd(_mm512_srli_epi64(b, 32)), t, vp, vi) + cd(b & m), vp, vi));
        }
    }
    // rounded Box-Muller (not an exact discrete Gaussian sampler); real-valued if r=0
    void gau(double *x, int n, double s, int r = 1) {
        for (int i = 0; i < n; i += 16) {
            VI a, b;
            two(a, b);
            V u = (_mm512_cvtepu64_pd(a) + S1(1)) * S1(0x1p-64), t = cd(b) * S1(0x1p-63 * M_PI);
            V R = _mm512_sqrt_pd(S1(-2) * _ZGVeN8v_log(u)) * S1(s);
            V c_ = R * _ZGVeN8v_cos(t), s_ = R * _ZGVeN8v_sin(t);
            ST(x + i, r ? rnd(c_) : c_);
            ST(x + i + 8, r ? rnd(s_) : s_);
        }
    }
};
