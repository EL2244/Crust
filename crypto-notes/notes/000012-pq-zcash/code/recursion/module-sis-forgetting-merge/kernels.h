// The kernels of portable.h in AVX-512 (IFMA, VNNI, VBMI). Products in R go through complex
// transforms in floating point and are rounded to integers. Products modulo q use 52-bit
// multiplications. The functions keep static buffers and are not reentrant.
#include <immintrin.h>
#include <map>
#include <algorithm>
typedef __m512d V;
typedef __m512i I;
#define KERNEL_INLINE static inline __attribute__((always_inline))
#define UN _Pragma("GCC unroll 32")
#define S1 _mm512_set1_pd
#define FMA _mm512_fmadd_pd
#define FNM _mm512_fnmadd_pd
#define FMS _mm512_fmsub_pd
#include <sys/mman.h>

// Zeroed memory on large pages, never freed.
static void *alc_(size_t n) {
    static char *p = 0;
    static size_t left = 0;
    n = (n + 191) / 64 * 64;
    if (n > left) {
        left = (std::max<size_t>(n, 8 << 20) + (2 << 20) - 1) >> 21 << 21;
        p = (char *)aligned_alloc(2 << 20, left);
        madvise(p, left, MADV_HUGEPAGE);
        memset(p, 0, left);
    }
    void *r = p;
    p += n;
    left -= n;
    return r;
}
template <class T> static T *alc(size_t n) { return (T *)alc_(n * sizeof(T)); }
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64
#define AD _mm512_add_epi64
#define SB _mm512_sub_epi64
#define B1 _mm512_set1_epi64
#define AN _mm512_and_si512
#define ZI _mm512_setzero_si512()

// a += products of pairs of 16-bit cells, into 32-bit lanes. dpb_ broadcasts its second factor.
KERNEL_INLINE I dp_(I a, I x, I y) {
    asm("vpdpwssd %2,%1,%0" : "+v"(a) : "v"(x), "v"(y));
    return a;
}
KERNEL_INLINE I dpb_(I a, I x, const int &p) {
    asm("vpdpwssd %2%{1to16%},%1,%0" : "+v"(a) : "v"(x), "m"(p));
    return a;
}
#define DP(a, x, y) a = dp_(a, x, y)
#define DPB(a, x, p) a = dpb_(a, x, p)

// ---- Arithmetic modulo q on eight lanes
//
// A constant w with floor(w 2^52 / q), and the product a w in [0, 2q).
struct Tw {
    u64 w, s;
};
static Tw tw(u64 w) { return {w, (u64)(((U)w << 52) / q)}; }
KERNEL_INLINE I sm(I a, const Tw &t) {
    return AN(LO(LO(ZI, a, B1(t.w)), HI(ZI, a, B1(t.s)), B1((1ULL << 52) - q)), B1((1ULL << 52) - 1));
}

// Folds the bits above 2^48, using 2^48 = 3663.
KERNEL_INLINE I fo(I x) { return LO(AN(x, B1((1ULL << 48) - 1)), _mm512_srli_epi64(x, 48), B1(3663)); }

// From [0, 2q) to [0, q).
KERNEL_INLINE I csq(I x) { return _mm512_min_epu64(x, SB(x, B1(q))); }

// lo + 2^52 hi for lo < 2^63 and hi < 2^52, below q + 2^29. rdq gives the residue.
KERNEL_INLINE I rd0(I lo, I hi) {
    I c = B1(58608);
    return fo(LO(LO(lo, hi, c), HI(ZI, hi, c), c));
}
KERNEL_INLINE I rdq(I lo, I hi) { return csq(rd0(lo, hi)); }

// From (-q, q) to [0, q).
KERNEL_INLINE I posq(I x) { return _mm512_min_epu64(x, AD(x, B1(q))); }

// The residue of lo + 2^sh hi, for signed lanes with |lo| < 2^51.
KERNEL_INLINE I sfin(I lo, I hi, int sh) {
    I v = AD(AD(lo, B1(16 * q)), _mm512_slli_epi64(AN(hi, B1((1LL << (48 - sh)) - 1)), sh));
    return csq(fo(AD(v, _mm512_mul_epi32(_mm512_srai_epi64(hi, 48 - sh), B1(3663)))));
}

// Transposes 8 by 8 words.
KERNEL_INLINE void t88(I *x) {
    I a[8], b[8];
    UN for (int t = 0; t < 4; t++) {
        a[2 * t] = _mm512_unpacklo_epi64(x[2 * t], x[2 * t + 1]);
        a[2 * t + 1] = _mm512_unpackhi_epi64(x[2 * t], x[2 * t + 1]);
    }
    UN for (int h = 0; h < 2; h++) UN for (int e = 0; e < 2; e++) {
        b[4 * h + e] = _mm512_shuffle_i64x2(a[4 * h + e], a[4 * h + e + 2], 0x88);
        b[4 * h + e + 2] = _mm512_shuffle_i64x2(a[4 * h + e], a[4 * h + e + 2], 0xdd);
    }
    UN for (int e = 0; e < 4; e++) {
        x[e] = _mm512_shuffle_i64x2(b[e], b[e + 4], 0x88);
        x[e + 4] = _mm512_shuffle_i64x2(b[e], b[e + 4], 0xdd);
    }
}

// ---- Products in R, in double precision
//
// Three trees of roots: T = 0 for X^64 = i, which gives X^128 + 1, and T = 1, 2 for X^64 = zeta and
// -zeta with zeta = exp(i pi / 4), which give X^128 - i for products that are not reduced.
static double TR[3][64], TI[3][64];
static bool fin_ = 0;
alignas(64) static i16 ZROW[D];
static void finit() {
    if (fin_) return;
    fin_ = 1;
    long double p0[3] = {M_PIl / 2, M_PIl / 4, M_PIl * 5 / 4};
    for (int t = 0; t < 3; t++) {
        long double ph[128];
        ph[1] = p0[t];
        for (int n = 1; n < 64; n++) {
            TR[t][n] = cosl(ph[n] / 2);
            TI[t][n] = sinl(ph[n] / 2);
            ph[2 * n] = ph[n] / 2;
            ph[2 * n + 1] = ph[n] / 2 + M_PIl;
        }
    }
}

// Butterflies, forward and inverse, and three levels of them.
KERNEL_INLINE void bf(V &ar, V &ai, V &br, V &bi, V sr, V si) {
    V xr = FNM(si, bi, FMA(sr, br, ar)), xi = FMA(si, br, FMA(sr, bi, ai)), tw = S1(2.0);
    br = FMS(tw, ar, xr);
    bi = FMS(tw, ai, xi);
    ar = xr;
    ai = xi;
}
KERNEL_INLINE void ib(V &ar, V &ai, V &br, V &bi, V sr, V si) {
    V dr = ar - br, di = ai - bi;
    ar = ar + br;
    ai = ai + bi;
    br = FMA(di, si, dr * sr);
    bi = FNM(dr, si, di * sr);
}
KERNEL_INLINE void r8(V *r, V *m, const double *c, const double *s, int n) {
    UN for (int t = 0; t < 4; t++) bf(r[t], m[t], r[t + 4], m[t + 4], S1(c[n]), S1(s[n]));
    UN for (int t = 0; t < 4; t++) {
        int u = (t & 1) + (t >> 1) * 4, k = 2 * n + (t >> 1);
        bf(r[u], m[u], r[u + 2], m[u + 2], S1(c[k]), S1(s[k]));
    }
    UN for (int t = 0; t < 4; t++)
        bf(r[2 * t], m[2 * t], r[2 * t + 1], m[2 * t + 1], S1(c[4 * n + t]), S1(s[4 * n + t]));
}
KERNEL_INLINE void i8(V *r, V *m, const double *c, const double *s, int n) {
    UN for (int t = 0; t < 4; t++)
        ib(r[2 * t], m[2 * t], r[2 * t + 1], m[2 * t + 1], S1(c[4 * n + t]), S1(s[4 * n + t]));
    UN for (int t = 0; t < 4; t++) {
        int u = (t & 1) + (t >> 1) * 4, k = 2 * n + (t >> 1);
        ib(r[u], m[u], r[u + 2], m[u + 2], S1(c[k]), S1(s[k]));
    }
    UN for (int t = 0; t < 4; t++) ib(r[t], m[t], r[t + 4], m[t + 4], S1(c[n]), S1(s[n]));
}
KERNEL_INLINE V cv(const __m128i *x) { return _mm512_cvtepi64_pd(_mm512_cvtepi16_epi64(_mm_load_si128(x))); }
KERNEL_INLINE V cv(const V *x) { return *x; }

// Eight rows at once: o[f st] and o[f st + 1] are the real and imaginary parts at root f.
template <int T, int PF = 0, class X> static __attribute__((noinline)) void fft(const X *x, V *o, size_t st) {
    V a[128];
    const double *c = TR[T], *s = TI[T];
    for (int j = 0; j < 8; j++) {
        V r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            V lo = cv(x + j + 8 * t), hi = cv(x + 64 + j + 8 * t);
            if (PF) {
                __builtin_prefetch(o + (8 * j + t) * st, 1);
                __builtin_prefetch(o + (8 * j + t) * st + 1, 1);
            }
            if (T == 0) {
                r[t] = lo;
                m[t] = hi;
            } else {
                m[t] = hi * S1(T == 1 ? M_SQRT1_2 : -M_SQRT1_2);
                r[t] = lo + m[t];
            }
        }
        r8(r, m, c, s, 1);
        UN for (int t = 0; t < 8; t++) {
            a[2 * (j + 8 * t)] = r[t];
            a[2 * (j + 8 * t) + 1] = m[t];
        }
    }
    for (int g = 0; g < 8; g++) {
        V r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = a[16 * g + 2 * t];
            m[t] = a[16 * g + 2 * t + 1];
        }
        r8(r, m, c, s, 8 + g);
        UN for (int t = 0; t < 8; t++) {
            o[(8 * g + t) * st] = r[t];
            o[(8 * g + t) * st + 1] = m[t];
        }
    }
}

// The inverse, in place: a[2k] and a[2k + 1] are the parts of coefficient k.
static void ifft(int T, V *a) {
    const double *c = TR[T], *s = TI[T];
    for (int g = 0; g < 8; g++) {
        V r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = a[16 * g + 2 * t];
            m[t] = a[16 * g + 2 * t + 1];
        }
        i8(r, m, c, s, 8 + g);
        UN for (int t = 0; t < 8; t++) {
            a[16 * g + 2 * t] = r[t];
            a[16 * g + 2 * t + 1] = m[t];
        }
    }
    for (int j = 0; j < 8; j++) {
        V r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = a[2 * (j + 8 * t)];
            m[t] = a[2 * (j + 8 * t) + 1];
        }
        i8(r, m, c, s, 1);
        UN for (int t = 0; t < 8; t++) {
            a[2 * (j + 8 * t)] = r[t] * S1(1 / 64.);
            a[2 * (j + 8 * t) + 1] = m[t] * S1(1 / 64.);
        }
    }
}
KERNEL_INLINE V rnd(V x) { return _mm512_roundscale_pd(x, 0); }

// The 256 coefficients of a product from its transforms for T = 1 and 2.
static void inv256(V *a, V *b, V *o) {
    ifft(1, a);
    ifft(2, b);
    V h = S1(.5), c = S1(M_SQRT1_2 * .5);
    for (int k = 0; k < 64; k++) {
        V dr = a[2 * k] - b[2 * k], di = a[2 * k + 1] - b[2 * k + 1];
        o[k] = rnd((a[2 * k] + b[2 * k]) * h);
        o[k + 128] = rnd((a[2 * k + 1] + b[2 * k + 1]) * h);
        o[k + 64] = rnd((dr + di) * c);
        o[k + 192] = rnd((di - dr) * c);
    }
}

// Eight rows of cells to 128 vectors of eight cells.
static __attribute__((noinline)) void tr8(const i16 *const *p, __m128i *x) {
    for (int c = 0; c < 4; c++) {
        I r[8], a[8], b[8];
        UN for (int t = 0; t < 8; t++) r[t] = _mm512_loadu_si512(p[t] + 32 * c);
        UN for (int t = 0; t < 4; t++) {
            a[2 * t] = _mm512_unpacklo_epi16(r[2 * t], r[2 * t + 1]);
            a[2 * t + 1] = _mm512_unpackhi_epi16(r[2 * t], r[2 * t + 1]);
        }
        UN for (int h = 0; h < 2; h++) {
            b[4 * h] = _mm512_unpacklo_epi32(a[4 * h], a[4 * h + 2]);
            b[4 * h + 1] = _mm512_unpackhi_epi32(a[4 * h], a[4 * h + 2]);
            b[4 * h + 2] = _mm512_unpacklo_epi32(a[4 * h + 1], a[4 * h + 3]);
            b[4 * h + 3] = _mm512_unpackhi_epi32(a[4 * h + 1], a[4 * h + 3]);
        }
        UN for (int t = 0; t < 4; t++) {
            I lo = _mm512_unpacklo_epi64(b[t], b[t + 4]), hi = _mm512_unpackhi_epi64(b[t], b[t + 4]);
            I e = _mm512_permutex2var_epi64(lo, _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), hi),
              f = _mm512_permutex2var_epi64(lo, _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15), hi);
            __m256i *o = (__m256i *)(x + 32 * c + 2 * t);
            o[0] = _mm512_castsi512_si256(e);
            o[4] = _mm512_extracti64x4_epi64(e, 1);
            o[8] = _mm512_castsi512_si256(f);
            o[12] = _mm512_extracti64x4_epi64(f, 1);
        }
    }
}
KERNEL_INLINE void rows8(const i16 *w, int i, int i1, __m128i *x) {
    const i16 *p[8];
    for (int t = 0; t < 8; t++) p[t] = i + t < i1 ? w + (size_t)(i + t) * D : ZROW;
    tr8(p, x);
}

// (r, m) += (kr, ki) (wr, wi) over the complex numbers.
KERNEL_INLINE void cmac(V &r, V &m, V kr, V ki, V wr, V wi) {
    r = FNM(ki, wi, FMA(kr, wr, r));
    m = FMA(ki, wr, FMA(kr, wi, m));
}
#define PD 3 // prefetch distance
#define KH _MM_HINT_T0

// The transform of A in two limbs of 24 bits: [81 blocks][64 roots][8 rows, 2 limbs][re, im][16].
static double *Kh;
static void setkey(const u64 *A) {
    finit();
    if (!Kh) Kh = alc<double>((size_t)81 * 64 * 512 + 4096);
    V x[128], o[128];
    for (int r = 0; r < KA; r++)
        for (int b = 0; b < 162; b++)
            for (int L = 0; L < 2; L++) {
                for (int l = 0; l < D; l++)
                    for (int t = 0; t < 8; t++) {
                        i64 a = ce(A[((size_t)r * M + 8 * b + t) * D + l]),
                            lo = ((a + (1 << 23)) & 0xffffff) - (1 << 23);
                        x[l][t] = L ? (a - lo) >> 24 : lo;
                    }
                fft<0>(x, o, 2);
                for (int f = 0; f < 64; f++)
                    for (int c = 0; c < 2; c++)
                        _mm512_store_pd(Kh + ((size_t)(b / 2) * 64 + f) * 512 + ((2 * r + L) * 2 + c) * 16 +
                                            8 * (b & 1),
                                        o[2 * f + c]);
            }
}
struct Hat {
    std::vector<const i16 *> w;
};
static void hats(const std::vector<const i16 *> &w, Hat &h) { h.w = w; }
KERNEL_INLINE u64 cmb(i64 lo, i64 hi) { return fq(lo + ((hi & 0xffffff) << 24) + (hi >> 24) * 3663); }

// RT limbs of A times 16 rows of 8 NV columns, at one root.
template <int RT, int NV> KERNEL_INLINE void tileC(const double *k, const V *h, V *ac, const V *nh) {
    V r[RT][NV], m[RT][NV];
    UN for (int a = 0; a < RT; a++) UN for (int v = 0; v < NV; v++) {
        r[a][v] = ac[(a * NV + v) * 2];
        m[a][v] = ac[(a * NV + v) * 2 + 1];
    }
    for (int i = 0; i < 16; i++) {
        V wr[NV], wi[NV];
        UN for (int v = 0; v < NV; v++) {
            wr[v] = h[(i * NV + v) * 2];
            wi[v] = h[(i * NV + v) * 2 + 1];
        }
        if (i < 4 * RT) _mm_prefetch((char *)(k + PD * 512 + 8 * i), KH);
        _mm_prefetch((char *)(nh + 2 * i), _MM_HINT_T0);
        _mm_prefetch((char *)(nh + 2 * i + 1), _MM_HINT_T0);
        _mm_prefetch((char *)(ac + RT * NV * 2 + i), _MM_HINT_T0);
        if (NV == 3 && i < 8) _mm_prefetch((char *)(ac + RT * NV * 2 + 16 + i), _MM_HINT_T0);
        UN for (int a = 0; a < RT; a++) {
            V kr = S1(k[a * 32 + i]);
            UN for (int v = 0; v < NV; v++) {
                r[a][v] = FMA(kr, wr[v], r[a][v]);
                m[a][v] = FMA(kr, wi[v], m[a][v]);
            }
            V ki = S1(k[a * 32 + 16 + i]);
            UN for (int v = 0; v < NV; v++) {
                r[a][v] = FNM(ki, wi[v], r[a][v]);
                m[a][v] = FMA(ki, wr[v], m[a][v]);
            }
        }
    }
    UN for (int a = 0; a < RT; a++) UN for (int v = 0; v < NV; v++) {
        ac[(a * NV + v) * 2] = r[a][v];
        ac[(a * NV + v) * 2 + 1] = m[a][v];
    }
}

// The same for four columns, with two rows in a vector.
template <int RT, int PK> KERNEL_INLINE void tileP(const double *k, const V *h, V *ac) {
    V r[RT], m[RT];
    UN for (int a = 0; a < RT; a++) {
        r[a] = ac[2 * a];
        m[a] = ac[2 * a + 1];
    }
    for (int i = 0; i < 8; i++) {
        V wr = h[2 * i], wi = h[2 * i + 1];
        _mm_prefetch((char *)(h + 17 + 2 * i), _MM_HINT_T0);
        _mm_prefetch((char *)(h + 18 + 2 * i), _MM_HINT_T0);
        _mm_prefetch((char *)(ac + 32 + 2 * i), _MM_HINT_T0);
        _mm_prefetch((char *)(ac + 33 + 2 * i), _MM_HINT_T0);
        if (PK) {
            UN for (int e = 0; e < RT / 2; e++) _mm_prefetch((char *)(k + PD * 512 + 4 * RT * i + 8 * e), KH);
        }
        UN for (int a = 0; a < RT; a++) cmac(r[a], m[a], _mm512_broadcast_f64x2(_mm_load_pd(k + a * 32 + 2 * i)),
                                             _mm512_broadcast_f64x2(_mm_load_pd(k + a * 32 + 16 + 2 * i)), wr, wi);
    }
    UN for (int a = 0; a < RT; a++) {
        ac[2 * a] = r[a];
        ac[2 * a + 1] = m[a];
    }
}

// Commitments to 8 NV columns, and up to four more if X is set.
template <int NV, int X> static void namesC(const i16 *const *w, int P, u64 *t, int rows) {
    const int HS = 32 * NV + 1;
    static V *hb = alc<V>(66 * HS), *ac = alc<V>(65 * 32 * NV + 64), *hp = alc<V>(66 * 17), *ap = alc<V>(66 * 32);
    int R = 2 * rows;
    memset((void *)ac, 0, 64 * 64 * 32 * NV);
    if (X) memset((void *)ap, 0, 64 * 64 * 32);
    alignas(64) __m128i x[128];
    for (int b = 0; b < 81; b++) {
        for (int i = 0; i < 16; i++) {
            for (int v = 0; v < NV; v++) {
                const i16 *p[8];
                for (int s = 0; s < 8; s++) {
                    p[s] = 8 * v + s < P ? w[8 * v + s] + (16 * b + i) * D : ZROW;
                    if (8 * v + s < P)
                        for (int e = 0; e < 4; e++) _mm_prefetch((char *)(p[s] + 2 * D + 32 * e), _MM_HINT_T0);
                }
                tr8(p, x);
                fft<0, 1>(x, hb + (i * NV + v) * 2, HS);
            }
            if (X && (i & 1)) {
                const i16 *p[8];
                for (int s = 0; s < 8; s++) {
                    int c = 8 * NV + s / 2;
                    p[s] = c < P ? w[c] + (16 * b + i - 1 + (s & 1)) * D : ZROW;
                    if (c < P)
                        for (int e = 0; e < 4; e++) _mm_prefetch((char *)(p[s] + 4 * D + 32 * e), _MM_HINT_T0);
                }
                tr8(p, x);
                fft<0, 1>(x, hp + i - 1, 17);
            }
        }
        for (int f = 0; f < 64; f++) {
            const double *k = Kh + ((size_t)b * 64 + f) * 512;
            int a = 0;
            if constexpr (NV > 0) {
                for (; a + 4 <= R; a += 4)
                    tileC<4, NV>(k + a * 32, hb + f * HS, ac + (f * 16 + a) * NV * 2,
                                 hb + (f + 1) * HS + std::min(a / 4, NV - 1) * 32);
                if (a < R)
                    tileC<2, NV>(k + a * 32, hb + f * HS, ac + (f * 16 + a) * NV * 2,
                                 hb + (f + 1) * HS + std::min(a / 4, NV - 1) * 32);
            }
            if (X) {
                for (a = 0; a + 8 <= R; a += 8) tileP<8, !NV>(k + a * 32, hp + f * 17, ap + (f * 16 + a) * 2);
                if (a + 6 == R)
                    tileP<6, !NV>(k + a * 32, hp + f * 17, ap + (f * 16 + a) * 2);
                else
                    for (; a < R; a += 2) tileP<2, !NV>(k + a * 32, hp + f * 17, ap + (f * 16 + a) * 2);
            }
        }
    }
    for (int r = 0; r < rows; r++)
        for (int v = 0; v < NV + X; v++) {
            V a[2][128];
            for (int L = 0; L < 2; L++) {
                for (int f = 0; f < 64; f++)
                    for (int c = 0; c < 2; c++)
                        if (v < NV)
                            a[L][2 * f + c] = ac[((f * 16 + 2 * r + L) * NV + v) * 2 + c];
                        else {
                            V y = ap[(f * 16 + 2 * r + L) * 2 + c];
                            a[L][2 * f + c] = _mm512_maskz_compress_pd(0x55, y + _mm512_permute_pd(y, 0x55));
                        }
                ifft(0, a[L]);
            }
            for (int l = 0; l < D; l += 8) {
                I y[8];
                UN for (int u = 0; u < 8; u++) {
                    int e = 2 * ((l + u) & 63) + (l >> 6);
                    y[u] = sfin(_mm512_cvtpd_epi64(a[0][e]), _mm512_cvtpd_epi64(a[1][e]), 24);
                }
                t88(y);
                for (int s = 0; s < 8 && 8 * v + s < P; s++)
                    _mm512_storeu_si512(t + ((size_t)(8 * v + s) * KA + r) * D + l, y[s]);
            }
        }
}

// Commitments to one or two columns, with eight rows in a vector.
template <int C> static void namesR(const i16 *const *w, u64 *t, int rows) {
    const int HS = 12 * C + 1;
    static V *hb = alc<V>(64 * 49 + 8), *ac = alc<V>(64 * 128);
    int R = 2 * rows;
    memset((void *)ac, 0, 64 * 64 * 32 * C);
    alignas(64) __m128i x[128];
    for (int b = 0; b < 27; b++) {
        for (int i = 0; i < 6; i++)
            for (int c = 0; c < C; c++) {
                rows8(w[c], 48 * b + 8 * i, M, x);
                fft<0, 1>(x, hb + (i * C + c) * 2, HS);
            }
        for (int f = 0; f < 64; f++)
            for (int a = 0; a < R; a += 2) {
                V r[2][C], m[2][C], *p = ac + (f * 16 + a) * C * 2;
                const V *h = hb + f * HS;
                UN for (int e = 0; e < 2 * C; e++) {
                    r[e / C][e % C] = p[2 * e];
                    m[e / C][e % C] = p[2 * e + 1];
                }
                UN for (int i = 0; i < 6; i++) {
                    const double *k = Kh + ((size_t)(3 * b + i / 2) * 64 + f) * 512 + a * 32 + 8 * (i & 1);
                    UN for (int e = 0; e < 2; e++) {
                        _mm_prefetch((char *)(k + 1024 + e * 32), _MM_HINT_T0);
                        _mm_prefetch((char *)(k + 1040 + e * 32), _MM_HINT_T0);
                        V kr = _mm512_load_pd(k + e * 32), ki = _mm512_load_pd(k + e * 32 + 16);
                        UN for (int c = 0; c < C; c++)
                            cmac(r[e][c], m[e][c], kr, ki, h[(i * C + c) * 2], h[(i * C + c) * 2 + 1]);
                    }
                }
                UN for (int e = 0; e < 2 * C; e++) {
                    p[2 * e] = r[e / C][e % C];
                    p[2 * e + 1] = m[e / C][e % C];
                }
            }
    }
    for (int c = 0; c < C; c++) {
        V a[2][128];
        for (int L = 0; L < 2; L++) {
            for (int f = 0; f < 128; f++) {
                V z = S1(0);
                for (int r = 0; r < rows; r++)
                    z[r] = _mm512_reduce_add_pd(ac[((f / 2 * 16 + 2 * r + L) * C + c) * 2 + (f & 1)]);
                a[L][f] = z;
            }
            ifft(0, a[L]);
        }
        for (int l = 0; l < D; l++) {
            int e = 2 * (l & 63) + (l >> 6);
            I lo = _mm512_cvtpd_epi64(a[0][e]), hi = _mm512_cvtpd_epi64(a[1][e]);
            for (int r = 0; r < rows; r++) t[((size_t)c * KA + r) * D + l] = cmb(lo[r], hi[r]);
        }
    }
}

// The commitments t[j][row][l] = (A W_j)[row][l], for the first rows of A.
static void names(const Hat &h, u64 *t, int rows = KA) {
    int P = h.w.size();
    for (int j = 0; j < P;) {
        int n = P - j;
        const i16 *const *w = &h.w[j];
        u64 *o = t + (size_t)j * KA * D;
        if (n > 28) n = n <= 36 ? 16 : 24;
        if (n == 1)
            namesR<1>(w, o, rows);
        else if (n == 2)
            namesR<2>(w, o, rows);
        else if (n <= 4)
            namesC<0, 1>(w, n, o, rows);
        else if (n <= 8)
            namesC<1, 0>(w, n, o, rows);
        else if (n <= 12)
            namesC<1, 1>(w, n, o, rows);
        else if (n <= 16)
            namesC<2, 0>(w, n, o, rows);
        else if (n <= 20)
            namesC<2, 1>(w, n, o, rows);
        else if (n <= 24)
            namesC<3, 0>(w, n, o, rows);
        else
            namesC<3, 1>(w, n, o, rows);
        j += n;
    }
}

// The transforms of the 81 rows of p2, continued cyclically to 88.
template <int T> static void p2hat(const i16 *p2, double *h) {
    alignas(64) __m128i x[128];
    V o[128];
    for (int b = 0; b < 11; b++) {
        const i16 *p[8];
        for (int t = 0; t < 8; t++) p[t] = p2 + (8 * b + t) % 81 * D;
        tr8(p, x);
        fft<T>(x, o, 2);
        for (int f = 0; f < 128; f++) _mm512_store_pd(h + f * 88 + 8 * b, o[f]);
    }
}
template <int T> KERNEL_INLINE void pacc(const __m128i *x, const double *h, V *ac) {
    V o[128];
    fft<T>(x, o, 2);
    for (int f = 0; f < 64; f++)
        cmac(ac[2 * f], ac[2 * f + 1], _mm512_loadu_pd(h + f * 176), _mm512_loadu_pd(h + f * 176 + 88), o[2 * f],
             o[2 * f + 1]);
}

// The sum of p1[i % 16] p2[i % 81] W_i over the integers, not reduced: 384 coefficients.
static void pinfull(const i16 *w, const i16 *p1, const i16 *p2, i64 *o) {
    finit();
    static double *h1 = alc<double>(128 * 88), *h2 = alc<double>(128 * 88);
    static V ac[2][2][128], u[2][512 + 8];
    p2hat<1>(p2, h1);
    p2hat<2>(p2, h2);
    memset((void *)ac, 0, sizeof ac);
    alignas(64) __m128i x[128], y[2][128];
    for (int b = 0; b < 162; b++) {
        rows8(w, 8 * b, M, x);
        pacc<1>(x, h1 + 8 * b % 81, ac[b & 1][0]);
        pacc<2>(x, h2 + 8 * b % 81, ac[b & 1][1]);
    }
    for (int s = 0; s < 2; s++) {
        inv256(ac[s][0], ac[s][1], u[s] + 128);
        rows8(p1, 8 * s, 16, y[s]);
    }
    for (int n = 0; n < 384; n += 8) {
        V a[8];
        UN for (int t = 0; t < 8; t++) a[t] = S1(0);
        int k0 = std::max(0, n - 255), k1 = std::min(127, n + 7);
        for (int s = 0; s < 2; s++)
            for (int k = k0; k <= k1; k++) {
                V c = cv(&y[s][k]);
                UN for (int t = 0; t < 8; t++) a[t] = FMA(c, u[s][128 + n + t - k], a[t]);
            }
        for (int t = 0; t < 8; t++) o[n + t] = (i64)_mm512_reduce_add_pd(a[t]);
    }
}

// pins, acorr and fold in double precision.
static void pins64(const Hat &h, const i16 *p1, const i16 *p2, i64 *v) {
    finit();
    static double *h0 = alc<double>(128 * 88);
    static V ac[2][128], g[2][128], s[128];
    p2hat<0>(p2, h0);
    alignas(64) __m128i x[128];
    for (int e = 0; e < 2; e++) {
        rows8(p1, 8 * e, 16, x);
        fft<0>(x, g[e], 2);
    }
    int P = h.w.size();
    for (int j = 0; j < P; j++) {
        memset((void *)ac, 0, sizeof ac);
        for (int e = 0; e < 2; e++)
            for (int b = e; b < 162; b += 2) {
                rows8(h.w[j], 8 * b, M, x);
                pacc<0>(x, h0 + 8 * b % 81, ac[e]);
            }
        for (int f = 0; f < 64; f++) {
            V r = S1(0), m = r;
            for (int e = 0; e < 2; e++) cmac(r, m, g[e][2 * f], g[e][2 * f + 1], ac[e][2 * f], ac[e][2 * f + 1]);
            s[2 * f][j & 7] = _mm512_reduce_add_pd(r);
            s[2 * f + 1][j & 7] = _mm512_reduce_add_pd(m);
        }
        if ((j & 7) == 7 || j == P - 1) {
            ifft(0, s);
            for (int l = 0; l < D; l++) {
                I z = _mm512_cvtpd_epi64(s[2 * (l & 63) + (l >> 6)]);
                for (int t = 0; t <= (j & 7); t++) v[(size_t)((j & ~7) + t) * D + l] = z[t];
            }
        }
    }
}
static void acorr64(const i16 *w, i64 *g) {
    finit();
    static V a[2][128], o[256];
    V s[2][64];
    memset((void *)s, 0, sizeof s);
    alignas(64) __m128i x[128];
    for (int b = 0; b < 162; b++) {
        rows8(w, 8 * b, M, x);
        fft<1>(x, o, 2);
        for (int f = 0; f < 64; f++) s[0][f] = FMA(o[2 * f], o[2 * f], FMA(o[2 * f + 1], o[2 * f + 1], s[0][f]));
        fft<2>(x, o, 2);
        for (int f = 0; f < 64; f++) s[1][f] = FMA(o[2 * f], o[2 * f], FMA(o[2 * f + 1], o[2 * f + 1], s[1][f]));
    }
    for (int e = 0; e < 2; e++)
        for (int f = 0; f < 64; f++) {
            a[e][2 * f] = s[e][f];
            a[e][2 * f + 1] = S1(0);
        }
    inv256(a[0], a[1], o);
    for (int k = 0; k < D; k++) g[k] = (i64)_mm512_reduce_add_pd(o[k]);
}

// The sum of B_i W_i over the rows i0 <= i < i1, not reduced: 256 coefficients.
// With B2 and o2 it does the same for a second table. The transforms of a table are kept by
// address.
static void tabfull(const i16 *B, const i16 *w, int i0, int i1, i64 *o, const i16 *B2 = 0, i64 *o2 = 0) {
    finit();
    static std::map<const i16 *, V *> ch;
    alignas(64) __m128i x[128];
    auto hat = [&](const i16 *B) {
        V *&h = ch[B];
        if (!h) {
            h = alc<V>(81 * 256);
            for (int i = 0; i < 648; i += 8) {
                rows8(B, i, M, x);
                fft<1>(x, h + 32 * i, 2);
                fft<2>(x, h + 32 * i + 128, 2);
            }
        }
        return h;
    };
    assert(i0 % 8 == 0 && i1 % 8 == 0 && i1 <= 648);
    V a[4][128], u[256], p[128], *h = hat(B), *g = B2 ? hat(B2) : 0;
    memset((void *)a, 0, sizeof a / (B2 ? 1 : 2));
    for (int i = i0; i < i1; i += 8) {
        rows8(w, i, i1, x);
        for (int t = 0; t < 2; t++) {
            if (t)
                fft<2>(x, p, 2);
            else
                fft<1>(x, p, 2);
            V *r = h + 32 * i + 128 * t;
            for (int f = 0; f < 64; f++)
                cmac(a[t][2 * f], a[t][2 * f + 1], p[2 * f], p[2 * f + 1], r[2 * f], r[2 * f + 1]);
            if (g) {
                r = g + 32 * i + 128 * t;
                for (int f = 0; f < 64; f++)
                    cmac(a[2 + t][2 * f], a[2 + t][2 * f + 1], p[2 * f], p[2 * f + 1], r[2 * f], r[2 * f + 1]);
            }
        }
    }
    if (g) {
        inv256(a[2], a[3], u);
        for (int k = 0; k < 256; k++) o2[k] = (i64)_mm512_reduce_add_pd(u[k]);
    }
    inv256(a[0], a[1], u);
    for (int k = 0; k < 256; k++) o[k] = (i64)_mm512_reduce_add_pd(u[k]);
}
static void fold64(const std::vector<const i16 *> &w, const Ch *c, int *z) {
    finit();
    int P = w.size();
    std::vector<double> ch((P + 8) * 128);
    std::vector<i16> cp((P + 8) * D, 0);
    alignas(64) __m128i x[128];
    V o[128], a[128];
    for (int j = 0; j < P; j++)
        for (int e = 0; e < WT; e++) cp[j * D + c[j].pos[e]] += c[j].sg[e];
    for (int j = 0; j < P; j += 8) {
        rows8(cp.data(), j, P, x);
        fft<0>(x, o, 2);
        for (int t = 0; t < 8; t++)
            for (int f = 0; f < 128; f++) ch[(j + t) * 128 + f] = o[f][t];
    }
    for (int b = 0; b < 162; b++) {
        memset((void *)a, 0, sizeof a);
        for (int j = 0; j < P; j++) {
            rows8(w[j], 8 * b, M, x);
            fft<0>(x, o, 2);
            const double *k = &ch[j * 128];
            for (int f = 0; f < 64; f++)
                cmac(a[2 * f], a[2 * f + 1], S1(k[2 * f]), S1(k[2 * f + 1]), o[2 * f], o[2 * f + 1]);
        }
        ifft(0, a);
        for (int l = 0; l < D; l += 8) {
            I y[8];
            UN for (int t = 0; t < 8; t++) y[t] = _mm512_cvtpd_epi64(a[2 * ((l + t) & 63) + (l >> 6)]);
            t88(y);
            UN for (int t = 0; t < 8; t++)
                _mm256_storeu_si256((__m256i *)(z + (8 * b + t) * D + l), _mm512_cvtepi64_epi32(y[t]));
        }
    }
}

// ---- Transforms modulo q
//
// n = 81 n1 is split by the Chinese remainder theorem: crt and rur are the output and input orders,
// and neg negates an index. With g = GS, sc[0][s], sc[1][s] and sc[2][s] hold g^(sk), g^(sk) / n
// and g^(-sk) / n.
struct Plan {
    int n, n1;
    Tw t1[8], t2[65], w3, a1, a2, a4, ni;
    std::vector<int> crt, rur, neg;
    std::vector<Tw> sc[3][3];
};
static Plan *plan(int n) {
    static Plan *c[17];
    int n1 = n / 81;
    if (c[n1]) return c[n1];
    Plan *p = c[n1] = new Plan;
    p->n = n;
    p->n1 = n1;
    int u = M / n;
    for (int j = 0; j < 8; j++) p->t1[j] = tw(om[u * 81 * j % M]);
    for (int j = 0; j < 65; j++) p->t2[j] = tw(om[16 * j]);
    p->w3 = tw(om[432]);
    p->a1 = tw(om[144]);
    p->a2 = tw(om[288]);
    p->a4 = tw(om[576]);
    u64 ni = inv(n);
    p->ni = tw(ni);
    p->crt.resize(n);
    p->rur.resize(n);
    p->neg.resize(n);
    for (int i = 0; i < n; i++) p->crt[i % 81 * n1 + i % n1] = i;
    for (int a = 0; a < 81; a++)
        for (int b = 0; b < n1; b++) {
            p->rur[a * n1 + b] = (b * 81 + a * n1) % n;
            p->neg[a * n1 + b] = (81 - a) % 81 * n1 + (n1 - b) % n1;
        }
    for (int s = 0; s < 3; s++)
        for (int i = 0; i < n; i++) {
            u64 g = pw(pw(GS, s), p->rur[i]);
            p->sc[0][s].push_back(tw(g));
            p->sc[1][s].push_back(tw(mu(g, ni)));
            p->sc[2][s].push_back(tw(mu(inv(g), ni)));
        }
    return p;
}
constexpr int brv(int j, int n) {
    int r = 0;
    for (int b = 1; b < n; b *= 2) r = r * 2 + ((j & b) ? 1 : 0);
    return r;
}

// Transforms of length N (a power of 2), 3 and 9.
template <int N, int H> KERNEL_INLINE void lay(I *x, const Tw *t) {
    if constexpr (H < N) {
        UN for (int e = 0; e < N / 2; e++) {
            int j = e % H, s = e / H * 2 * H + j;
            I a = x[s], b = x[s + H];
            if (j) b = sm(b, t[j * (N / 2 / H)]);
            x[s] = AD(a, b);
            x[s + H] = SB(AD(a, B1(j ? 2 * q : 2 * q * H)), b);
        }
        lay<N, 2 * H>(x, t);
    }
}
template <int O> KERNEL_INLINE void d3(I &a, I &b, I &c, const Tw &w) {
    I t = sm(SB(AD(b, B1(O * q)), c), w), s = AD(a, AD(b, c)), u = AD(a, B1(O * q)), y = AD(SB(u, c), t);
    c = SB(AD(u, B1(2 * q)), AD(b, t));
    b = y;
    a = s;
}
KERNEL_INLINE void d9(I *x, const Plan &p) {
    UN for (int j = 0; j < 3; j++) d3<2>(x[j], x[j + 3], x[j + 6], p.w3);
    x[4] = sm(x[4], p.a1);
    x[7] = sm(x[7], p.a2);
    x[5] = sm(x[5], p.a2);
    x[8] = sm(x[8], p.a4);
    UN for (int i = 0; i < 3; i++) d3<6>(x[3 * i], x[3 * i + 1], x[3 * i + 2], p.w3);
}

// The transform of length 81 N, from in to b, which may be the same. Inputs are below 2q, or below
// 2^52 if they are first scaled by sc. Outputs are below q + 2^29, or residues if CAN is set.
template <int N, bool CAN> static void core(const I *in, I *b, const Plan &p, const Tw *sc) {
    for (int k = 0; k < 81; k++) {
        I x[N];
        if (sc) {
            UN for (int j = 0; j < N; j++) x[j] = sm(in[k * N + brv(j, N)], sc[k * N + brv(j, N)]);
        } else {
            UN for (int j = 0; j < N; j++) x[j] = in[k * N + brv(j, N)];
        }
        lay<N, 1>(x, p.t1);
        UN for (int j = 0; j < N; j++) b[k * N + j] = fo(x[j]);
    }
    for (int k = 0; k < N; k++) {
        I t[81];
        for (int j = 0; j < 9; j++) {
            I x[9];
            UN for (int e = 0; e < 9; e++) x[e] = b[(j + 9 * e) * N + k];
            d9(x, p);
            t[j] = fo(x[0]);
            UN for (int e = 1; e < 9; e++) t[j + 9 * e] = sm(x[3 * (e % 3) + e / 3], p.t2[j * e]);
        }
        for (int i = 0; i < 9; i++) {
            I x[9];
            UN for (int e = 0; e < 9; e++) x[e] = t[9 * i + e];
            d9(x, p);
            UN for (int e = 0; e < 9; e++) {
                I y = fo(x[3 * (e % 3) + e / 3]);
                b[(i + 9 * e) * N + k] = CAN ? csq(y) : y;
            }
        }
    }
}

// One lane, for lengths that 81 does not divide.
static void dft_(u64 *x, int n, int st, u64 *o, int dir) {
    if (n == 1) {
        o[0] = x[0];
        return;
    }
    int p = n % 2 ? 3 : 2, h = n / p;
    for (int j = 0; j < p; j++) dft_(x + j * st, h, st * p, o + j * h, dir);
    u64 t[3];
    int u = M / n;
    for (int k = 0; k < h; k++) {
        for (int j = 0; j < p; j++) t[j] = o[j * h + k];
        for (int b = 0; b < p; b++) {
            U s = t[0];
            for (int j = 1; j < p; j++) {
                int e = (i64)u * j * (k + b * h) % M;
                s += (U)t[j] * om[dir > 0 ? e : (M - e) % M];
            }
            o[b * h + k] = red(s);
        }
    }
}

// The transform over the subgroup of order n, on nl lanes (a multiple of 8) stored as x[i nl + a].
// dir = 1 takes coefficients to values, and dir = -1 takes them back.
static void ntt(u64 *x, int n, int nl, int dir) {
    if (n % 81) {
        FV a(n), o(n);
        u64 ni = inv(n);
        for (int l = 0; l < nl; l++) {
            for (int i = 0; i < n; i++) a[i] = x[(size_t)i * nl + l];
            dft_(a.data(), n, 1, o.data(), dir);
            for (int i = 0; i < n; i++) x[(size_t)i * nl + l] = dir > 0 ? o[i] : mu(o[i], ni);
        }
        return;
    }
    const Plan &p = *plan(n);
    static I *b = alc<I>(M);
    const Tw *sc = dir > 0 ? 0 : p.sc[1][0].data();
    for (int l = 0; l < nl; l += 8) {
        for (int i = 0; i < n; i++) b[i] = _mm512_loadu_si512(x + (size_t)p.rur[i] * nl + l);
        switch (p.n1) {
        case 16: core<16, 1>(b, b, p, sc); break;
        case 8: core<8, 1>(b, b, p, sc); break;
        case 4: core<4, 1>(b, b, p, sc); break;
        case 2: core<2, 1>(b, b, p, sc); break;
        default: core<1, 1>(b, b, p, sc);
        }
        for (int i = 0; i < n; i++) _mm512_storeu_si512(x + (size_t)p.crt[dir > 0 ? i : p.neg[i]] * nl + l, b[i]);
    }
}

// The values of eight lanes on the coset GS H.
template <bool CAN> KERNEL_INLINE void lde8(const i16 *w, I *b, const Plan &p) {
    for (int i = 0; i < M; i++)
        b[i] = posq(_mm512_cvtepi16_epi64(_mm_loadu_si128((__m128i *)(w + p.crt[p.neg[i]] * D))));
    core<16, 0>(b, b, p, 0);
    core<16, CAN>(b, b, p, p.sc[1][1].data());
}

// Lane t is the sum of the lanes of x[t].
KERNEL_INLINE I hs8(const I *x) {
    I a[4];
    UN for (int i = 0; i < 4; i++) a[i] =
        AD(_mm512_unpacklo_epi64(x[2 * i], x[2 * i + 1]), _mm512_unpackhi_epi64(x[2 * i], x[2 * i + 1]));
    I b0 = AD(_mm512_shuffle_i64x2(a[0], a[1], 0x88), _mm512_shuffle_i64x2(a[0], a[1], 0xdd)),
      b1 = AD(_mm512_shuffle_i64x2(a[2], a[3], 0x88), _mm512_shuffle_i64x2(a[2], a[3], 0xdd));
    return AD(_mm512_shuffle_i64x2(b0, b1, 0x88), _mm512_shuffle_i64x2(b0, b1, 0xdd));
}

// o[i] += sum over l of wt[l] (w^2 - w)(GS OM^i), where w is lane l.
static void bitq(const i16 *w, const K *wt, K *o) {
    const Plan &p = *plan(M);
    static I(*E)[M + 1] = (I(*)[M + 1]) alc<I>(8 * (M + 1));
    for (int h = 0; h < 2; h++) {
        I k[8][3];
        for (int g = 0; g < 8; g++) {
            lde8<0>(w + 64 * h + 8 * g, E[g], p);
            for (int c = 0; c < 3; c++)
                for (int t = 0; t < 8; t++) k[g][c][t] = wt[64 * h + 8 * g + t].a[c];
        }
        for (int i = 0; i < M; i += 8) {
            I s[6][8];
            for (int t = 0; t < 8; t++) {
                I a[6];
                UN for (int c = 0; c < 6; c++) a[c] = ZI;
                UN for (int g = 0; g < 8; g++) {
                    I x = E[g][i + t], y = AD(x, B1(q - 1)), e = rd0(LO(ZI, x, y), HI(ZI, x, y));
                    UN for (int c = 0; c < 3; c++) {
                        a[2 * c] = LO(a[2 * c], e, k[g][c]);
                        a[2 * c + 1] = HI(a[2 * c + 1], e, k[g][c]);
                    }
                }
                UN for (int c = 0; c < 6; c++) s[c][t] = a[c];
            }
            for (int c = 0; c < 3; c++) {
                I r = rdq(hs8(s[2 * c]), hs8(s[2 * c + 1]));
                for (int t = 0; t < 8; t++) {
                    u64 &y = o[p.crt[i + t]].a[c];
                    y = ad(y, r[t]);
                }
            }
        }
    }
}

// o[i] = sum over l of W[i][l] ty[l]. The weights are cut into limbs of 10 bits.
static void contract(const i16 *w, const K *ty, K *o) {
    alignas(64) i16 T[64][32];
    memset(T, 0, sizeof T);
    for (int l = 0; l < D; l++)
        for (int c = 0; c < 3; c++) {
            i64 v = ce(ty[l].a[c]);
            for (int k = 0; k < 5; k++) {
                i64 d = k < 4 ? ((v + 512) & 1023) - 512 : v;
                T[l / 2][2 * (5 * c + k) + (l & 1)] = d;
                v = (v - d) >> 10;
            }
        }
    const I i0 = _mm512_setr_epi64(0, 8, 0, 1, 9, 0, 2, 10), j0 = _mm512_setr_epi64(0, 1, 8, 3, 4, 9, 6, 7),
            i1 = _mm512_setr_epi64(0, 3, 11, 0, 4, 12, 0, 5), j1 = _mm512_setr_epi64(10, 1, 2, 11, 4, 5, 12, 7),
            i2 = _mm512_setr_epi64(13, 0, 6, 14, 0, 7, 15, 0), j2 = _mm512_setr_epi64(0, 13, 2, 3, 14, 5, 6, 15);
    for (int i = 0; i < M; i += 16) {
        I a[16];
        UN for (int t = 0; t < 16; t++) a[t] = ZI;
        const int *x = (const int *)(w + i * D);
        for (int e = 0; e < 64; e++) {
            I v = _mm512_load_si512(T[e]);
            _mm_prefetch((char *)(x + 1024 + 16 * e), _MM_HINT_T0);
            UN for (int t = 0; t < 16; t++) DPB(a[t], v, x[t * 64 + e]);
        }
        UN for (int h = 0; h < 2; h++) {
            I y[8];
            UN for (int e = 0; e < 8; e++) y[e] = a[8 * h + e];
            t88(y);
            I L[16], r[3];
            UN for (int e = 0; e < 8; e++) {
                L[2 * e] = _mm512_srai_epi64(_mm512_slli_epi64(y[e], 32), 32);
                L[2 * e + 1] = _mm512_srai_epi64(y[e], 32);
            }
            UN for (int c = 0; c < 3; c++) r[c] =
                sfin(AD(L[5 * c], AD(_mm512_slli_epi64(L[5 * c + 1], 10), _mm512_slli_epi64(L[5 * c + 2], 20))),
                     AD(L[5 * c + 3], _mm512_slli_epi64(L[5 * c + 4], 10)), 30);
            u64 *d = o[i + 8 * h].a;
            _mm512_storeu_si512(d, _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(r[0], i0, r[1]), j0, r[2]));
            _mm512_storeu_si512(d + 8, _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(r[0], i1, r[1]), j1, r[2]));
            _mm512_storeu_si512(d + 16, _mm512_permutex2var_epi64(_mm512_permutex2var_epi64(r[0], i2, r[1]), j2, r[2]));
        }
    }
}

// o[l] = sum over i of W[i][l] L[i]. The weights are cut into limbs of 12 bits,
// and cells are below 9,700 in size.
static void yeval(const i16 *w, const K *L, K *o) {
    static K *Lc = alc<K>(M);
    static i16 *T = alc<i16>(M * 12);
    if (memcmp(Lc, L, M * sizeof(K))) {
        memcpy((void *)Lc, L, M * sizeof(K));
        for (int i = 0; i < M; i++)
            for (int c = 0; c < 3; c++) {
                i64 v = ce(L[i].a[c]);
                for (int k = 0; k < 4; k++) {
                    i64 d = k < 3 ? ((v + 2048) & 4095) - 2048 : v;
                    T[i / 2 * 24 + 2 * (4 * c + k) + (i & 1)] = d;
                    v = (v - d) >> 12;
                }
            }
    }
    I S[4][2][12][2];
    memset((void *)S, 0, sizeof S);
    for (int ch = 0; ch < 12; ch++)
        for (int g = 0; g < 4; g++) {
            auto &s = S[g];
            I a[24];
            UN for (int t = 0; t < 24; t++) a[t] = ZI;
            for (int e = 54 * ch; e < 54 * ch + 54; e++) {
                I r0 = _mm512_loadu_si512(w + 2 * e * D + 32 * g), r1 = _mm512_loadu_si512(w + 2 * e * D + D + 32 * g),
                  x = _mm512_unpacklo_epi16(r0, r1), y = _mm512_unpackhi_epi16(r0, r1);
                const int *k = (const int *)(T + e * 24);
                _mm_prefetch((char *)(w + (2 * e + 108) * D + 32 * g), _MM_HINT_T1);
                _mm_prefetch((char *)(w + (2 * e + 109) * D + 32 * g), _MM_HINT_T1);
                UN for (int t = 0; t < 12; t++) {
                    I b = _mm512_set1_epi32(k[t]);
                    DP(a[t], x, b);
                    DP(a[12 + t], y, b);
                }
            }
            UN for (int t = 0; t < 24; t++) {
                I *u = s[t / 12][t % 12];
                u[0] = AD(u[0], _mm512_cvtepi32_epi64(_mm512_castsi512_si256(a[t])));
                u[1] = AD(u[1], _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(a[t], 1)));
            }
        }
    for (int g = 0; g < 4; g++) {
        auto &s = S[g];
        for (int v = 0; v < 2; v++)
            for (int h = 0; h < 2; h++)
                for (int c = 0; c < 3; c++) {
                    I r = sfin(AD(s[v][4 * c][h], _mm512_slli_epi64(s[v][4 * c + 1][h], 12)),
                               AD(s[v][4 * c + 2][h], _mm512_slli_epi64(s[v][4 * c + 3][h], 12)), 24);
                    for (int t = 0; t < 8; t++) o[32 * g + 16 * h + 8 * (t / 4) + 4 * v + t % 4].a[c] = r[t];
                }
    }
}

// Balanced base-64 digits of the centered x[i nl + a], a < na, into row r0 + rs i from cell l0 +
// 8a. The lower seven lie in [-32, 31].
static void digits(const u64 *x, int n, int nl, int na, i16 *w, int r0, int rs, int l0) {
    const I bi = B1(0x20820820820LL), ct = B1(0x2A241E18120C0600LL), mk = B1(0xff3f3f3f3f3f3f3fLL),
            of = B1(0x0020202020202020LL);
    for (int i = 0; i < n; i++)
        for (int a = 0; a < na; a += 8) {
            int m = std::min(8, na - a);
            I v = _mm512_maskz_loadu_epi64((1 << m) - 1, x + (size_t)i * nl + a);
            v = _mm512_mask_sub_epi64(v, _mm512_cmpgt_epu64_mask(v, B1(q / 2)), v, B1(q));
            v = _mm512_sub_epi8(AN(_mm512_multishift_epi64_epi8(ct, AD(v, bi)), mk), of);
            i16 *o = w + (r0 + rs * i) * D + l0 + 8 * a;
            u64 k = m == 8 ? ~0ULL : (1ULL << 8 * m) - 1;
            _mm512_mask_storeu_epi16(o, (unsigned)k, _mm512_cvtepi8_epi16(_mm512_castsi512_si256(v)));
            _mm512_mask_storeu_epi16(o + 32, (unsigned)(k >> 32),
                                     _mm512_cvtepi8_epi16(_mm512_extracti64x4_epi64(v, 1)));
        }
}

// ---- Sums of products of polynomials
//
// A polynomial of degree below M, as values on H (fm = 0) or as coefficients (fm = 1), and a
// product of two or three of them (c.p is null for two).
struct Pol {
    const K *p;
    int fm;
};
struct Term {
    Pol a, b, c;
};

// A distinct factor: its form, the number of cosets needed, its nonzero parts and their values.
struct PU {
    const K *p;
    int cf, nd, cnt, nz;
    I *ev[3];
};
static void trs(const I *b, const int *ix, I *const *d, int n, int off) {
    for (int v = 0; v < 162; v++) {
        I x[8];
        if (ix) {
            UN for (int t = 0; t < 8; t++) x[t] = b[ix[8 * v + t]];
        } else {
            UN for (int t = 0; t < 8; t++) x[t] = b[8 * v + t];
        }
        t88(x);
        if (n == 8) {
            UN for (int t = 0; t < 8; t++) d[t][off + v] = x[t];
        } else
            for (int t = 0; t < n; t++) d[t][off + v] = x[t];
    }
}
KERNEL_INLINE void mac(I &l, I &h, I a, I b) {
    l = LO(l, a, b);
    h = HI(h, a, b);
}

// s += a b in K, as low and high halves.
KERNEL_INLINE void kk(I *s, const I *a, const I *b) {
    I d1 = AD(b[1], b[1]), d2 = AD(b[2], b[2]);
    mac(s[0], s[1], a[0], b[0]);
    mac(s[2], s[3], a[0], b[1]);
    mac(s[4], s[5], a[0], b[2]);
    mac(s[0], s[1], a[1], d2);
    mac(s[2], s[3], a[1], b[0]);
    mac(s[4], s[5], a[1], b[1]);
    mac(s[0], s[1], a[2], d1);
    mac(s[2], s[3], a[2], d2);
    mac(s[4], s[5], a[2], b[0]);
}

// The 3M coefficients of the sum of the products. With f null the terms are added to those of
// the next call. Products with a common factor are merged first. Each factor is evaluated on two
// or three cosets of H, and the sums are interpolated.
static void polysum(const std::vector<Term> &T0, K *f) {
    static I(*AC)[6] = (I(*)[6])alc<I>(5 * 162 * 6);
    static int used = 0;
    const Plan &p = *plan(M);
    static std::vector<K *> sp;
    static std::vector<I *> ep;
    static I *Z = alc<I>(486), *V2 = alc<I>(16 * 162);
    static I *b = alc<I>(M), *c = alc<I>(M);
    size_t ns = 0, ne = 0;
    std::map<const K *, int> cnt;
    for (auto &t : T0) {
        cnt[t.a.p]++;
        cnt[t.b.p]++;
        if (t.c.p) cnt[t.c.p]++;
    }
    std::vector<Term> T;
    std::map<std::pair<const K *, int>, std::pair<int, K *>> gr;
    for (Term t : T0) {
        if (t.c.p) {
            T.push_back(t);
            continue;
        }
        if (cnt[t.a.p] > 1) std::swap(t.a, t.b);
        if (cnt[t.a.p] > 1 || cnt[t.b.p] < 2) {
            T.push_back(t);
            continue;
        }
        auto key = std::make_pair(t.b.p, (t.a.fm == 1) + 2 * (t.b.fm == 1));
        auto it = gr.find(key);
        if (it == gr.end()) {
            gr[key] = {(int)T.size(), (K *)0};
            T.push_back(t);
            continue;
        }
        auto &g = it->second;
        const u64 *x = T[g.first].a.p->a, *y = t.a.p->a;
        if (!g.second) {
            if (ns == sp.size()) sp.push_back(alc<K>(M));
            g.second = sp[ns++];
            T[g.first].a.p = g.second;
        }
        u64 *o = g.second->a;
        for (int i = 0; i < 3 * M; i += 8)
            _mm512_storeu_si512(o + i, csq(AD(_mm512_loadu_si512(x + i), _mm512_loadu_si512(y + i))));
    }
    std::vector<PU> u;
    std::map<std::pair<const K *, int>, int> id;
    struct TT {
        int a, b, c;
    };
    std::vector<TT> t2, t3;
    auto gi = [&](const Pol &a, int nd) {
        auto k = std::make_pair(a.p, (int)(a.fm == 1));
        auto it = id.find(k);
        if (it == id.end()) {
            it = id.emplace(k, (int)u.size()).first;
            u.push_back({a.p, k.second, nd, 0, 0, {Z, Z, Z}});
        }
        u[it->second].nd = std::max(u[it->second].nd, nd);
        return it->second;
    };
    for (auto &t : T)
        if (t.c.p)
            t3.push_back({gi(t.a, 3), gi(t.b, 3), gi(t.c, 3)});
        else
            t2.push_back({gi(t.a, 2), gi(t.b, 2), -1});
    std::vector<std::pair<const u64 *, I *>> ln[2][2];
    for (auto &x : u) {
        I o[3] = {ZI, ZI, ZI};
        const u64 *s = x.p->a;
        for (int i = 0; i < 3 * M; i += 24)
            for (int e = 0; e < 3; e++) o[e] = _mm512_or_si512(o[e], _mm512_loadu_si512(s + i + 8 * e));
        for (int e = 0; e < 24; e++)
            if (o[e / 8][e % 8]) x.nz |= 1 << e % 3;
        for (int e = 0; e < 3; e++)
            if (x.nz >> e & 1) {
                if (ne == ep.size()) ep.push_back(alc<I>(487));
                x.ev[e] = ep[ne++];
                ln[x.cf][x.nd - 2].push_back({s + e, x.ev[e]});
            }
    }
    for (int cf = 0; cf < 2; cf++) {
        auto L = ln[cf][1];
        size_t n3 = L.size();
        L.insert(L.end(), ln[cf][0].begin(), ln[cf][0].end());
        for (size_t j = 0; j < L.size(); j += 8) {
            int n = std::min<size_t>(8, L.size() - j), nd = j < n3 ? 3 : 2;
            I a;
            I *d[8];
            for (int t = 0; t < 8; t++) {
                a[t] = (i64)L[j + std::min(t, n - 1)].first;
                d[t] = L[j + std::min(t, n - 1)].second;
            }
            static int iv[2][M];
            if (!iv[0][1])
                for (int i = 0; i < M; i++) {
                    iv[0][p.crt[p.neg[i]]] = i;
                    iv[1][p.rur[i]] = i;
                }
            {
                const u64 *pp[8];
                for (int t = 0; t < 8; t++) pp[t] = (const u64 *)a[t];
                for (int i = 0; i < M; i += 8) {
                    I x[8];
                    UN for (int t = 0; t < 8; t++) {
                        const u64 *z = pp[t] + 3 * i;
                        x[t] = _mm512_permutex2var_epi64(
                            _mm512_permutex2var_epi64(_mm512_loadu_si512(z),
                                                      _mm512_setr_epi64(0, 3, 6, 9, 12, 15, 0, 0),
                                                      _mm512_loadu_si512(z + 8)),
                            _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 10, 13), _mm512_maskz_loadu_epi64(0x3f, z + 16));
                    }
                    t88(x);
                    UN for (int t = 0; t < 8; t++) c[iv[cf][i + t]] = x[t];
                }
            }
            if (cf) {
                core<16, 0>(c, b, p, 0);
                trs(b, 0, d, n, 0);
            } else {
                trs(c, p.neg.data(), d, n, 0);
                core<16, 0>(c, c, p, 0);
            }
            for (int s = 1; s < nd; s++) {
                core<16, 0>(c, b, p, p.sc[!cf][s].data());
                trs(b, 0, d, n, 162 * s);
            }
        }
    }
    for (auto &t : t2)
        if (u[t.a].nz <= 1) std::swap(t.a, t.b);
    for (auto &t : t3) {
        if (u[t.a].nz <= 1)
            std::swap(t.a, t.b);
        else if (u[t.c].nz <= 1)
            std::swap(t.c, t.b);
    }
    const int TL = 27;
    for (int e = 0; e < 5; e++) {
        int s = e < 2 ? e : e - 2;
        auto &tt = e < 2 ? t2 : t3;
        if (tt.empty() && !f) continue;
        bool fr = !(used >> e & 1);
        used |= 1 << e;
        for (int v0 = 0; v0 < 162; v0 += TL) {
            I(*ac)[6] = AC + e * 162 + v0;
            if (fr) memset((void *)ac, 0, TL * 384);
            int o = 162 * s + v0;
            for (auto &t : tt) {
                const PU &A = u[t.a], &B = u[t.b];
                if (!A.nz || !B.nz || (t.c >= 0 && !u[t.c].nz)) continue;
                bool bs = B.nz == 1;
                for (int v = 0; v < TL; v++) {
                    I a[3], y[3], r[6];
                    UN for (int k = 0; k < 3; k++) a[k] = A.ev[k][o + v];
                    if (t.c < 0) {
                        UN for (int k = 0; k < 6; k++) r[k] = ac[v][k];
                    } else {
                        UN for (int k = 0; k < 6; k++) r[k] = ZI;
                    }
                    if (bs) {
                        I x = B.ev[0][o + v];
                        UN for (int k = 0; k < 3; k++) mac(r[2 * k], r[2 * k + 1], a[k], x);
                    } else {
                        UN for (int k = 0; k < 3; k++) y[k] = B.ev[k][o + v];
                        kk(r, a, y);
                    }
                    if (t.c >= 0) {
                        UN for (int k = 0; k < 3; k++) {
                            a[k] = rd0(r[2 * k], r[2 * k + 1]);
                            y[k] = u[t.c].ev[k][o + v];
                        }
                        UN for (int k = 0; k < 6; k++) r[k] = ac[v][k];
                        kk(r, a, y);
                    }
                    UN for (int k = 0; k < 6; k++) ac[v][k] = r[k];
                }
            }
            if (f)
                for (int v = 0; v < TL; v++)
                    for (int k = 0; k < 3; k++)
                        V2[(3 * e + k) * 162 + v0 + v] = rd0(ac[v][2 * k], fo(ac[v][2 * k + 1]));
        }
    }
    if (!f) return;
    used = 0;
    // Lane 3e + k is part k on coset e. After the inverse transforms, position i holds coefficient
    // rur[i].
    for (int h = 0; h < 2; h++) {
        for (int v = 0; v < 162; v++) {
            I x[8];
            UN for (int t = 0; t < 8; t++) x[t] = V2[(8 * h + t) * 162 + v];
            t88(x);
            UN for (int t = 0; t < 8; t++) b[p.neg[8 * v + t]] = x[t];
        }
        core<16, 0>(b, b, p, p.sc[1][0].data());
        I *d[8];
        for (int t = 0; t < 8; t++) d[t] = V2 + (8 * h + t) * 162;
        trs(b, 0, d, 8, 0);
    }
    static I G[2][162];
    static bool gi_ = 0;
    if (!gi_) {
        gi_ = 1;
        for (int s = 1; s < 3; s++)
            for (int i = 0; i < M; i++) G[s - 1][i / 8][i % 8] = mu(p.sc[2][s][i].w, M);
    }
    u64 n1 = pw(GS, M), n2 = mu(n1, n1);
    Tw i1 = tw(inv(sb(n1, 1))), i2 = tw(inv(sb(n2, n1))), i3 = tw(inv(sb(n2, 1))), w1 = tw(ad(1, n1)), w2 = tw(n1);
    I q2 = B1(2 * q), ix;
    for (int v = 0; v < 162; v++) {
        for (int t = 0; t < 8; t++) ix[t] = 3 * p.rur[8 * v + t];
        for (int k = 0; k < 3; k++) {
            auto g = [&](int e, int s) {
                I x = V2[(3 * e + k) * 162 + v];
                return s ? rd0(LO(ZI, x, G[s - 1][v]), HI(ZI, x, G[s - 1][v])) : x;
            };
            I r0 = g(2, 0), r1 = g(3, 1), r2 = g(4, 2), a0 = AD(r0, g(0, 0)), a1 = AD(r1, g(1, 1));
            I d3 = sm(SB(AD(r1, q2), r0), i1), d2 = sm(SB(AD(sm(SB(AD(r2, q2), r1), i2), q2), d3), i3),
              d1 = sm(SB(AD(a1, AD(q2, q2)), a0), i1);
            u64 *o = f[0].a + k;
            _mm512_i64scatter_epi64(o + 6 * M, ix, csq(d2), 8);
            _mm512_i64scatter_epi64(o + 3 * M, ix, csq(fo(SB(AD(d1, q2), sm(d2, w1)))), 8);
            _mm512_i64scatter_epi64(o, ix, csq(fo(AD(SB(AD(a0, q2), d1), sm(d2, w2)))), 8);
        }
    }
}

// ---- Single precision, with 16 rows in a vector
//
// A result that is not within 1/8 of an integer, or is above 2^18, is computed again in double
// precision.
typedef __m512 F;
#define SF _mm512_set1_ps
static float FR[64], FI[64];
KERNEL_INLINE void bff(F &ar, F &ai, F &br, F &bi, F sr, F si) {
    F xr = _mm512_fnmadd_ps(si, bi, _mm512_fmadd_ps(sr, br, ar)),
      xi = _mm512_fmadd_ps(si, br, _mm512_fmadd_ps(sr, bi, ai)), t = SF(2.f);
    br = _mm512_fmsub_ps(t, ar, xr);
    bi = _mm512_fmsub_ps(t, ai, xi);
    ar = xr;
    ai = xi;
}
KERNEL_INLINE void ibf(F &ar, F &ai, F &br, F &bi, F sr, F si) {
    F dr = ar - br, di = ai - bi;
    ar = ar + br;
    ai = ai + bi;
    br = _mm512_fmadd_ps(di, si, dr * sr);
    bi = _mm512_fnmadd_ps(dr, si, di * sr);
}
KERNEL_INLINE void r8f(F *r, F *m, int n) {
    UN for (int t = 0; t < 4; t++) bff(r[t], m[t], r[t + 4], m[t + 4], SF(FR[n]), SF(FI[n]));
    UN for (int t = 0; t < 4; t++) {
        int u = (t & 1) + (t >> 1) * 4, k = 2 * n + (t >> 1);
        bff(r[u], m[u], r[u + 2], m[u + 2], SF(FR[k]), SF(FI[k]));
    }
    UN for (int t = 0; t < 4; t++)
        bff(r[2 * t], m[2 * t], r[2 * t + 1], m[2 * t + 1], SF(FR[4 * n + t]), SF(FI[4 * n + t]));
}
KERNEL_INLINE void i8f(F *r, F *m, int n) {
    UN for (int t = 0; t < 4; t++)
        ibf(r[2 * t], m[2 * t], r[2 * t + 1], m[2 * t + 1], SF(FR[4 * n + t]), SF(FI[4 * n + t]));
    UN for (int t = 0; t < 4; t++) {
        int u = (t & 1) + (t >> 1) * 4, k = 2 * n + (t >> 1);
        ibf(r[u], m[u], r[u + 2], m[u + 2], SF(FR[k]), SF(FI[k]));
    }
    UN for (int t = 0; t < 4; t++) ibf(r[t], m[t], r[t + 4], m[t + 4], SF(FR[n]), SF(FI[n]));
}
KERNEL_INLINE void tr16(const i16 *w, I *x) {
    for (int c = 0; c < 8; c++) {
        I r[8], a[8], b[8];
        UN for (int t = 0; t < 8; t++) r[t] =
            _mm512_inserti64x4(_mm512_castsi256_si512(_mm256_loadu_si256((__m256i *)(w + t * D + 16 * c))),
                               _mm256_loadu_si256((__m256i *)(w + (t + 8) * D + 16 * c)), 1);
        UN for (int t = 0; t < 4; t++) {
            a[2 * t] = _mm512_unpacklo_epi16(r[2 * t], r[2 * t + 1]);
            a[2 * t + 1] = _mm512_unpackhi_epi16(r[2 * t], r[2 * t + 1]);
        }
        UN for (int h = 0; h < 2; h++) {
            b[4 * h] = _mm512_unpacklo_epi32(a[4 * h], a[4 * h + 2]);
            b[4 * h + 1] = _mm512_unpackhi_epi32(a[4 * h], a[4 * h + 2]);
            b[4 * h + 2] = _mm512_unpacklo_epi32(a[4 * h + 1], a[4 * h + 3]);
            b[4 * h + 3] = _mm512_unpackhi_epi32(a[4 * h + 1], a[4 * h + 3]);
        }
        UN for (int t = 0; t < 4; t++) {
            x[8 * c + 2 * t] = _mm512_permutex2var_epi64(b[t], _mm512_setr_epi64(0, 8, 4, 12, 2, 10, 6, 14), b[t + 4]);
            x[8 * c + 2 * t + 1] =
                _mm512_permutex2var_epi64(b[t], _mm512_setr_epi64(1, 9, 5, 13, 3, 11, 7, 15), b[t + 4]);
        }
    }
}

// Cell j + 8t of 16 rows.
KERNEL_INLINE F cvf(const I *x, int j, int t) {
    return _mm512_cvtepi32_ps(
        _mm512_cvtepi16_epi32(_mm256_load_si256((const __m256i *)(x + (t >> 1) * 8 + j) + (t & 1))));
}

// ac += k times the transform of 16 rows. k is broadcast if KS = 0, and else a vector at stride KS.
template <int KS> KERNEL_INLINE void fmac(const i16 *w, const i16 *nx, const float *k, F *ac) {
    I x[64];
    F a[128];
    tr16(w, x);
    for (int j = 0; j < 8; j++) {
        F r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = cvf(x, j, t);
            m[t] = cvf(x, j, t + 8);
            _mm_prefetch((char *)nx + 512 * j + 64 * t, _MM_HINT_T0);
        }
        r8f(r, m, 1);
        UN for (int t = 0; t < 8; t++) {
            a[2 * (j + 8 * t)] = r[t];
            a[2 * (j + 8 * t) + 1] = m[t];
        }
    }
    for (int g = 0; g < 8; g++) {
        F r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = a[16 * g + 2 * t];
            m[t] = a[16 * g + 2 * t + 1];
        }
        r8f(r, m, 8 + g);
        UN for (int t = 0; t < 8; t++) {
            int f = 16 * g + 2 * t;
            F kr = KS ? _mm512_load_ps(k + f * KS) : SF(k[f]), ki = KS ? _mm512_load_ps(k + f * KS + KS) : SF(k[f + 1]);
            ac[f] = _mm512_fnmadd_ps(ki, m[t], _mm512_fmadd_ps(kr, r[t], ac[f]));
            ac[f + 1] = _mm512_fmadd_ps(ki, r[t], _mm512_fmadd_ps(kr, m[t], ac[f + 1]));
        }
    }
}

// The inverse, rounded. False if the rounding is in doubt.
static bool ifftf(F *a, I *o) {
    for (int g = 0; g < 8; g++) {
        F r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = a[16 * g + 2 * t];
            m[t] = a[16 * g + 2 * t + 1];
        }
        i8f(r, m, 8 + g);
        UN for (int t = 0; t < 8; t++) {
            a[16 * g + 2 * t] = r[t];
            a[16 * g + 2 * t + 1] = m[t];
        }
    }
    F e = SF(0), mx = e;
    for (int j = 0; j < 8; j++) {
        F r[8], m[8];
        UN for (int t = 0; t < 8; t++) {
            r[t] = a[2 * (j + 8 * t)];
            m[t] = a[2 * (j + 8 * t) + 1];
        }
        i8f(r, m, 1);
        UN for (int t = 0; t < 16; t++) {
            F y = (t < 8 ? r[t] : m[t - 8]) * SF(1 / 64.f);
            e = _mm512_max_ps(e, _mm512_abs_ps(_mm512_reduce_ps(y, 0)));
            mx = _mm512_max_ps(mx, _mm512_abs_ps(y));
            o[j + 8 * t] = _mm512_cvtps_epi32(y);
        }
    }
    return _mm512_reduce_max_ps(e) < .125f && _mm512_reduce_max_ps(mx) < 262144.f;
}
static void fini() {
    finit();
    for (int i = 0; i < 64; i++) FR[i] = TR[0][i], FI[i] = TI[0][i];
}

// z = sum of c_j W_j in R.
static void fold(const std::vector<const i16 *> &w, const Ch *c, int *z) {
    fini();
    int P = w.size();
    std::vector<float> ch((P + 8) * 128);
    std::vector<i16> cp((P + 8) * D, 0);
    alignas(64) __m128i x[128];
    V o[128];
    F a[128];
    I y[128];
    for (int j = 0; j < P; j++)
        for (int e = 0; e < WT; e++) cp[j * D + c[j].pos[e]] += c[j].sg[e];
    for (int j = 0; j < P; j += 8) {
        rows8(cp.data(), j, P, x);
        fft<0>(x, o, 2);
        for (int t = 0; t < 8; t++)
            for (int f = 0; f < 128; f++) ch[(j + t) * 128 + f] = o[f][t];
    }
    for (int b = 0; b < 81; b++) {
        memset((void *)a, 0, sizeof a);
        for (int j = 0; j < P; j++)
            fmac<0>(w[j] + 16 * b * D, j + 1 < P ? w[j + 1] + 16 * b * D : w[0] + 16 * std::min(b + 1, 80) * D,
                    &ch[j * 128], a);
        if (!ifftf(a, y)) return fold64(w, c, z);
        for (int l = 0; l < D; l += 16) {
            I u[2][8];
            UN for (int t = 0; t < 8; t++) {
                u[0][t] = _mm512_unpacklo_epi32(y[l + 2 * t], y[l + 2 * t + 1]);
                u[1][t] = _mm512_unpackhi_epi32(y[l + 2 * t], y[l + 2 * t + 1]);
            }
            UN for (int h = 0; h < 2; h++) {
                t88(u[h]);
                UN for (int t = 0; t < 8; t++)
                    _mm512_storeu_si512(z + (16 * b + 4 * (t >> 1) + 2 * h + (t & 1)) * D + l, u[h][t]);
            }
        }
    }
}

// v[j] = psi W_j in R, for psi given by p1 and p2.
static void pins(const Hat &h, const i16 *p1, const i16 *p2, i64 *v) {
    fini();
    static double *h0 = alc<double>(128 * 88);
    static F ac[4][128], (*kb)[128] = (F(*)[128])alc<F>(81 * 128);
    static V g[2][128], s[128];
    p2hat<0>(p2, h0);
    {
        alignas(64) float t[112];
        for (int f = 0; f < 128; f++) {
            for (int i = 0; i < 97; i++) t[i] = h0[f * 88 + i % 81];
            for (int b = 0; b < 81; b++) kb[b][f] = _mm512_loadu_ps(t + 16 * b % 81);
        }
    }
    alignas(64) __m128i x[128];
    for (int e = 0; e < 2; e++) {
        rows8(p1, 8 * e, 16, x);
        fft<0>(x, g[e], 2);
    }
    int P = h.w.size();
    std::vector<int> bad;
    for (int j0 = 0; j0 < P; j0 += 2) {
        int n = std::min(2, P - j0);
        memset((void *)ac, 0, sizeof(F) * 256);
        for (int b = 0; b < 81; b++)
            for (int j = 0; j < n; j++)
                fmac<16>(h.w[j0 + j] + 16 * b * D, h.w[j0 + j] + 16 * std::min(b + 1, 80) * D, (float *)kb[b], ac[j]);
        for (int j = j0; j < j0 + n; j++) {
            I y[128];
            V u[128], o[2][128];
            if (!ifftf(ac[j - j0], y)) bad.push_back(j);
            for (int e = 0; e < 2; e++) {
                for (int l = 0; l < D; l++) u[l] = _mm512_cvtepi32_pd(((__m256i *)(y + l))[e]);
                fft<0>(u, o[e], 2);
            }
            for (int f = 0; f < 64; f++) {
                V r = S1(0), m = r;
                for (int e = 0; e < 2; e++) cmac(r, m, g[e][2 * f], g[e][2 * f + 1], o[e][2 * f], o[e][2 * f + 1]);
                s[2 * f] = r;
                s[2 * f + 1] = m;
            }
            ifft(0, s);
            for (int l = 0; l < D; l += 8) {
                I z[8];
                UN for (int t = 0; t < 8; t++) z[t] = _mm512_cvtpd_epi64(s[2 * ((l + t) & 63) + (l >> 6)]);
                _mm512_storeu_si512(v + (size_t)j * D + l, hs8(z));
            }
        }
    }
    for (int j : bad) {
        Hat k;
        k.w = {h.w[j]};
        pins64(k, p1, p2, v + (size_t)j * D);
    }
}

// g[k] = sum over i, l of W[i][l] W[i][l + k]. In 32-bit integers, unless the cells are large.
static void acorr(const i16 *w, i64 *g) {
    I a[2][8], mx = ZI;
    UN for (int t = 0; t < 16; t++) a[t / 8][t % 8] = ZI;
    alignas(64) int X[2][160];
    memset(X, 0, sizeof X);
    const I p0 = _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), p1 = _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15);
    for (int e = -1; e < 648; e++) {
        if (e < 647) {
            int *y = X[~e & 1];
            UN for (int c = 0; c < 4; c++) {
                I r0 = _mm512_loadu_si512(w + (2 * e + 2) * D + 32 * c),
                  r1 = _mm512_loadu_si512(w + (2 * e + 3) * D + 32 * c), lo = _mm512_unpacklo_epi16(r0, r1),
                  hi = _mm512_unpackhi_epi16(r0, r1);
                mx = _mm512_or_si512(mx, _mm512_or_si512(_mm512_abs_epi16(r0), _mm512_abs_epi16(r1)));
                _mm512_store_si512(y + 32 * c, _mm512_permutex2var_epi64(lo, p0, hi));
                _mm512_store_si512(y + 32 * c + 16, _mm512_permutex2var_epi64(lo, p1, hi));
            }
        }
        if (e < 0) continue;
        const int *x = X[e & 1];
        for (int s = 0; s < 16; s++) {
            I u[8];
            UN for (int m = 0; m < 8; m++) u[m] = _mm512_loadu_si512(x + s + 16 * m);
            UN for (int b = 0; b < 8; b++) {
                I k = _mm512_set1_epi32(x[16 * b + s]);
                UN for (int m = b; m < 8; m++) DP(a[b & 1][m - b], u[m], k);
            }
        }
    }
    if (_mm512_test_epi16_mask(mx, _mm512_set1_epi16((short)0xff00))) return acorr64(w, g);
    if (_mm512_test_epi16_mask(mx, _mm512_set1_epi16(0xc0))) {
        I s = ZI, t = ZI;
        for (int i = 0; i < M * D; i += 64) {
            I u = _mm512_loadu_si512(w + i), r = _mm512_loadu_si512(w + i + 32);
            DP(s, u, u);
            DP(t, r, r);
        }
        s = _mm512_add_epi32(s, t);
        if (_mm512_reduce_add_epi64(AD(AN(s, B1(0xffffffffLL)), _mm512_srli_epi64(s, 32))) >> 31) return acorr64(w, g);
    }
    UN for (int m = 0; m < 8; m++) {
        I s = _mm512_add_epi32(a[0][m], a[1][m]);
        _mm512_storeu_si512(g + 16 * m, _mm512_cvtepi32_epi64(_mm512_castsi512_si256(s)));
        _mm512_storeu_si512(g + 16 * m + 8, _mm512_cvtepi32_epi64(_mm512_extracti64x4_epi64(s, 1)));
    }
}

// o[i] += sum over u of w1[u] a (a - 1) + w2[u] (2ab - a - b + c) at GS OM^i, where a, b, c are the
// lanes pa[u], pb[u], po[u] of the columns, with lane l of w[j] numbered j D + l. The second part is left out if
// pb[u] < 0.
static void quadq(const std::vector<const i16 *> &w, const std::vector<int> &pa, const std::vector<int> &pb,
                  const std::vector<int> &po, const K *w1, const K *w2, K *o) {
    const Plan &p = *plan(M);
    static I *b = alc<I>(M), *E = alc<I>(162 * 1033);
    int L = w.size() * D, S = L + 9;
    assert(L <= 1024 && pa.size() <= 1000);
    std::vector<char> us(L / 8, 0);
    for (size_t u = 0; u < pa.size(); u++) {
        us[pa[u] / 8] = 1;
        if (pb[u] >= 0) us[pb[u] / 8] = us[po[u] / 8] = 1;
    }
    for (int g = 0; g < L / 8; g++)
        if (us[g]) {
            lde8<0>(w[g / 16] + g % 16 * 8, b, p);
            for (int v = 0; v < 162; v++) {
                I x[8], *d = E + v * S + 8 * g;
                UN for (int t = 0; t < 8; t++) {
                    x[t] = b[8 * v + t];
                    __builtin_prefetch(d + 2 * S + t, 1);
                }
                t88(x);
                UN for (int t = 0; t < 8; t++) d[t] = x[t];
            }
        }
    for (int v = 0; v < 162; v += 2) {
        I s[2][6];
        UN for (int t = 0; t < 12; t++) s[t / 6][t % 6] = ZI;
        const I *e = E + v * S;
        for (size_t u = 0; u < pa.size(); u++) {
            UN for (int h = 0; h < 2; h++) {
                const I *f = e + h * S;
                I a = f[pa[u]], y = AD(a, B1(q - 1)), x = rd0(LO(ZI, a, y), HI(ZI, a, y));
                _mm_prefetch((char *)(f + 2 * S + pa[u]), _MM_HINT_T1);
                UN for (int c = 0; c < 3; c++) mac(s[h][2 * c], s[h][2 * c + 1], x, B1(w1[u].a[c]));
            }
            if (pb[u] >= 0) {
                UN for (int h = 0; h < 2; h++) {
                    const I *f = e + h * S;
                    I a = f[pa[u]], y = f[pb[u]], y2 = AD(y, y),
                      x = rd0(LO(SB(AD(f[po[u]], B1(4 * q)), AD(a, y)), a, y2), HI(ZI, a, y2));
                    UN for (int c = 0; c < 3; c++) mac(s[h][2 * c], s[h][2 * c + 1], x, B1(w2[u].a[c]));
                }
            }
        }
        for (int h = 0; h < 2; h++)
            for (int c = 0; c < 3; c++) {
                I r = rdq(s[h][2 * c], fo(s[h][2 * c + 1]));
                for (int t = 0; t < 8; t++) {
                    u64 &y = o[p.crt[8 * (v + h) + t]].a[c];
                    y = ad(y, r[t]);
                }
            }
    }
}
