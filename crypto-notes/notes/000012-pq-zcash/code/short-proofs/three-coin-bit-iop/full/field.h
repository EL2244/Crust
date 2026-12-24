// The fields K = GF(2^18), F = GF(2^(18 C)) and E = F[w]/(w^2 + w + nu), and the additive FFT over K.
#pragma once
#include <immintrin.h>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#ifndef C
#define C 6
#endif
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef __m512i Z;
constexpr int s = 18, c = C, f = s * c;
static_assert(c == 6 || c == 7, "F is GF(2^108) or GF(2^126)");
constexpr int FK = c == 6 ? 17 : 21; // F = GF(2)[t]/(t^f + t^FK + 1)
constexpr u32 KM = (1u << s) - 1;    // K = GF(2)[x]/(x^18 + x^7 + 1), with the basis beta_u = x^u

// Zeroed, 64-byte aligned storage, with room to read a vector past the end.
template <class T> struct Buf {
    T *p = nullptr;
    size_t n = 0;
    Buf() {}
    explicit Buf(size_t k) { reset(k); }
    Buf(const Buf &) = delete;
    ~Buf() { free(p); }
    void reset(size_t k) {
        free(p);
        p = nullptr;
        n = k;
        if (!k) return;
        size_t b = (k * sizeof(T) + 191) / 64 * 64;
        p = (T *)aligned_alloc(64, b);
        memset((void *)p, 0, b);
    }
    operator T *() const { return p; }
};
inline Z ld(const void *p) { return _mm512_loadu_si512(p); }
inline void st(void *p, Z v) { _mm512_storeu_si512(p, v); }
inline Z x3(Z a, Z b, Z d) { return _mm512_ternarylogic_epi64(a, b, d, 0x96); }

// ---- K
typedef u32 K;
inline K kred(u64 p) {
    u64 h = p >> s;
    p = (p & KM) ^ h ^ h << 7;
    h = p >> s;
    return (p & KM) ^ h ^ h << 7;
}
inline K kmul(K a, K b) {
    return kred(_mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi32_si128(a), _mm_cvtsi32_si128(b), 0)));
}
inline K kpow(K a, u64 n) {
    K r = 1;
    for (; n; n >>= 1, a = kmul(a, a))
        if (n & 1) r = kmul(r, a);
    return r;
}
inline K kinv(K a) {
    assert(a);
    return kpow(a, KM - 1);
}

// ---- F. An element is held as any 128-bit polynomial in its class; canon() gives the one of degree below f.
inline u64 products = 0; // products in F, counted as they are made
struct F {
    __m128i v;
    F() : v(_mm_setzero_si128()) {}
    F(__m128i x) : v(x) {}
    explicit F(u128 x) { memcpy(&v, &x, 16); }
    u128 canon() const {
        u128 a;
        memcpy(&a, &v, 16);
        u128 t = a >> f;
        return a ^ t << f ^ t << FK ^ t;
    }
    bool zero() const { return !canon(); }
};
constexpr u64 FR = (1ull << (128 - f)) | (1ull << (128 - f + FK)); // t^128 in F
inline F operator+(F a, F b) { return _mm_xor_si128(a.v, b.v); }
inline F &operator+=(F &a, F b) { return a = a + b; }
inline bool operator==(F a, F b) { return (a + b).zero(); }
inline F operator*(F a, F b) {
    products++;
    __m128i R = _mm_cvtsi64_si128(FR), lo = _mm_clmulepi64_si128(a.v, b.v, 0),
            hi = _mm_clmulepi64_si128(a.v, b.v, 0x11),
            m = _mm_clmulepi64_si128(a.v, b.v, 1) ^ _mm_clmulepi64_si128(a.v, b.v, 0x10);
    hi ^= _mm_srli_si128(m, 8);
    __m128i t = _mm_clmulepi64_si128(hi, R, 1);
    hi ^= _mm_srli_si128(t, 8);
    return lo ^ _mm_slli_si128(m ^ t, 8) ^ _mm_clmulepi64_si128(hi, R, 0);
}
inline F &operator*=(F &a, F b) { return a = a * b; }
const F ONE(u128(1));
inline F fpow(F a, u128 n) {
    F r = ONE;
    for (; n; n >>= 1, a *= a)
        if (n & 1) r *= a;
    return r;
}
inline F frob(F a, int k) {
    while (k--) a *= a;
    return a;
}
inline F finv(F a) {
    assert(!a.zero());
    return fpow(a, ((u128)1 << f) - 2);
}
inline void batch_inv(F *a, int n) {
    std::vector<F> p(n + 1);
    p[0] = ONE;
    for (int i = 0; i < n; i++) p[i + 1] = p[i] * a[i];
    F r = finv(p[n]);
    for (int i = n; i--;) {
        F t = r * p[i];
        r *= a[i];
        a[i] = t;
    }
}
inline F horner(const F *a, int n, F x) {
    F r;
    while (n--) r = r * x + a[n];
    return r;
}

// Four products at a time, added up before they are reduced.
struct Acc {
    Z lo = _mm512_setzero_si512(), hi = lo, m = lo;
    void add(Z a, Z b) {
        lo ^= _mm512_clmulepi64_epi128(a, b, 0);
        hi ^= _mm512_clmulepi64_epi128(a, b, 0x11);
        m = x3(m, _mm512_clmulepi64_epi128(a, b, 1), _mm512_clmulepi64_epi128(a, b, 0x10));
    }
    Z get() const {
        Z R = _mm512_set1_epi64(FR), h = hi ^ _mm512_bsrli_epi128(m, 8), t = _mm512_clmulepi64_epi128(h, R, 1);
        h ^= _mm512_bsrli_epi128(t, 8);
        return x3(lo, _mm512_bslli_epi128(m ^ t, 8), _mm512_clmulepi64_epi128(h, R, 0));
    }
};
inline __mmask8 tailmask(int n) { return n >= 4 ? 0xff : (1 << 2 * n) - 1; }
inline Z ldn(const F *p, int n) { return _mm512_maskz_loadu_epi64(tailmask(n), p); }
inline F fold4(Z v) {
    __m256i a = _mm512_castsi512_si256(v) ^ _mm512_extracti64x4_epi64(v, 1);
    return _mm256_castsi256_si128(a) ^ _mm256_extracti128_si256(a, 1);
}
inline F dot(const F *a, const F *b, int n) {
    products += n;
    Acc s_;
    for (int i = 0; i < n; i += 4) s_.add(ldn(a + i, n - i), ldn(b + i, n - i));
    return fold4(s_.get());
}
inline void vmul(F *o, const F *a, const F *b, int n) {
    products += n;
    for (int i = 0; i < n; i += 4) {
        Acc s_;
        s_.add(ldn(a + i, n - i), ldn(b + i, n - i));
        _mm512_mask_storeu_epi64(o + i, tailmask(n - i), s_.get());
    }
}
// o[v] = sum over i < nr of w[i] rows[i * stride + v], for v < n. Rows of weight zero are skipped.
inline void lincomb(F *o, const F *rows, size_t stride, const F *w, int nr, int n) {
    std::vector<int> ix;
    for (int i = 0; i < nr; i++)
        if (!w[i].zero()) ix.push_back(i);
    products += (u64)n * ix.size();
    for (int v = 0; v < n; v += 8) {
        Acc a, b;
        for (int i : ix) {
            Z k = _mm512_broadcast_i32x4(w[i].v);
            const F *r = rows + i * stride + v;
            a.add(ldn(r, n - v), k);
            if (v + 4 < n) b.add(ldn(r + 4, n - v - 4), k);
        }
        _mm512_mask_storeu_epi64(o + v, tailmask(n - v), a.get());
        if (v + 4 < n) _mm512_mask_storeu_epi64(o + v + 4, tailmask(n - v - 4), b.get());
    }
}

// K sits in F through a root of x^18 + x^7 + 1. The K-coordinates of an element of F are those in the basis 1, t, ...,
// t^(c-1).
inline F EMB[3][64], NU;
inline u128 TOK[16][256], FROMK[16][256];
inline F emb(K a) { return EMB[0][a & 63] + EMB[1][a >> 6 & 63] + EMB[2][a >> 12]; }
inline u128 apply(const u128 (*T)[256], u128 a) {
    u128 r = 0;
    for (int i = 0; i < (f + 7) / 8; i++) r ^= T[i][(u8)(a >> 8 * i)];
    return r;
}
inline u128 to_k(F a) { return apply(TOK, a.canon()); } // coordinate j in bits 18 j to 18 j + 17
inline F from_k(u128 a) { return F(apply(FROMK, a)); }
inline K coord(u128 a, int j) { return (K)(a >> s * j) & KM; }
inline bool in_subfield(F a, int d) { return frob(a, s * d) == a; } // lies in the subfield of degree d over K

// ---- E
struct E {
    F a, b;
    bool zero() const { return a.zero() && b.zero(); }
};
inline E operator+(E x, E y) { return {x.a + y.a, x.b + y.b}; }
inline E &operator+=(E &x, E y) { return x = x + y; }
inline E operator*(E x, F y) { return {x.a * y, x.b * y}; }
inline E operator*(E x, E y) {
    F p = x.a * y.a, q = x.b * y.b, r = (x.a + x.b) * (y.a + y.b);
    return {p + NU * q, r + p};
}

// ---- Vectors over K. A vector of 64 G lanes is three planes of 64 G bytes: bits 0-7, bits 8-15 and bits 16-17.
// A product with a constant is nine GF2P8AFFINE maps, whose matrices are linear in the constant.
alignas(64) inline u64 MT[3][64][16];
struct Mat {
    alignas(64) u64 m[16];
    explicit Mat(K k) {
        const u64 *a = MT[0][k & 63], *b = MT[1][k >> 6 & 63], *d = MT[2][k >> 12];
        st(m, x3(ld(a), ld(b), ld(d)));
        m[8] = a[8] ^ b[8] ^ d[8];
    }
};
#define AFF(x, i) _mm512_gf2p8affine_epi64_epi8(x, M[i], 0)
#define LOADM \
    Z M[9];   \
    for (int i = 0; i < 9; i++) M[i] = _mm512_set1_epi64(k.m[i]);
enum { ADD, BUTTERFLY, SCALE };
// ADD: d = b + k a. BUTTERFLY: the same, and o = a + d. SCALE: d = k a.
template <int mode> inline void kv(u8 *d, const u8 *b, const u8 *a, u8 *o, int G, const Mat &k) {
    LOADM int P = 64 * G;
    for (int g = 0; g < P; g += 64) {
        Z x = ld(a + g), y = ld(a + P + g), z = ld(a + 2 * P + g);
        Z r0 = x3(AFF(x, 0), AFF(y, 1), AFF(z, 2)), r1 = x3(AFF(x, 3), AFF(y, 4), AFF(z, 5)),
          r2 = x3(AFF(x, 6), AFF(y, 7), AFF(z, 8));
        if (mode != SCALE) r0 ^= ld(b + g), r1 ^= ld(b + P + g), r2 ^= ld(b + 2 * P + g);
        st(d + g, r0);
        st(d + P + g, r1);
        st(d + 2 * P + g, r2);
        if (mode == BUTTERFLY) st(o + g, r0 ^ x), st(o + P + g, r1 ^ y), st(o + 2 * P + g, r2 ^ z);
    }
}
inline void xor_into(u8 *d, const u8 *a, size_t n) {
    for (size_t i = 0; i < n; i += 64) st(d + i, ld(d + i) ^ ld(a + i));
}
inline K get(const u8 *v, int G, int l) { return v[l] | v[64 * G + l] << 8 | v[128 * G + l] << 16; }
inline void put(u8 *v, int G, int l, K x) {
    v[l] = x;
    v[64 * G + l] = x >> 8;
    v[128 * G + l] = x >> 16;
}
inline Z get16(const u8 *v, int G, int l) {
    auto L = [&](int o) { return _mm512_cvtepu8_epi32(_mm_loadu_si128((const __m128i *)(v + o + l))); };
    return x3(L(0), _mm512_slli_epi32(L(64 * G), 8), _mm512_slli_epi32(L(128 * G), 16));
}
inline void put16(u8 *v, int G, int l, Z x) {
    for (int i = 0; i < 3; i++)
        _mm_storeu_si128((__m128i *)(v + 64 * G * i + l), _mm512_cvtepi32_epi8(_mm512_srli_epi32(x, 8 * i)));
}
// out[o] += sum over i of A[o * ni + i] in[i], for vectors with G a multiple of 4.
inline void matvec(u8 *out, int no, const u8 *in, int ni, const K *A, int G) {
    int P = 64 * G;
    for (int g = 0; g < P; g += 256)
        for (int o = 0; o < no; o++) {
            u8 *d = out + (size_t)o * 3 * P + g;
            Z r[12];
            for (int j = 0; j < 12; j++) r[j] = ld(d + j / 4 * P + j % 4 * 64);
            for (int i = 0; i < ni; i++) {
                Mat k(A[(size_t)o * ni + i]);
                LOADM const u8 *a = in + (size_t)i * 3 * P + g;
#pragma GCC unroll 4
                for (int j = 0; j < 4; j++) {
                    Z x = ld(a + 64 * j), y = ld(a + P + 64 * j), z = ld(a + 2 * P + 64 * j);
                    r[j] = x3(r[j], AFF(x, 0), AFF(y, 1)) ^ AFF(z, 2);
                    r[4 + j] = x3(r[4 + j], AFF(x, 3), AFF(y, 4)) ^ AFF(z, 5);
                    r[8 + j] = x3(r[8 + j], AFF(x, 6), AFF(y, 7)) ^ AFF(z, 8);
                }
            }
            for (int j = 0; j < 12; j++) st(d + j / 4 * P + j % 4 * 64, r[j]);
        }
}

// ---- The additive FFT of Lin, Chung and Han on K, whose point with index i is the element with bit pattern i.
// With off = 1 the same calls treat a polynomial in z = x^2 + x, at the point z(2 i). The change from monomials is Gao
// and Mateer's.
inline K SH[s][s], DELTA[s];
inline K twiddle(int k, u32 idx) {
    K r = 0;
    for (; idx; idx &= idx - 1) r ^= SH[k][__builtin_ctz(idx)];
    return r;
}
struct Fft {
    int lg, G, off;
    size_t w; // size 2^lg, and w bytes for each vector
    Fft(int lg, int G, int off = 0) : lg(lg), G(G), off(off), w(192 * G) {}
    void taylor(u8 *a, size_t len, int k, size_t q,
                bool inv) const { // one pass over blocks of four quarters of q vectors
        for (size_t b = 0; b + 2 * q < len; b += 4 * q) {
            auto X = [&](size_t d, size_t r) {
                if (r < len) xor_into(a + d * w, a + r * w, (r + q < len ? q : len - r) * w);
            };
            if (!inv)
                X(b + 2 * q, b + 3 * q), X(b + q, b + 2 * q);
            else
                X(b + q, b + 2 * q), X(b + 2 * q, b + 3 * q);
        }
    }
    void scale(u8 *a, size_t len, int k, K d) const {
        if (d == 1) return;
        K p = d;
        for (size_t i = (size_t)1 << k; i < len; i += (size_t)1 << k, p = kmul(p, d)) {
            Mat m(p);
            for (size_t j = i; j < i + ((size_t)1 << k) && j < len; j++) kv<SCALE>(a + j * w, 0, a + j * w, 0, G, m);
        }
    }
    void from_monomial(u8 *a, size_t len) const {
        for (int k = 0; k < lg; k++) {
            scale(a, len, k, DELTA[k + off]);
            for (int j = lg - 2; j >= k; j--) taylor(a, len, k, (size_t)1 << j, false);
        }
    }
    void to_monomial(u8 *a, size_t len) const {
        for (int k = lg; k--;) {
            for (int j = k; j <= lg - 2; j++) taylor(a, len, k, (size_t)1 << j, true);
            scale(a, len, k, kinv(DELTA[k + off]));
        }
    }
    // Values at the points idx, ..., idx + 2^k - 1 of the polynomial whose first len coefficients are at a.
    void forward(u8 *d, const u8 *a, size_t len, int k, u32 idx) const {
        if (!k) {
            if (d != a) memcpy(d, a, w);
            return;
        }
        size_t h = (size_t)1 << (k - 1), n = len > h ? len - h : 0;
        Mat m(twiddle(k - 1 + off, idx << off));
        for (size_t i = 0; i < n; i++) kv<BUTTERFLY>(d + i * w, a + i * w, a + (h + i) * w, d + (h + i) * w, G, m);
        size_t l = len < h ? len : h;
        if (l > n) {
            memcpy(d + (h + n) * w, a + n * w, (l - n) * w);
            if (d != a) memcpy(d + n * w, a + n * w, (l - n) * w);
        }
        forward(d, d, l, k - 1, idx);
        forward(d + h * w, d + h * w, l, k - 1, idx + h);
    }
    void inverse(u8 *a, int k, u32 idx) const {
        if (!k) return;
        size_t h = (size_t)1 << (k - 1);
        inverse(a, k - 1, idx);
        inverse(a + h * w, k - 1, idx + h);
        Mat m(twiddle(k - 1 + off, idx << off));
        xor_into(a + h * w, a, h * w);
        for (size_t i = 0; i < h; i++) kv<ADD>(a + i * w, a + i * w, a + (h + i) * w, 0, G, m);
    }
    // Values at the 2^low points of the aligned block that holds idx, into d, which has room for 2^(lg-1) vectors.
    void at(u8 *d, const u8 *a, size_t len, u32 idx, int low) const {
        for (int k = lg; k > low; k--) {
            size_t h = (size_t)1 << (k - 1), n = len > h ? len - h : 0, l = len < h ? len : h;
            Mat m(twiddle(k - 1 + off, idx >> (k - 1) << (k - 1) << off));
            for (size_t i = 0; i < n; i++) kv<ADD>(d + i * w, a + i * w, a + (h + i) * w, 0, G, m);
            if (d != a) memcpy(d + n * w, a + n * w, (l - n) * w);
            a = d;
            len = l;
        }
        forward(d, d, len, low, idx >> low << low);
    }
};

inline void init_fields() {
    for (int j = 0; j < 3; j++)
        for (int v = 0; v < 64; v++)
            for (int i = 0; i < s; i++) {
                K col = kmul(v << 6 * j, 1u << i);
                for (int o = 0; o < s; o++)
                    if (col >> o & 1) MT[j][v][o / 8 * 3 + i / 8] |= 1ull << (8 * (7 - o % 8) + i % 8);
            }
    K b[s];
    for (int i = 0; i < s; i++) b[i] = 1u << i;
    for (int k = 0; k < s; k++) {
        DELTA[k] = b[k];
        K d = kinv(b[k]);
        for (int i = k; i < s; i++) {
            SH[k][i] = kmul(b[i], d);
            b[i] = kmul(SH[k][i], SH[k][i]) ^ SH[k][i];
        }
    }
    F t(u128(2)), root;
    for (u32 i = 0; root.zero(); i++) { // the norm of an element lies in K, and some power of it is a root
        F y = t + F(u128(i) << 2), n = ONE;
        for (int j = 0; j < c; j++, y = frob(y, s)) n *= y;
        F g = n;
        for (u32 k = 0; k < KM && !(g == ONE); k++, g *= n) {
            F g2 = g * g, g4 = g2 * g2, g16 = frob(g4, 2);
            if (g16 * g2 + g4 * g2 * g == ONE) {
                root = g;
                break;
            }
        }
    }
    u128 A[f], B[f], I[f];
    for (int j = 0; j < c; j++)
        for (int u = 0; u < s; u++) B[j * s + u] = A[j * s + u] = (fpow(root, u) * fpow(t, j)).canon();
    for (int i = 0; i < f; i++) I[i] = (u128)1 << i;
    for (int i = 0; i < f; i++) {
        int p = i;
        while (!(A[p] >> i & 1)) {
            p++;
            assert(p < f);
        }
        std::swap(A[p], A[i]);
        std::swap(I[p], I[i]);
        for (int r = 0; r < f; r++)
            if (r != i && (A[r] >> i & 1)) A[r] ^= A[i], I[r] ^= I[i];
    }
    for (int i = 0; i < f; i++)
        for (int v = 0; v < 256; v++)
            if (v >> i % 8 & 1) TOK[i / 8][v] ^= I[i], FROMK[i / 8][v] ^= B[i];
    for (int j = 0; j < 3; j++)
        for (int v = 0; v < 64; v++) EMB[j][v] = from_k((u128)v << 6 * j);
    for (int i = 0;; i++) { // w^2 + w + nu is irreducible when nu has trace 1
        F y = NU = F((u128)1 << i), tr;
        for (int j = 0; j < f; j++, y *= y) tr += y;
        if (tr == ONE) break;
    }
}
