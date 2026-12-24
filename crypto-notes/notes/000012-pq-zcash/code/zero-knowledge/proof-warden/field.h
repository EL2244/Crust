// GF(2^256) = F2[x]/(x^256+x^10+x^5+x^2+1) and GF(2^64) = F2[x]/(x^64+x^4+x^3+x+1), with AVX-512 and VPCLMULQDQ.
#include <immintrin.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m256i F;
typedef struct {
    u64 mul, sq, mulx, add, b3, b2, cap, tr;
} Count; // operations of one party
static Count *ct;
#define I static inline __attribute__((always_inline))
#define ZERO _mm256_setzero_si256()
#define ONE _mm256_set_epi64x(0, 0, 0, 1)
I F add(F a, F b) { return _mm256_xor_si256(a, b); }
I int iszero(F a) { return _mm256_testz_si256(a, a); }
I int same(F a, F b) { return iszero(add(a, b)); }
I F pick(int bit, F a) { return _mm256_and_si256(a, _mm256_set1_epi64x(-(int64_t)bit)); }
I F ld(const void *p) { return _mm256_loadu_si256(p); }
I void st(void *p, F a) { _mm256_storeu_si256(p, a); }

// An unreduced sum of products: the 16 word products of each, in four 128-bit lanes.
typedef struct {
    __m512i lo, mid, hi;
} Acc;
#define ACC0 ((Acc){_mm512_setzero_si512(), _mm512_setzero_si512(), _mm512_setzero_si512()})
I void mac(Acc *s, F a, F b) {
    __m512i A = _mm512_broadcast_i64x4(a), B = _mm512_castsi256_si512(b);
    B = _mm512_shuffle_i64x2(B, B, 0x50);
    s->lo = _mm512_xor_si512(s->lo, _mm512_clmulepi64_epi128(A, B, 0x00));
    s->mid =
        _mm512_ternarylogic_epi64(s->mid, _mm512_clmulepi64_epi128(A, B, 0x01), _mm512_clmulepi64_epi128(A, B, 0x10), 0x96);
    s->hi = _mm512_xor_si512(s->hi, _mm512_clmulepi64_epi128(A, B, 0x11));
}
I F fold(F l, F h) { // l + x^256 h
    const F c = _mm256_set1_epi64x(0x425);
    F e = _mm256_clmulepi64_epi128(h, c, 0x00),
      o = _mm256_permute4x64_epi64(_mm256_clmulepi64_epi128(h, c, 0x01), 0x93);
    __m128i t = _mm_clmulepi64_si128(_mm256_castsi256_si128(o), _mm256_castsi256_si128(c), 0x00);
    return _mm256_ternarylogic_epi64(add(l, e), _mm256_maskz_mov_epi64(14, o), _mm256_zextsi128_si256(t), 0x96);
}
I F red(Acc s) {
    __m512i L = _mm512_xor_si512(s.lo, _mm512_bslli_epi128(s.mid, 8)),
            H = _mm512_xor_si512(s.hi, _mm512_bsrli_epi128(s.mid, 8));
    // lanes sit at 128-bit offsets 0, 1, 1, 2 (L) and 1, 2, 2, 3 (H)
    __m512i r = _mm512_ternarylogic_epi64(_mm512_maskz_shuffle_i64x2(0x3f, L, L, 0x34), _mm512_maskz_shuffle_i64x2(0xfc, H, H, 0xd0),
    _mm512_maskz_permutex2var_epi64(0x3c, L, _mm512_set_epi64(0, 0, 13, 12, 5, 4, 0, 0), H), 0x96);
    return fold(_mm512_castsi512_si256(r), _mm512_extracti64x4_epi64(r, 1));
}
I F mul0(F a, F b) {
    Acc s = ACC0;
    mac(&s, a, b);
    return red(s);
} // not counted: loops count in bulk
I F mul(F a, F b) {
    ct->mul++;
    return mul0(a, b);
}
// Four products by one element, one in each 128-bit lane, by Karatsuba on halves
typedef __m512i Z;
typedef struct {
    Z l, h, m;
} By;
I By by(F b) {
    Z l = _mm512_broadcast_i32x4(_mm256_castsi256_si128(b)), h = _mm512_broadcast_i32x4(_mm256_extracti128_si256(b, 1));
    return (By){l, h, l ^ h};
}
#define CL _mm512_clmulepi64_epi128
#define X3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
I void mul4(F *o, const F *a, By b) {
    const Z c = _mm512_set1_epi64(0x425);
    Z p = _mm512_loadu_si512(a), q = _mm512_loadu_si512(a + 2), l = _mm512_shuffle_i64x2(p, q, 0x88),
      h = _mm512_shuffle_i64x2(p, q, 0xdd), m = l ^ h;
    Z l0 = CL(l, b.l, 0x00), l1 = CL(l, b.l, 0x01) ^ CL(l, b.l, 0x10), l2 = CL(l, b.l, 0x11), h0 = CL(h, b.h, 0x00),
      h1 = CL(h, b.h, 0x01) ^ CL(h, b.h, 0x10), h2 = CL(h, b.h, 0x11);
    Z m0 = X3(CL(m, b.m, 0x00), l0, h0), m1 = X3(CL(m, b.m, 0x01), CL(m, b.m, 0x10), l1) ^ h1, m2 = X3(CL(m, b.m, 0x11), l2, h2);
    // terms at 64-bit offsets 0 to 6: l0, l1, l2 + m0, m1, m2 + h0, h1, h2. Offsets 4 to 7 are folded.
    Z r2 = X3(m2, h0, _mm512_bsrli_epi128(m1, 8)) ^ _mm512_bslli_epi128(h1, 8), r3 = h2 ^ _mm512_bsrli_epi128(h1, 8),
                                                                             t = CL(r3, c, 0x01);
    l1 ^= CL(r2, c, 0x01);
    m1 ^= t;
    Z r0 = X3(l0, CL(r2, c, 0x00), CL(t, c, 0x01)) ^ _mm512_bslli_epi128(l1, 8),
                    r1 = X3(l2, m0, CL(r3, c, 0x00)) ^ _mm512_alignr_epi8(m1, l1, 8);
    _mm512_storeu_si512(o, _mm512_permutex2var_epi64(r0, _mm512_set_epi64(11, 10, 3, 2, 9, 8, 1, 0), r1));
    _mm512_storeu_si512(o + 2, _mm512_permutex2var_epi64(r0, _mm512_set_epi64(15, 14, 7, 6, 13, 12, 5, 4), r1));
}
static void muladd(F *o, const F *x, const F *a, F w, size_t n) { // o = x + w a
    By b = by(w);
    size_t i = 0;
    F t[4];
    for (; i + 4 <= n; i += 4) {
        mul4(t, a + i, b);
        for (int k = 0; k < 4; k++) o[i + k] = add(x[i + k], t[k]);
    }
    for (; i < n; i++) o[i] = add(x[i], mul0(w, a[i]));
}
I F sq0(F a) {
    F e = _mm256_clmulepi64_epi128(a, a, 0x00), o = _mm256_clmulepi64_epi128(a, a, 0x11);
    return fold(_mm256_permute2x128_si256(e, o, 0x20), _mm256_permute2x128_si256(e, o, 0x31));
}
I F sq(F a) {
    ct->sq++;
    return sq0(a);
}
I F mulx(F a) {
    F c = _mm256_permute4x64_epi64(_mm256_srli_epi64(a, 63), 0x93);
    return add(_mm256_slli_epi64(a, 1), _mm256_mul_epu32(c, _mm256_set_epi64x(1, 1, 1, 0x425)));
}
static F frob(F a, int k) {
    while (k--) a = sq(a);
    return a;
}
static F horner(const F *f, size_t K, F y) {
    F r = ZERO;
    ct->mul += K;
    while (K--) r = add(mul0(r, y), f[K]);
    return r;
}

// out[b] has bit i equal to bit b of in[i], for 256 elements
static void transpose(F *out, F *a) {
    static const u64 m[6] = {0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
                             0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff};
    ct->tr++;
    for (int k = 5; k >= 0; k--) {
        int h = 1 << k;
        F clear = _mm256_set1_epi64x(m[k]);
        for (int p = 0; p < 128; p++) {
            F *lo = a + p + (p & -h), d = _mm256_and_si256(add(_mm256_srli_epi64(lo[0], h), lo[h]), clear);
            lo[0] = add(lo[0], _mm256_slli_epi64(d, h));
            lo[h] = add(lo[h], d);
        }
    }
    for (int i = 0; i < 64; i++) {
        F p = _mm256_unpacklo_epi64(a[i], a[64 + i]), q = _mm256_unpackhi_epi64(a[i], a[64 + i]);
        F r = _mm256_unpacklo_epi64(a[128 + i], a[192 + i]), s = _mm256_unpackhi_epi64(a[128 + i], a[192 + i]);
        out[i] = _mm256_permute2x128_si256(p, r, 0x20);
        out[64 + i] = _mm256_permute2x128_si256(q, s, 0x20);
        out[128 + i] = _mm256_permute2x128_si256(p, r, 0x31);
        out[192 + i] = _mm256_permute2x128_si256(q, s, 0x31);
    }
}

// y = d + k + T s over GF(2^64), with (T s)_i the sum of T_{i+l} s_l: nd words of digest, ns of salt
static void hankel(u64 *y, const u64 *d, const u64 *k, const u64 *T, const u64 *s, int nd, int ns) {
    const __m128i c = _mm_set_epi64x(0, 0x1b);
    ct->cap += nd * ns;
    for (int i = 0; i < nd; i++) {
        __m128i a = _mm_setzero_si128();
        for (int l = 0; l < ns; l++)
            a = _mm_xor_si128(
                a, _mm_clmulepi64_si128(_mm_loadl_epi64((void *)(T + i + l)), _mm_loadl_epi64((void *)(s + l)), 0));
        __m128i h = _mm_clmulepi64_si128(a, c, 0x01);
        y[i] = d[i] ^ k[i] ^ _mm_cvtsi128_si64(_mm_ternarylogic_epi64(a, h, _mm_clmulepi64_si128(h, c, 0x01), 0x96));
    }
}

// Public constants: a Cantor basis (beta_0 = 1, beta_i^2 + beta_i = beta_{i-1}), and the basis omega whose trace dual
// is 1, x, x^2, ...
static F beta[64], omega[256];
static int bit(F a, int i) {
    u64 w[4];
    st(w, a);
    return w[i >> 6] >> (i & 63) & 1;
}
static F unit(int i) {
    u64 w[4] = {0};
    w[i >> 6] = 1ull << (i & 63);
    return ld(w);
}
static void eliminate(F *row, F *tag, int *piv) { // reduced echelon form; tag records the combinations
    for (int i = 0; i < 256; i++) {
        piv[i] = -1;
        for (int b = 0; b < 256 && piv[i] < 0; b++)
            if (bit(row[i], b)) piv[i] = b;
        if (piv[i] >= 0)
            for (int k = 0; k < 256; k++)
                if (k != i && bit(row[k], piv[i])) row[k] = add(row[k], row[i]), tag[k] = add(tag[k], tag[i]);
    }
}
static void field_init(void) {
    static F row[256], tag[256];
    static int piv[256];
    static u8 tr[511];
    for (int i = 0; i < 256; i++) tag[i] = unit(i), row[i] = add(sq0(tag[i]), tag[i]);
    eliminate(row, tag, piv);
    beta[0] = ONE;
    for (int k = 1; k < 64; k++) {
        beta[k] = ZERO;
        for (int i = 0; i < 256; i++)
            if (piv[i] >= 0 && bit(beta[k - 1], piv[i])) beta[k] = add(beta[k], tag[i]);
    }
    F y = ONE;
    for (int e = 0; e < 511; e++, y = mulx(y)) {
        F s = ZERO, p = y;
        for (int l = 0; l < 256; l++) s = add(s, p), p = sq0(p);
        tr[e] = bit(s, 0);
    }
    for (int i = 0; i < 256; i++) {
        tag[i] = unit(i);
        row[i] = ZERO;
        for (int b = 0; b < 256; b++)
            if (tr[i + b]) row[i] = add(row[i], unit(b));
    }
    eliminate(row, tag, piv);
    for (int i = 0; i < 256; i++) omega[piv[i]] = tag[i];
}

// Reed-Solomon evaluation by the additive FFT of Lin, Chung and Han. Point p of a domain of 2^m points is span(2^m +
// p).
static F span(u64 u) {
    F r = ZERO;
    for (; u; u &= u - 1) r = add(r, beta[__builtin_ctzll(u)]);
    return r;
}
static void to_novel(F *a,
                     int m) { // monomial coefficients to the basis of products of subspace polynomials; additions only
    for (int i = m - 1; i > 0; i--) {
        size_t h = (size_t)1 << i;
        int nt = 0;
        size_t back[64];
        for (int j = 0; j < i; j++)
            if ((j & i) == j) back[nt++] = h - ((size_t)1 << j);
        ct->add += ((size_t)nt << m) / 2;
        for (size_t o = 0; o >> m == 0; o += 2 * h)
            for (size_t d = o + 2 * h; d-- > o + h;)
                for (int k = 0; k < nt; k++) a[d - back[k]] = add(a[d - back[k]], a[d]);
    }
}
static void fft(F *a, int m, u64 base) { // all 2^m values on the coset that starts at index base
    ct->mul += ((size_t)m << m) / 2;
    ct->add += (size_t)m << m;
    for (int i = m - 1; i >= 0; i--) {
        size_t h = (size_t)1 << i;
        for (size_t o = 0; o >> m == 0; o += 2 * h) {
            F w = span((base + o) >> i);
            muladd(a + o, a + o, a + o + h, w, h);
            for (size_t d = o; d < o + h; d++) a[d + h] = add(a[d + h], a[d]);
        }
    }
}
// Values on the listed blocks of 2^j points only; blocks are sorted, lie in this coset and are named by their first
// index. tmp has 2^m elements.
static F *fft_blocks(F *out, const F *a, int m, u64 base, int j, const u64 *blk, int nb, F *tmp) {
    if (!nb) return out;
    if (m == j) {
        memcpy(out, a, sizeof(F) << j);
        fft(out, j, base);
        return out + ((size_t)1 << j);
    }
    size_t h = (size_t)1 << (m - 1);
    int nl = 0;
    F w = span(base >> (m - 1));
    while (nl < nb && blk[nl] < base + h) nl++;
    ct->mul += h;
    ct->add += 2 * h;
    muladd(tmp, a, a + h, w, h);
    out = fft_blocks(out, tmp, m - 1, base, j, blk, nl, tmp + h);
    if (nl < nb) {
        for (size_t d = 0; d < h; d++) tmp[d] = add(tmp[d], a[d + h]);
        out = fft_blocks(out, tmp, m - 1, base + h, j, blk + nl, nb - nl, tmp + h);
    }
    return out;
}
