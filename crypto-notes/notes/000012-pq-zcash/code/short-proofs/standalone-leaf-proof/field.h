// field.h: the fields F = GF(2^L), K = GF(2^KAPPA) and the 8x8 bit blocks that GFNI multiplies by.
// Needs AVX-512 with VBMI, GFNI and VPCLMULQDQ. The parameters come from sets.h.
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include "sets.h"

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m512i V;
typedef __m128i K;
#define AI static inline __attribute__((always_inline))
#define UNROLL _Pragma("GCC unroll 32")
#define UP(a, b) (((a) + (b) - 1) / (b) * (b))
#define KAPPA (L * D)
#define NP ((L + 7) / 8)          // byte planes of an element of F
#define FMASK ((1u << L) - 1)

AI V vld(const void *p) { return _mm512_loadu_si512(p); }
AI void vst(void *p, V a) { _mm512_storeu_si512(p, a); }
AI V vx(V a, V b) { return _mm512_xor_si512(a, b); }
AI V vx3(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
AI V vz(void) { return _mm512_setzero_si512(); }
AI V vq(u64 a) { return _mm512_set1_epi64(a); }
#define CL(a, b, i) _mm512_clmulepi64_epi128(a, b, i)
#define CL1(a, b, i) _mm_clmulepi64_si128(a, b, i)
static void *zalloc(size_t n) {
    void *p = mmap(0, n + 256, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);   // slack for vector loads
    if (p == MAP_FAILED) abort();
    return p;
}

// ---- K = GF(2)[g]/(g^KAPPA + KTAIL). Products are reduced modulo g^(128-KAPPA) times the modulus,
// so an element has several 128-bit forms when KAPPA < 128. kcan() gives the canonical one.
#define KRED ((u64)KTAIL << (128 - KAPPA))
AI K kx(K a, K b) { return _mm_xor_si128(a, b); }
AI K kz(void) { return _mm_setzero_si128(); }
AI K kint(u64 a) { return _mm_cvtsi64_si128(a); }
AI u64 klo(K a) { return _mm_cvtsi128_si64(a); }
AI u64 khi(K a) { return _mm_extract_epi64(a, 1); }
AI K kmake(u64 lo, u64 hi) { return _mm_set_epi64x(hi, lo); }
AI K kred(K lo, K mid, K hi) {
    K r = kint(KRED);
    mid = kx(mid, CL1(hi, r, 0x01));
    hi = kx(hi, _mm_bsrli_si128(mid, 8));
    return kx(kx(lo, _mm_bslli_si128(mid, 8)), CL1(hi, r, 0x00));
}
#ifdef COUNT
static u64 products;   // products in K, squarings left out
#define COUNTED(n) (products += n)
#else
#define COUNTED(n) ((void)0)
#endif
AI K kmul(K a, K b) { return COUNTED(1), kred(CL1(a, b, 0x00), kx(CL1(a, b, 0x01), CL1(a, b, 0x10)), CL1(a, b, 0x11)); }
AI K ksq(K a) { return kred(CL1(a, a, 0x00), kz(), CL1(a, a, 0x11)); }
AI K kcan(K a) {
#if KAPPA < 128
    u64 t = khi(a) >> (KAPPA - 64);
    return kx(kx(a, kmake(0, t << (KAPPA - 64))), CL1(kint(t), kint(KTAIL), 0));
#else
    return a;
#endif
}
AI int kiszero(K a) { a = kcan(a); return _mm_test_all_zeros(a, a); }
AI int keq(K a, K b) { return kiszero(kx(a, b)); }
static K kfrob(K a, int n) { while (n-- > 0) a = ksq(a); return a; }
static K kfrobinv(K a, int n) { return kfrob(a, (KAPPA - n) % KAPPA); }
static K kinv(K a) {   // a^(2^KAPPA - 2) by Itoh and Tsujii's chain; b = a^(2^k - 1)
    int n = KAPPA - 1, k = 1, bit = 31 - __builtin_clz(n);
    K b = a;
    while (bit--) {
        b = kmul(kfrob(b, k), b), k *= 2;
        if (n >> bit & 1) b = kmul(ksq(b), a), k++;
    }
    return ksq(b);
}
// Four elements at once, and sums of products that are reduced once.
typedef struct { V lo, mid, hi; } Acc;
AI Acc acc0(void) { return (Acc){vz(), vz(), vz()}; }
AI void mac(Acc *s, V a, V b) {
    COUNTED(4);
    s->lo = vx(s->lo, CL(a, b, 0x00)), s->hi = vx(s->hi, CL(a, b, 0x11));
    s->mid = vx3(s->mid, CL(a, b, 0x01), CL(a, b, 0x10));
}
AI V vred(Acc s) {
    V r = vq(KRED), mid = vx(s.mid, CL(s.hi, r, 0x01)), hi = vx(s.hi, _mm512_bsrli_epi128(mid, 8));
    return vx3(s.lo, _mm512_bslli_epi128(mid, 8), CL(hi, r, 0x00));
}
AI V vmul(V a, V b) { Acc s = {CL(a, b, 0x00), vx(CL(a, b, 0x01), CL(a, b, 0x10)), CL(a, b, 0x11)}; return COUNTED(4), vred(s); }
AI V vsq(V a) { Acc s = {CL(a, a, 0x00), vz(), CL(a, a, 0x11)}; return vred(s); }
AI V vk(K a) { return _mm512_broadcast_i32x4(a); }
AI K vsum(V a) {
    __m256i b = _mm256_xor_si256(_mm512_castsi512_si256(a), _mm512_extracti64x4_epi64(a, 1));
    return kx(_mm256_castsi256_si128(b), _mm256_extracti128_si256(b, 1));
}
AI V vldn(const K *p, long n) { return n >= 4 ? vld(p) : _mm512_maskz_loadu_epi64((1u << 2 * n) - 1, p); }
AI void vstn(K *p, V a, long n) { if (n >= 4) vst(p, a); else _mm512_mask_storeu_epi64(p, (1u << 2 * n) - 1, a); }
static K kdot(const K *a, const K *b, long n) {
    Acc s = acc0();
    for (long i = 0; i < n; i += 4) mac(&s, vldn(a + i, n - i), vldn(b + i, n - i));
    return vsum(vred(s));
}
static void kaxpy(K *y, const K *x0, K c, const K *x, long n) {   // y = x0 + c x
    V cv = vk(c);
    for (long i = 0; i < n; i += 4) vstn(y + i, vx(vldn(x0 + i, n - i), vmul(cv, vldn(x + i, n - i))), n - i);
}
static void subsets(K *t, const K *a, int n) {   // t[s] = sum of a[i] over the bits i of s
    t[0] = kz();
    for (int i = 0; i < n; i++)
        for (int s = 0; s < 1 << i; s++) t[s | 1 << i] = kx(t[s], a[i]);
}
static void eqtable(K *e, const K *tau, int n) {   // e[j] = eq(tau, j), with tau[i] for bit i of j
    e[0] = kint(1);
    for (int i = 0; i < n; i++)
        for (int j = 0; j < 1 << i; j++) e[j | 1 << i] = kmul(e[j], tau[i]), e[j] = kx(e[j], e[j | 1 << i]);
}

// ---- F = GF(2)[x]/fpoly, where fpoly is the minimal polynomial of an element of K (field_init).
static struct {
    u64 poly, mu;
    K emb[NP][256];                 // F -> K, by bytes
    u64 mat[NP][256][NP * NP];      // blocks of "multiply by c", by bytes of c
} FT __attribute__((aligned(64)));
AI u32 fred(u64 p) {   // Barrett reduction of a product of degree below 2L-1
    u64 q = klo(CL1(kint(p >> L), kint(FT.mu), 0)) >> L;
    return (p ^ klo(CL1(kint(q), kint(FT.poly), 0))) & FMASK;
}
AI u32 fmul(u32 a, u32 b) { return fred(klo(CL1(kint(a), kint(b), 0))); }
static u32 finv(u32 a) {
    u32 r = a;
    for (int i = 0; i < L - 2; i++) r = fmul(fmul(r, r), a);
    return fmul(r, r);
}
AI K femb(u32 c) {
    K r = FT.emb[0][c & 255];
    UNROLL for (int p = 1; p < NP; p++) r = kx(r, FT.emb[p][c >> 8 * p & 255]);
    return r;
}
// The GFNI block of a map whose values at eight input bits are the bytes of w.
AI u64 block(u64 w) {
    return klo(_mm_gf2p8affine_epi64_epi8(kint(0x0102040810204080ull), kint(__builtin_bswap64(w)), 0));
}
// blk[p * ni + q] maps input plane q to output plane p; img holds the value at each input bit, "stride" bytes apart.
static void blocks(u64 *blk, int no, int ni, const u8 *img, int stride) {
    for (int p = 0; p < no; p++)
        for (int q = 0; q < ni; q++) {
            u64 w = 0;
            for (int u = 0; u < 8; u++) w |= (u64)img[(8 * q + u) * stride + p] << 8 * u;
            blk[p * ni + q] = block(w);
        }
}
AI V aff(V x, u64 b) {
    V m = vq(b);
#ifdef __clang__
    __asm__("" : "+v"(m));   // keeps the matrix in a register: clang 18 gave wrong results with a broadcast from memory
#endif
    return _mm512_gf2p8affine_epi64_epi8(x, m, 0);
}
typedef struct { u64 b[NP * NP]; } FMat;
AI FMat fmat(u32 c) {
    FMat m;
    UNROLL for (int i = 0; i < NP * NP; i++) {
        m.b[i] = FT.mat[0][c & 255][i];
        UNROLL for (int p = 1; p < NP; p++) m.b[i] ^= FT.mat[p][c >> 8 * p & 255][i];
    }
    return m;
}
AI void fmac(V *y, const FMat *m, const V *x) {   // y += c x on 64 elements in NP planes
    UNROLL for (int p = 0; p < NP; p++) {
        y[p] = vx3(y[p], aff(x[0], m->b[p * NP]), aff(x[1], m->b[p * NP + 1]));
        if (NP > 2) y[p] = vx(y[p], aff(x[NP - 1], m->b[p * NP + NP - 1]));
    }
}
// y += c x for vectors of 64 n elements whose planes lie ys and xs bytes apart
AI void paxpy(u8 *y, long ys, u32 c, const u8 *x, long xs, int n) {
    FMat m = fmat(c);
    for (int i = 0; i < n; i++) {
        V a[NP], b[NP];
        UNROLL for (int p = 0; p < NP; p++) a[p] = vld(y + p * ys + 64 * i), b[p] = vld(x + p * xs + 64 * i);
        fmac(a, &m, b);
        UNROLL for (int p = 0; p < NP; p++) vst(y + p * ys + 64 * i, a[p]);
    }
}
AI u32 pget(const u8 *v, long s, long i) {
    u32 c = 0;
    UNROLL for (int p = 0; p < NP; p++) c |= (u32)v[p * s + i] << 8 * p;
    return c;
}
AI void pset(u8 *v, long s, long i, u32 c) { UNROLL for (int p = 0; p < NP; p++) v[p * s + i] = c >> 8 * p; }

// ---- Transposes, and GF(2)-linear maps on 64 values at a time.
AI void tr4(V *o, V a, V b, V c, V d) {   // 4x4 words inside each 128-bit lane
    V p = _mm512_unpacklo_epi32(a, b), q = _mm512_unpackhi_epi32(a, b);
    V r = _mm512_unpacklo_epi32(c, d), s = _mm512_unpackhi_epi32(c, d);
    o[0] = _mm512_unpacklo_epi64(p, r), o[1] = _mm512_unpackhi_epi64(p, r);
    o[2] = _mm512_unpacklo_epi64(q, s), o[3] = _mm512_unpackhi_epi64(q, s);
}
AI void tr16(V *o, const V *a) {   // 16x16 words
    V b[16];
    UNROLL for (int i = 0; i < 16; i += 4) tr4(b + i, a[i], a[i + 1], a[i + 2], a[i + 3]);
    UNROLL for (int j = 0; j < 4; j++) {
        V p = _mm512_shuffle_i32x4(b[j], b[4 + j], 0x88), q = _mm512_shuffle_i32x4(b[j], b[4 + j], 0xdd);
        V r = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0x88), s = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0xdd);
        o[j] = _mm512_shuffle_i32x4(p, r, 0x88), o[4 + j] = _mm512_shuffle_i32x4(q, s, 0x88);
        o[8 + j] = _mm512_shuffle_i32x4(p, r, 0xdd), o[12 + j] = _mm512_shuffle_i32x4(q, s, 0xdd);
    }
}
static u8 PERM[4][64] __attribute__((aligned(64)));   // byte orders for to_planes, from_planes and bit_columns
AI void to_planes(V *pl, const K *e) {   // plane p holds byte p of 64 elements
    V a[16];
    UNROLL for (int i = 0; i < 16; i++) a[i] = _mm512_permutexvar_epi8(vld(PERM[0]), vld(e + 4 * i));
    tr16(pl, a);
}
AI void from_planes(K *e, const V *pl) {
    V a[16];
    tr16(a, pl);
    UNROLL for (int i = 0; i < 16; i++) vst(e + 4 * i, _mm512_permutexvar_epi8(vld(PERM[1]), a[i]));
}
static void plane_map(V *out, int no, const u64 *blk, const V *in, int ni) {   // ni is even
    for (int p = 0; p < no; p++) {
        V s = vz();
        for (int q = 0; q < ni; q += 2) s = vx3(s, aff(in[q], blk[p * ni + q]), aff(in[q + 1], blk[p * ni + q + 1]));
        out[p] = s;
    }
}
static void kmap(K *out, const u64 *blk, const K *in, long n) {   // both arrays have room for UP(n, 64)
    V a[16], b[16];
    for (long i = 0; i < n; i += 64) to_planes(a, in + i), plane_map(b, 16, blk, a, 16), from_planes(out + i, b);
}
// out[k] = sum over b < 128 of (bit k of in[b]) * img[b], where blk holds the blocks of img
static void bit_columns(K *out, const u64 *blk, const K *in) {
    V t[2][16], o[16];
    for (int g = 0; g < 16; g++)
        UNROLL for (int h = 0; h < 2; h++)
            t[h][g] = _mm512_gf2p8affine_epi64_epi8(vq(0x8040201008040201ull),
                _mm512_permutex2var_epi8(vld(in + 8 * g), vld(PERM[2 + h]), vld(in + 8 * g + 4)), 0);
    for (int h = 0; h < 2; h++) plane_map(o, 16, blk, t[h], 16), from_planes(out + 64 * h, o);
}
// Inverts an n x n bit matrix whose rows have w 64-bit words. Returns 0 if it is singular.
static int bit_inverse(u64 *inv, u64 *a, int n, int w) {
    memset(inv, 0, 8l * n * w);
    for (int i = 0; i < n; i++) inv[i * w + i / 64] = 1ull << i % 64;
    for (int c = 0; c < n; c++) {
        int p = c;
        while (p < n && !(a[p * w + c / 64] >> c % 64 & 1)) p++;
        if (p == n) return 0;
        for (int j = 0; j < w && p != c; j++) a[c * w + j] ^= a[p * w + j], inv[c * w + j] ^= inv[p * w + j];
        for (int i = 0; i < n; i++)
            if (i != c && a[i * w + c / 64] >> c % 64 & 1)
                for (int j = 0; j < w; j++) a[i * w + j] ^= a[c * w + j], inv[i * w + j] ^= inv[c * w + j];
    }
    return 1;
}
static int degree_is(K a, int step, int d) {   // a generates an extension of degree d of GF(2^step)
    for (int p = 2; p <= d; p++)
        if (d % p == 0 && keq(kfrob(a, step * (d / p)), a)) return 0;
    return 1;
}
static void field_init(void) {
    for (int i = 0; i < 64; i++) {
        PERM[0][i] = i % 4 * 16 + i / 4, PERM[1][i] = i % 16 * 4 + i / 16;
        PERM[2][i] = (7 - i % 8) * 16 + i / 8, PERM[3][i] = PERM[2][i] + 8;
    }
    K y;
    for (u64 c = 2;; c++) {   // the first norm N(c) that has degree L
        y = kint(1);
        for (int i = 0; i < D; i++) y = kmul(y, kfrob(kint(c), L * i));
        if (degree_is(y, 1, L)) break;
    }
    K m[L + 1] = {kint(1)}, r = y, pw[8 * NP] = {kint(1)};
    for (int i = 0; i < L; i++, r = ksq(r))
        for (int j = i + 1; j >= 0; j--) m[j] = kx(kmul(m[j], r), j ? m[j - 1] : kz());
    FT.poly = FT.mu = 0;
    for (int j = 0; j <= L; j++) FT.poly |= klo(kcan(m[j])) << j;
    u64 rem = 1ull << 2 * L;
    for (int j = L; j >= 0; j--)
        if (rem >> (L + j) & 1) FT.mu |= 1ull << j, rem ^= FT.poly << j;
    for (int i = 1; i < L; i++) pw[i] = kmul(pw[i - 1], y);
    for (int p = 0; p < NP; p++) {
        subsets(FT.emb[p], pw + 8 * p, 8);
        for (int i = 0; i < 8 && 8 * p + i < L; i++) {
            u32 img[8 * NP] = {0};
            u64 b[NP * NP];
            for (int u = 0; u < L; u++) img[u] = fmul(1u << (8 * p + i), 1u << u);
            blocks(b, NP, NP, (u8 *)img, 4);
            for (int s = 0; s < 1 << i; s++)
                for (int j = 0; j < NP * NP; j++) FT.mat[p][s | 1 << i][j] = FT.mat[p][s][j] ^ b[j];
        }
    }
}
