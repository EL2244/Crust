/* SHAKE256 (FIPS 202), small and portable.  On x86-64 with BMI2, -DSHAKE256_TARGET='"avx2"' (or "avx512vl") lets gcc and clang use
 * these instructions: shake256_many then hashes SHAKE256_LANES strings (4 if not given) in vector registers.
 * With AVX-512VL, -DSHAKE256_WIDTH=256 or 128 keeps a single state in registers of that width. */
#ifndef FASTP_SHAKE256_H
#define FASTP_SHAKE256_H
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#ifndef __ARM_FEATURE_BTI_DEFAULT
#define SHAKE256_INLINE static inline
#define SHAKE256_STATIC static
#else /* with branch targets enforced, every function keeps its landing pad */
#define SHAKE256_INLINE static inline __attribute__((always_inline))
#if defined(__clang__) && defined(__ELF__)
#define SHAKE256_STATIC static __attribute__((used, section(".text")))
#elif defined(__clang__)
#define SHAKE256_STATIC static __attribute__((used))
#else
#define SHAKE256_STATIC static __attribute__((used, noclone))
#endif
#endif

#define SHAKE256_RATE 136
/* block: what waits to be absorbed; at: how much of it is there, later how much of the rate has been squeezed */
typedef struct { uint64_t a[30]; uint8_t block[SHAKE256_RATE]; size_t at; } shake256;

#ifdef SHAKE256_TARGET
#define SHAKE256_FOR __attribute__((target("bmi,bmi2")))
#else
#define SHAKE256_FOR
#endif

static const uint64_t shake256_rc[24] = {
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};

/* One round from a to e, plane by plane; words of type T. */
#define ROL(x, n) ((x) << (n) | (x) >> (64 - (n)))
#define PARITY(a, x) (a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20])
#define TAKE(a, from, n) ROL(a[from] ^ d[from % 5], n)
#define PLANE(T, e, y, u, v, w, x, z) { T b0 = u, b1 = v, b2 = w, b3 = x, b4 = z; \
    e[y] = b0 ^ (~b1 & b2), e[y + 1] = b1 ^ (~b2 & b3), e[y + 2] = b2 ^ (~b3 & b4), e[y + 3] = b3 ^ (~b4 & b0), e[y + 4] = b4 ^ (~b0 & b1); }
#define ROUND(T, a, e, r) { \
    T c0 = PARITY(a, 0), c1 = PARITY(a, 1), c2 = PARITY(a, 2), c3 = PARITY(a, 3), c4 = PARITY(a, 4); \
    T d[5] = {c4 ^ ROL(c1, 1), c0 ^ ROL(c2, 1), c1 ^ ROL(c3, 1), c2 ^ ROL(c4, 1), c3 ^ ROL(c0, 1)}; \
    PLANE(T, e, 0, a[0] ^ d[0], TAKE(a, 6, 44), TAKE(a, 12, 43), TAKE(a, 18, 21), TAKE(a, 24, 14)) \
    PLANE(T, e, 5, TAKE(a, 3, 28), TAKE(a, 9, 20), TAKE(a, 10, 3), TAKE(a, 16, 45), TAKE(a, 22, 61)) \
    PLANE(T, e, 10, TAKE(a, 1, 1), TAKE(a, 7, 6), TAKE(a, 13, 25), TAKE(a, 19, 8), TAKE(a, 20, 18)) \
    PLANE(T, e, 15, TAKE(a, 4, 27), TAKE(a, 5, 36), TAKE(a, 11, 10), TAKE(a, 17, 15), TAKE(a, 23, 56)) \
    PLANE(T, e, 20, TAKE(a, 2, 62), TAKE(a, 8, 55), TAKE(a, 14, 39), TAKE(a, 15, 41), TAKE(a, 21, 2)) \
    e[0] ^= shake256_rc[r]; }
#define PERMUTE(T, a) for (int r = 0; r < 24; r += 2) { T e[25]; ROUND(T, a, e, r) ROUND(T, e, a, r + 1) }

/* Frames can pass a page in unoptimised builds, and with eight lanes in 256-bit registers.  Then the pages are touched in order first, so that no frame jumps a guard page. */
__attribute__((noinline, unused)) SHAKE256_STATIC void shake256_probe(size_t kib) {
    for (size_t i = 0, n = 1008; i < kib; i++) {
        __asm__ volatile("" : "+r"(n));
        volatile uint8_t *p = (volatile uint8_t *)__builtin_alloca(n);
        __asm__ volatile("" : "+r"(p));
        (void)*p;
    }
}
#ifdef __OPTIMIZE__
#define SHAKE256_DEEP(yes) if (yes) shake256_probe(64)
#else
#define SHAKE256_DEEP(yes) shake256_probe(64)
#endif

SHAKE256_INLINE uint64_t shake256_load(const uint8_t *b) {
    return (uint64_t)b[0] | (uint64_t)b[1] << 8 | (uint64_t)b[2] << 16 | (uint64_t)b[3] << 24 | (uint64_t)b[4] << 32 | (uint64_t)b[5] << 40 | (uint64_t)b[6] << 48 | (uint64_t)b[7] << 56;
}

/* shake256_blocks: n >= 1 times, a block is added to the state a and the state is permuted.  Word i of the rate is a[place[i]], complemented where bit i of
 * SHAKE256_TURNED is set; the state 0 is shake256_zero.  Not inlined, so that spills lie below the caller's frame, where the caller can overwrite them. */
#define KW(i) ((long long)shake256_load(b + 8 * (i)))
#if SHAKE256_WIDTH + 0
#include <immintrin.h>
#define SHAKE256_ONE __attribute__((noinline, target("avx512f,avx512vl")))
#define KZERO(n) __asm__ volatile("vpxord {%%|}xmm" #n ", {%%|}xmm" #n ", {%%|}xmm" #n : : : "xmm" #n);
#define KCLEAR KZERO(16) KZERO(17) KZERO(18) KZERO(19) KZERO(20) KZERO(21) KZERO(22) KZERO(23) KZERO(24) KZERO(25) KZERO(26) KZERO(27) KZERO(28) KZERO(29) KZERO(30) KZERO(31) _mm256_zeroall();
#endif
#if SHAKE256_WIDTH == 256
/* Take (x, y) modulo 5.  pi is linear, so it takes a line through the origin to another: y0 .. y5 hold a line each, without the origin, which is word 3 of y6.
 * With rows 2 and 3 complemented, one ternary operation makes chi for the four words of a line.  A round's constant is added in the next round. */
static const uint8_t shake256_place[17] = {27, 23, 20, 21, 22, 0, 4, 8, 12, 16, 2, 14, 6, 18, 10, 3, 11};
static const uint64_t shake256_zero[30] = {0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, -1, -1};
#define SHAKE256_TURNED 0x1fc0c
#define KT(a, b, c, i) _mm256_ternarylogic_epi64(a, b, c, i)
#define KP(a, i) _mm256_permute4x64_epi64(a, i)
#define KS(a) _mm256_shuffle_epi32(a, 78)
#define KV(w, x, y, z) _mm256_set_epi64x(z, y, x, w)
#define KR(a, w, x, y, z) _mm256_rolv_epi64(a, KV(w, x, y, z))
#define KB(a, b) _mm256_blend_epi32(a, b, 204)
#define KC(a, b) _mm256_blend_epi32(a, b, 60)
SHAKE256_STATIC SHAKE256_ONE void shake256_blocks(uint64_t *a, const uint8_t *b, size_t n) {
    __m256i *s = (__m256i *)a, y0 = _mm256_loadu_si256(s), y1 = _mm256_loadu_si256(s + 1), y2 = _mm256_loadu_si256(s + 2), y3 = _mm256_loadu_si256(s + 3),
            y4 = _mm256_loadu_si256(s + 4), y5 = _mm256_loadu_si256(s + 5), y6 = _mm256_loadu_si256(s + 6), k = _mm256_setzero_si256();
    for (; n--; b += SHAKE256_RATE) {
        y0 ^= KV(KW(5), 0, KW(10), KW(15)), y1 ^= KV(KW(6), 0, KW(12), 0), y2 ^= KV(KW(7), 0, KW(14), KW(16)), y3 ^= KV(KW(8), 0, KW(11), 0);
        y4 ^= KV(KW(9), 0, KW(13), 0), y5 ^= KV(KW(2), KW(3), KW(4), KW(1)), y6 ^= KV(0, 0, 0, KW(0));
        for (int r = 0; r < 24; r++) {
            __m256i t = KP(y0, 30), c = KP(y1, 30), d = KS(y3), e = KT(KT(KP(y4, 75), y2, y5, 150), d, c, 150), f = KT(y0, t, y6, 150), g = _mm256_rol_epi64(e, 1);
            __m256i h = KT(_mm256_maskz_permutex_epi64(11, g, 9), _mm256_maskz_permutex_epi64(7, e, 19), _mm256_maskz_rolv_epi64(12, KT(f, KS(f), k, 150), KV(0, 0, 1, 0)), 150);
            __m256i i = KS(e) ^ g, o = KT(y6, i, k, 150), j = KP(i, 255), m = KP(h, 30);
            __m256i l0 = KR(KT(t, j, j, 195), 3, 41, 18, 36), l1 = KR(KT(c, h, h, 195), 43, 21, 14, 44), l2 = KP(KR(h ^ y2, 6, 56, 39, 45), 75);
            __m256i l3 = KR(KT(h, d, d, 195), 61, 55, 8, 10), l4 = KR(KT(y4, m, m, 195), 20, 2, 25, 15), l5 = KS(KR(h ^ y5, 62, 28, 27, 1));
            __m256i u = _mm256_permutex2var_epi64(l1, KV(2, 7, 3, 0), o), v = _mm256_permutex2var_epi64(l1, KV(1, 2, 7, 1), o);
            y4 = KT(KC(l4, l0), l3, KB(l5, l2), 156), y0 = KT(KB(l4, l3), l5, KC(l0, l2), 198), y1 = KT(KB(l0, l5), l4, KC(l2, l3), 198);
            y3 = KT(KB(l3, l0), l2, KC(l5, l4), 198), y2 = KT(l0, KB(l2, l4), KC(l3, l5), 210);
            y5 = KT(KT(v, l1, u, 198), u, KV(-1, 0, 0, 0), 120), y6 = _mm256_maskz_ternarylogic_epi64(8, o, l1, u, 225);
            k = _mm256_set1_epi64x((long long)shake256_rc[r]);
        }
    }
    _mm256_storeu_si256(s, y0), _mm256_storeu_si256(s + 1, y1), _mm256_storeu_si256(s + 2, y2), _mm256_storeu_si256(s + 3, y3);
    _mm256_storeu_si256(s + 4, y4), _mm256_storeu_si256(s + 5, y5), _mm256_storeu_si256(s + 6, _mm256_maskz_xor_epi64(8, y6, k));
    KCLEAR
}
#undef KP
#undef KS
#undef KB
#undef KC
#elif SHAKE256_WIDTH == 128
/* Column x of rows 0 and 3 is in p[x], of rows 4 and 1 in q[x], of row 2 in s[x] beside a 0: theta sums registers, pi is one shuffle a register, chi moves nothing. */
static const uint8_t shake256_place[17] = {0, 2, 4, 6, 8, 11, 13, 15, 17, 19, 20, 22, 24, 26, 28, 1, 3};
static const uint64_t shake256_zero[30] = {0};
#define SHAKE256_TURNED 0
#define KT(a, b, c, i) _mm_ternarylogic_epi64(a, b, c, i)
#define KV(x, y) _mm_set_epi64x(y, x)
#define KR(how, a, b, m, n) _mm_rolv_epi64(_mm_unpack##how##_epi64(a, b), KV(m, n))
#define KALL(f) f(0, 1, 2, 4) f(1, 2, 3, 0) f(2, 3, 4, 1) f(3, 4, 0, 2) f(4, 0, 1, 3)
#define KIN(x, y, z, w) p##x = _mm_loadu_si128(o + x), q##x = _mm_loadu_si128(o + 5 + x), s##x = _mm_loadu_si128(o + 10 + x),
#define KOUT(x, y, z, w) _mm_storeu_si128(o + x, p##x), _mm_storeu_si128(o + 5 + x, q##x), _mm_storeu_si128(o + 10 + x, s##x);
#define KADD(x, y, z, w) p##x ^= KV(KW(x), x < 2 ? KW(15 + x % 2) : 0), q##x ^= KV(0, KW(5 + x)), s##x ^= KV(KW(10 + x), 0);
#define KSUM(x, y, z, w) __m128i h##x = KT(p##x, q##x, s##x, 150), c##x = h##x ^ _mm_shuffle_epi32(h##x, 78), r##x = _mm_rol_epi64(c##x, 1);
#define KTHETA(x, y, z, w) p##x = KT(p##x, c##w, r##y, 150), q##x = KT(q##x, c##w, r##y, 150), s##x = KT(s##x, c##w, r##y, 150);
#define KCHI(x, y, z, w) p##x = KT(P##x, P##y, P##z, 210), q##x = KT(Q##x, Q##y, Q##z, 210), s##x = _mm_maskz_ternarylogic_epi64(1, S##x, S##y, S##z, 210);
SHAKE256_STATIC SHAKE256_ONE void shake256_blocks(uint64_t *a, const uint8_t *b, size_t n) {
    __m128i *o = (__m128i *)a, KALL(KIN) k;
    for (; n--; b += SHAKE256_RATE) {
        KALL(KADD)
        for (int r = 0; r < 24; r++) {
            KALL(KSUM) KALL(KTHETA)
            __m128i P0 = KR(lo, p0, p4, 0, 27), P1 = KR(hi, q1, q0, 44, 36), P2 = KR(lo, s2, s1, 43, 10), P3 = KR(hi, p3, p2, 21, 15), P4 = KR(lo, q4, q3, 14, 56);
            __m128i Q0 = KR(lo, p2, p3, 62, 28), Q1 = KR(hi, q3, q4, 55, 20), Q2 = KR(lo, s4, s0, 39, 3), Q3 = KR(hi, p0, p1, 41, 45), Q4 = KR(lo, q1, q2, 2, 61);
            __m128i S0 = _mm_rol_epi64(p1, 1), S1 = KR(hi, q2, q2, 6, 6), S2 = _mm_rol_epi64(s3, 25), S3 = KR(hi, p4, p4, 8, 8), S4 = _mm_rol_epi64(q0, 18);
            KALL(KCHI)
            k = KV((long long)shake256_rc[r], 0), p0 ^= k;
        }
    }
    KALL(KOUT)
    KCLEAR
}
#undef KALL
#undef KIN
#undef KOUT
#undef KADD
#undef KSUM
#undef KTHETA
#undef KCHI
#else
static const uint8_t shake256_place[17] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16};
static const uint64_t shake256_zero[30] = {0};
#define SHAKE256_TURNED 0
__attribute__((noinline)) SHAKE256_STATIC SHAKE256_FOR void shake256_blocks(uint64_t *a, const uint8_t *b, size_t n) {
    for (; n--; b += SHAKE256_RATE) {
        for (int i = 0; i < 17; i++) a[i] ^= (uint64_t)KW(i);
        PERMUTE(uint64_t, a)
    }
}
#endif
#undef KW
#undef KT
#undef KV
#undef KR
#undef KZERO
#undef KCLEAR

#ifdef SHAKE256_TARGET
#ifndef SHAKE256_LANES
#define SHAKE256_LANES 4
#elif SHAKE256_LANES > 8
#error "at most eight lanes: schnorr.h and shake256_probe have room for no more"
#endif
typedef uint64_t shake256_words __attribute__((vector_size(8 * SHAKE256_LANES)));
SHAKE256_STATIC __attribute__((noinline, target(SHAKE256_TARGET))) void shake256_lanes(uint8_t *const out[SHAKE256_LANES], size_t m, uint8_t *const in[SHAKE256_LANES], size_t len) {
    shake256_words a[25] = {{0}};
    size_t end = len / SHAKE256_RATE * SHAKE256_RATE + SHAKE256_RATE;
    uint64_t w[17];
    for (int i = 0; i < SHAKE256_LANES; i++) memset(in[i] + len, 0, end - len), in[i][len] = 0x1f, in[i][end - 1] |= 0x80;
    for (size_t at = 0; at < end; at += SHAKE256_RATE) {
        for (int i = 0; i < SHAKE256_LANES; i++) {
            memcpy(w, in[i] + at, SHAKE256_RATE);
            for (int j = 0; j < 17; j++) a[j][i] ^= w[j];
        }
        PERMUTE(shake256_words, a)
    }
    for (int i = 0; i < SHAKE256_LANES; i++) {
        for (int j = 0; j < 17; j++) w[j] = a[j][i];
        memcpy(out[i], w, m);
    }
}
/* out[i] = the first m <= 136 bytes of SHAKE256(in[i]), for strings of len bytes, each with room for 136 more, which is overwritten. */
SHAKE256_INLINE void shake256_many(uint8_t *const out[SHAKE256_LANES], size_t m, uint8_t *const in[SHAKE256_LANES], size_t len) {
    SHAKE256_DEEP(SHAKE256_LANES > 4);
    shake256_lanes(out, m, in, len);
}
#endif
#undef ROL
#undef PARITY
#undef TAKE
#undef PLANE
#undef ROUND
#undef PERMUTE

SHAKE256_INLINE void shake256_init(shake256 *s) {
    SHAKE256_DEEP(0);
    memcpy(s->a, shake256_zero, sizeof s->a);
    s->at = 0;
}

/* In small steps: a library's memcpy leaves longer strings in registers that compiled code does not clear. */
SHAKE256_INLINE void shake256_copy(uint8_t *d, const uint8_t *s, size_t n) {
    size_t i = 0;
    for (; i + 8 <= n; i += 8) { __builtin_memcpy(d + i, s + i, 8); __asm__ volatile("" : : : "memory"); }
    for (; i < n; i++) { __builtin_memcpy(d + i, s + i, 1); __asm__ volatile("" : : : "memory"); }
}

SHAKE256_INLINE void shake256_absorb(shake256 *s, const uint8_t *in, size_t len) {
    size_t n = SHAKE256_RATE - s->at;
    if (len >= n) {
        shake256_copy(s->block + s->at, in, n), in += n, len -= n, s->at = 0;
        shake256_blocks(s->a, s->block, 1);
        if ((n = len / SHAKE256_RATE)) shake256_blocks(s->a, in, n), in += n * SHAKE256_RATE, len -= n * SHAKE256_RATE;
    }
    if (len) shake256_copy(s->block + s->at, in, len), s->at += len;
}

/* Once, between the last absorb and the first squeeze. */
SHAKE256_INLINE void shake256_finish(shake256 *s) {
    memset(s->block + s->at, 0, SHAKE256_RATE - s->at);
    s->block[s->at] = 0x1f, s->block[SHAKE256_RATE - 1] |= 0x80;
    shake256_blocks(s->a, s->block, 1), s->at = 0;
}

SHAKE256_INLINE void shake256_squeeze(shake256 *s, uint8_t *out, size_t len) {
    size_t at = s->at;
    while (len) {
        if (at == SHAKE256_RATE) memset(s->block, 0, SHAKE256_RATE), shake256_blocks(s->a, s->block, 1), at = 0;
        uint64_t w = (s->a[shake256_place[at / 8]] ^ -(uint64_t)(SHAKE256_TURNED >> at / 8 & 1)) >> 8 * (at % 8);
        if (at % 8 == 0 && len >= 8) {
            out[0] = (uint8_t)w, out[1] = (uint8_t)(w >> 8), out[2] = (uint8_t)(w >> 16), out[3] = (uint8_t)(w >> 24);
            out[4] = (uint8_t)(w >> 32), out[5] = (uint8_t)(w >> 40), out[6] = (uint8_t)(w >> 48), out[7] = (uint8_t)(w >> 56);
            at += 8, out += 8, len -= 8;
        } else {
            *out++ = (uint8_t)w, at++, len--;
        }
    }
    s->at = at;
}
#endif
