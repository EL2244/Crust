// The base proof's fields: K = F_2[x]/(x^64+x^4+x^3+x+1) and F = K[y]/(y^3+y+1).
// F is one element, F8 is eight of them (one 512-bit vector for each word), and
// Wide is a sum of F8 products before reduction modulo the polynomial of K.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef uint64_t u64;
typedef uint8_t u8;
typedef unsigned __int128 u128;
typedef __m512i V;
#define INLINE static inline __attribute__((always_inline))
#define XOR _mm512_xor_si512
#define XOR3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define CLMUL _mm512_clmulepi64_epi128

typedef struct {
    u64 w[3];
} F;
typedef struct {
    V w[3];
} F8;
typedef struct {
    V even[3], odd[3];
} Wide;

static const F ONE = {{1, 0, 0}};

INLINE F8 add8(F8 a, F8 b) { return (F8){{XOR(a.w[0], b.w[0]), XOR(a.w[1], b.w[1]), XOR(a.w[2], b.w[2])}}; }
INLINE F8 spread(F a) {
    return (F8){{_mm512_set1_epi64(a.w[0]), _mm512_set1_epi64(a.w[1]), _mm512_set1_epi64(a.w[2])}};
}

// Karatsuba on three words, with y^3 = y + 1 applied to the unreduced products.
#define KARATSUBA(out, sel)                                                                                  \
    {                                                                                                        \
        V p0 = CLMUL(a.w[0], b.w[0], sel), p1 = CLMUL(a.w[1], b.w[1], sel), p2 = CLMUL(a.w[2], b.w[2], sel); \
        V p01 = CLMUL(a01, b01, sel), p02 = CLMUL(a02, b02, sel), p12 = CLMUL(a12, b12, sel);                \
        out[0] = XOR3(XOR3(out[0], p0, p1), p2, p12);                                                            \
        out[1] = XOR(XOR3(out[1], p0, p01), p12);                                                              \
        out[2] = XOR(XOR3(out[2], p0, p1), p02);                                                               \
    }

INLINE void muladd8(Wide *s, F8 a, F8 b) {
    V a01 = XOR(a.w[0], a.w[1]), a02 = XOR(a.w[0], a.w[2]), a12 = XOR(a.w[1], a.w[2]);
    V b01 = XOR(b.w[0], b.w[1]), b02 = XOR(b.w[0], b.w[2]), b12 = XOR(b.w[1], b.w[2]);
    KARATSUBA(s->even, 0x00)
    KARATSUBA(s->odd, 0x11)
}

INLINE V reduce_words(V even, V odd) {
    V lo = _mm512_unpacklo_epi64(even, odd), hi = _mm512_unpackhi_epi64(even, odd);
    V t = XOR(XOR3(hi, _mm512_srli_epi64(hi, 63), _mm512_srli_epi64(hi, 61)), _mm512_srli_epi64(hi, 60));
    return XOR3(XOR3(lo, t, _mm512_slli_epi64(t, 1)), _mm512_slli_epi64(t, 3), _mm512_slli_epi64(t, 4));
}

INLINE F8 reduce8(const Wide *s) {
    return (F8){{reduce_words(s->even[0], s->odd[0]), reduce_words(s->even[1], s->odd[1]),
                 reduce_words(s->even[2], s->odd[2])}};
}

INLINE F8 mul8(F8 a, F8 b) {
    Wide s = {0};
    muladd8(&s, a, b);
    return reduce8(&s);
}

INLINE V times_x_words(V a) {
    return XOR(_mm512_slli_epi64(a, 1), _mm512_and_si512(_mm512_srai_epi64(a, 63), _mm512_set1_epi64(0x1b)));
}
INLINE F8 times_x8(F8 a) { return (F8){{times_x_words(a.w[0]), times_x_words(a.w[1]), times_x_words(a.w[2])}}; }

static inline F lane(const F8 *a, int i) {
    return (F){{((u64 *)&a->w[0])[i], ((u64 *)&a->w[1])[i], ((u64 *)&a->w[2])[i]}};
}
static inline void set_lane(F8 *a, int i, F x) {
    for (int k = 0; k < 3; k++) ((u64 *)&a->w[k])[i] = x.w[k];
}
static inline F add(F a, F b) { return (F){{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2]}}; }
static inline int equal(F a, F b) { return !memcmp(&a, &b, sizeof a); }
static F mul(F a, F b) {
    F8 c = mul8(spread(a), spread(b));
    return lane(&c, 0);
}
static F sum_lanes(F8 a) {
    F s = {0};
    for (int i = 0; i < 8; i++) s = add(s, lane(&a, i));
    return s;
}
static F inverse(F a) { // a^(2^192 - 2)
    F r = ONE;
    for (int i = 1; i < 192; i++) {
        a = mul(a, a);
        r = mul(r, a);
    }
    return r;
}

// The same product bit by bit, to test the code above.
static u64 slow_word(u64 a, u64 b) {
    u64 r = 0;
    for (int i = 0; i < 64; i++, a = a << 1 ^ (a >> 63 ? 0x1b : 0))
        if (b >> i & 1) r ^= a;
    return r;
}
static F slow_mul(F a, F b) {
    u64 c[5] = {0};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++) c[i + j] ^= slow_word(a.w[i], b.w[j]);
    return (F){{c[0] ^ c[3], c[1] ^ c[3] ^ c[4], c[2] ^ c[4]}};
}
