// GF(2^148) as F_2[W]/(1 + W + ... + W^148). An element is a 149-bit string, up to complement; the normal form has bit
// 0 clear.
#pragma once
#include <immintrin.h>
#include <stdint.h>

typedef struct {
    uint64_t w[3];
} gf;
typedef struct {
    __m128i t[5];
} gf_wide; // an unreduced sum of products; t[i] has weight W^(64 i)

#define GF_TOP ((1ULL << 21) - 1)

static inline gf gf_add(gf a, gf b) { return (gf){{a.w[0] ^ b.w[0], a.w[1] ^ b.w[1], a.w[2] ^ b.w[2]}}; }
static inline int gf_eq(gf a, gf b) { return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2]; }

static inline gf gf_normal(gf a) {
    uint64_t m = -(a.w[0] & 1);
    return (gf){{a.w[0] ^ m, a.w[1] ^ m, a.w[2] ^ (m & GF_TOP)}};
}
static inline gf gf_one(void) { return gf_normal((gf){{1, 0, 0}}); }

static inline void gf_wide_zero(gf_wide *s) {
    for (int i = 0; i < 5; i++) s->t[i] = _mm_setzero_si128();
}

static inline void gf_mac(gf_wide *s, gf a, gf b) {
    __m128i x = _mm_loadu_si128((const __m128i *)a.w), y = _mm_loadu_si128((const __m128i *)b.w);
    __m128i u = _mm_cvtsi64_si128(a.w[2]), v = _mm_cvtsi64_si128(b.w[2]);
    s->t[0] ^= _mm_clmulepi64_si128(x, y, 0x00);
    s->t[1] ^= _mm_clmulepi64_si128(x, y, 0x01) ^ _mm_clmulepi64_si128(x, y, 0x10);
    s->t[2] ^= _mm_clmulepi64_si128(x, y, 0x11) ^ _mm_clmulepi64_si128(x, v, 0x00) ^ _mm_clmulepi64_si128(y, u, 0x00);
    s->t[3] ^= _mm_clmulepi64_si128(x, v, 0x01) ^ _mm_clmulepi64_si128(y, u, 0x01);
    s->t[4] ^= _mm_clmulepi64_si128(u, v, 0x00);
}

static inline gf gf_reduce(const gf_wide *s) {
    uint64_t p[5];
    p[0] = s->t[0][0];
    for (int i = 1; i < 5; i++) p[i] = s->t[i - 1][1] ^ s->t[i][0];
    gf r = {{p[0] ^ (p[2] >> 21 | p[3] << 43), p[1] ^ (p[3] >> 21 | p[4] << 43),
             (p[2] & GF_TOP) ^ (p[4] >> 21)}}; // W^149 = 1
    return gf_normal(r);
}

static inline gf gf_mul(gf a, gf b) {
    gf_wide s;
    gf_wide_zero(&s);
    gf_mac(&s, a, b);
    return gf_reduce(&s);
}

// out[w] = eq(z, w) for w < 2^n, with z[0] on the lowest bit of w
static inline void gf_eq_table(gf *out, const gf *z, int n) {
    out[0] = gf_one();
    for (int i = 0; i < n; i++)
        for (long w = 0; w < 1L << i; w++) {
            gf h = gf_mul(out[w], z[i]);
            out[w + (1L << i)] = h;
            out[w] = gf_add(out[w], h);
        }
}

// SplitMix64, as a test generator
typedef struct {
    uint64_t s;
} rng;
static inline uint64_t rnd(rng *r) {
    uint64_t z = r->s += 0x9E3779B97F4A7C15ULL;
    z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ z >> 27) * 0x94D049BB133111EBULL;
    return z ^ z >> 31;
}
static inline gf gf_random(rng *r) {
    gf a;
    a.w[0] = rnd(r) & ~1ULL, a.w[1] = rnd(r), a.w[2] = rnd(r) & GF_TOP;
    return a;
}
