// AES, binary fields and SHAKE128, each in two versions: AES-NI, PCLMUL and AVX2,
// or (with -DPORTABLE) plain 64-bit C with lookup tables. Little-endian hosts only.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
#define INLINE static inline __attribute__((always_inline))
#define FOR(i, n) for (int i = 0; i < (int)(n); i++)
#define UNROLL(i, n) _Pragma("GCC unroll 32") FOR(i, n)

static const u8 RCON[10] = {1, 2, 4, 8, 16, 32, 64, 128, 0x1b, 0x36};
static u8 SBOX[256], INVERSE[256];
INLINE u8 xtime(u8 a) { return a << 1 ^ (a >> 7) * 0x1b; }
static u8 mul8(u8 a, u8 b) { u8 r = 0; FOR(i, 8) r ^= (b >> i & 1) * a, a = xtime(a); return r; }

// A block is 128 bits, and also an element of GF(2)[x] / (x^128 + x^7 + x^2 + x + 1).
// BETA[i] is the image in that field of x^i in the AES field.
#ifndef PORTABLE
#include <immintrin.h>
typedef __m128i block;
static block BETA[8];
#define CLMUL _mm_clmulepi64_si128
INLINE block make(u64 lo, u64 hi) { return _mm_set_epi64x(hi, lo); }
INLINE block add(block a, block b) { return a ^ b; }
INLINE block counter(block iv, u32 tweak, u32 i) { return _mm_add_epi32(iv, _mm_set_epi32(tweak, 0, 0, i)); }

INLINE block reduce(block lo, block mid, block hi) {
  block m = make(0x87, 0);
  mid ^= CLMUL(hi, m, 0x01) ^ _mm_slli_si128(hi, 8);
  return lo ^ CLMUL(mid, m, 0x01) ^ _mm_slli_si128(mid, 8);
}
INLINE block mul(block a, block b) {
  return reduce(CLMUL(a, b, 0), CLMUL(a, b, 0x01) ^ CLMUL(a, b, 0x10), CLMUL(a, b, 0x11));
}
typedef struct { block k; } factor;  // a value that is multiplied many times
INLINE void factor_init(factor *f, block k) { f->k = k; }
INLINE block scale(const factor *f, block a) { return mul(a, f->k); }
INLINE block times_beta(block a) { return mul(a, BETA[1]); }
INLINE block combine(const block b[8]) {  // the sum of b[i] * BETA[i]
  block lo = b[0], mid = make(0, 0), hi = mid;
  UNROLL(i, 7) {
    block x = b[i + 1], y = BETA[i + 1];
    lo ^= CLMUL(x, y, 0), mid ^= CLMUL(x, y, 0x01) ^ CLMUL(x, y, 0x10), hi ^= CLMUL(x, y, 0x11);
  }
  return reduce(lo, mid, hi);
}

// The leaf hash adds x * key to c, modulo x^384 + x^12 + x^3 + x^2 + 1.
typedef struct { block k[3]; } leaf_key;
static void leaf_hash_init(leaf_key *h, const u8 key[48]) { memcpy(h, key, 48); }
INLINE void leaf_hash(const leaf_key *h, block x, block c[3]) {
  block m = make(0x100d, 0), mid[3], hi[3];
  UNROLL(i, 3) {
    c[i] ^= CLMUL(x, h->k[i], 0);
    mid[i] = CLMUL(x, h->k[i], 0x01) ^ CLMUL(x, h->k[i], 0x10), hi[i] = CLMUL(x, h->k[i], 0x11);
  }
  block top = hi[2] ^ _mm_srli_si128(mid[2], 8);
  mid[0] ^= CLMUL(top, m, 0x01);
  c[0] ^= CLMUL(top, m, 0) ^ _mm_slli_si128(mid[0], 8);
  UNROLL(i, 2) c[i + 1] ^= hi[i] ^ _mm_alignr_epi8(mid[i + 1], mid[i], 8);
}

// Eight AES-128 instances with independent keys.
typedef struct { block k[11][8]; } aes8;
INLINE void aes8_keys(aes8 *a, const block key[8]) {
  block k[8], rot = _mm_set1_epi32(0x0c0f0e0d), spread = _mm_set_epi32(0x07060504, 0x07060504, -1, -1);
  UNROLL(j, 8) a->k[0][j] = k[j] = key[j];
  _Pragma("GCC unroll 1") FOR(r, 10) {
    block rcon = _mm_set1_epi32(RCON[r]);
    UNROLL(j, 8) {
      block t = _mm_aesenclast_si128(_mm_shuffle_epi8(k[j], rot), rcon);
      k[j] ^= _mm_slli_epi64(k[j], 32);
      a->k[r + 1][j] = k[j] ^= _mm_shuffle_epi8(k[j], spread) ^ t;
    }
  }
}
INLINE void aes8_encrypt(const aes8 *a, block s[8]) {
  __asm__ volatile("" : "+r"(a));  // stops the compiler from copying the round keys
  UNROLL(j, 8) s[j] ^= a->k[0][j];
  UNROLL(r, 9) UNROLL(j, 8) s[j] = _mm_aesenc_si128(s[j], a->k[r + 1][j]);
  UNROLL(j, 8) s[j] = _mm_aesenclast_si128(s[j], a->k[10][j]);
}
static void tables_init(void) {}

#else  // The same interface in plain C.
typedef struct { u64 lo, hi; } block;
static block BETA[8], TIMES_BETA[16][256];
static u32 TE[4][256], LAST[4][256];
INLINE block make(u64 lo, u64 hi) { return (block){lo, hi}; }
INLINE block add(block a, block b) { return make(a.lo ^ b.lo, a.hi ^ b.hi); }
INLINE block counter(block iv, u32 tweak, u32 i) {
  return make(iv.lo >> 32 << 32 | (u32)(iv.lo + i), iv.hi + ((u64)tweak << 32));
}

static block clmul(u64 a, u64 b) {
  u64 t[16], low = a << 3 >> 3;
  t[0] = 0;
  UNROLL(i, 15) t[i + 1] = i & 1 ? t[(i + 1) / 2] << 1 : t[i] ^ low;
  u64 lo = t[b & 15], hi = 0;
  UNROLL(i, 15) { int s = 4 * i + 4; u64 x = t[b >> s & 15]; lo ^= x << s, hi ^= x >> (64 - s); }
  UNROLL(i, 3) { u64 x = b & -(a >> (61 + i) & 1); lo ^= x << (61 + i), hi ^= x >> (3 - i); }
  return make(lo, hi);
}
static block mul(block a, block b) {
  block l = clmul(a.lo, b.lo), h = clmul(a.hi, b.hi), m = add(clmul(a.lo ^ a.hi, b.lo ^ b.hi), add(l, h));
  u64 x = h.hi, y = h.lo ^ m.hi ^ x >> 63 ^ x >> 62 ^ x >> 57;
  return make(l.lo ^ y ^ y << 1 ^ y << 2 ^ y << 7,
              l.hi ^ m.lo ^ x ^ x << 1 ^ x << 2 ^ x << 7 ^ y >> 63 ^ y >> 62 ^ y >> 57);
}
typedef struct { block t[32][16]; } factor;
static void factor_init(factor *f, block k) {
  FOR(i, 32) FOR(b, 4) {
    f->t[i][0] = make(0, 0);
    FOR(n, 1 << b) f->t[i][(1 << b) + n] = add(f->t[i][n], k);
    k = make(k.lo << 1 ^ (k.hi >> 63) * 0x87, k.hi << 1 | k.lo >> 63);
  }
}
static block scale(const factor *f, block a) {
  block r = {0, 0};
  UNROLL(i, 16) r = add(r, add(f->t[i][a.lo >> 4 * i & 15], f->t[16 + i][a.hi >> 4 * i & 15]));
  return r;
}
INLINE block times_beta(block a) {
  block r = {0, 0};
  UNROLL(i, 8) r = add(r, add(TIMES_BETA[i][(u8)(a.lo >> 8 * i)], TIMES_BETA[8 + i][(u8)(a.hi >> 8 * i)]));
  return r;
}
static block combine(const block b[8]) { block r = b[7]; FOR(i, 7) r = add(times_beta(r), b[6 - i]); return r; }

typedef struct { u64 t[32][16][6]; } leaf_key;
static void leaf_hash_init(leaf_key *h, const u8 key[48]) {
  u64 k[6];
  memcpy(k, key, 48);
  FOR(i, 32) FOR(b, 4) {
    memset(h->t[i][0], 0, 48);
    FOR(n, 1 << b) FOR(j, 6) h->t[i][(1 << b) + n][j] = h->t[i][n][j] ^ k[j];
    u64 carry = (k[5] >> 63) * 0x100d;
    FOR(j, 6) { u64 next = k[j] >> 63; k[j] = k[j] << 1 ^ carry, carry = next; }
  }
}
INLINE void leaf_hash(const leaf_key *h, block x, block c[3]) {
  u64 r[6];
  memcpy(r, c, 48);
  FOR(i, 16) { UNROLL(j, 6) r[j] ^= h->t[i][x.lo & 15][j] ^ h->t[16 + i][x.hi & 15][j]; x.lo >>= 4, x.hi >>= 4; }
  memcpy(c, r, 48);
}

typedef struct { u32 k[8][44]; } aes8;
#define LOOKUP(T, a, b, c, d) (T[0][(u8)(a)] ^ T[1][(u8)((b) >> 8)] ^ T[2][(u8)((c) >> 16)] ^ T[3][(d) >> 24])
static void aes8_keys(aes8 *a, const block key[8]) {
  FOR(j, 8) memcpy(a->k[j], key + j, 16);
  FOR(r, 10) UNROLL(j, 8) {
    u32 *k = a->k[j] + 4 * r, t = k[3] >> 8 | k[3] << 24;
    t = LOOKUP(LAST, t, t, t, t) ^ RCON[r];
    UNROLL(i, 4) k[4 + i] = t ^= k[i];
  }
}
static void aes8_encrypt(const aes8 *a, block blocks[8]) {
  FOR(j, 8) {
    const u32 *k = a->k[j];
    u32 s[4], t[4];
    memcpy(s, blocks + j, 16);
    UNROLL(i, 4) s[i] ^= k[i];
    UNROLL(r, 10) {
      UNROLL(i, 4) t[i] = k[4 * r + 4 + i] ^ LOOKUP((r < 9 ? TE : LAST), s[i], s[(i + 1) % 4], s[(i + 2) % 4], s[(i + 3) % 4]);
      UNROLL(i, 4) s[i] = t[i];
    }
    blocks[j] = make(s[0] | (u64)s[1] << 32, s[2] | (u64)s[3] << 32);
  }
}
static void tables_init(void) {
  FOR(x, 256) {
    u32 s = SBOX[x], d = xtime(s), t = d | s << 8 | s << 16 | (d ^ s) << 24;
    FOR(i, 4) TE[i][x] = t, t = t << 8 | t >> 24, LAST[i][x] = s << 8 * i;
    FOR(i, 8) TIMES_BETA[i][x] = mul(BETA[1], make((u64)x << 8 * i, 0)),
              TIMES_BETA[8 + i][x] = mul(BETA[1], make(0, (u64)x << 8 * i));
  }
}
#endif

#define ZERO make(0, 0)
#define ONE make(1, 0)
INLINE block load(const void *p) { block b; memcpy(&b, p, 16); return b; }
INLINE u64 load64(const void *p) { u64 x; memcpy(&x, p, 8); return x; }
INLINE void store(void *p, block b) { memcpy(p, &b, 16); }
INLINE int bit(const void *p, int i) { return ((const u8 *)p)[i >> 3] >> (i & 7) & 1; }
INLINE block when(int b, block x) { block t[2] = {ZERO, x}; return t[b]; }
INLINE int equal(block a, block b) { return !memcmp(&a, &b, 16); }
static block invert(block a) { block r = ONE; FOR(i, 127) a = mul(a, a), r = mul(r, a); return r; }

// Keccak-f[1600], on one state or on LANES states at once.
static u64 KECCAK_RC[24];
static const int RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
#define ROL(x, n) ((n) ? (x) << (n) | (x) >> (-(n) & 63) : (x))
#define DEFINE_KECCAK(name, T)                                                               \
  INLINE void name##_round(const T *restrict a, T *restrict e, T c[5], u64 rc) {             \
    T d[5], b[5];                                                                            \
    UNROLL(x, 5) d[x] = c[(x + 4) % 5] ^ ROL(c[(x + 1) % 5], 1);                             \
    UNROLL(y, 5) {                                                                           \
      UNROLL(x, 5) { int i = (x + 3 * y) % 5; T t = a[i + 5 * x] ^ d[i]; b[x] = ROL(t, RHO[i + 5 * x]); } \
      UNROLL(x, 5) {                                                                         \
        T t = b[x] ^ (~b[(x + 1) % 5] & b[(x + 2) % 5]) ^ (x + y ? 0 : rc);                  \
        e[x + 5 * y] = t, c[x] = y ? c[x] ^ t : t;                                           \
      }                                                                                      \
    }                                                                                        \
  }                                                                                          \
  static void name(T a[25]) {                                                                \
    T other[25], *e = other, c[5];                                                           \
    UNROLL(x, 5) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];                 \
    _Pragma("GCC unroll 1") FOR(r, 24) { name##_round(a, e, c, KECCAK_RC[r]); T *t = a; a = e, e = t; } \
  }
DEFINE_KECCAK(keccak, u64)
#ifndef PORTABLE
#define LANES 4
typedef u64 lanes __attribute__((vector_size(32)));
DEFINE_KECCAK(keccak_lanes, lanes)
#define LANE(x, l) (x)[l]
#else
#define LANES 1
typedef u64 lanes;
#define keccak_lanes keccak
#define LANE(x, l) (x)
#endif

#define RATE 168
typedef struct { u64 a[25]; size_t n; } shake;
static void absorb(shake *s, const void *data, size_t len) {
  for (const u8 *p = data; len;) {
    size_t n = len < RATE - s->n ? len : RATE - s->n;
    u8 *to = (u8 *)s->a + s->n;
    FOR(i, n) to[i] ^= p[i];
    p += n, len -= n, s->n += n;
    if (s->n == RATE) keccak(s->a), s->n = 0;
  }
}
static void pad(shake *s) { ((u8 *)s->a)[s->n] ^= 0x1f, ((u8 *)s->a)[RATE - 1] ^= 0x80; }
static void squeeze(shake *s, void *out, int len) { pad(s), keccak(s->a), memcpy(out, s->a, len); }

// HASH(out, length, domain, {data, length}, ...) is SHAKE128(data || ... || domain).
typedef struct { const void *p; size_t len; } span;
static void hash_spans(void *out, int len, u8 domain, const span *in) {
  shake s = {0};
  for (; in->p; in++) absorb(&s, in->p, in->len);
  absorb(&s, &domain, 1), squeeze(&s, out, len);
}
#define HASH(out, len, domain, ...) hash_spans(out, len, domain, (span[]){__VA_ARGS__, {0, 0}})

// Hashes n <= LANES buffers, longest first. Each has room for the longest, plus padding.
static void hash_lanes(u8 (*out)[32], u8 domain, u8 *const in[LANES], const size_t *len, int n) {
  lanes a[25] = {0};
  size_t end[LANES] = {0};
  FOR(l, n) {
    end[l] = ((len[l] + 1) / RATE + 1) * RATE;
    memset(in[l] + len[l], 0, end[l] - len[l]);
    in[l][len[l]] = domain, in[l][len[l] + 1] = 0x1f, in[l][end[l] - 1] ^= 0x80;
  }
  for (size_t at = 0; at < end[0]; at += RATE) {
    FOR(i, RATE / 8) { lanes x = {0}; UNROLL(l, LANES) LANE(x, l) = load64(in[l] + at + 8 * i); a[i] ^= x; }
    keccak_lanes(a);
    FOR(l, n) if (at + RATE == end[l]) FOR(i, 4) { u64 x = LANE(a[i], l); memcpy(out[l] + 8 * i, &x, 8); }
  }
}

static void primitives_init(void) {
  FOR(a, 256) {
    FOR(b, 256) if (mul8(a, b) == 1) INVERSE[a] = b;
    u32 x = INVERSE[a] * 0x101;
    SBOX[a] = x ^ x >> 7 ^ x >> 6 ^ x >> 5 ^ x >> 4 ^ 0x63;
  }
  u8 lfsr = 1;
  FOR(r, 24) FOR(j, 7) KECCAK_RC[r] |= (u64)(lfsr & 1) << ((1 << j) - 1), lfsr = lfsr << 1 ^ (lfsr >> 7) * 0x71;
  // The root of the AES polynomial in Appendix A.1 of FAEST's specification.
  FOR(i, 8) BETA[i] = i ? mul(BETA[i - 1], make(0xa13fe8ac5560ce0d, 0x053d8555a9979a1c)) : ONE;
  tables_init();
}
