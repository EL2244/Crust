// ML-KEM-1024 key generation with the expanded key; branches read the public matrix seed only. Test code.
#include <stdint.h>
#include <string.h>
#define KK 4
#define Q 3329
#define EK (384 * KK + 32)
typedef uint8_t u8;
typedef uint64_t u64;
typedef uint32_t P[256];
static inline uint32_t dq(uint32_t x) {
  return (u64)x * 2642262849u >> 43;
} // x / q, all x < 2^31 (km_dq tests this in bounds.cpp; inputs stay below 2^27)
static inline uint32_t mq(uint32_t x) { return x - dq(x) * Q; }
static void kf(u64 *a) {
  static const int ro[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                             25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
  u64 b[25], c[5];
  u8 l = 1;
  for (int r = 0; r < 24; r++) {
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    _Pragma("GCC unroll 25") for (int j = 0; j < 25; j++) {
      int i = (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5);
      u64 e = c[(i + 1) % 5], v = a[i] ^ c[(i + 4) % 5] ^ (e << 1 | e >> 63);
      b[j] = ro[i] ? v << ro[i] | v >> (64 - ro[i]) : v;
    }
    _Pragma("GCC unroll 25") for (int i = 0; i < 25; i++) a[i] =
        b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
    for (int j = 0; j < 7; j++) {
      if (l & 1) a[0] ^= 1ULL << ((1 << j) - 1);
      l = l << 1 ^ (l >> 7) * 0x71;
    }
  }
}
static void sp(int rate, u8 d, const u8 *m, long n, u8 *o, long k) {
  u64 a[25] = {0};
  u8 *s = (u8 *)a;
  int p = 0;
  for (long i = 0; i < n; i++) {
    s[p++] ^= m[i];
    if (p == rate) kf(a), p = 0;
  }
  s[p] ^= d;
  s[rate - 1] ^= 128;
  for (long i = 0; i < k; i++) {
    if (i % rate == 0) kf(a);
    o[i] = s[i % rate];
  }
}
static int z[128], g[128];
static int br(int i) {
  int r = 0;
  for (int j = 0; j < 7; j++) r |= (i >> j & 1) << (6 - j);
  return r;
}
static int pw(int e) {
  int r = 1;
  while (e--) r = r * 17 % Q;
  return r;
}
static void ini() {
  if (!z[0])
    for (int i = 127; i >= 0; i--) g[i] = pw(2 * br(i) + 1), z[i] = pw(br(i));
}
static void ntt(uint32_t *f) {
  int i = 1;
  for (int l = 128; l >= 2; l /= 2)
    for (int s = 0; s < 256; s += 2 * l) {
      uint32_t w = z[i++];
      for (int j = s; j < s + l; j++) {
        uint32_t t = mq(w * f[j + l]);
        f[j + l] = mq(f[j] + Q - t);
        f[j] = mq(f[j] + t);
      }
    }
}
static void mac(uint32_t *h, uint32_t *a, uint32_t *b) {
  for (int i = 0; i < 128; i++) {
    uint32_t *x = a + 2 * i, *y = b + 2 * i;
    h[2 * i] = mq(h[2 * i] + x[0] * y[0] + mq(x[1] * y[1]) * g[i]);
    h[2 * i + 1] = mq(h[2 * i + 1] + x[0] * y[1] + x[1] * y[0]);
  }
}
static void mat(uint32_t *a, const u8 *rho, int i, int j) {
  u8 s[34], b[168 * 8];
  memcpy(s, rho, 32); /* rho: rejection sampling, FIPS 203 */
  s[32] = j;
  s[33] = i;
  sp(168, 31, s, 34, b, 504);
  int n = 0, m = 504;
  for (int p = 0; n < 256; p += 3) {
    if (p == m) sp(168, 31, s, 34, b, m = sizeof b);
    int x = b[p] | (b[p + 1] & 15) << 8, y = b[p + 1] >> 4 | b[p + 2] << 4;
    if (x < Q) a[n++] = x;
    if (y < Q && n < 256) a[n++] = y;
  }
}
static void cbd(uint32_t *f, const u8 *s, int n) {
  u8 m[33], b[128];
  memcpy(m, s, 32);
  m[32] = n;
  sp(136, 31, m, 33, b, 128);
  for (int i = 0; i < 256; i++) {
    int v = b[i / 2] >> 4 * (i & 1);
    f[i] = mq((v & 1) + (v >> 1 & 1) - (v >> 2 & 1) - (v >> 3 & 1) + Q);
  }
}
static void en(u8 *o, uint32_t *f) {
  uint32_t a = 0;
  int n = 0;
  for (int i = 0; i < 256; i++) {
    a |= f[i] << n;
    for (n += 12; n >= 8; n -= 8) *o++ = a, a >>= 8;
  }
}
static void de(uint32_t *f, const u8 *b) {
  uint32_t a = 0;
  int n = 0;
  for (int i = 0; i < 256; i++) {
    for (; n < 12; n += 8) a |= (uint32_t)*b++ << n;
    f[i] = mq(a & 4095);
    a >>= 12;
    n -= 12;
  }
}
typedef struct {
  u8 h[32];
  P a[KK + 1][KK];
} E;
typedef struct {
  E e;
  P s[KK];
  u8 z[32];
} D;
static void ex(E *x, const u8 *ek) {
  sp(136, 6, ek, EK, x->h, 32);
  for (int j = 0; j < KK; j++) {
    de(x->a[KK][j], ek + 384 * j);
    for (int i = 0; i < KK; i++) mat(x->a[i][j], ek + 384 * KK, j, i);
  }
}
void km_key(void *k, u8 *ek, const u8 *d, const u8 *zz) {
  ini();
  D *y = k;
  u8 m[33], r[64];
  P e, a;
  memcpy(m, d, 32);
  m[32] = KK;
  sp(72, 6, m, 33, r, 64);
  for (int i = 0; i < KK; i++) cbd(y->s[i], r + 32, i), ntt(y->s[i]);
  for (int i = 0; i < KK; i++) {
    cbd(e, r + 32, KK + i);
    ntt(e);
    for (int j = 0; j < KK; j++) mat(a, r, i, j), mac(e, a, y->s[j]);
    en(ek + 384 * i, e);
  }
  memcpy(ek + 384 * KK, r, 32);
  ex(&y->e, ek);
  memcpy(y->z, zz, 32);
}
int km_dq() {
  for (u64 x = 0; x >> 31 == 0; x++)
    if (dq(x) != x / Q) return 0;
  return 1;
}
