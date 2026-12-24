// ML-KEM-1024 (FIPS 203); plain, not constant time; test harness only.
// kem: 0 ek(d|z), 1 ct|K (ek, m), 2 K(d|z, ct)
#include <stdint.h>
#include <string.h>
#define KK 4
#define DU 11
#define DV 5
#define Q 3329
#define EK (384 * KK + 32)
#define CT (32 * (DU * KK + DV))
typedef uint8_t u8;
typedef uint64_t u64;
typedef uint32_t P[256];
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
        uint32_t t = w * f[j + l] % Q;
        f[j + l] = (f[j] + Q - t) % Q;
        f[j] = (f[j] + t) % Q;
      }
    }
}
static void inv(uint32_t *f) {
  int i = 127;
  for (int l = 2; l <= 128; l *= 2)
    for (int s = 0; s < 256; s += 2 * l) {
      uint32_t w = z[i--];
      for (int j = s; j < s + l; j++) {
        uint32_t t = f[j];
        f[j] = (t + f[j + l]) % Q;
        f[j + l] = w * (f[j + l] + Q - t) % Q;
      }
    }
  for (int j = 0; j < 256; j++) f[j] = f[j] * 3303 % Q;
}
static void mac(uint32_t *h, uint32_t *a, uint32_t *b) {
  for (int i = 0; i < 128; i++) {
    uint32_t *x = a + 2 * i, *y = b + 2 * i;
    h[2 * i] = (h[2 * i] + x[0] * y[0] + x[1] * y[1] % Q * g[i]) % Q;
    h[2 * i + 1] = (h[2 * i + 1] + x[0] * y[1] + x[1] * y[0]) % Q;
  }
}
static void mat(uint32_t *a, const u8 *rho, int i, int j) {
  u8 s[34], b[168 * 8];
  memcpy(s, rho, 32);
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
    f[i] = ((v & 1) + (v >> 1 & 1) - (v >> 2 & 1) - (v >> 3 & 1) + Q) % Q;
  }
}
static void en(u8 *o, uint32_t *f, int d) {
  uint32_t a = 0;
  int n = 0;
  for (int i = 0; i < 256; i++) {
    a |= (d < 12 ? (((uint32_t)f[i] << d) + Q / 2) / Q & ((1 << d) - 1) : f[i]) << n;
    for (n += d; n >= 8; n -= 8) *o++ = a, a >>= 8;
  }
}
static void de(uint32_t *f, const u8 *b, int d) {
  uint32_t a = 0;
  int n = 0;
  for (int i = 0; i < 256; i++) {
    for (; n < d; n += 8) a |= (uint32_t)*b++ << n;
    uint32_t v = a & ((1 << d) - 1);
    a >>= d;
    n -= d;
    f[i] = d < 12 ? (v * Q + (1 << (d - 1))) >> d : v % Q;
  }
}
static struct {
  u8 ek[EK], h[32];
  P a[KK + 1][KK];
} X[128];
static struct {
  u8 d[33], ek[EK];
  P s[KK];
} Y[128]; // caches: expanded ek, KeyGen
static void gen(const u8 *d, u8 *ek, P *s) {
  u8 m[33], r[64];
  P e, a;
  memcpy(m, d, 32);
  m[32] = KK;
  sp(72, 6, m, 33, r, 64);
  for (int i = 0; i < KK; i++) cbd(s[i], r + 32, i), ntt(s[i]);
  for (int i = 0; i < KK; i++) {
    cbd(e, r + 32, KK + i);
    ntt(e);
    for (int j = 0; j < KK; j++) mat(a, r, i, j), mac(e, a, s[j]);
    en(ek + 384 * i, e, 12);
  }
  memcpy(ek + 384 * KK, r, 32);
}
static void cap(const u8 *ek, const u8 *m, u8 *c, u8 *K) {
  u8 x[64], r[64];
  P y[KK], u, a, e;
  memcpy(x, m, 32);
  int q = ek[EK - 1] & 127;
  if (memcmp(X[q].ek, ek, EK) || !X[q].a[0][0][0]) {
    sp(136, 6, memcpy(X[q].ek, ek, EK), EK, X[q].h, 32);
    for (int j = 0; j < KK; j++) {
      de(X[q].a[KK][j], ek + 384 * j, 12);
      for (int i = 0; i < KK; i++) mat(X[q].a[i][j], ek + 384 * KK, j, i);
    }
  }
  memcpy(x + 32, X[q].h, 32);
  sp(72, 6, x, 64, r, 64);
  memcpy(K, r, 32);
  for (int i = 0; i < KK; i++) cbd(y[i], r + 32, i), ntt(y[i]);
  for (int i = 0; i <= KK; i++) {
    memset(u, 0, sizeof u);
    for (int j = 0; j < KK; j++) mac(u, X[q].a[i][j], y[j]);
    inv(u);
    cbd(e, r + 32, KK + i);
    if (i == KK) de(a, m, 1);
    for (int j = 0; j < 256; j++) u[j] = (u[j] + e[j] + (i == KK ? a[j] : 0)) % Q;
    en(c + 32 * DU * i, u, i < KK ? DU : DV);
  }
}
long kem(int op, const u8 *a, long na, const u8 *b, long nb, u8 *o) {
  ini();
  P s[KK], u, w = {0};
  u8 m[32], c[32 + CT];
  if (op == 0 && na == 64) {
    gen(a, o, s);
    return EK;
  }
  if (op == 1 && na == EK && nb == 32) {
    cap(a, b, o, o + CT);
    return CT + 32;
  }
  if (op == 2 && na == 64 && nb == CT) {
    int q = a[0] & 127;
    if (!Y[q].d[32] || memcmp(Y[q].d, a, 32)) gen(memcpy(Y[q].d, a, 32), Y[q].ek, Y[q].s), Y[q].d[32] = 1;
    for (int i = 0; i < KK; i++) de(u, b + 32 * DU * i, DU), ntt(u), mac(w, Y[q].s[i], u);
    inv(w);
    de(u, b + 32 * DU * KK, DV);
    for (int j = 0; j < 256; j++) u[j] = (u[j] + Q - w[j]) % Q;
    en(m, u, 1);
    cap(Y[q].ek, m, c, o);
    if (memcmp(c, b, CT)) memcpy(c, a + 32, 32), memcpy(c + 32, b, CT), sp(136, 31, c, 32 + CT, o, 32);
    return 32;
  }
  return 0;
}
// inner values, for hostile test entries
void g3(const u8 *m, const u8 *ek, u8 *o) {
  u8 x[64];
  memcpy(x, m, 32);
  sp(136, 6, ek, EK, x + 32, 32);
  sp(72, 6, x, 64, o, 64);
}
void jz(const u8 *z, const u8 *b, u8 *o) {
  u8 c[32 + CT];
  memcpy(c, z, 32);
  memcpy(c + 32, b, CT);
  sp(136, 31, c, 32 + CT, o, 32);
}
void raw(const u8 *a, const u8 *b, u8 *m) {
  ini();
  P s[KK], u, w = {0};
  u8 ek[EK];
  gen(a, ek, s);
  for (int i = 0; i < KK; i++) de(u, b + 32 * DU * i, DU), ntt(u), mac(w, s[i], u);
  inv(w);
  de(u, b + 32 * DU * KK, DV);
  for (int j = 0; j < 256; j++) u[j] = (u[j] + Q - w[j]) % Q;
  en(m, u, 1);
}
