// SHAKE256 streams, exact negacyclic products, table samplers.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <gmp.h>
#include "../../shared/keccakf.h"
typedef uint8_t u8; typedef uint32_t u32; typedef uint64_t u64; typedef int32_t i32; typedef int64_t i64;
typedef unsigned __int128 u128; typedef __int128 i128;

static void keccak(u64 *s) { keccak_f1600(s); }
typedef struct { u64 s[25]; int p; } xof;
static void xin(xof *x, const void *d, int n) {
  const u8 *b = d; u8 *s = (u8 *)x->s;
  while (n > 0) {
    int c = 136 - x->p < n ? 136 - x->p : n;
    for (int i = 0; i < c; i++) s[x->p + i] ^= b[i];
    x->p += c; b += c; n -= c;
    if (x->p == 136) { keccak(x->s); x->p = 0; }
  }
}
static void xstart(xof *x, u8 role) { memset(x, 0, sizeof *x); xin(x, &role, 1); }
static void xend(xof *x) { u8 *s = (u8 *)x->s; s[x->p] ^= 0x1f; s[135] ^= 0x80; keccak(x->s); x->p = 0; }
static inline u64 x64(xof *x) { if (x->p == 136) { keccak(x->s); x->p = 0; } u64 v = x->s[x->p / 8]; x->p += 8; return v; }
static void xout(xof *x, u8 *o, int n) { while (n > 0) { u64 v = x64(x); memcpy(o, &v, n < 8 ? n : 8); o += 8; n -= 8; } }
static inline double xunit(xof *x) { return (x64(x) >> 11) * 0x1p-53; }

// Products in Z[x]/(x^d+1) through a transform modulo a 50-bit prime P; exact while results stay below P/2.
static u64 P, PINV, R2, ZF[256], ZI[256], DINV; static int d;
static inline u64 red(u128 t) { u64 m = (u64)t * PINV, r = (t + (u128)m * P) >> 64; return r >= P ? r - P : r; }
static inline u64 mul(u64 a, u64 b) { return red((u128)a * b); }
static u64 pw(u64 a, u64 e) { u64 r = 1; for (; e; e >>= 1, a = (u128)a * a % P) if (e & 1) r = (u128)r * a % P; return r; }
static void ntt_init(int deg) {
  d = deg; mpz_t z; mpz_init(z);
  for (P = (1ULL << 50) - 511;; P -= 512) { mpz_set_ui(z, P); if (mpz_probab_prime_p(z, 40)) break; }
  mpz_clear(z);
  u64 i = P; for (int k = 0; k < 6; k++) i *= 2 - P * i;
  PINV = -i; u64 R = (((u128)1) << 64) % P; R2 = (u128)R * R % P;
  u64 w; for (u64 g = 2;; g++) { w = pw(g, (P - 1) / (2 * d)); if (pw(w, d) == P - 1) break; }
  int lg = __builtin_ctz(d);
  for (int k = 0; k < d; k++) {
    int b = 0; for (int j = 0; j < lg; j++) b |= ((k >> j) & 1) << (lg - 1 - j);
    ZF[k] = mul(pw(w, b), R2); ZI[k] = mul(pw(w, 2 * d - b), R2);
  }
  DINV = mul(pw(d, P - 2), R2);
}
static void ntt(u64 *a, const i32 *x) {
  for (int i = 0; i < d; i++) a[i] = x[i] < 0 ? P + x[i] : (u64)x[i];
  for (int len = d / 2, k = 1; len; len >>= 1)
    for (int s = 0; s < d; s += 2 * len) {
      u64 z = ZF[k++];
      for (int j = s; j < s + len; j++) {
        u64 t = mul(a[j + len], z), u = a[j] + t, v = a[j] + P - t;
        a[j] = u >= P ? u - P : u; a[j + len] = v >= P ? v - P : v;
      }
    }
}
static void intt(i64 *o, u64 *a) {  // centred result
  for (int len = 1; len < d; len <<= 1)
    for (int s = 0, k = d / (2 * len); s < d; s += 2 * len, k++)
      for (int j = s; j < s + len; j++) {
        u64 u = a[j] + a[j + len], v = a[j] + P - a[j + len];
        a[j] = u >= P ? u - P : u; a[j + len] = mul(v, ZI[k]);
      }
  for (int i = 0; i < d; i++) { u64 v = mul(a[i], DINV); o[i] = v > P / 2 ? (i64)v - (i64)P : (i64)v; }
}

// Discrete Gaussian: a sign bit and a cumulative table of |x| with "bits" bits, cut at 13 widths.
typedef struct { int n; u64 *c; } gauss;
static gauss gmake(int s, int bits) {
  gauss g = {13 * s + 1, malloc(8 * (13 * s + 1))}; long double t = 0, a = 0;
  for (int x = 0; x < g.n; x++) t += (x ? 2 : 1) * expl(-(long double)x * x / (2.0L * s * s));
  for (int x = 0; x < g.n; x++) {
    a += (x ? 2 : 1) * expl(-(long double)x * x / (2.0L * s * s));
    g.c[x] = (u64)roundl(ldexpl(a / t, bits)) << (53 - bits);
  }
  g.c[g.n - 1] = 1ULL << 53; return g;
}
static inline i32 gdraw(const gauss *g, xof *x) {
  u64 v = x64(x), u = v >> 11; int lo = 0, hi = g->n - 1;
  while (lo < hi) { int m = (lo + hi) >> 1; if (u < g->c[m]) hi = m; else lo = m + 1; }
  return v & 1 ? -lo : lo;
}
