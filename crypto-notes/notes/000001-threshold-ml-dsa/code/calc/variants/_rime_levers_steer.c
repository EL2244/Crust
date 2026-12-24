// The search of the coordinator in section 8 of specs/rime-capped-levers.md: 128 runs of Centre with 512 turns each, and the index of least score.
#include <stdint.h>
#include <string.h>
#define Q 8380417
#define G 523776
typedef int64_t i64; typedef int32_t i32; typedef int16_t i16; typedef uint16_t u16; typedef uint8_t u8; typedef uint32_t u32;
static void ntt(i64 *w, const i64 *z) {
  int m = 0;
  for (int ln = 128; ln >= 1; ln /= 2) for (int s = 0; s < 256; s += 2*ln) { i64 t0 = z[++m]; for (int j = s; j < s + ln; j++) { i64 t = t0*w[j + ln] % Q; w[j + ln] = (w[j] - t + Q) % Q; w[j] = (w[j] + t) % Q; } }
}
static void intt(i64 *w, const i64 *z) {
  int m = 256;
  for (int ln = 1; ln < 256; ln *= 2) for (int s = 0; s < 256; s += 2*ln) { i64 t0 = Q - z[--m]; for (int j = s; j < s + ln; j++) { i64 t = w[j]; w[j] = (t + w[j + ln]) % Q; w[j + ln] = t0*((t - w[j + ln] + Q) % Q) % Q; } }
  for (int j = 0; j < 256; j++) w[j] = w[j]*8347681 % Q;
}
static void centre(const u8 *dual, const i16 *mu, const i32 *Y, const i64 *w, i32 *y) {
  u8 f[256]; i16 g[512]; u32 s[256];
  for (int p = 0; p < 256; p++) f[p] = ((((((w[p] << 16) + Q/2)/Q) & 65535) + 128) >> 8) & 15;
  for (int j = 0; j < 512; j++) { u16 x = 8; for (int p = 0; p < 256; p++) x += (u16)dual[256*j + p]*f[p]; g[j] = (x & 15) - 8; }
  for (int j = 191; j >= 0; j--) { u32 a = 512*(i32)g[j] + 4096; for (int i = (j + 1) & ~31; i < 512; i++) a += (u32)((i32)mu[512*j + i]*g[i]); g[j] = (i16)((i32)g[j] - 16*((i32)a >> 13)); }
  memset(s, 0, sizeof s);
  for (int j = 0; j < 512; j++) { u32 c = (u32)(i32)g[j]; for (int p = 0; p < 256; p++) s[p] += c*(u32)Y[256*j + p]; }
  for (int p = 0; p < 256; p++) y[p] = (i32)(s[p] << 8) >> 12;
}
static inline i64 rot(const i64 *a, int p, int e) { int i = (p & 255) - e, neg = 0; while (i < 0) { i += 256; neg ^= 1; } i64 v = a[(p & ~255) + i]; return neg ? -v : v; }
// base: the points d* k; high: -2^13 t1 mod q; a0: column 0 as transforms; a1: column 1; P = A0 v0; T: the phases of the turns of P on rows 1 to 5.
// All indices are scored on phases of 16 bits, and the best 16 of them exactly. It returns the least score, with its index, b on the scored rows, the points mod q - 1 and u_0.
int search(const u8 *dual, const i16 *mu, const i32 *Y, const i64 *v0, const i64 *z, const i64 *a0, const i64 *a1, const i64 *P, const u16 *T, const i64 *base, const i64 *high,
           int L, int d0, int cap, i32 *index, u8 *idx, i32 *a, i32 *u) {
  static i64 o[128][1536]; static i32 y[128][256]; enum { K = 16 }; int dA = G/L, be[K]; u32 bs[K];
  for (int i = 0; i < K; i++) bs[i] = ~0u;
  for (int b = 0; b < 128; b++) {
    i64 w[256], h[256]; u16 st[1280];
    for (int p = 0; p < 256; p++) w[p] = ((base[p] + rot(a1, p, b) + high[p]) % Q + Q) % Q;
    centre(dual, mu, Y, w, y[b]);
    for (int p = 0; p < 256; p++) h[p] = (y[b][p] + Q) % Q;
    ntt(h, z);
    for (int r = 0; r < 6; r++) {
      i64 *x = o[b] + 256*r;
      for (int p = 0; p < 256; p++) x[p] = a0[256*r + p]*h[p] % Q;
      intt(x, z);
      for (int p = 0; p < 256; p++) x[p] = (x[p] + rot(a1, 256*r + p, b) + high[256*r + p] + Q) % Q;
    }
    for (int p = 0; p < 1280; p++) st[p] = (u16)((((base[256 + p] + o[b][256 + p] + dA/2) % G) << 16)/G);
    for (int r = 0; r < 512; r++) {
      const u16 *t = T + 1280*r; u32 s = 0;
      for (int k = 0; k < 5; k++) {
        u32 part = 0;
        for (int p = 256*k; p < 256*k + 256; p++) { u16 v = st[p] + t[p], n = (u16)(((u32)v*(u32)L) >> 16), m = L - n, d = n < m ? n : m; d = d > d0 ? d - d0 : 0; u16 c = d*d*d; part += c < cap ? c : cap; }
        s += part;
      }
      if (s < bs[K - 1]) { int i = K - 1; while (i > 0 && bs[i - 1] > s) { bs[i] = bs[i - 1]; be[i] = be[i - 1]; i--; } bs[i] = s; be[i] = 512*b + r; }
    }
  }
  u32 least = ~0u; int e = 0;
  for (int i = 0; i < K; i++) {
    int b = be[i]/512, r = be[i] % 512; u32 s = 0;
    for (int p = 256; p < 1536; p++) { i64 v = (o[b][p] + rot(P, p, r) + Q) % Q; int k = (base[p]/dA + (v + dA/2)/dA) % L, d = k < L - k ? k : L - k; d = d > d0 ? d - d0 : 0; d = d*d*d; s += d < cap ? d : cap; }
    if (s < least) { least = s; e = be[i]; }
  }
  int b = e/512, r = e % 512; *index = e;
  for (int p = 0; p < 1536; p++) { i64 v = (o[b][p] + rot(P, p, r) + Q) % Q; a[p] = (base[p] + v) % (Q - 1); if (p >= 256) idx[p - 256] = (base[p]/dA + (v + dA/2)/dA) % L; }
  for (int p = 0; p < 256; p++) u[p] = y[b][p] + rot(v0, p, r);
  return least;
}
