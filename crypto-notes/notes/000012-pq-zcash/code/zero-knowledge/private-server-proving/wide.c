// gcc -O3 -march=native wide.c   (AVX-512 with IFMA)
// Arithmetic modulo a prime p = c 2^52 + 1 of 100 bits, eight lanes at once: products, transforms,
// products in the quadratic extension, small integer sums, and a whole range check by logarithmic derivatives.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <immintrin.h>
#include <x86intrin.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef __m512i Z;
typedef struct { Z l, h; } F;        // value below 2p, low limb below 2^52, Montgomery form with R = 2^104
typedef struct { F a, b; } E;        // a + b x, x^2 = 3
#define IN static inline __attribute__((always_inline))
#define BEST(R, body) ({ u64 b_ = ~0ULL; for (int r_ = 0; r_ < R; r_++) { u64 t_ = __rdtsc(); body; t_ = __rdtsc() - t_; if (t_ < b_) b_ = t_; } b_; })
#define B(x) _mm512_set1_epi64(x)
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64
static const u64 M = (1ULL << 52) - 1; static u64 C, st = 88172645463325252ULL; static u128 P;
static u64 rn(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static u128 smul(u128 a, u128 b) { u128 r = 0; for (a %= P; b; b >>= 1, a = 2 * a % P) if (b & 1) r = (r + a) % P; return r; }
static u128 spow(u128 a, u128 e) { u128 r = 1; for (; e; e >>= 1, a = smul(a, a)) if (e & 1) r = smul(r, a); return r; }
IN F red(Z l, Z h) { Z m = B(M); h += l >> 52; l &= m; Z a = l - B(2), b = h - B(2 * C) + (a >> 63); __mmask8 k = _mm512_movepi64_mask(b);
  return (F){_mm512_mask_blend_epi64(k, a & m, l), _mm512_mask_blend_epi64(k, b, h)}; }
IN F add(F x, F y) { return red(x.l + y.l, x.h + y.h); }
IN F sub(F x, F y) { return red(x.l - y.l + B(2), x.h - y.h + B(2 * C)); }
typedef struct { Z t0, t1, t2, t3; } T; // an unreduced sum of products
IN T mac(T t, F x, F y) { return (T){LO(t.t0, x.l, y.l), LO(LO(HI(t.t1, x.l, y.l), x.l, y.h), x.h, y.l), LO(HI(HI(t.t2, x.l, y.h), x.h, y.l), x.h, y.h), HI(t.t3, x.h, y.h)}; }
IN F mont(T t) { Z c = B(C), m = B(M), u = -t.t0 & m; t.t1 = LO(t.t1 + ((t.t0 + u) >> 52), u, c); t.t2 = HI(t.t2, u, c); u = -t.t1 & m; t.t2 = LO(t.t2 + ((t.t1 + u) >> 52), u, c);
  return (F){t.t2 & m, HI(t.t3, u, c) + (t.t2 >> 52)}; }
IN F mul(F x, F y) { return mont(mac((T){0}, x, y)); }
IN E eadd(E x, E y) { return (E){add(x.a, y.a), add(x.b, y.b)}; }
IN E esub(E x, E y) { return (E){sub(x.a, y.a), sub(x.b, y.b)}; }
IN E emul(E x, E y) { Z l = y.b.l + y.b.l + y.b.l; F t = {l & B(M), y.b.h + y.b.h + y.b.h + (l >> 52)}; return (E){mont(mac(mac((T){0}, x.a, y.a), x.b, t)), mont(mac(mac((T){0}, x.a, y.b), x.b, y.a))}; }
static F bc(u128 v) { return (F){B((u64)v & M), B((u64)(v >> 52))}; }
static F rf(void) { F x; for (int i = 0; i < 8; i++) { x.l[i] = rn() & M; x.h[i] = rn() % C; } return x; }
static E re(void) { u128 a = (((u128)rn() << 64) | rn()) % P, b = (((u128)rn() << 64) | rn()) % P; return (E){bc(a), bc(b)}; }
static u128 val(F x, int i) { return ((u128)x.h[i] << 52 | (u64)x.l[i]) % P; }
static void *al(size_t n) { return aligned_alloc(64, n); }
static E lanesum(E x) { u128 a = 0, b = 0; for (int i = 0; i < 8; i++) a = (a + val(x.a, i)) % P, b = (b + val(x.b, i)) % P; return (E){bc(a), bc(b)}; }
static int eeq(E x, E y) { return val(x.a, 0) == val(y.a, 0) && val(x.b, 0) == val(y.b, 0); }
// eight independent transforms of length n, decimation in frequency
static void ntt(F *a, int n, const F *w) { for (int h = n / 2, s = 1; h; h /= 2, s *= 2) for (int i = 0; i < n; i += 2 * h) for (int j = 0; j < h; j++) { F x = a[i + j], y = a[i + j + h]; a[i + j] = add(x, y); a[i + j + h] = mul(sub(x, y), w[j * s]); } }
// Sum of 1/(X - v) over 8n small values: the tree of fractions, then one sumcheck per layer. Returns whether the last check of every small layer (s <= 64) holds.
static int logup(int n, const u64 *v, E *p, E *q, E *t, E *e) { int ok = 1; E X = re(), zero = {bc(0), bc(0)}; F r2 = bc(spow(2, 208));
  for (int i = 0; i < n; i++) q[n + i] = (E){sub(X.a, mul((F){_mm512_loadu_si512(v + 8 * i), B(0)}, r2)), X.b};
  for (int i = 0; i < n / 2; i++) p[n / 2 + i] = eadd(q[n + i], q[n + n / 2 + i]), q[n / 2 + i] = emul(q[n + i], q[n + n / 2 + i]);
  for (int s = n / 4; s; s /= 2) for (int i = 0; i < s; i++) { E *a = p + 2 * s + i, *b = q + 2 * s + i; p[s + i] = eadd(emul(a[0], b[s]), emul(a[s], b[0])); q[s + i] = emul(b[0], b[s]); }
  for (int s = 2; s < n; s *= 2) { int leaf = 2 * s == n, k = __builtin_ctz(s); E lam = re(), r[32]; for (int j = 0; j < k; j++) r[j] = re();
    e[0] = (E){rf(), rf()}; for (int j = k - 1, m = 1; j > 0; j--, m *= 2) for (int i = 0; i < m; i++) e[m + i] = emul(e[i], r[j]), e[i] = esub(e[i], e[m + i]); // weights of all variables but the first
    E *p0 = p + 2 * s, *p1 = p0 + s, *q0 = q + 2 * s, *q1 = q0 + s, claim = zero;
    for (int j = 0, h = s / 2; h; j++, h /= 2) { E g0 = zero, g1 = zero, g2 = zero, c = re();
#define H(a, b, x, y) (leaf ? eadd(eadd(x, y), emul(lam, emul(x, y))) : eadd(emul(a, y), emul(x, eadd(b, emul(lam, y)))))
      for (int i = 0; i < h; i++) { E dx = esub(q0[h + i], q0[i]), dy = esub(q1[h + i], q1[i]);
        if (leaf) { g0 = eadd(g0, emul(e[i], H(0[p0], 0[p0], q0[i], q1[i]))); g2 = eadd(g2, emul(e[i], emul(dx, dy))); }
        else { g0 = eadd(g0, emul(e[i], H(p0[i], p1[i], q0[i], q1[i]))); g2 = eadd(g2, emul(e[i], H(esub(p0[h + i], p0[i]), esub(p1[h + i], p1[i]), dx, dy))); }
        if (j == 0 && s <= 64) g1 = eadd(g1, emul(e[i], H(p0[h + i], p1[h + i], q0[h + i], q1[h + i]))); }
      if (leaf) g2 = emul(lam, g2);
      if (s <= 64) { g0 = lanesum(g0); g2 = lanesum(g2); // small layers: follow the claim to the end
        if (j == 0) { g1 = esub(esub(lanesum(g1), g0), g2); claim = eadd(g0, emul(r[0], eadd(g1, g2))); }
        else { E d = esub(claim, g0); u128 a = val(r[j].a, 0), b = val(r[j].b, 0), R = spow(2, 104), Ri = spow(R, P - 2); a = smul(a, Ri); b = smul(b, Ri);
          u128 in = spow((smul(a, a) + P - smul(3, smul(b, b))) % P, P - 2); g1 = esub(emul(d, (E){bc(smul(smul(a, in), R)), bc(smul(smul(P - b, in), R))}), g2); }
        claim = eadd(g0, emul(c, eadd(g1, emul(c, g2)))); }
      E *o = t; for (int i = 0; i < h; i++) { o[2 * s + i] = eadd(q0[i], emul(c, esub(q0[h + i], q0[i]))); o[3 * s + i] = eadd(q1[i], emul(c, esub(q1[h + i], q1[i])));
        if (!leaf) o[i] = eadd(p0[i], emul(c, esub(p0[h + i], p0[i]))), o[s + i] = eadd(p1[i], emul(c, esub(p1[h + i], p1[i]))); }
      p0 = o; p1 = o + s; q0 = o + 2 * s; q1 = o + 3 * s; if (h > 1) for (int i = 0; i < h / 2; i++) e[i] = eadd(e[i], e[h / 2 + i]); }
    if (s <= 64) ok &= eeq(claim, lanesum(emul(e[0], H(p0[0], p1[0], q0[0], q1[0])))); }
  return ok; }
int main(void) { for (C = (1ULL << 48) - 1;; C--) { P = ((u128)C << 52) + 1; if (spow(2, P - 1) == 1 && spow(3, (P - 1) / 2) == P - 1) break; }
  printf("p = %lu * 2^52 + 1\n", C);
  int n = 1 << 13, ok = 1; F *a = al(128 * n), *b = al(128 * n), *w = al(128 * n); for (int i = 0; i < n; i++) a[i] = rf(), b[i] = rf();
  for (int i = 0; i < 64; i++) { F c = mul(a[i], b[i]), s = add(a[i], b[i]), d = sub(a[i], b[i]); u128 x = val(a[i], 3), y = val(b[i], 3); ok &= smul(val(c, 3), spow(2, 104)) == smul(x, y) && val(s, 3) == (x + y) % P && val(d, 3) == (x + P - y) % P; }
  u128 g = spow(3, (P - 1) / n); for (int i = 0; i < n / 2; i++) w[i] = bc(smul(spow(g, i), spow(2, 104)));
  memcpy(b, a, 128 * n); ntt(b, n, w); u128 s = 0; for (int i = 0; i < n; i++) s = (s + smul(val(a[i], 1), spow(g, i))) % P; ok &= s == val(b[n / 2], 1);
  printf("check %s\n", ok ? "OK" : "BAD");
  printf("product %.2f cycles\n", BEST(50, for (int i = 0; i < 256; i++) w[n / 2 + i] = mul(a[i], b[i])) / 2048.);
  printf("sum %.2f cycles\n", BEST(50, for (int i = 0; i < 256; i++) w[n / 2 + i] = add(a[i], b[i])) / 2048.);
  printf("butterfly %.2f cycles (length 2^13)\n", BEST(10, ntt(b, n, w)) / (8. * n / 2 * 13));
  E *x = (E *)a, *y = (E *)b, *o = al(256 * 256); printf("quadratic product %.2f cycles\n", BEST(50, for (int i = 0; i < 256; i++) o[i] = emul(x[i], y[i])) / 2048.);
  int m = 1 << 15, K = 48; uint32_t *v = al(4 * m * K), cf[6 * 48]; Z *acc = al(8 * m * 6); for (int i = 0; i < m * K; i++) v[i] = rn() & 0x7fff; for (int i = 0; i < 6 * K; i++) cf[i] = rn() >> 34;
  printf("integer sum of 15-bit by 30-bit products %.3f cycles a term\n", BEST(5, for (int j = 0; j < m; j += 8) { Z t[6] = {0}; for (int i = 0; i < K; i++) { Z u = _mm512_cvtepu32_epi64(_mm256_load_si256((void *)(v + i * m + j)));
    for (int c = 0; c < 6; c++) t[c] += _mm512_mul_epu32(u, B(cf[6 * i + c])); } for (int c = 0; c < 6; c++) acc[j / 8 * 6 + c] = t[c]; }) / (6. * m * K));
  n = 1 << 17; u64 *u = al(64 * n); for (int i = 0; i < 8 * n; i++) u[i] = rn() & 0x7fff; E *p = al(512L * n), *q = al(512L * n), *t = al(512L * n), *e = al(128L * n);
  u64 c = BEST(3, ok = logup(n, u, p, q, t, e)); printf("range check by logarithmic derivatives %.1f cycles a value (2^20 values) %s %lu\n", c / (8. * n), ok ? "OK" : "BAD", (u64)acc[5][1] & 1); }
