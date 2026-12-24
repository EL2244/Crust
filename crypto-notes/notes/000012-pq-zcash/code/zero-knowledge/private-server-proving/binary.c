// gcc -O3 -march=native binary.c   (AVX-512 with GFNI)
// Kernels for a Ligero argument over F = GF(2^16) with challenges in E = GF(2^176), a vector space of dimension 11 over F.
// Elements of F are a0 + a1 y over GF(256), y^2 = y + c, stored as two planes of 64 bytes.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <immintrin.h>
#include <x86intrin.h>
typedef uint64_t u64; typedef uint8_t u8; typedef __m512i Z; typedef struct { Z a, b; } V; typedef struct { Z w, x, y, z; } K;
#define IN static inline __attribute__((always_inline))
#define BEST(R, ...) ({ u64 b_ = ~0ULL; for (int r_ = 0; r_ < R; r_++) { u64 t_ = __rdtsc(); __VA_ARGS__; t_ = __rdtsc() - t_; if (t_ < b_) b_ = t_; } b_; })
#define G _mm512_gf2p8mul_epi8
#define X3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
static u8 c; static u64 st = 88172645463325252ULL; static u64 rn(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static u8 m8(u8 a, u8 b) { u8 r = 0; for (; b; b >>= 1, a = a << 1 ^ (a >> 7) * 0x1b) if (b & 1) r ^= a; return r; }
static unsigned m16(unsigned a, unsigned b) { u8 h = m8(a >> 8, b >> 8); return (m8(a, b) ^ m8(c, h)) | (m8(a, b >> 8) ^ m8(a >> 8, b) ^ h) << 8; }
typedef struct { u8 w, x, y, z; } k8; static k8 pre(unsigned t) { return (k8){t, m8(c, t >> 8), t >> 8, t ^ t >> 8}; }
IN V mac(V s, V v, k8 k) { return (V){X3(s.a, G(v.a, _mm512_set1_epi8(k.w)), G(v.b, _mm512_set1_epi8(k.x))), X3(s.b, G(v.a, _mm512_set1_epi8(k.y)), G(v.b, _mm512_set1_epi8(k.z)))}; }
static unsigned at(V v, int i) { return ((u8 *)&v.a)[i] | ((u8 *)&v.b)[i] << 8; }
// the butterflies of an additive transform of length n on 64 polynomials at once, one constant for each block
static void fft(V *a, int n, const k8 *t) { for (int h = n / 2, b = 1; h; h /= 2, b *= 2) for (int i = 0; i < b; i++) for (V *u = a + 2 * h * i, *e = u + h; u < e; u++) { V x = mac(u[0], u[h], t[b + i]); u[0] = x; u[h] = (V){u[h].a ^ x.a, u[h].b ^ x.b}; } }
int main(void) { for (c = 1;; c++) { int r = 0; for (int y = 0; y < 256; y++) r |= (m8(y, y) ^ y) == c; if (!r) break; }
  int n = 8192, N = 2048, ok = 1; V *a = aligned_alloc(64, 128 * n), s[11]; k8 *t = malloc(4 * 11 * n); unsigned *tv = malloc(4 * 11 * n); u64 *m = malloc(8 * 22 * N);
  for (int i = 0; i < 16 * n; i++) ((u64 *)a)[i] = rn(); for (int i = 0; i < 11 * n; i++) tv[i] = rn() & 65535, t[i] = pre(tv[i]); for (int i = 0; i < 22 * N; i++) m[i] = rn();
  u64 e = BEST(20, for (int k = 0; k < 11; k++) s[k] = (V){0}; for (int i = 0; i < N; i++) { V v = a[i]; _Pragma("GCC unroll 11") for (int k = 0; k < 11; k++) s[k] = mac(s[k], v, t[11 * i + k]); });
  unsigned r = 0; for (int i = 0; i < N; i++) r ^= m16(at(a[i], 5), tv[11 * i + 7]); ok &= r == at(s[7], 5);
  Z o[22]; u64 f = BEST(20, for (int k = 0; k < 22; k++) o[k] = (Z){0}; for (int i = 0; i < N; i++) { Z v = a[i].a; _Pragma("GCC unroll 22") for (int k = 0; k < 22; k++) o[k] ^= _mm512_gf2p8affine_epi64_epi8(v, _mm512_set1_epi64(m[22 * i + k]), 0); });
  r = 0; for (int i = 0; i < N; i++) r ^= __builtin_parity(((u8 *)&a[i].a)[9] & m[22 * i + 3] >> 56); ok &= r == (((u8 *)&o[3])[9] & 1);
  V p = {0}; Z cc = _mm512_set1_epi8(c); u64 g = BEST(20, for (int i = 0; i < N; i += 2) { Z h = G(a[i].b, a[i + 1].b), l = G(a[i].a, a[i + 1].a); p = (V){X3(p.a, l, G(h, cc)), X3(p.b, l, G(a[i].a ^ a[i].b, a[i + 1].a ^ a[i + 1].b))}; });
  for (int k = 0; k < 11; k++) p.a ^= s[k].a ^ s[k].b ^ o[2 * k] ^ o[2 * k + 1]; // keeps every sum alive
  printf("check %s %d\n", ok ? "OK" : "BAD", at(p, 0) & 1);
  printf("constant of E times element of F, summed: %.3f cycles\n", e / (64. * N));
  printf("constants of E selected by eight bits, summed: %.3f cycles a byte\n", f / (64. * N));
  printf("product in F: %.3f cycles\n", g / (32. * N));
  printf("butterfly %.3f cycles (length 2^13)\n", BEST(10, fft(a, n, t)) / (64. * n / 2 * 13)); }
