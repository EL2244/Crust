// Matrix kernels modulo q = 2^kappa, in 64-bit words. Bits above kappa are left as they fall.
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint8_t u8;
typedef uint64_t u64;
typedef u64 vec __attribute__((vector_size(64), aligned(64)));
typedef u8 bytes __attribute__((vector_size(64)));
enum { D = 256, TILE = 64, GROUPS = 16 };

static void *mem(size_t n) { return memset(aligned_alloc(64, (n + 127) & ~(size_t)63), 0, (n + 127) & ~(size_t)63); }
static u64 sum(vec a) { u64 s = 0; for (int i = 0; i < 8; i++) s += a[i]; return s; }

// Eight values of kappa <= 56 bits fill kappa bytes. Reading them is one shuffle and one shift.
static bytes pick;
static vec drop;
static int kappa;
static void set_kappa(int k) {
  kappa = k;
  for (int i = 0; i < 8; i++) {
    drop[i] = i * k % 8;
    for (int j = 0; j < 8; j++) pick[8 * i + j] = i * k / 8 + j;
  }
}
static inline vec load8(const u8 *p) {
  bytes b;
  memcpy(&b, p, 64);
  return (vec)__builtin_shuffle(b, pick) >> drop;
}
static void unpack(const u8 *p, size_t words, u64 *out) {
  for (size_t j = 0; j < words / 8; j++) ((vec *)out)[j] = load8(p + j * kappa);
}
// Writes words * kappa bits, and up to eight zero bytes after them.
static void pack(const u64 *in, size_t words, u8 *p) {
  u64 mask = ((u64)1 << kappa) - 1, carry = 0;
  int held = 0;
  for (size_t j = 0; j < words; j++) {
    u64 x = carry | (in[j] & mask) << held;
    int full = (held + kappa) / 8;
    memcpy(p, &x, 8);
    p += full, held = (held + kappa) % 8, carry = x >> 8 * full;
  }
  memcpy(p, &carry, 8);
}

// out = M x for one vector; M has D packed rows of c values, c a multiple of 8.
static void product_packed(const u8 *M, int c, const u64 *x, u64 *out) {
  const vec *xv = (const vec *)x;
  size_t row = (size_t)c / 8 * kappa;
  for (int i = 0; i < D; i += 4) {
    const u8 *r = M + i * row;
    vec a0 = {0}, a1 = {0}, a2 = {0}, a3 = {0};
    for (int j = 0; j < c / 8; j++, r += kappa) {
      a0 += load8(r) * xv[j]; a1 += load8(r + row) * xv[j]; a2 += load8(r + 2 * row) * xv[j]; a3 += load8(r + 3 * row) * xv[j];
    }
    out[i] = sum(a0); out[i + 1] = sum(a1); out[i + 2] = sum(a2); out[i + 3] = sum(a3);
  }
}
// out[e] = M X[e] for k vectors, k a multiple of 16, in blocks of four rows by four vectors.
// M has D rows of c words, and the vectors are stride words apart.
static void product_batch(const u64 *M, int c, const u64 *X, int stride, int k, u64 *out) {
  int w = c / 8, z = stride / 8;
  for (int e0 = 0; e0 < k; e0 += 16)
    for (int i = 0; i < D; i += 4)
      for (int e = e0; e < e0 + 16; e += 4) {
        const vec *r = (const vec *)(M + (size_t)i * c), *x = (const vec *)(X + (size_t)e * stride);
        vec a[4][4] = {{{0}}};
        for (int j = 0; j < w; j++)
          for (int s = 0; s < 4; s++)
            for (int t = 0; t < 4; t++) a[s][t] += r[s * w + j] * x[t * z + j];
        for (int s = 0; s < 4; s++)
          for (int t = 0; t < 4; t++) out[(size_t)(e + t) * D + i + s] = sum(a[s][t]);
      }
}
// acc[e] += A delta[e] for k ternary vectors. A is stored by columns of rows words.
// code[e][g] in 0..26 holds three ternary digits; the 27 signed sums of three columns are tabulated per tile.
static void shift_batch(const u64 *A, int rows, int groups, const u8 *code, int k, u64 *acc) {
  static vec tab[GROUPS * 27 * 8];
  for (int r0 = 0; r0 < rows; r0 += TILE)
    for (int g0 = 0; g0 < groups; g0 += GROUPS) {
      int n = groups - g0 < GROUPS ? groups - g0 : GROUPS;
      for (int g = 0; g < n; g++) {
        const vec *c0 = (const vec *)(A + (size_t)(3 * (g0 + g)) * rows + r0), *c1 = c0 + rows / 8, *c2 = c1 + rows / 8;
        vec *t = tab + (size_t)g * 27 * 8;
        for (int v = 0; v < 8; v++) {
          vec x = -c0[v] - c1[v] - c2[v];
          for (int a = 0; a < 3; a++, x += c2[v]) {
            vec y = x;
            for (int b = 0; b < 3; b++, y += c1[v]) {
              vec z = y;
              for (int c = 0; c < 3; c++, z += c0[v]) t[(9 * a + 3 * b + c) * 8 + v] = z;
            }
          }
        }
      }
      for (int e = 0; e < k; e++) {
        vec *o = (vec *)(acc + (size_t)e * rows + r0), a[8];
        const u8 *cd = code + (size_t)e * groups + g0;
        for (int v = 0; v < 8; v++) a[v] = o[v];
        for (int g = 0; g < n; g++) {
          const vec *t = tab + ((size_t)g * 27 + cd[g]) * 8;
          for (int v = 0; v < 8; v++) a[v] += t[v];
        }
        for (int v = 0; v < 8; v++) o[v] = a[v];
      }
    }
}
