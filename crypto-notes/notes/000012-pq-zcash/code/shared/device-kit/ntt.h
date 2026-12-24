// Arithmetic modulo the prime of FIPS 204. On a Cortex-M4 link ntt_asm.s (it uses FPU registers s0 to s10); elsewhere the transforms below are used.
// ntt: inputs below q in size, outputs below 9q, in the standard's order. intt: inputs below q, outputs below q, times 2^32.
#ifndef NTT_H
#define NTT_H
#include <stdint.h>
#define NTT_Q 8380417
#define NTT_R (-4186625) // 2^32 mod q

// a/2^32 mod q in (-q,q) for |a| < 2^31 q. 4236238847 is -1/q mod 2^32, so the low word of the sum is zero.
static inline int32_t mont(int64_t a) {
  int32_t m = (int32_t)((uint32_t)a * 4236238847u);
  return (int32_t)((a + (int64_t)m * NTT_Q) >> 32);
}
// At most 3q/4 in size for |a| < 2^31 - 2^22. Barrett reduction with factor 1, since q = 2^23 - 8191; the formula is that of the CRYSTALS-Dilithium authors.
static inline int32_t reduce(int32_t a) { return a - ((a + (1 << 22)) >> 23) * NTT_Q; }
// (-q,q) to [0,q).
static inline int32_t lift(int32_t a) { return a + (a >> 31 & NTT_Q); }

#ifdef __thumb2__
void ntt(int32_t *a), intt(int32_t *a);
#else
// Entry i is 2^32 1753^brv8(i) mod q, below q in size.
static const int32_t *ntt_roots(void) {
  static int32_t w[256];
  if (!w[0]) {
    int64_t p = NTT_R;
    for (int e = 0; e < 256; e++, p = p * 1753 % NTT_Q) {
      int i = 0;
      for (int b = 0; b < 8; b++) i |= (e >> b & 1) << (7 - b);
      w[i] = (int32_t)p;
    }
  }
  return w;
}
// Algorithm 41. A layer with n blocks uses roots n to 2n-1 and adds less than q to every entry.
static void ntt(int32_t *a) {
  const int32_t *w = ntt_roots();
  for (int n = 1, d = 128; d; n *= 2, d /= 2)
    for (int k = 0; k < n; k++)
      for (int32_t *x = a + 2 * d * k, *end = x + d; x < end; x++) {
        int32_t t = mont((int64_t)w[n + k] * x[d]);
        x[d] = x[0] - t, x[0] += t;
      }
}
// Algorithm 42. Entries at most double per layer and 256 q < 2^31. The last factor is 2^32 2^32 / 256.
static void intt(int32_t *a) {
  const int32_t *w = ntt_roots();
  for (int n = 128, d = 1; n; n /= 2, d *= 2)
    for (int k = 0; k < n; k++)
      for (int32_t *x = a + 2 * d * k, *end = x + d; x < end; x++) {
        int32_t t = x[d] - x[0];
        x[0] += x[d], x[d] = mont((int64_t)w[2 * n - 1 - k] * t);
      }
  for (int i = 0; i < 256; i++) a[i] = mont((int64_t)((1ull << 56) % NTT_Q) * a[i]);
}
#endif
#endif
