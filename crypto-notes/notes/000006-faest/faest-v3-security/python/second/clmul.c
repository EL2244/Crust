// Multiplies polynomials over F_2, held in little-endian 64-bit words, without reduction.
// faest.py compiles this file on first use, and falls back to Python if it cannot.

#include <emmintrin.h>
#include <stdint.h>
#include <string.h>
#include <wmmintrin.h>

void clmul(const uint8_t *pa, int na, const uint8_t *pb, int nb, uint8_t *pout) {
  uint64_t a[16], b[16], out[32];
  memcpy(a, pa, 8 * na);
  memcpy(b, pb, 8 * nb);
  memset(out, 0, sizeof out);
  for (int i = 0; i < na; i++)
    for (int j = 0; j < nb; j++) {
      __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a[i]), _mm_cvtsi64_si128(b[j]), 0);
      out[i + j] ^= (uint64_t)_mm_cvtsi128_si64(p);
      out[i + j + 1] ^= (uint64_t)_mm_cvtsi128_si64(_mm_srli_si128(p, 8));
    }
  memcpy(pout, out, 8 * (na + nb));
}
