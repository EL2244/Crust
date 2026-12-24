/* The score of Pick (specs/moulin-signing.md, section 6) for all 8,192 offsets. _pick.py has the same code in numpy. */
#include <stdint.h>
void score(const uint16_t *w, const uint16_t *first, const uint16_t *second, uint32_t *out) {
  for (int f = 0; f < 16; f++) {
    uint16_t base[1536];
    for (int m = 0; m < 1536; m++) base[m] = (uint16_t)(w[m] + second[1536 * f + m] + 512);
    for (int e = 0; e < 512; e++) {
      const uint16_t *a = first + 1536 * e;
      uint32_t sum = 0;
      for (int m = 0; m < 1536; m++) {
        int16_t d = (int16_t)(((uint16_t)(base[m] + a[m]) & 1023) - 512);
        d = (int16_t)((d < 0 ? -d : d) - 390);
        d = d > 0 ? d : 0;
        sum += (uint32_t)(d * d);
      }
      out[512 * f + e] = sum;
    }
  }
}
