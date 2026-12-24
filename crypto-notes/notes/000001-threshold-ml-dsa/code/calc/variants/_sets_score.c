/* The score of Pick for all offsets, for any parameter set. _sets_pick.py has the same code in numpy. */
#include <stdint.h>
void score(const uint16_t *w, const uint16_t *first, const uint16_t *second, uint32_t *out, int n, int rows, int cell, int near) {
  uint16_t base[2048];
  for (int f = 0; f < rows; f++) {
    for (int m = 0; m < n; m++) base[m] = (uint16_t)(w[m] + second[n * f + m] + cell / 2);
    for (int e = 0; e < 512; e++) {
      const uint16_t *a = first + n * e;
      uint32_t sum = 0;
      for (int m = 0; m < n; m++) {
        int16_t d = (int16_t)(((uint16_t)(base[m] + a[m]) & (cell - 1)) - cell / 2);
        d = (int16_t)((d < 0 ? -d : d) - near);
        d = d > 0 ? d : 0;
        sum += (uint32_t)(d * d);
      }
      out[512 * f + e] = sum;
    }
  }
}
