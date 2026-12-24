// BLAKE3 compressions, for make.py
#include "interface.h"
#include "blake3.h"
void compress(const u32 *cv, const u32 *m, u32 flags, u32 *o) {
  u32 r[16];
  b3c(cv ? cv : B3IV, m, 0, 64, flags, r);
  memcpy(o, r, 32);
}
// the end of the chain over n groups (D, S), as a validator computes it from the list
void chain(const u32 *key, const u32 *list, long n, u32 *o) {
  u32 m[16] = {};
  for (long i = 0; i < n; i++) {
    compress(key, list + 16 * i, 10, m + 8);
    compress(key, m, 10, m);
  }
  memcpy(o, m, 32);
}
