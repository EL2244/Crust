/* The compiler knows nothing of a value that has passed a barrier, and wipe clears its bytes and no others. */
#include "mldsa.c"
static inline uint32_t open32(uint32_t x) { return x; }
int main(void) {
  uint32_t a = hide32(5), c = open32(5); uint64_t b = hide64(5); uint8_t w[4] = {1, 1, 1, 1};
  wipe(w + 1, 2);
  return __builtin_constant_p(a) || __builtin_constant_p(b) || !__builtin_constant_p(c) || a != 5 || b != 5 || w[0] + w[3] != 2 || w[1] + w[2];
}
