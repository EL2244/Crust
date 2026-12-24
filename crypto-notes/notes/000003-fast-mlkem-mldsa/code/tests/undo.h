/* The inverse of the Keccak permutation. Its step chi has order 4, and theta has order 192. */
#include <stdint.h>
#include <string.h>

static void undo(uint64_t s[25]) {
#define TURN(x, n) ((x) << (n) | (x) >> (63 - (n)) >> 1)
  uint64_t constant[24] = {0}, t[25];
  for (unsigned r = 0, x = 1; r < 24 * 7; r++, x = x << 1 ^ (x >> 7) * 0x171)
    constant[r / 7] |= (uint64_t)(x & 1) << ((1 << r % 7) - 1);
  for (int r = 23; r >= 0; r--) {
    s[0] ^= constant[r];
    for (int n = 0; n < 3; n++) {
      memcpy(t, s, 200);
      for (int i = 0; i < 25; i++)
        s[i] = t[i] ^ (~t[i / 5 * 5 + (i + 1) % 5] & t[i / 5 * 5 + (i + 2) % 5]);
    }
    memcpy(t, s, 200);
    for (int n = 0, x = 1, y = 0, next; n < 24; n++, next = (2 * x + 3 * y) % 5, x = y, y = next)
      s[x + 5 * y] = TURN(t[y + 5 * ((2 * x + 3 * y) % 5)], -((n + 1) * (n + 2) / 2) & 63);
    for (int n = 0; n < 191; n++) {
      for (int x = 0; x < 5; x++)
        t[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
      for (int i = 0; i < 25; i++)
        s[i] ^= t[(i + 4) % 5] ^ TURN(t[(i + 1) % 5], 1);
    }
  }
}
