/* SHA-3 and SHAKE, absorbed and squeezed in pieces, with the state moved between calls. */
#define CORPUS "tests/fuzz/sha3.txt"
#include "fuzz.h"

/* The length of the next piece, often close to a multiple of the block length. */
static size_t piece(size_t rate, size_t rest) {
  size_t b = number(1), n = !b ? rest : b & 1 ? b / 16 % 8 * rate + b / 2 % 8 + (b & 128 ? rate - 4 : 0) : b / 2 - 1;
  return n < rest ? n : rest;
}

static void run(void) {
  static uint8_t m[4096], want[4096];
  int kind = number(1) % 6;
  size_t rate = (size_t[]){144, 136, 104, 72, 168, 136}[kind], n = number(2) % 4096, length = kind < SHAKE128 ? 100 - rate / 2 : number(2) % 4096;
  text(m, n), hash(kind, want, length, m, n, 0, 0), result(1, want, length, 0, 0);
  const uint8_t *pieces = input;
  size_t size = left;
  EACH {
    fastpq_sha3 *h, *moved;
    int calls = 0;
    input = pieces, left = size, starts[kind](cpu, KEY(0, h));
    for (size_t at = 0, k; at < n; at += k) {
      k = piece(rate, n - at), fastpq_sha3_absorb(h, IN(2, m + at, k), k);
      *KEY(++calls & 1, moved) = *h, h = moved;
    }
    for (size_t at = 0, k; at < length; at += k) {
      uint8_t *o = OUT(3, k = piece(rate, length - at));
      fastpq_sha3_squeeze(h, k || junk & 1 ? o : 0, k);
      CHECK(!memcmp(o, want + at, k));
      *KEY(++calls & 1, moved) = *h, h = moved;
    }
  }
}
