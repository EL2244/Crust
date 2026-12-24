// oracle_calls.h: eight BLAKE3 oracle calls at once, each on five groups of four words and a tag
// The shared header below is included for two field routines: fqn (repeated squaring) and fqi (inversion)
#include "keccak_search.h"
#include "oracle.h"
#define kd8 ob8
AI void obl(const V *a, const V *b, const V *c, const V *d, const V *e, V t, V *o) {
  V x[25];
  const V *p[5] = {a, b, c, d, e};
  for (int i = 0; i < 20; i++) x[i] = p[i / 4][i % 4];
  x[20] = t;
  ob8(x);
  memcpy(o, x, 256);
}
