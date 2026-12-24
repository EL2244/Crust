/* What whole calls take from the C implementation: numbers from and to bytes, range checks, and the inversion of its
 * backend mulx. Numbers have nine words; wide is 1 for P-521. */
#include "comb.h"
#include <string.h>

static fastp_curve curves[2] __attribute__((aligned(64)));
static const curve *of(int wide) { return (const curve *)&curves[wide]; }
__attribute__((constructor)) static void begin(void) {
  static fastp_work w;
  if (fastp_init(&curves[0], &w, 384, FASTP_MULX) || fastp_init(&curves[1], &w, 521, FASTP_MULX)) __builtin_trap();
}

/* These two return masks: 0 < k < n, and x < p. */
uint64_t shell_scalar(uint64_t *k, const uint8_t *bytes, int wide) {
  fastp_set_bytes(k, bytes, of(wide)->size);
  return -fastp_in_range(k, of(wide)->constants + SLOT * N);
}
uint64_t shell_number(uint64_t *x, const uint8_t *bytes, int wide) {
  uint64_t t[9];
  fastp_set_bytes(x, bytes, of(wide)->size);
  return -fastp_sub(t, x, of(wide)->constants + SLOT * P);
}
void shell_reduce(uint64_t *x, int wide) { fastp_reduce(x, x, of(wide)->constants + SLOT * P); }
void shell_store(uint8_t *bytes, const uint64_t *x, uint64_t ok, int wide) { fastp_store(bytes, x, of(wide)->size, ok); }

/* x = 1/x modulo p, by a program of one instruction. */
void shell_invert(uint64_t *x, int wide) {
  const curve *c = of(wide);
  uint64_t at = SLOT * T3, m[FIELD_AT] __attribute__((aligned(64)));
  uint64_t text[] = {INVERT | (uint64_t)c->limbs << 8 | (at | (uint64_t)c->passes << 11) << 16 | at << 32 | (uint64_t)SLOT * P << 48, END};
  memcpy(m, c->constants, sizeof c->constants);
  memcpy(m + at, x, 72);
  m[PACE] = 0;
  field_of(c)->run(text, m, 0, 0, 0, 0);
  memcpy(x, m + at, 72);
  memset(m, 0, sizeof m);
  __asm__("" : : "r"(m) : "memory");
}
