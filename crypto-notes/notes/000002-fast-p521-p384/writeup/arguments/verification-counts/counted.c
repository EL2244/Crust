/* The C implementation with its portable backend, and a count of what its bytecode programs execute (counted.py). */
#define FIXED
#include "curve.c"

long counts[5]; /* products, inversions modulo p, and runs of ONCE_COMB, ONCE_KEY and HALVES_SUM */
static const curve *its;
static const extra *more;
static field counting[2];
static machine *real[2];

static int count(const uint64_t *program, uint64_t *w, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) {
  const uint64_t *pc = program;
  for (long turns = 1; (*pc & 255) != END; pc++) {
    int code = *pc & 255, n = *pc >> 8 & 255;
    if (code == REPEAT) turns = n;
    if (code == NEXT) turns = 1;
    if (code == MUL || code == MULBY || code == SQR) counts[0] += turns * n;
    if (code == TWICE) counts[0] += turns * n * 8;
    if (code == INVERT && *pc >> 48 == SLOT * P) counts[1] += turns;
    if (code == SCAN) pc++;
    if (code > TWICE && code < PLUS) __builtin_trap(); /* the portable backend has these written out */
  }
  counts[2] += program == its->store + its->start[ONCE_COMB];
  counts[3] += program == its->store + its->start[ONCE_KEY];
  counts[4] += program == more->store + more->start[HALVES_SUM];
  return real[its->bits == 521](program, w, tables, in0, in1, out);
}

/* counted makes the curve and its extra, and counts from now on. */
int counted(fastp_curve *c, fastp_extra *e, fastp_work *w, int bits) {
  int i = bits == 521;
  its = (curve *)c, more = (extra *)e;
  if (fastp_init(c, w, bits, 0) || fastp_extend(c, e)) return 1;
  if (!real[i]) counting[i] = *field_of(its), real[i] = counting[i].run, counting[i].run = count, fastp_fields[its->field] = &counting[i];
  return 0;
}
