/* The vectors again, with verify sent down its fallback: every sum of both multiples is reported as undecided. */
#include "../c/curve.c"
#include <stdlib.h>

static const curve *current;
static const field *real;
static int fell; /* whether the fallback has run */

static int undecided(const uint64_t *program, uint64_t *w, const uint64_t *tables, const uint8_t *in0,
                     const uint8_t *in1, uint8_t *out) {
  fell |= program == current->store + current->start[ONCE_KEY];
  static int timed; /* ONCE_G_SUM follows TIMES_KEY */
  if (program == current->store + current->start[SCALARS]) timed = 0;
  if (program == current->store + current->start[TIMES_KEY]) timed = 1;
  int status = real->run(program, w, tables, in0, in1, out);
  if (program == current->store + current->start[ONCE_BOTH_SUM] || program == current->store + current->start[timed ? ONCE_G_SUM : ROUTINE_SUM]) memset(w + SLOT * T3, 0, 72);
  return status;
}

static int verify_apart(const fastp_curve *storage, fastp_work *w, const uint8_t *point, const uint8_t *digest,
                        size_t length, const uint8_t *signature) {
  current = (const curve *)storage;
  real = field_of(current);
  field f = *real;
  f.run = undecided;
  fastp_fields[current->field] = &f;
  fell = 0;
  int status = fastp_verify(storage, w, point, digest, length, signature);
  if (!status && !fell) abort();
  fastp_fields[current->field] = real;
  return status;
}

#define fastp_verify verify_apart
#include "vectors.c"
