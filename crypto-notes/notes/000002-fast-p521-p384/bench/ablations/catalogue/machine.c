/* The interpreter of code/small as a shared object for bytecode.py: it runs and times programs that it is given. */
#include "comb.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define EXPORT __attribute__((visibility("default")))

static fastp_curve storage[16];
static fastp_work work;
static uint64_t memory[MEMORY + 64] __attribute__((aligned(64)));
static const curve *curve_at(int h) { return (const curve *)&storage[h]; }

EXPORT unsigned cpu(void) { return fastp_cpu(); }

/* open_curve makes curve number h for these features. It returns the name of the backend, and the numbers that programs need. */
EXPORT const char *open_curve(int h, int bits, unsigned features, int *numbers) {
  fastp_init(&storage[h], &work, bits, features & ~(unsigned)FASTP_TUNED);
  const curve *c = curve_at(h);
  const field *f = field_of(c);
  int all[] = {f->unit, f->entry, c->limbs, c->passes};
  memcpy(numbers, all, sizeof all);
  return f->name;
}

/* A job is a list of programs. Behind each, the elements (x, y) of "count" points go into tables. */
typedef struct { const uint64_t *program; int count; const int *points; /* x, y, offset, entry and size of each */ } part;

EXPORT void run(int h, const part *parts, int n, uint64_t *tables, const uint8_t *in0, const uint8_t *in1, uint8_t *out) {
  const curve *c = curve_at(h);
  memcpy(memory, c->constants, sizeof c->constants);
  memory[PACE] &= ~(uint64_t)COLD;
  for (; n > 0; n--, parts++) {
    field_of(c)->run(parts->program, memory, tables, in0, in1, out);
    for (const int *p = parts->points; p < parts->points + 5 * parts->count; p += 5)
      field_of(c)->table(memory, (vec){p[0], 1}, (vec){p[1], 1}, tables + p[2], p[3], p[4], 1);
  }
}

#define LEAST(runs, call)                                                      \
  double best = 1e18;                                                          \
  for (struct timespec a, b; runs-- > 0;) {                                    \
    clock_gettime(CLOCK_MONOTONIC, &a);                                        \
    call;                                                                      \
    clock_gettime(CLOCK_MONOTONIC, &b);                                        \
    double t = (b.tv_sec - a.tv_sec) * 1e9 + (b.tv_nsec - a.tv_nsec);          \
    if (t < best) best = t;                                                    \
  }                                                                            \
  return best

/* least returns the least time of so many runs, in nanoseconds. */
EXPORT double least(int runs, int h, const part *parts, int n, uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
    uint8_t *out) {
  LEAST(runs, run(h, parts, n, tables, in0, in1, out));
}

/* call does the same for key generation or ECDH of the C implementation, without routines. */
EXPORT double call(int runs, int h, int ecdh, const uint8_t *d) {
  uint8_t point[132], out[132];
  fastp_public_key(&storage[h], &work, point, d);
  LEAST(runs, if (ecdh ? fastp_ecdh(&storage[h], &work, out, d, point, point) : fastp_public_key(&storage[h], &work, out, d)) abort());
}
