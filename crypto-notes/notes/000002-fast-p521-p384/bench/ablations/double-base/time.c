/* time: the sums beside key generation and ECDH, the sum on public scalars, and verification, by turns. */
#include "../turns.h"
#include "curve.c"
#include "double.h"

enum { POOL = 16 };
static fastp_curve storage __attribute__((aligned(64)));
static const curve *const c = (const curve *)&storage;
static fastp_work work __attribute__((aligned(64)));
static pair with;
static struct { uint8_t a[66], b[66], point[132], digest[64], rs[132]; } in[POOL];
static uint8_t seed[32], out[132];
static uint64_t halves[64], open_sum[2048], open_end[64];
static int open_resume, next;
#define IN (in + next++ % POOL)
#define MUST(call) if (call) abort()

/* The sum as verification makes it, with both coordinates: tables of G are read by address, and nothing is cleared. */
static void write_open(void) {
  program p = {c, halves, 0, 0, 0}, q = {c, open_sum, 0, 0, 0}, r = {c, open_end, 0, 0, 0};
  begin(&p);
  for (int i = 0; i < 2; i++) scalar(&p, T2 - i, i), word_op(&p, WMUL, c->words, T2 - i, HALF, N);
  fastp_emit(&p, END, 0, 0, 0, 0);
  open_resume = fastp_sum(&q, &c->shapes[ALONE], T2, T1, result, 1, &c->shapes[ONCE]);
  fastp_emit(&q, END, 0, 0, 0, 0);
  written((frame){&r, FIRST}, 1);
  fastp_emit(&r, END, 0, 0, 0, 0);
}

static void variable(void *unused) {
  const __typeof__(*in) *x = IN;
  int by = routine(c, TIMES) || opens(c);
  memory *m = sums(c) && routine(c, TIMES) ? memory_for_routines(c, &work, 0) : memory_of(c, &work);
  MUST(comb_of_bytes(c, m, by ? 0 : &c->shapes[ONCE], m->tables, x->point, 0) || run_if(by, c, POINT_CHECK, m));
  MUST(execute(c, halves, m, 0, x->a, x->b, 0));
  if (by) {
    MUST(sum_by(c, m));
  } else {
    execute(c, open_sum, m, 0, 0, 0, 0);
    fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
    execute(c, open_sum + open_resume, m, m->tables, 0, 0, 0);
  }
  MUST(execute(c, open_end, m, 0, 0, 0, out));
  (void)unused;
}

static void constant(void *join) {
  const __typeof__(*in) *x = IN;
  MUST(double_base(c, &with, (enum join)(uintptr_t)join, &work, out, x->a, x->b, x->point, seed));
}

static void two_calls(void *unused) {
  const __typeof__(*in) *x = IN;
  MUST(fastp_public_key(&storage, &work, out, x->a) || fastp_ecdh(&storage, &work, out, x->b, x->point, seed));
  (void)unused;
}

static void verify(void *by_sum) {
  const __typeof__(*in) *x = IN;
  MUST(by_sum ? verify_by(c, &with, COMPLETE, &work, x->point, x->digest, 64, x->rs)
              : fastp_verify(&storage, &work, x->point, x->digest, 64, x->rs));
}

static void draw(uint8_t *k, int n) {
  for (int i = 0; i < n; i++) k[i] = (uint8_t)random();
  if (n == 66) k[0] &= 1;
}

static void timed(int bits, unsigned cpu) {
  char backend[24];
  fastp_init(&storage, &work, bits, cpu);
  if (cpu & FASTP_TUNED && !c->constants[CHOICE]) return;
  snprintf(backend, sizeof backend, "%s%s", field_of(c)->name, cpu & FASTP_TUNED ? " with routines" : "");
  new_pair(c, &with);
  write_open();
  draw(seed, 32);
  for (int i = 0; i < POOL; i++) {
    uint8_t d[66], want[132];
    draw(d, c->size), draw(in[i].a, c->size), draw(in[i].b, c->size), draw(in[i].digest, 64);
    MUST(fastp_public_key(&storage, &work, in[i].point, d) || fastp_sign(&storage, &work, in[i].rs, d, in[i].a, in[i].digest, 64));
    next = i, constant(COMPLETE), memcpy(want, out, 132);
    next = i, variable(0);
    MUST(memcmp(want, out, 2 * (size_t)c->size));
  }
  int first = turn_count;
  turn_t *base = turn("double-base", bits, backend, "sum", "complete addition", 0, constant, (void *)COMPLETE);
  turn("double-base", bits, backend, "sum", "unified addition", base, constant, (void *)UNIFIED);
  turn("double-base", bits, backend, "sum", "incomplete addition", base, constant, (void *)INCOMPLETE);
  turn("double-base", bits, backend, "sum", "key generation and ECDH", base, two_calls, 0);
  turn("double-base", bits, backend, "sum", "variable time", base, variable, 0);
  base = turn("double-base", bits, backend, "verify", "complete addition", 0, verify, &with);
  turn("double-base", bits, backend, "verify", "the code", base, verify, 0);
  for (int i = first; i < turn_count; i++)
    snprintf(all_turns[i].how, sizeof all_turns[i].how, "whole call; cpu %u; routines for%s%s", cpu,
        routine(c, BASE) ? " G" : "", routine(c, TIMES) ? " P" : routine(c, BASE) ? "" : " neither");
  turns();
}

int main(int argc, char **argv) { /* argument: bits added to the CPU feature word */
  unsigned cpu = fastp_cpu() | (argc > 1 ? (unsigned)atoi(argv[1]) : 0), plain = cpu & ~(unsigned)FASTP_TUNED;
  srandom((unsigned)now());
  for (int bits = 384; bits <= 521; bits += 137) {
    timed(bits, cpu);
    if (cpu != plain) timed(bits, plain);
    if (cpu & FASTP_IFMA && cpu & FASTP_AVX2) timed(bits, FASTP_MULX | FASTP_AVX2);
    if (cpu & FASTP_IFMA) timed(bits, FASTP_MULX | FASTP_TUNED), timed(bits, FASTP_MULX);
    timed(bits, cpu & (FASTP_DIT | FASTP_SB));
  }
}
