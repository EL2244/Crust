/* time: ECDH with each list, and the programs that make the tables alone, by turns. */
#include "../turns.h"
#include "multiples.h"
#include "curve.c"

static fastp_curve curves[LISTS + 1] __attribute__((aligned(64)));
static fastp_work work __attribute__((aligned(64)));
static uint8_t k[66], point[132], seed[32], out[66];

static void ecdh(void *c) {
  k[20]++;
  if (fastp_ecdh(c, &work, out, k, point, seed)) abort();
}

static void table(void *storage) {
  const curve *c = storage;
  memory *m = memory_of(c, &work);
  if (comb_of_bytes(c, m, &c->shapes[ONCE], m->tables, point, seed)) abort();
}

int main(void) {
  srandom((unsigned)now());
  for (int i = 1; i < 66; i++) k[i] = (uint8_t)random(), seed[i % 32] = (uint8_t)random();
  const unsigned all = fastp_cpu(), cpus[] = {all & (FASTP_MULX | FASTP_A64 | FASTP_PAIRS | FASTP_DIT | FASTP_SB), all & (FASTP_DIT | FASTP_SB)};
  for (int bits = 384; bits <= 521; bits += 137)
    for (int i = 0; i < 2; i++) {
      for (list = -1; list < LISTS; list++) fastp_init_with(&curves[list + 1], &work, bits, cpus[i], FASTP_MUL_SEVEN);
      if (fastp_public_key(curves, &work, point, k)) abort();
      const char *backend = field_of((const curve *)curves)->name;
      for (int op = 0; op < 2; op++) {
        turn_t *base = turn("odd-multiples", bits, backend, op ? "table" : "ecdh", lists[1].name, 0, op ? table : ecdh, &curves[2]);
        for (int j = -1; j < LISTS; j++)
          if (j != 1)
            turn("odd-multiples", bits, backend, op ? "table" : "ecdh", j < 0 ? "comb" : lists[j].name, base, op ? table : ecdh, &curves[j + 1]);
      }
      for (int j = 0; j < turn_count; j++)
        if (all_turns[j].call == table) strcpy(all_turns[j].how, "check of the point and table");
      turns();
    }
}
