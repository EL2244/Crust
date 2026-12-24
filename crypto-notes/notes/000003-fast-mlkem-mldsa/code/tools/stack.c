/* stack: the stack depth in bytes of the public functions, on each target that this processor supports. One line for each target
 * and parameter set; a cell is the largest depth over 16 keys, and over the forms with a message and with mu. */
#define _GNU_SOURCE
#include <stdio.h>
#include <ucontext.h>
#include "secrets/calls.h"

enum { SIZE = 1 << 19, CELLS = 8 };
static _Alignas(64) uint8_t stack[SIZE], public[1 << 17], private[1 << 17], pk[KEY], sk[KEY], text[KEY], seed[64], key[32];
static unsigned cpu, cell;

#define KEM_CELLS(N)                                                                           \
  static void kem##N(void) {                                                                   \
    switch (cell) {                                                                            \
    case 0: fastpq_mlkem##N##_keygen(cpu, pk, sk, seed); break;                                \
    case 1: fastpq_mlkem##N##_keygen_prepared(cpu, pk, (void *)private, seed); break;          \
    case 2: fastpq_mlkem##N##_prepare_ek(cpu, (void *)public, pk); break;                      \
    case 3: fastpq_mlkem##N##_prepare_dk(cpu, (void *)private, sk); break;                     \
    case 4: fastpq_mlkem##N##_encaps(cpu, text, key, pk, seed); break;                         \
    case 5: fastpq_mlkem##N##_decaps(cpu, key, text, sk); break;                               \
    case 6: fastpq_mlkem##N##_encaps_prepared(text, key, (void *)public, seed); break;         \
    case 7: fastpq_mlkem##N##_decaps_prepared(key, text, (void *)private); break;              \
    }                                                                                          \
  }
#define DSA_CELLS(N)                                                                           \
  static void dsa##N(void) {                                                                   \
    switch (cell) {                                                                            \
    case 0: fastpq_mldsa##N##_keygen(cpu, pk, sk, seed); break;                                \
    case 1: fastpq_mldsa##N##_keygen_prepared(cpu, pk, (void *)private, seed); break;          \
    case 2: fastpq_mldsa##N##_prepare_pk(cpu, (void *)public, pk); break;                      \
    case 3: fastpq_mldsa##N##_prepare_sk(cpu, (void *)private, sk); break;                     \
    case 4: fastpq_mldsa##N##_verify(cpu, pk, text, seed, 50, seed, 8);                        \
      fastpq_mldsa##N##_verify_mu(cpu, pk, text, seed); break;                                 \
    case 5: fastpq_mldsa##N##_sign_mu(cpu, text, sk, seed, seed);                              \
      fastpq_mldsa##N##_sign(cpu, text, sk, seed, 50, seed, 8, seed); break;                   \
    case 6: fastpq_mldsa##N##_verify_prepared((void *)public, text, seed, 50, seed, 8);        \
      fastpq_mldsa##N##_verify_prepared_mu((void *)public, text, seed); break;                 \
    case 7: fastpq_mldsa##N##_sign_prepared_mu(text, (void *)private, seed, seed);             \
      fastpq_mldsa##N##_sign_prepared(text, (void *)private, seed, 50, seed, 8, seed); break;  \
    }                                                                                          \
  }
KEM_CELLS(512) KEM_CELLS(768) KEM_CELLS(1024) DSA_CELLS(44) DSA_CELLS(65) DSA_CELLS(87)

static void nothing(void) {}

static size_t depth(void (*f)(void)) {
  ucontext_t back, there;
  size_t unused = 0;
  memset(stack, 0xa5, SIZE);
  getcontext(&there);
  there.uc_stack = (stack_t){.ss_sp = stack, .ss_size = SIZE}, there.uc_link = &back;
  makecontext(&there, f, 0);
  swapcontext(&back, &there);
  while (stack[unused] == 0xa5) unused++;
  return SIZE - unused;
}

int main(void) {
  static const char *const target[] = {"portable", "avx2", "avx512y", "avx512", "neon", "sha3", "apple", "zen", "v2"};
  static const struct { const char *name; void (*f)(void); } sets[] = {{"ML-KEM-512", kem512}, {"ML-KEM-768", kem768},
      {"ML-KEM-1024", kem1024}, {"ML-DSA-44", dsa44}, {"ML-DSA-65", dsa65}, {"ML-DSA-87", dsa87}};
  static const unsigned order[] = {0, 1, 2, 3, 4, 5, 4, 6, 7}; /* the first verification precedes a signature */
  unsigned list[8], n = targets(list);
  for (unsigned t = 0; t < n; t++)
    for (int s = 0; s < 6; s++) {
      size_t most[CELLS] = {0};
      cpu = list[t];
      for (int round = 0; round <= 16; round++) /* the dynamic loader resolves symbols in round 0 */
        for (int i = (fill(seed, 64, round), 0); i < 9; i++) {
          size_t d = (cell = order[i], depth(sets[s].f) - depth(nothing));
          if (round && d > most[cell]) most[cell] = d;
        }
      printf("%s\t%s", target[cpu & 255], sets[s].name);
      for (int i = 0; i < CELLS; i++) printf("\t%zu", most[i]);
      puts("");
    }
}
