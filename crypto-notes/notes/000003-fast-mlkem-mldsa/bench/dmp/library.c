/* ML-KEM-768 for probe.c. */
#include "fastpq.h"
static unsigned cpu;
static uint8_t ek[FASTPQ_MLKEM768_EK], dk[FASTPQ_MLKEM768_DK];
static fastpq_mlkem768_dk prepared_key;

void seal(const uint8_t *seed, const uint8_t *m, uint8_t *ct) {
  uint8_t key[32];
  if (!cpu) {
    cpu = fastpq_cpu();
    fastpq_mlkem768_keygen(cpu, ek, dk, seed);
    fastpq_mlkem768_prepare_dk(cpu, &prepared_key, dk);
  }
  fastpq_mlkem768_encaps(cpu, ct, key, ek, m);
}

void open_with(int prepared, const uint8_t *ct, uint8_t *out) {
  if (prepared)
    fastpq_mlkem768_decaps_prepared(out, ct, &prepared_key);
  else
    fastpq_mlkem768_decaps(cpu, out, ct, dk);
}
