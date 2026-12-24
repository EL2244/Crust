/* The loops of comb.c in plain instructions give what TWICE and STEP give; curves of another build are refused. */
#include "oracle.h"

/* All layouts give the same results, and refuse one another's keys and peers. */
static void test_combs(unsigned cpu, const uint8_t *d, const uint8_t *point, const uint8_t *x, const uint8_t *rs,
    const fastp_key *their_key, const fastp_peer *their_peer) {
  static fastp_curve with;
  static fastp_key k;
  static fastp_peer p;
  size_t size = (size_t)c->size;
  uint8_t out[132];
  for (unsigned method = 0; method <= FASTP_COMB_FOURS; method += 256) {
    if (fastp_init_with(&with, &work, c->bits, cpu, method)) FAIL("method %x", method);
    if (fastp_public_key(&with, &work, out, d) || memcmp(out, point, 2 * size) ||
        fastp_sign(&with, &work, out, d, d, d, 64) || memcmp(out, rs, 2 * size) ||
        fastp_prepare_peer(&with, &work, &p, point, point) || fastp_ecdh_prepared(&with, &work, out, d, &p) ||
        memcmp(out, x, size) || fastp_prepare_key(&with, &work, &k, point) || fastp_verify_prepared(&with, &work, &k, d, 64, rs))
      FAIL("method %x gives another result", method);
    int refused = method != (c->method & FASTP_COMB);
    if (fastp_verify_prepared(&with, &work, their_key, d, 64, rs) != refused ||
        fastp_ecdh_prepared(&with, &work, out, d, their_peer) != refused)
      FAIL("keys and peers of method %x", method);
  }
  if (!fastp_init_with(&with, &work, c->bits, cpu, FASTP_COMB_FOURS + 256) || !fastp_init_with(&with, &work, c->bits, cpu, 255))
    FAIL("no such method");
  if (FASTP_MUL_SEVEN != 1 || FASTP_MUL_ROUNDS != fastp_chains() || FASTP_COMB_EIGHT != 2 << 8 || FASTP_COMB_TOP != 3 << 8 ||
      FASTP_COMB_SUMS != 4 << 8 || FASTP_COMB_FOURS != 5 << 8)
    FAIL("the names of methods");
}

static void test(int steps) {
  static struct {
    fastp_curve curve;
    uint64_t more[1024]; /* the programs are longer */
  } plain_storage;
  const field *real = field_of(c);
  field plain = *real;
  unsigned cpu = (unsigned)c->constants[CPU];
  uint8_t d[66], point[132], x[2][66];
  (void)steps;
  for (int i = 0; i < 66; i++) d[i] = (uint8_t)random_word();
  d[0] = 1;
  if (fastp_public_key(&storage, &work, point, d) || fastp_ecdh(&storage, &work, x[0], d, point, point)) FAIL("ecdh");
  static fastp_peer unseeded;
  if (!fastp_ecdh(&storage, &work, x[1], d, point, 0) || !fastp_prepare_peer(&storage, &work, &unseeded, point, 0))
    FAIL("no seed");
  plain.last = NEXT;
  fastp_fields[c->field] = &plain;
  fastp_init(&plain_storage.curve, &work, c->bits, cpu);
  if (fastp_ecdh(&plain_storage.curve, &work, x[1], d, point, point) || memcmp(x[0], x[1], (size_t)c->size)) FAIL("plain loops");
  uint8_t again[132];
  if (fastp_public_key(&plain_storage.curve, &work, again, d) || memcmp(again, point, 2 * (size_t)c->size)) FAIL("plain loops");
  fastp_fields[c->field] = real;

  static fastp_key prepared;
  static fastp_peer other;
  uint8_t rs[132];
  if (fastp_sign(&storage, &work, rs, d, d, d, 64) || fastp_prepare_key(&storage, &work, &prepared, point) ||
      fastp_prepare_peer(&storage, &work, &other, point, point))
    FAIL("sign or prepare");
  test_combs(cpu, d, point, x[0], rs, &prepared, &other);
  ((key *)&prepared)->stamp ^= 1, ((peer *)&other)->stamp ^= 1;
  if (!(fastp_verify_prepared(&storage, &work, &prepared, d, 64, rs) & fastp_ecdh_prepared(&storage, &work, x[1], d, &other)) ||
      x[1][9] | x[1][40])
    FAIL("another version's key or peer is taken");
  ((key *)&prepared)->stamp ^= 1, ((peer *)&other)->stamp ^= 1;
  c->stamp ^= 1;
  if (!(fastp_verify(&storage, &work, point, d, 64, rs) & fastp_verify_prepared(&storage, &work, &prepared, d, 64, rs) &
        fastp_ecdh(&storage, &work, rs, d, point, point) & fastp_ecdh_prepared(&storage, &work, rs, d, &other) &
        fastp_prepare_key(&storage, &work, &prepared, point) & fastp_prepare_peer(&storage, &work, &other, point, point) &
        fastp_public_key(&storage, &work, point, d)))
    FAIL("another version's curve is taken");
  c->stamp ^= 1;
  c->method ^= 1 << 20;
  if (!fastp_public_key(&storage, &work, point, d)) FAIL("a curve of no method is taken");
  c->method ^= 1 << 20;
  c->field ^= 2;
  int taken = !fastp_sign(&storage, &work, point, d, d, d, 64);
  c->field ^= 2;
  if (c->field >= KIND_MULX) { /* field and stamp agree, but cpu chooses another field */
    c->constants[CPU] = 0;
    taken |= !fastp_sign(&storage, &work, point, d, d, d, 64);
    c->constants[CPU] = cpu;
  }
  c->constants[CHOICE] ^= 1;
  taken |= !fastp_sign(&storage, &work, point, d, d, d, 64);
  c->constants[CHOICE] ^= 1;
  if (taken) FAIL("another build's curve is taken");
}
