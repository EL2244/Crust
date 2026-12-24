/* test [seed [steps]]: ECDH with each list against ECDH by the default method, with the programs read by the
 * checker of the implementation's own tests, and the control. */
#include "multiples.h"
#include "../../../code/small/tests/oracle.h"
#include "../../../code/small/tests/follow.h"

static void test(int steps) {
  static fastp_curve code;
  unsigned cpu = (unsigned)c->constants[CPU];
  field followed = *field_of(c);
  number n;
  real = field_of(c);
  memcpy(n.w, c->constants + SLOT * N, 72);
  code = storage;
  followed.run = follow, followed.pick = followed_pick, followed.table = followed_table;
  for (list = 0; list < LISTS; list++)
    for (broken = 0; broken < 2; broken++) {
      int wrong = 0, tried = 0;
      fastp_init_with(&storage, &work, c->bits, cpu, FASTP_MUL_SEVEN);
      if ((size_t)(c->base[SECRET] + c->shapes[SECRET].at[c->shapes[SECRET].count + 1]) > sizeof c->store / 8) FAIL("no room");
      for (int i = 0; i < steps / 10; i++) {
        uint8_t k[66], point[132], blind[32], want[66], got[66];
        for (int j = 0; j < 32; j++) blind[j] = (uint8_t)random_word();
        to_bytes(k, edgy(n), c->size);
        if (fastp_public_key(&code, &work, point, k)) continue;
        to_bytes(k, i < 8 ? single_bit(i) : i < 16 ? difference(n, single_bit(i - 8)) : edgy(n), c->size);
        if (fastp_ecdh(&code, &work, want, k, point, blind)) continue;
        fastp_fields[c->field] = &followed;
        wrong += CALL(1, fastp_ecdh(&storage, &work, got, k, point, blind)) || memcmp(got, want, (size_t)c->size);
        fastp_fields[c->field] = real;
        tried++;
      }
      if (tried < steps / 20 || !wrong != !broken) FAIL("%s: %d of %d wrong", lists[list].name, wrong, tried);
    }
}
