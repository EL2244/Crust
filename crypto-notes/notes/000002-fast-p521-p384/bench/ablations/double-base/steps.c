/* Takes the place of curve.c in code/small/tests/step_test.c, where the sum stands in for signing: the key and the nonce
 * are its scalars, and the test follows them through each instruction. ADDITION: the addition. */
#define fastp_sign real_sign
#define fastp_extend real_extend
#include "curve.c"
#include "double.h"
#undef fastp_sign
#undef fastp_extend

static pair with;
static fastp_work own;
static uint8_t point[132];

int fastp_extend(const fastp_curve *c, fastp_extra *e) {
  static const uint8_t t[66] = {1, 2, 3};
  new_pair((const curve *)c, &with);
  return fastp_public_key(c, &own, point, t) || real_extend(c, e);
}

int fastp_sign(const fastp_curve *c, fastp_work *w, uint8_t *out, const uint8_t *a, const uint8_t *b, const uint8_t *digest,
    size_t length) {
  static const uint8_t seed[32] = {5};
  (void)w, (void)digest, (void)length;
  return double_base((const curve *)c, &with, ADDITION, &own, out, a, b, point, seed);
}
