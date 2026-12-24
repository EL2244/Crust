/* test [seed [steps]]: the sums on every backend and setting that the processor runs, for P = [t]G, against the public
 * key of a + b·t, with each program read by the checker of the implementation's own tests. */
#include "../../../code/small/tests/oracle.h"
#include "../../../code/small/tests/follow.h"
#include "double.h"

static pair with;
static number n;

static number scalar_below(void) {
  number x = edgy(n);
  return equal(x, nought) ? unity : x;
}

/* wrong says whether the join differs from the reference on the case. */
static int wrong(enum join j, number a, number b, number t) {
  uint8_t A[66], B[66], T[66], point[132], want[132] = {0}, got[132], blind[32];
  number sum = plus(a, times(b, t, n), n);
  for (int i = 0; i < 32; i++) blind[i] = (uint8_t)random_word();
  to_bytes(A, a, c->size), to_bytes(B, b, c->size), to_bytes(T, t, c->size);
  if (CALL(1, fastp_public_key(&storage, &work, point, T))) FAIL("no point");
  to_bytes(T, sum, c->size);
  int infinite = CALL(1, fastp_public_key(&storage, &work, want, T));
  int status = CALL(1, double_base(c, &with, j, &work, got, A, B, point, blind));
  if (j == COMPLETE && !broken && !status && getenv("LIST")) {
    const uint8_t *all[] = {A, B, point, point + c->size, got, got + c->size};
    printf("sum %d", c->bits);
    for (int i = 0; i < 6 * c->size; i++) printf("%s%02x", i % c->size ? "" : " ", all[i / c->size][i % c->size]);
    printf("\n");
  }
  return status != infinite || memcmp(got, want, 2 * (size_t)c->size);
}

/* A signature whose two multiples are equal, opposite, or of a zero digest, and an ordinary one, right and wrong. */
static int wrong_verdict(enum join j) {
  int bad = 0;
  for (int i = 0; i < 8; i++) {
    uint8_t D[66], K[66], E[66], point[132], rs[132];
    number d = scalar_below(), k = scalar_below(), e = i / 2 == 2 ? nought : scalar_below(), r = {{0}};
    to_bytes(K, k, c->size);
    fastp_public_key(&storage, &work, point, K);
    fastp_set_bytes(r.w, point, c->size);
    fastp_reduce(r.w, r.w, n.w);
    if (i / 2 == 0) e = times(r, d, n); /* e = r·d */
    to_bytes(D, d, c->size);
    fastp_public_key(&storage, &work, point, D);
    for (int s = 0; s < 8 * c->size - c->bits; s++) e = sum(e, e); /* the leftmost bits count */
    to_bytes(E, e, c->size);
    if (fastp_sign(&storage, &work, rs, D, K, E, (size_t)c->size)) continue;
    if (i / 2 == 1) { /* e = −r·d, which nobody can sign */
      e = minus(nought, times(r, d, n), n);
      for (int s = 0; s < 8 * c->size - c->bits; s++) e = sum(e, e);
      to_bytes(E, e, c->size);
    }
    rs[2 * c->size - 1] ^= i % 2;
    bad |= CALL(0, verify_by(c, &with, j, &work, point, E, (size_t)c->size, rs)) != (i % 2 || i / 2 == 1);
  }
  return bad;
}

static void test(int steps) {
  field followed = *field_of(c);
  real = field_of(c);
  followed.run = follow, followed.pick = followed_pick, followed.table = followed_table;
  fastp_fields[c->field] = &followed;
  memcpy(n.w, c->constants + SLOT * N, 72);
  number last = difference(n, unity);
  for (broken = 0; broken < 2; broken++) {
    new_pair(c, &with);
    for (enum join j = COMPLETE; j < JOINS; j++) {
      int same = 0, special = 0, ordinary = 0, rounds = steps / 100 + 1;
      for (int i = 0; i < rounds; i++) {
        number b = scalar_below(), t = scalar_below(), a = times(b, t, n);
        same += wrong(j, a, b, t) + wrong(j, unity, unity, unity) + wrong(j, last, unity, last);
        special += wrong(j, minus(nought, a, n), b, t) + wrong(j, nought, nought, t) + wrong(j, unity, last, unity);
        special += j != INCOMPLETE && wrong(j, nought, b, t) + wrong(j, a, nought, t) + wrong(j, last, nought, t);
        for (int k = 0; k < 10; k++) {
          number other = scalar_below();
          ordinary += !equal(other, a) && wrong(j, other, b, t);
        }
      }
      if (special || ordinary) FAIL("join %d: %d and %d wrong", j, special, ordinary);
      if (same != (broken || j == INCOMPLETE ? 3 * rounds : 0)) FAIL("join %d: %d wrong on equal points", j, same);
      if (j != INCOMPLETE && wrong_verdict(j) != broken) FAIL("join %d: verification", j);
      uint8_t N_[66], zeros[132] = {0}, got[132], point[132], one_[66] = {0};
      to_bytes(N_, n, c->size), to_bytes(one_, unity, c->size);
      fastp_public_key(&storage, &work, point, one_);
      for (int i = 0; i < 2; i++)
        if (!double_base(c, &with, j, &work, got, i ? N_ : one_, i ? one_ : N_, point, zeros) || memcmp(got, zeros, 2 * (size_t)c->size))
          FAIL("the scalar n is taken");
    }
  }
  broken = 0;
  fastp_fields[c->field] = real;
}
