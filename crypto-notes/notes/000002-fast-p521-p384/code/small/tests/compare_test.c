/* Comparisons look at all bits: each is tried on values that differ from its threshold in one bit, every bit in turn. */
#include "oracle.h"

/* The instructions that compare, on each machine. */
static void test_numbers(int q) {
  number n = *slot(q), top = single_bit(575), lost;
  if (fastp_add(lost.w, top.w, top.w) != 1 || fastp_add(lost.w, top.w, n.w)) FAIL("the carry of fastp_add");
  for (int i = 0; i < 575; i++) {
    number power = single_bit(i);
    *slot(T0) = sum(n, power), *slot(T1) = power, *slot(T2) = difference(n, power);
    if (!RUN(op(CHECK, 0, 0, SLOT * T0, SLOT * q)) || RUN(op(CHECK, 0, 0, SLOT * T1, SLOT * q)) != (i >= c->bits))
      FAIL("CHECK of 2^%d, or of the modulus plus that", i);
    if (i >= c->bits) continue;
    if (RUN(op(CHECK, 0, 0, SLOT * T2, SLOT * q))) FAIL("CHECK of the modulus less 2^%d", i);
    RUN(op(REDUCE, 0, SLOT * T0, SLOT * T0, SLOT * q), op(REDUCE, 0, SLOT * T3, SLOT * T2, SLOT * q));
    if (!equal(*slot(T0), power) || !equal(*slot(T3), *slot(T2))) FAIL("REDUCE, bit %d", i);
    for (int a = T1; a <= T2; a++) { /* on its way g has one bit, or none below it */
      RUN(op(INVERT, c->limbs | 16, SLOT * T0 | c->passes << 11, SLOT * a, SLOT * q),
          op(INVERT, c->limbs, SLOT * T3 | c->passes << 11, SLOT * a, SLOT * q));
      if (!equal(*slot(T0), *slot(T3))) FAIL("INVERT stops early, bit %d", i);
    }
  }
}

/* GET of p − 2^i, p and p + 2^i, as sums and as products. */
static void test_get(void) {
  for (int i = 0; i < c->bits; i++) {
    number power = single_bit(i), want[3] = {difference(*slot(P), power), nought, power};
    *slot(T0) = want[0], *slot(T1) = power;
    RUN(op(SET, 1, at(0), SLOT * T0, 0), op(SET, 1, at(8), SLOT * T1, 0), op(SET, 1, at(16), SLOT * ONE, 0));
    for (int j = 0; j < 3; j++) {
      RUN(op(GET, 1, SLOT * T2, at(0), 0), op(MUL, 1, at(24), at(0), at(16)), op(GET, 1, SLOT * T3, at(24), 0),
          op(ADD, 1, at(0), at(0), at(8)));
      if (!equal(*slot(T2), want[j]) || !equal(*slot(T3), want[j])) FAIL("GET, bit %d", i);
    }
  }
}

/* For the comparisons of curve.c, a stand-in for the machine leaves given numbers and notes the programs. */
static number left[ONCE_COMB + 1][T3 + 1];
static uint64_t trail;
static int stand_in(const uint64_t *program, uint64_t *w, const uint64_t *tables, const uint8_t *in0, const uint8_t *in1,
                    uint8_t *out) {
  (void)tables, (void)in0, (void)in1, (void)out;
  for (int i = 0; i <= ONCE_COMB; i++)
    if (program == c->store + c->start[i]) {
      trail = trail * 16 + (uint64_t)i;
      memcpy(w + SLOT * T0, &left[SCALARS][T0], i == SCALARS ? 72 : 0);
      memcpy(w + SLOT * T2, &left[i][T2], 72);
      memcpy(w + SLOT * T3, &left[i][T3], 72);
    }
  return 0;
}

static uint8_t d[66], point[132], rs[132], blind[32];
static fastp_key prepared;
static fastp_peer friend;

/* follow returns the programs of a verification, and its status. */
static uint64_t follow(int kept, const uint8_t *at) {
  trail = 1;
  int status = kept ? fastp_verify_prepared(&storage, &work, &prepared, d, 48, rs) : fastp_verify(&storage, &work, at, d, 48, rs);
  return trail * 2 + (uint64_t)status;
}

static void test_zero_tests(void) {
  static const struct { int program, slot; } sites[] = { /* each on the path that zeros at those behind it give */
      {COMPARE, T3}, {COMPARE, T2}, {PREPARED_SUM, T3}, {ON_CURVE, T3},
      {ONCE_BOTH_SUM, T3}, {ONCE_KEY, T2}, {ONCE_G_SUM, T3}, {ONCE_G_SUM, T2}};
  number other = difference(*slot(P), unity);
  for (int i = 0; i < 81; i++) { /* words that cancel */
    number x = single_bit(64 * (i / 9) + 63);
    if (x.w[i % 9] |= (uint64_t)1 << 63, is_zero(x.w)) FAIL("is_zero");
  }
  for (size_t s = 0; s < sizeof sites / sizeof *sites; s++) {
    number *x = &left[sites[s].program][sites[s].slot];
    int kept = sites[s].program == PREPARED_SUM;
    memset(left, 0, sizeof left);
    left[SCALARS][T0] = left[COMPARE][T2] = left[ONCE_KEY][T2] = unity;
    *x = nought;
    uint64_t if_zero = follow(kept, point);
    *x = other;
    uint64_t if_not = follow(kept, point);
    if (if_zero == if_not) FAIL("program %d: nothing follows from slot %d", sites[s].program, sites[s].slot);
    for (int i = 0; i < c->bits; i++)
      if (*x = single_bit(i), follow(kept, point) != if_not)
        FAIL("program %d: 2^%d in slot %d is taken for zero", sites[s].program, i, sites[s].slot);
  }
}

/* x, y and r are below p. */
static void test_ranges(void) {
  number p = *slot(P);
  memset(left, 0, sizeof left);
  left[COMPARE][T2] = unity;
  for (int i = -1; i < 8 * c->size; i++)
    for (int above = i < 0 || i >= c->bits; above < 2; above++) {
      number x = i < 0 ? p : above ? sum(p, single_bit(i)) : difference(p, single_bit(i));
      left[SCALARS][T0] = x;
      if ((int)(follow(0, point) & 1) != above) FAIL("r against p, bit %d", i);
      left[SCALARS][T0] = unity;
      for (int y = 0; y < 2 && less(x, single_bit(8 * c->size)); y++) {
        uint8_t near[132] = {0};
        to_bytes(near + y * c->size, x, c->size);
        if ((int)(follow(0, near) & 1) != above) FAIL("coordinate %d against p, bit %d", y, i);
      }
    }
}

/* call returns the status of a function of fastp.h on the curve, for digests of the given length. */
static int call(int i, uint8_t *out, size_t length) {
  static fastp_key other;
  static fastp_peer stranger;
  return i == 0   ? fastp_sign(&storage, &work, out, d, d, d, length)
         : i == 1 ? fastp_verify(&storage, &work, point, d, length, rs)
         : i == 2 ? fastp_verify_prepared(&storage, &work, &prepared, d, length, rs)
         : i == 3 ? fastp_ecdh_prepared(&storage, &work, out, d, &friend)
         : i == 4 ? fastp_public_key(&storage, &work, out, d)
         : i == 5 ? fastp_ecdh(&storage, &work, out, d, point, blind)
         : i == 6 ? fastp_prepare_key(&storage, &work, &other, point)
                  : fastp_prepare_peer(&storage, &work, &stranger, point, blind);
}

static void test_stamps(void) {
  static fastp_curve none;
  uint8_t out[132];
  for (int i = 0; i < 64; i++) {
    uint64_t flip = (uint64_t)1 << i, *stamp[3] = {&c->stamp, &((key *)&prepared)->stamp, &((peer *)&friend)->stamp};
    for (int s = 0; s < 3; s++) {
      *stamp[s] ^= flip;
      for (int j = s ? s + 1 : 0; j < (s ? s + 2 : 8); j++)
        if (call(j, out, (size_t)c->size) != 1) FAIL("call %d takes stamp %d with bit %d flipped", j, s, i);
      *stamp[s] ^= flip;
    }
    if (i >= 32) continue;
    c->field ^= (int)(uint32_t)flip;
    int status = call(4, out, 0);
    c->field ^= (int)(uint32_t)flip;
    if (status != 1) FAIL("a field with bit %d flipped", i);
    if (fastp_init(&none, &work, c->bits ^ (int)(uint32_t)flip, 0) != 1) FAIL("init takes bit %d flipped", i);
  }
}

/* Of a long digest the first bytes count, and no more are read. */
static void test_lengths(void) {
  for (int i = 7; i < 64; i++) {
    uint8_t out[132];
    size_t length = (size_t)1 << i;
    if (call(0, out, length) || memcmp(out, rs, 2 * (size_t)c->size) || call(1, 0, length) || call(2, 0, length))
      FAIL("a digest of 2^%d bytes", i);
  }
}

static void test(int steps) {
  const field *real = field_of(c);
  field f = *real;
  (void)steps;
  test_numbers(P);
  test_numbers(N);
  test_get();
  for (int i = 1; i < 66; i++) d[i] = (uint8_t)(i * 37), blind[i % 32] = (uint8_t)i;
  if (call(4, point, 0) || call(0, rs, (size_t)c->size) || fastp_prepare_key(&storage, &work, &prepared, point) ||
      fastp_prepare_peer(&storage, &work, &friend, point, blind))
    FAIL("a call fails");
  test_stamps();
  test_lengths();
  f.run = stand_in, fastp_fields[c->field] = &f;
  test_zero_tests();
  test_ranges();
  fastp_fields[c->field] = real;
}
