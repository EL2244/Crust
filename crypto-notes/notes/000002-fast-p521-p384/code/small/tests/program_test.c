/* The programs, the shapes of the combs, and the verifications that meet equal x-coordinates. */
#include "oracle.h"

#include "follow.h"

static int words_of(int kind) { return c->shapes[kind].at[c->shapes[kind].count + (kind != ONCE)]; }

static void test_sizes(void) {
  if (8 * (size_t)(c->base[SECRET] + words_of(SECRET)) > sizeof c->store) FAIL("fastp_curve is too small");
  if (8 * (size_t)words_of(PUBLIC) > sizeof((key *)0)->tables) FAIL("fastp_key is too small");
  if (8 * (size_t)words_of(SECRET) > sizeof((peer *)0)->tables) FAIL("fastp_peer is too small");
  if (words_of(ONCE) > ONCE_WORDS) FAIL("ONCE_WORDS is too small");
}

static uint64_t mix(uint64_t hash, uint64_t x) { return (hash ^ hash >> 29 ^ x) * 0x9e3779b97f4a7c15 + 1; }

static void test_stamp(void) {
  static fastp_curve fresh;
  uint64_t hash = MEMORY;
  for (int method = 0; method <= FASTP_COMB_FOURS; method += method < fastp_chains() ? 1 : 256 - method % 256) {
    memset(&fresh, 0, sizeof fresh);
    fastp_init_with(&fresh, &work, c->bits, (unsigned)c->constants[CPU], (unsigned)method);
    ((curve *)&fresh)->constants[CPU] = ((curve *)&fresh)->constants[MODE] = 0;
    ((curve *)&fresh)->constants[PACE] = ((curve *)&fresh)->constants[CHOICE] = ((curve *)&fresh)->stamp = 0;
    for (size_t i = 0; i < sizeof fresh / 8; i++) hash = mix(hash, fresh.opaque[i]);
  }
  static fastp_key k;
  static fastp_peer p;
  uint8_t d[66] = {[40] = 1}, point[132];
  memset(&k, 0, sizeof k), memset(&p, 0, sizeof p);
  fastp_public_key(&storage, &work, point, d);
  fastp_prepare_key(&storage, &work, &k, point), fastp_prepare_peer(&storage, &work, &p, point, point);
  ((key *)&k)->stamp = ((peer *)&p)->stamp = 0;
  for (size_t i = 0; i < sizeof k / 8; i++) hash = mix(hash, k.opaque[i]);
  for (size_t i = 0; i < sizeof p / 8; i++) hash = mix(hash, p.opaque[i]);
  if (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ && !c->method && hash != c->stamp)
    FAIL("curves have changed: stamps[%d] in curve.c is now 0x%016llx", c->field, (unsigned long long)hash);
}

/* The conditions of the argument beside shapes in curve.c, and what comb.c takes for granted. */
static void test_shape(const curve *of, int kind) {
  const shape *s = &of->shapes[kind];
  int w = s->columns, places = w * s->teeth;
  number t = nought, n = *slot(N), offset, bare;
  memcpy(offset.w, of->constants + SLOT * s->offset, 72);
  memcpy(bare.w, of->constants + SLOT * BARE, 72);
  for (int v = 0; v < s->teeth; v++) t = sum(t, single_bit(w * v));
  if (s->shift) t = sum(t, single_bit(s->shift));
  if (!less(sum(sum(t, t), sum(t, t)), sum(n, sum(n, n)))) FAIL("a column is too large");
  int started = s->join == FROM_START || !s->secret;
  number all = sum(sum(offset, offset), sum(n, unity)), want = single_bit(places);
  if (started) all = sum(all, single_bit(w + 1));
  if (s->shift) all = sum(all, single_bit(s->shift)), want = sum(want, single_bit(places + w));
  if (w < 2 || places >= 575 || bit(offset, 575) || !equal(all, want)) FAIL("offset");
  if ((of->method & FASTP_COMB) == FASTP_COMB_START && s->join != FROM_START) FAIL("FASTP_COMB_START");
  if (s->shift && (bit(offset, places) || places + w >= 575)) FAIL("the offset is negative");
  if (s->shift && (s->join != FROM_TOP || s->shift != w - 1 || s->teeth / s->count < 2)) FAIL("shift");
  if (s->join == FROM_TOP && !s->shift && w * (s->teeth - 1) < of->bits - 1) FAIL("too few spare places");
  int rows = s->count;
  while (rows > 4) rows -= rows / 2;
  if (s->join == TWO_SUMS && (rows != 4 || w < 3 || !less(sum(sum(t, t), sum(t, t)), n))) FAIL("two sums");
  if (kind == PUBLIC && !equal(bare, sum(offset, single_bit(w)))) FAIL("BARE");
  if (s->count + 2 > (int)(sizeof s->at / sizeof *s->at)) FAIL("%d tables", s->count);
  if (s->once ? s->teeth != 6 || s->count != 1 : s->count < 3 || s->teeth > 9 * s->count) FAIL("the tables of a shape");
  if (s->once && w <= of->shapes[PUBLIC].columns) FAIL("no columns above those of G");
  if (1 << (s->teeth / s->count - 1) < real->least) FAIL("a table is too small for SCAN");
}

/* Those of fields with and without lanes, whichever the host runs. */
static void test_shapes(field *followed) {
  static curve other;
  shape alone = c->shapes[PUBLIC];
  alone.sides = 1, alone.join = FROM_START;
  if (memcmp(&alone, &c->shapes[ALONE], sizeof alone)) FAIL("ALONE");
  other = *c;
  memset(other.shapes, 0, sizeof other.shapes);
  memset(other.constants + SLOT * OFFSET, 0, 8 * SLOT * 4);
  followed->unit = real->unit == 1 ? 9 : 1, followed->last = STEP;
  for (int i = PUBLIC; i <= ONCE; i++) new_shape(&other, i);
  followed->unit = real->unit, followed->last = real->last;
  for (int i = PUBLIC; i <= ONCE; i++) test_shape(c, i), test_shape(&other, i);
}

typedef struct {
  uint8_t point[132], digest[66], rs[132];
} signed_digest;

/* sign_number signs the number e under d with the nonce k. */
static signed_digest sign_number(number d, number k, number e) {
  signed_digest s;
  uint8_t key[66], nonce[66];
  to_bytes(key, d, c->size);
  to_bytes(nonce, k, c->size);
  for (int i = c->bits; i < 8 * c->size; i++) e = sum(e, e);
  to_bytes(s.digest, e, c->size);
  if (CALL(1, fastp_public_key(&storage, &work, s.point, key))) FAIL("public_key");
  if (CALL(1, fastp_sign(&storage, &work, s.rs, key, nonce, s.digest, (size_t)c->size))) FAIL("sign");
  return s;
}

static number r_of(number k) {
  number r;
  fastp_set_bytes(r.w, sign_number(unity, k, unity).rs, c->size);
  return r;
}

/* column returns the multiple of the point that the lowest teeth of column 0 stand for, for the scalar 2·half. */
static number column(number half, const shape *s, int offset, int teeth) {
  number n = *slot(N), signs = sum(half, *slot(offset)), total = nought;
  for (int v = 0; v < teeth; v++) {
    number place = single_bit(s->columns * v);
    total = bit(signs, s->columns * v) ? plus(total, place, n) : minus(total, place, n);
  }
  return total;
}

static int offset_of(const shape *s) { return s->join == FROM_START ? s->offset : BARE; }

static number random_scalar(void) {
  return times(single_bit(below(c->bits)), (number){{random_word() | 1, random_word()}}, *slot(N));
}

/* signature_for signs under d so that verification takes [2·half1]G + [2·half2]Q. */
static signed_digest signature_for(number d, number half1, number half2) {
  number n = *slot(N), u1 = plus(half1, half1, n), u2 = plus(half2, half2, n), k = plus(u1, times(u2, d, n), n);
  return sign_number(d, k, times(times(u1, r_of(k), n), inverse(u2, n), n));
}

static number over(number a, number b, int opposite) {
  number n = *slot(N);
  return times(a, inverse(opposite ? minus(nought, b, n) : b, n), n);
}

/* A key for which the first entries of G and of the key are equal or opposite points: verify_prepared falls back. */
static void test_undecided(int opposite) {
  static fastp_key prepared;
  const shape *s = &c->shapes[PUBLIC];
  number half1 = random_scalar(), half2 = random_scalar();
  number d = over(column(half1, s, offset_of(s), s->teeth / s->count), column(half2, s, BARE, s->teeth / s->count), opposite);
  if (equal(times(d, d, *slot(N)), unity)) return; /* the tables are the same, and any signature may fall back */
  signed_digest undecided = signature_for(d, half1, half2);
  size_t size = (size_t)c->size;
  if (CALL(0, fastp_prepare_key(&storage, &work, &prepared, undecided.point))) FAIL("prepare_key");
  if (CALL(0, fastp_verify_prepared(&storage, &work, &prepared, undecided.digest, size, undecided.rs)))
    FAIL("an undecided signature is refused");
  ((key *)&prepared)->point[0] ^= 1; /* only the fallback reads it */
  if (!CALL(0, fastp_verify_prepared(&storage, &work, &prepared, undecided.digest, size, undecided.rs)))
    FAIL("the fallback was not taken");
  for (int i = 0; i < 4; i++) { /* one in 200 meets such entries too */
    signed_digest ordinary = sign_number(d, random_scalar(), unity);
    if (!CALL(0, fastp_verify_prepared(&storage, &work, &prepared, ordinary.digest, size, ordinary.rs))) return;
  }
  FAIL("the fallback was taken");
}

/* A key for which the last step meets R = T, which fails, or R = −T, which does not: prepared, or seen once. */
static void test_last_step(int opposite, int once) {
  static fastp_key prepared;
  const shape *s = &c->shapes[PUBLIC], *k = &c->shapes[once ? ONCE : PUBLIC];
  number n = *slot(N), half1 = random_scalar(), half2 = random_scalar();
  number by = opposite ? difference(n, unity) : (number){{3}}; /* u1 + u2·d = 2R + T = by·T, with T = t1 + t2·d */
  number t1 = column(half1, s, once ? BARE : offset_of(s), s->teeth), t2 = column(half2, k, once ? k->offset : BARE, k->teeth);
  number d = over(minus(times(by, t1, n), plus(half1, half1, n), n), minus(plus(half2, half2, n), times(by, t2, n), n), 0);
  signed_digest g = signature_for(d, half1, half2);
  if (CALL(0, fastp_prepare_key(&storage, &work, &prepared, g.point))) FAIL("prepare_key");
  again = parted = 0;
  int status = once ? CALL(0, fastp_verify(&storage, &work, g.point, g.digest, (size_t)c->size, g.rs))
                    : CALL(0, fastp_verify_prepared(&storage, &work, &prepared, g.digest, (size_t)c->size, g.rs));
  if (status || (once ? parted : again) == opposite) FAIL("R = ±T in the last step");
}

/* A key seen once whose lowest column meets that of G: verify takes the two multiples apart. */
static void test_merged(int opposite) {
  const shape *g = &c->shapes[PUBLIC], *once = &c->shapes[ONCE];
  number half1 = random_scalar(), half2 = random_scalar();
  number t1 = column(half1, g, BARE, g->teeth), t2 = column(half2, once, once->offset, once->teeth);
  number d = over(t1, t2, opposite);
  signed_digest s = signature_for(d, half1, half2);
  parted = 0;
  if (CALL(0, fastp_verify(&storage, &work, s.point, s.digest, (size_t)c->size, s.rs)) || parted != 1)
    FAIL("merged columns");
}

/* e = r·d makes the two multiples in verify equal, e = −r·d opposite, and e = 0 leaves one. */
static void test_last_addition(void) {
  number n = *slot(N), d = random_scalar(), k = random_scalar(), rd = times(r_of(k), d, n);
  signed_digest same = sign_number(d, k, rd), alone = sign_number(d, k, nought);
  signed_digest opposite = sign_number(unity, k, minus(nought, rd, n)); /* for its digest */
  size_t size = (size_t)c->size;
  if (CALL(0, fastp_verify(&storage, &work, same.point, same.digest, size, same.rs))) FAIL("a doubling is refused");
  if (CALL(0, fastp_verify(&storage, &work, alone.point, alone.digest, size, alone.rs)))
    FAIL("a digest of zero is refused");
  if (!CALL(0, fastp_verify(&storage, &work, same.point, opposite.digest, size, same.rs)))
    FAIL("the point at infinity is accepted");
  /* Forgeries: with r and s doubled the sum for e = 0 stays as it was. */
  number r = r_of(k), s;
  fastp_set_bytes(s.w, alone.rs + size, c->size);
  to_bytes(alone.rs, plus(r, r, n), c->size), to_bytes(alone.rs + size, plus(s, s, n), c->size);
  if (!CALL(0, fastp_verify(&storage, &work, alone.point, alone.digest, size, alone.rs))) FAIL("a forgery on a digest of zero");
  same.rs[2 * size - 1] ^= 1; /* the multiples are still equal */
  if (!CALL(0, fastp_verify(&storage, &work, same.point, same.digest, size, same.rs))) FAIL("a forgery on a doubling");
  for (size_t length = 0; length <= size; length++)
    if (!CALL(0, fastp_verify(&storage, &work, same.point, same.digest, length, same.rs))) FAIL("a forgery on a short digest");
}

static void test_ecdh(void) {
  static fastp_peer friend;
  signed_digest s = sign_number(random_scalar(), unity, unity);
  uint8_t once[66], prepared[66];
  if (CALL(1, fastp_ecdh(&storage, &work, once, s.rs, s.point, s.rs + 7))) FAIL("ecdh");
  if (CALL(1, fastp_prepare_peer(&storage, &work, &friend, s.point, s.rs + 7))) FAIL("prepare_peer");
  if (CALL(1, fastp_ecdh_prepared(&storage, &work, prepared, s.rs, &friend)) || memcmp(once, prepared, (size_t)c->size))
    FAIL("ecdh_prepared");
  again = 0;
  if (CALL(0, fastp_verify(&storage, &work, s.point, s.digest, (size_t)c->size, s.rs)) || again == (routine(c, TIMES) || opens(c)))
    FAIL("an ordinary signature takes the wrong path");
  c->b[0] ^= 4; /* sums do not read b, so the test of the point alone refuses */
  if (!CALL(0, fastp_verify(&storage, &work, s.point, s.digest, (size_t)c->size, s.rs)) ||
      !CALL(1, fastp_ecdh(&storage, &work, once, s.rs, s.point, s.rs + 7)))
    FAIL("a point off the curve is taken");
  c->b[0] ^= 4;
}

/* Scalars for which R = ±T in a step of a sum without a start and without a shift: below the top sign s of a tooth come
 * the signs −s, which keep s in R, and then s or −s. The places that the range of k settles are left to it. */
static void test_near(void) {
  const shape *s = &c->shapes[SECRET];
  static fastp_curve plain;
  fastp_init_with(&plain, &work, c->bits, (unsigned)c->constants[CPU], FASTP_COMB_START);
  for (int i = 0; i < 2 * (s->columns - 1); i++) {
    number signs = nought, offset = *slot(s->offset), half;
    for (int v = 0; v < s->teeth; v++)
      for (int j = s->columns - 1, top = below(2); j >= 0; j--) {
        int sign = j == s->columns - 1 ? top : j > i / 2 ? !top : j == i / 2 ? top ^ i % 2 : below(2);
        if (sign && s->columns * v + j < c->bits - 1) signs = sum(signs, single_bit(s->columns * v + j));
      }
    for (int j = c->bits - 1; j < 576; j++) offset.w[j / 64] &= ~((uint64_t)1 << j % 64);
    half = less(offset, signs) ? difference(signs, offset) : difference(sum(signs, single_bit(c->bits - 1)), offset);
    uint8_t d[66], point[2][132];
    to_bytes(d, plus(half, half, *slot(N)), c->size);
    if (CALL(1, fastp_public_key(&storage, &work, point[0], d)) | CALL(1, fastp_public_key(&plain, &work, point[1], d)) ||
        memcmp(point[0], point[1], 2 * (size_t)c->size))
      FAIL("columns that nearly meet");
  }
}

/* Points at a random scale go to their tables at no two equal steps in a row. */
static int last, step;
static void stepped_table(uint64_t *w, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  if (x.at != last && x.at - last == step) FAIL("tables are written at a constant stride");
  step = x.at - last, last = x.at;
  followed_table(w, x, n, t, first, size, secret);
}

static void test_order(field *followed) {
  followed->table = stepped_table;
  last = step = 0;
  test_ecdh();
  followed->table = followed_table;
}

/* The other methods of ECDH (c/windows.c): the bound on columns, the programs, and results at the scalars where chains
 * start or end near a multiple of n. */
static void test_method(unsigned method, field *followed) {
  static fastp_curve plain;
  unsigned cpu = (unsigned)c->constants[CPU], was = (unsigned)c->method;
  fastp_init_with(&plain, &work, c->bits, cpu, 0);
  if (fastp_init_with(&storage, &work, c->bits, cpu, method)) FAIL("method %u", method);
  windowing w = fastp_windows(c);
  number n = *slot(N), t = nought, last = nought, signs, half = inverse((number){{2}}, n);
  for (int i = 0; i < w.tables * w.teeth; i++) last = sum(last, single_bit(w.gap * (i / w.teeth) + i % w.teeth));
  for (int i = 0; i < 16; i++) t = sum(t, last);
  if (!less(t, n) || w.tables * w.teeth * w.columns < c->bits || w.tables << (w.teeth - 1) != 32) FAIL("the layout");
  test_sizes();
  test_order(followed);
  memcpy(signs.w, c->store + c->windows_at - 27, 72);
  number bad = sum(signs, n); /* S = n ± 2T */
  for (int i = 0; i < 9; i++) bad.w[i] ^= last.w[i];
  bad = difference(bad, signs);
  if (w.selected && (w.tables != 4 || !less(bad, n))) FAIL("the pair to select");
  fastp_reduce(bad.w, bad.w, n.w);
  signed_digest s = sign_number(random_scalar(), unity, unity);
  for (int i = 0; i < 2 * 8; i++) {
    number halves[8] = {bad, plus(bad, unity, n), half, unity, times(half, half, n), single_bit(w.width), last, random_scalar()};
    number k = plus(halves[i / 2], halves[i / 2], n);
    uint8_t d[66], x[2][66];
    to_bytes(d, i % 2 ? difference(n, k) : k, c->size);
    if (CALL(1, fastp_ecdh(&storage, &work, x[0], d, s.point, s.rs)) || CALL(1, fastp_ecdh(&plain, &work, x[1], d, s.point, s.rs)) ||
        memcmp(x[0], x[1], (size_t)c->size))
      FAIL("method %u, scalar %d", method, i);
    c->store[c->windows_at - 18] ^= 1; /* without the selection the first two fail */
    if (CALL(1, fastp_ecdh(&storage, &work, x[0], d, s.point, s.rs)) != (w.selected && i < 2)) FAIL("the selection");
    c->store[c->windows_at - 18] ^= 1;
  }
  for (int i = 0; i < 2; i++) {
    uint8_t d[66], x[66], zeros[66] = {0};
    to_bytes(d, i ? n : nought, c->size);
    if (!CALL(1, fastp_ecdh(&storage, &work, x, d, s.point, s.rs)) || memcmp(x, zeros, (size_t)c->size)) FAIL("a scalar is taken");
  }
  fastp_init_with(&storage, &work, c->bits, cpu, was);
}

static void test(int steps) {
  field followed = *field_of(c);
  (void)steps;
  real = field_of(c);
  test_stamp();
  followed.run = follow;
  followed.pick = followed_pick;
  followed.table = followed_table;
  fastp_fields[c->field] = &followed;
  test_sizes();
  test_shapes(&followed);
  past = 1;
  test_undecided(0);
  test_undecided(1);
  for (int i = 0; i < 4; i++) test_last_step(i % 2, i / 2);
  test_near();
  test_merged(0);
  test_merged(1);
  past = 0;
  for (force = 0; force < 2; force++) test_last_addition();
  force = 0;
  test_order(&followed);
  for (int m = 1; m <= fastp_chains(); m++) test_method((unsigned)m, &followed);
  static fastp_curve refused;
  if (!fastp_init_with(&refused, &work, c->bits, 0, (unsigned)fastp_chains() + 1)) FAIL("an unknown method");
  fastp_fields[c->field] = real;
}
