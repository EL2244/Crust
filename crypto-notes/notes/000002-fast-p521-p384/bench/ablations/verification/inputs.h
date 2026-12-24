/* What further.c and chosen.c share: inputs, and calls that check their results. A program defines enter_all. */
#include "race.h"
#include "curve.c"

enum { POOL = 64, KEYS = 256, CLAIMS = 166 };
static fastp_curve storage __attribute__((aligned(64)));
static fastp_work work __attribute__((aligned(64)));
static fastp_extra more;
static fastp_room space;
static const curve *const c = (const curve *)&storage;
static int size;
#define ALL &storage, &more, &work

/* Numbers modulo n. */
typedef struct { uint64_t w[9]; } number;
static const uint64_t *order(void) { return c->constants + SLOT * N; }
static number small(uint64_t k) { return (number){{k}}; }
static number plus(number a, number b) { return fastp_add(a.w, a.w, b.w), fastp_reduce(a.w, a.w, order()), a; }
static number minus(number a) { return opposite(c, a.w), a; }
static number times(number a, number b) {
  fastp_mul(a.w, b.w, order(), c->words);
  fastp_mul(a.w, c->constants + SLOT * RR, order(), c->words);
  return a;
}
static number over(number a, number b) {
  number e, two = small(2), z = small(1);
  fastp_sub(e.w, order(), two.w);
  for (int i = c->bits - 1; i >= 0; i--) z = times(z, z), z = e.w[i / 64] >> i % 64 & 1 ? times(z, b) : z;
  return times(a, z);
}
static number uniform(void) {
  number k = small(0);
  for (int i = 0; i < c->bits - 1; i++) k.w[i / 64] |= (uint64_t)(random() >> 8 & 1) << i % 64;
  return k;
}
static void put(uint8_t *to, number k) { fastp_store(to, k.w, size, ~(uint64_t)0); }
static void point_of(uint8_t *to, number k) {
  uint8_t d[66];
  put(d, k);
  if (fastp_public_key(&storage, &work, to, d)) abort();
}

/* ECDSA signatures (r, s) on a digest e under A = [d]G. R has even y but for VALID (any), ODD and MEETING. From EQUAL_PARTS
 * on the two multiples are equal; ON_G has A = G, and MEETING takes every path. */
enum { VALID, EVEN, ODD, OTHER_DIGEST, VANISHING, EQUAL_PARTS, ON_G, MEETING, SIGNATURES };
static struct { uint8_t A[132], rs[132], e[66], multiples[3][6 * 132]; } signed_as[SIGNATURES][POOL];
static fastp_key keys[KEYS], generator;
static uint8_t by_key[2][KEYS][132]; /* signatures on digest under the first key, and under each */
static uint8_t digest[66], secrets[POOL + 8][66], eights[2][8 * 66], out[CLAIMS * 132];

static void put_digest(uint8_t *to, number e) { /* so that its leftmost bits are e */
  number shifted;
  shift_left(shifted.w, e.w, 8 * size - c->bits);
  put(to, shifted);
}

/* lowest_column is the multiple that column 0 of a comb adds for [k]P, by the rule of comb.h; begins: the
 * sum starts from a point of its own, which the digits leave out. */
static number lowest_column(number k, const shape *s, int begins) {
  number t = over(k, small(2)), all = small(0), sum = small(0), power = small(1);
  set_bit(all.w, s->columns * s->teeth), fastp_sub(all.w, all.w, order()), shift_right(all.w, 1);
  fastp_add(t.w, t.w, all.w);
  if (begins) all = small(0), set_bit(all.w, s->columns), fastp_sub(t.w, t.w, all.w);
  for (int i = 0; i < s->columns * s->teeth; i++, power = plus(power, power))
    if (i % s->columns == 0) sum = plus(sum, t.w[i / 64] >> i % 64 & 1 ? power : minus(power));
  return sum;
}

/* meeting finds k1 and k2 for which the lowest columns of G and of A = [k1/k2]G are equal. It guesses the six signs in
 * the column of A, which fix k2, and one guess in 64 is right. */
static void meeting(number *k1, number *k2) {
  for (;;) {
    number want = lowest_column(uniform(), &c->shapes[ONCE], 1), got;
    *k1 = uniform();
    *k2 = over(times(want, *k1), lowest_column(*k1, &c->shapes[ALONE], 0));
    got = lowest_column(*k2, &c->shapes[ONCE], 1);
    if (!memcmp(&got, &want, sizeof got)) return;
  }
}

static void sign_as(int kind, int i) {
  uint8_t R[132];
  number d = kind == ON_G ? small(1) : uniform(), k, r, e = uniform();
  do {
    k = uniform();
    if (kind == MEETING) meeting(&k, &d), d = over(k, d), k = plus(k, k); /* from k1 and k2 */
    point_of(R, k);
  } while ((kind == ODD || kind == MEETING) != (R[2 * size - 1] & 1) && kind != VALID);
  fastp_set_bytes(r.w, R, size), r = plus(r, small(0));
  if (kind >= EQUAL_PARTS) e = times(r, d); /* [e/s]G = [r/s]A */
  number s = over(plus(e, times(r, d)), k);
  if (kind == OTHER_DIGEST) e = uniform();
  if (kind == VANISHING) e = minus(times(r, d)); /* [e/s]G + [r/s]A = O */
  point_of(signed_as[kind][i].A, d), put(signed_as[kind][i].rs, r), put(signed_as[kind][i].rs + size, s);
  put_digest(signed_as[kind][i].e, e);
  for (int j = 0; j < 3; j++)
    if (fastp_multiples(ALL, signed_as[kind][i].multiples[j], signed_as[kind][i].A, (int[]){2, 3, 6}[j])) abort();
}

/* Claims [s]G = R + [h]A. */
enum { TRUE, ONE_KEY, OTHER_S, R_IS_A, R_IS_MINUS_A, DOUBLED, AT_INFINITY, REPEATED, ALL_SLOW, ONE_FALSE, KINDS };
static uint8_t claims[KINDS][(CLAIMS + POOL) * 6 * 66], packed[(CLAIMS + POOL) * 67], random_bytes[(CLAIMS + POOL) * 16];

static void claim_as(int kind, int i) {
  static number key;
  uint8_t *x = claims[kind] + 6 * size * i;
  number a = kind == ONE_KEY && i ? key : uniform(), r = uniform(), h = uniform();
  key = a;
  if (kind == R_IS_A || kind == DOUBLED || kind == AT_INFINITY || kind == ALL_SLOW) r = a;
  if (kind == R_IS_MINUS_A) r = minus(a);
  if (kind == DOUBLED || kind == ALL_SLOW) h = minus(over(small(1), small(2))); /* [s]G = [−h]A, which the complete path has to double */
  number s = plus(r, times(h, a));
  if (kind == OTHER_S || (kind == ONE_FALSE && i % 64 == 0)) s = uniform();
  if (kind == AT_INFINITY) s = times(h, a);
  point_of(x, a), point_of(x + 2 * size, r), put(x + 4 * size, s), put(x + 5 * size, h);
  if ((kind == REPEATED || kind == ALL_SLOW) && i % 64 == 2) /* the two R are the first to be added in their table */
    memcpy(x, x - 6 * size, 6 * (size_t)size);
  if (kind == TRUE) packed[(size + 1) * i] = 2 + (x[2 * size - 1] & 1), memcpy(packed + (size + 1) * i + 1, x, (size_t)size);
}

static void inputs(void) {
  for (int kind = 0; kind < SIGNATURES; kind++)
    for (int i = 0; i < POOL; i++)
      if (kind == MEETING && i >= 8) signed_as[kind][i] = signed_as[kind][i % 8];
      else sign_as(kind, i);
  for (int kind = 0; kind < KINDS; kind++)
    for (int i = 0; i < CLAIMS + POOL; i++) claim_as(kind, i);
  for (size_t i = 0; i < sizeof random_bytes; i++) random_bytes[i] = (uint8_t)random();
  for (int i = 0; i < POOL + 8; i++) put(secrets[i], uniform());
  for (int i = 0; i < 16; i++) put(eights[i / 8] + size * (i % 8), uniform());
  put_digest(digest, uniform());
  for (int i = 0; i < KEYS; i++) {
    uint8_t *d = i ? out : secrets[0], k[66], A[132];
    put(out, uniform()), put(k, uniform());
    if (fastp_public_key(&storage, &work, A, d) || fastp_prepare_key(&storage, &work, &keys[i], A) ||
        fastp_sign(&storage, &work, by_key[0][i], secrets[0], k, digest, (size_t)size) ||
        fastp_sign(&storage, &work, by_key[1][i], d, k, digest, (size_t)size))
      abort();
  }
  if (fastp_prepare_key(&storage, &work, &generator, signed_as[ON_G][0].A)) abort();
}

#define S signed_as[kind][i % POOL]
static int invalid(long kind) { return kind == OTHER_DIGEST || kind == VANISHING; }
static int verify(int i, long kind) { return fastp_verify(&storage, &work, S.A, S.e, (size_t)size, S.rs) != invalid(kind); }
static int even(int i, long kind) { return fastp_verify_even(ALL, S.A, S.e, (size_t)size, S.rs) != invalid(kind); }
static int multiples(int i, long with) { /* with: 8·kind + count */
  int kind = (int)with / 8, count = (int)with % 8;
  return fastp_verify_multiples(ALL, S.multiples[count / 3], count, S.e, (size_t)size, S.rs) != invalid(kind);
}
static int make_multiples(int i, long count) { return fastp_multiples(ALL, out, signed_as[VALID][i % POOL].A, (int)count); }
static int prepare(int i, long unused) {
  static fastp_key key;
  return (void)unused, fastp_prepare_key(&storage, &work, &key, signed_as[VALID][i % POOL].A);
}
static int prepared(int i, long many) {
  i = i * 77 % KEYS;
  return fastp_verify_prepared(&storage, &work, &keys[many ? i : 0], digest, (size_t)size, by_key[many][i]);
}
static int prepared_slow(int i, long kind) { /* the tables of G, for r = −e or r = e */
  uint8_t e[66];
  number r;
  fastp_set_bytes(r.w, signed_as[ON_G][i % POOL].rs, size);
  put_digest(e, kind == VANISHING ? minus(r) : r);
  return fastp_verify_prepared(&storage, &work, &generator, e, (size_t)size, signed_as[ON_G][i % POOL].rs) != invalid(kind);
}
static int untrue(long kind) { return kind == OTHER_S || kind == AT_INFINITY || kind == ONE_FALSE; }
static int claim(int i, long kind) { return fastp_check_claim(ALL, claims[kind] + 6 * size * (i % POOL)) != untrue(kind); }
static int batch(int i, long with) { /* with: 256·kind + count */
  int kind = (int)with / 256, at = kind >= REPEATED ? i % 3 * 64 : i % POOL;
  return fastp_check_claims(ALL, &space, claims[kind] + 6 * size * at, random_bytes + 16 * (i % POOL), (size_t)with % 256) != untrue(kind);
}
static int roots(int i, long count) { return fastp_decompress(ALL, out, packed + (size + 1) * (i % POOL), (size_t)count); }
static int on_the_curve(int i, long kind) { return fastp_check_point(&storage, &work, S.A); }
static int secret(int i, long call) {
  const uint8_t *d = secrets[i % POOL], *k = secrets[i % POOL + 1], *A = signed_as[VALID][i % POOL].A;
  switch (call) {
  case 0: return fastp_public_key(&storage, &work, out, d);
  case 1: return fastp_public_keys8(ALL, out, eights[i % 2]);
  case 2: return fastp_sign(&storage, &work, out, d, k, digest, 48);
  case 3: return fastp_sign8(ALL, out, eights[i % 2], eights[1 - i % 2], claims[TRUE], 48);
  case 4: return fastp_ecdh(&storage, &work, out, d, A, k);
  default: return fastp_multiply(ALL, out, d, A, k);
  }
}

static void enter_all(int test);

int main(int argc, char **argv) {
  int test = start_race(argc, argv);
  backend list[8];
  for (int i = 0, n = backends(list); i < n; i++)
    for (int bits = 384; bits <= 521; bits += 137) {
      if (fastp_init(&storage, &work, bits, list[i].cpu) || fastp_extend(&storage, &more)) return 1;
      size = c->size;
      inputs();
      enter_all(test);
      if (test) try_forms(POOL), printf("P-%d %s: all results as expected\n", bits, list[i].name);
      else race(bits, list[i].name, list[i].cpu);
    }
}
