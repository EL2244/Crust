/* chains test: every form against the calls of fastp.h, planted faults, and controls without each check.
 * chains time: the forms, by turns. Run it in this directory. */
#include "race.h"
#define FIXED /* the test puts in a field that follows the programs */
#include "curve.c"
static void spoilt(uint64_t u[2][9], uint64_t v[2][9], int h); /* shorten, or in the test a pair of another kind */
#define shorten spoilt
#include "chain.h"
#undef shorten

static fastp_curve storage __attribute__((aligned(64)));
static fastp_work work __attribute__((aligned(64)));
static fastp_extra more;
static curve *const c = (curve *)&storage;
#define FAIL(...) (printf("%s, P-%d: ", field_of(c)->name, c->bits), printf(__VA_ARGS__), printf("\n"), exit(1))
static int at(int element) { return FIELD_AT + element * field_of(c)->unit; }
#include "../../../code/small/tests/follow.h"

enum { ONE_CHAIN, ONE_COMB, TWIN, STORED, STORED_COMB, HALF_CHAIN, HALF_COMB, PLACES, THIRD, FORMS };
static const calling forms_of[FORMS] = {{1, 16, SLIDING, 0, 0}, {1, 16, SLIDING, 1, 0}, {1, 32, SCANNED, 1, 0},
    {2, 16, SLIDING, 0, 0}, {2, 16, SLIDING, 1, 0}, {2, 16, SLIDING, 0, 1}, {2, 16, SLIDING, 1, 0}, {2, 16, FIXED_PLACES, 1, 0},
    {3, 8, SLIDING, 1, 0}};
static int undecided;        /* calls that went on to fastp.h */
static const uint8_t *third; /* the stored point of THIRD */

static int verify(int form, const uint8_t *A, const uint8_t *digest, size_t length, const uint8_t *rs) {
  int outcome = by_chain(c, &work, forms_of[form], A, digest, length, rs);
  return outcome == UNKNOWN ? undecided++, fastp_verify(&storage, &work, A, digest, length, rs) : outcome;
}

static int verify_even(int form, const uint8_t *A, const uint8_t *digest, size_t length, const uint8_t *rs) {
  memory *m = memory_of(c, &work);
  uint64_t k1[9], k2[9];
  uint8_t R[132], even[67] = {2};
  if (scalars(c, m, digest, length, rs)) return 1;
  memcpy(k1, SLOT_AT(m, T2), 72), memcpy(k2, SLOT_AT(m, T1), 72), memcpy(even + 1, rs, (size_t)c->size);
  if (!lift(c, &more, m, 0, R, even, 1) && by_halves(c, &more, m, forms_of[form], A, R, third, k1, k2) == SAME) return 0;
  return undecided++, fastp_verify(&storage, &work, A, digest, length, rs);
}

static int check_claim(int form, const uint8_t *claim) {
  memory *m = memory_of(c, &work);
  uint64_t k1[9], k2[9];
  if (halved(c, k1, claim + 4 * c->size, SLOT_AT(m, HALF)) || halved(c, k2, claim + 5 * c->size, SLOT_AT(m, HALF))) return 1;
  opposite(c, k2);
  int outcome = by_halves(c, &more, m, forms_of[form], claim, claim + 2 * c->size, third, k1, k2);
  return outcome == UNKNOWN ? undecided++, fastp_check_claim(&storage, &more, &work, claim) : outcome;
}

/* Further faults, which are right in value: too many steps for G, a long u, a long v, and both even. */
enum { MANY_STEPS = NOT_ZERO + 1, LONG_U, LONG_V, BOTH_EVEN };
static void spoilt(uint64_t u[2][9], uint64_t v[2][9], int h) {
  if (fault != LONG_U) shorten(u, v, h);
  if (fault == LONG_V) fastp_add(v[1], v[1], c->constants + SLOT * N);
  if (fault == BOTH_EVEN) fastp_add(u[1], u[1], u[1]), fastp_add(v[1], v[1], v[1]);
}

/* planted spoils the list of a recoder so that one check alone objects. */
static int planted(step *s, int n, int size) {
  int i = n / 2, of_g = 0;
  for (int j = 0; j < n && fault == MANY_STEPS; j++) of_g += s[j].table > 1;
  for (; fault == MANY_STEPS && of_g <= MOST_G; of_g += 2, n += 2) /* G and −G at the lowest place */
    memmove(s + 3, s + 1, sizeof *s * (size_t)(n - 1)), s[1] = (step){s[0].place, 2, 0, 0}, s[2] = (step){s[0].place, 2, 0, 1};
  while (i + 1 < n && (s[i].table || s[i].place == s[i + 1].place)) i++;
  if (i + 1 >= n) return n;
  step was = s[i];
  if (fault == IN_ORDER) s[i] = s[i + 1], s[i + 1] = was;
  if (fault == SUM_RIGHT) s[i].index ^= 1;
  if (fault != IN_TABLE) return n;
  s[i].index += size; /* and a step that takes 2·size off again */
  was = (step){was.place + __builtin_ctz((unsigned)size) + 1, 0, 0, !was.negated};
  for (i = n; s[i - 1].place > was.place; i--) s[i] = s[i - 1];
  s[i] = was;
  return n + 1;
}

/* Inputs: signatures whose R has an even y, with keys and their multiples, and true claims. */
enum { MANY = 64 };
static struct { uint8_t A[264], thirds[396], digest[48], rs[132], claim[396]; } in[MANY];
static void draw(uint64_t *k) {
  uint8_t b[66];
  for (int i = 0; i < 66; i++) b[i] = (uint8_t)random();
  fastp_set_bytes(k, b, c->size - 1);
}
static void times_n(uint64_t *z, const uint64_t *a, const uint64_t *b) {
  uint64_t t[9];
  memcpy(t, a, 72), fastp_mul(t, c->constants + SLOT * RR, c->constants + SLOT * N, c->words);
  fastp_mul(t, b, c->constants + SLOT * N, c->words), memcpy(z, t, 72);
}
static void point_of(uint8_t *point, const uint64_t *k) {
  uint8_t d[66];
  fastp_store(d, k, c->size, ~(uint64_t)0);
  if (fastp_public_key(&storage, &work, point, d)) FAIL("no point");
}
static void make_claim(uint8_t *to, const uint64_t *a, const uint64_t *r, const uint64_t *h) {
  uint64_t s[9];
  point_of(to, a), point_of(to + 2 * c->size, r), times_n(s, h, a);
  fastp_add(s, s, r), fastp_reduce(s, s, c->constants + SLOT * N);
  fastp_store(to + 4 * c->size, s, c->size, ~(uint64_t)0), fastp_store(to + 5 * c->size, h, c->size, ~(uint64_t)0);
}
static void begin_curve(int bits, unsigned cpu) {
  fastp_init(&storage, &work, bits, cpu), fastp_extend(&storage, &more), prepare(&storage, &more, &work);
  for (int i = 0; i < MANY; i++) {
    uint64_t a[9], r[9], h[9];
    uint8_t d[66], k[66];
    do draw(a), draw(r), draw(h), make_claim(in[i].claim, a, r, h);
    while (in[i].claim[4 * c->size - 1] & 1);
    fastp_multiples(&storage, &more, &work, in[i].A, in[i].claim, 2), fastp_multiples(&storage, &more, &work, in[i].thirds, in[i].claim, 3);
    fastp_store(d, a, c->size, ~(uint64_t)0), fastp_store(k, r, c->size, ~(uint64_t)0), fastp_store(in[i].digest, h, 48, ~(uint64_t)0);
    fastp_sign(&storage, &work, in[i].rs, d, k, in[i].digest, 48);
  }
}

static size_t unhex(uint8_t *b, const char *s) {
  size_t n = 0;
  for (unsigned x; n < 300 && sscanf(s + 2 * n, "%2x", &x) == 1;) b[n++] = (uint8_t)x;
  return n;
}

static int passed, refused; /* false inputs that a form has accepted, and true ones that it has refused */
static int differs(int got, int want) { return passed += got < want, refused += got > want, got != want; }

/* vectors counts the lines "verify" of a file on which a form differs from the answer given. */
static int vectors(const char *path, int form, int *count) {
  FILE *file = fopen(path, "r");
  char line[3000], name[8], w[3][900], answer[8];
  int wrong = 0;
  if (!file) FAIL("no %s", path);
  while (fgets(line, sizeof line, file)) {
    uint8_t A[400], e[300], rs[300];
    if (sscanf(line, "verify %7s %899s %899s %899s %7s", name, w[0], w[1], w[2], answer) < 5 || atoi(name + 1) != c->bits) continue;
    size_t length = unhex(e, w[1]);
    if (unhex(A, w[0]) != 2 * (size_t)c->size || unhex(rs, w[2]) != 2 * (size_t)c->size) continue;
    int stored = form == THIRD ? 3 : form == STORED || form == STORED_COMB ? 2 : 0;
    if (stored && fastp_multiples(&storage, &more, &work, A, A, stored)) continue;
    third = A + 2 * c->size;
    wrong += differs(CALL(0, (form < HALF_CHAIN ? verify : verify_even)(form, A, e, length, rs)), !!strcmp(answer, "ok"));
    ++*count;
  }
  fclose(file);
  return wrong;
}

/* claims counts the claims on which a form differs from fastp_check_claim: R = [i/j]A for small i and j, small and large
 * h, each true and spoilt. */
static int claims(int form, int *count) {
  int wrong = 0;
  for (int i = 0; i < 400; i++) {
    uint64_t a[9], r[9], h[9], small[3][9] = {{1 + (uint64_t)random() % 33}, {1 + (uint64_t)random() % 33}, {(uint64_t)random() % 5}};
    uint8_t x[396], thirds[396];
    draw(a), draw(r), draw(h);
    if (i % 8 == 0) memcpy(a, small[0], 72);
    if (i % 2) times_n(r, a, small[0]), times_n(a, a, small[1]);
    if (i % 4 == 1) opposite(c, r);
    if (i % 3 == 0) memcpy(h, small[2], 72);
    if (i % 9 == 0) opposite(c, h);
    if (i % 7 == 0) shift_left(h, small[0], (int)(random() % (c->bits - 8)));
    if (i % 40 == 2) memcpy(r, small[2], 72), r[0] |= 1, opposite(c, r), memcpy(h, c->constants + SLOT * ONE, 72);
    make_claim(x, a, r, h);
    if (i % 40 == 2) opposite(c, r), fastp_store(x + 4 * c->size, r, c->size, ~(uint64_t)0); /* false, and [−s]G meets R */
    for (int how = 0; how < 3; how++, ++*count) {
      if (form == THIRD && fastp_multiples(&storage, &more, &work, thirds, x, 3)) break;
      third = thirds + 2 * c->size;
      int got = CALL(0, check_claim(form, x));
      wrong += differs(got, CALL(0, fastp_check_claim(&storage, &more, &work, x)));
      if (how) memcpy(x + 4 * c->size, in[i % MANY].claim + 4 * c->size, (size_t)c->size);
      else x[random() % (6 * c->size)] ^= (uint8_t)(1 << random() % 8);
    }
  }
  return wrong;
}

/* same_y replaces the x of a point by another with the same y, (−x + √(12 − 3x²))/2, or fails if there is none. */
static void times_p(uint64_t *z, const uint64_t *a, const uint64_t *b) {
  uint64_t t[9];
  fastp_power_of_two(t, 128 * c->words, c->constants), fastp_mul(t, a, c->constants, c->words);
  fastp_mul(t, b, c->constants, c->words), memcpy(z, t, 72);
}
static int same_y(uint8_t *point) {
  const uint64_t *p = c->constants + SLOT * P;
  uint64_t x[9], d[9], e[9], y[9] = {1}, small[3][9] = {{3}, {12}, {1}};
  fastp_set_bytes(x, point, c->size), times_p(d, x, x), times_p(d, d, small[0]);
  fastp_sub(d, p, d), fastp_add(d, d, small[1]), fastp_reduce(d, d, p);
  fastp_add(e, p, small[2]), shift_right(e, 2);
  for (int i = c->bits; i >= 0; i--) {
    times_p(y, y, y);
    if (e[i / 64] >> i % 64 & 1) times_p(y, y, d);
  }
  fastp_add(y, y, p), fastp_sub(y, y, x), fastp_reduce(y, y, p);
  if (odd(y)) fastp_add(y, y, p);
  shift_right(y, 1), fastp_store(point, y, c->size, ~(uint64_t)0);
  return fastp_check_point(&storage, &work, point);
}

/* near counts wrong verdicts on claims with a small h. With s off by ±2h·a or ±2r the sum before the last step
 * of the chain is the last point and not its negative. With another R it differs from the negative in x alone. For
 * s = h = 0, after a true claim, R is the only step. */
static int near(int form, int *count) {
  int wrong = 0;
  for (int i = 0; i < 64; i++, ++*count) {
    uint64_t a[9], r[9], h[9] = {1 + (uint64_t)i / 8}, off[9], s[9];
    uint8_t x[396], thirds[396];
    draw(a), draw(r);
    if (i & 1) opposite(c, h);
    make_claim(x, a, r, h), times_n(off, h, a);
    if (i & 2) memcpy(off, r, 72);
    if (i & 4) opposite(c, off);
    fastp_set_bytes(s, x + 4 * c->size, c->size);
    for (int j = 0; j < 2; j++) fastp_add(s, s, off), fastp_reduce(s, s, c->constants + SLOT * N);
    fastp_store(x + 4 * c->size, s, c->size, ~(uint64_t)0), fastp_multiples(&storage, &more, &work, thirds, x, 3);
    third = thirds + 2 * c->size, wrong += !CALL(0, check_claim(form, x));
    if (i % 8) continue;
    do draw(r), make_claim(x, a, r, h);
    while (same_y(x + 2 * c->size));
    wrong += !CALL(0, check_claim(form, x));
    make_claim(x, a, r, h), wrong += CALL(0, check_claim(form, x));
    memset(x + 4 * c->size, 0, 2 * (size_t)c->size), wrong += !CALL(0, check_claim(form, x));
    *count += 3;
  }
  return wrong;
}

/* products_in counts the multiplications of a program without loops. */
static int products_in(const uint64_t *op) {
  int n = 0;
  for (; (*op & 255) != END; op++) n += (*op & 255) >= MUL && (*op & 255) <= SQR ? (int)(*op >> 8 & 255) : 0;
  return n;
}

/* ordinary counts the true inputs that a form refuses. */
static int ordinary(int form) {
  int wrong = 0;
  for (int i = 0; i < MANY; i++)
    third = in[i].thirds + 2 * c->size, wrong += CALL(0, form < HALF_CHAIN ? verify(form, in[i].A, in[i].digest, 48, in[i].rs) : check_claim(form, in[i].claim));
  return wrong;
}

static void test(void) {
  field followed = *field_of(c);
  real = field_of(c), followed.run = follow, followed.pick = followed_pick, followed.table = followed_table;
  fastp_fields[c->field] = &followed;
  for (int form = 0; form < FORMS; form++) {
    int count = 0, more_count = 0, met;
    undecided = 0;
    if (ordinary(form) || undecided) FAIL("form %d fails on ordinary inputs", form);
    if (vectors("../../../code/small/testdata/edge_ecdsa.txt", form, &count) ||
        vectors("../../../code/small/testdata/wycheproof_ecdsa.txt", form, &count) || count < 1000) FAIL("form %d fails on vectors", form);
    if (form >= HALF_CHAIN && (undecided = 0, claims(form, &count) || near(form, &count))) FAIL("form %d fails on claims", form);
    met = undecided;
    for (fault = IN_ORDER; fault <= PAIR_RIGHT; fault++) {
      if (fault == PAIR_RIGHT ? form < HALF_CHAIN : forms_of[form].chain != SLIDING) continue;
      undecided = 0;
      if (ordinary(form) || undecided != MANY) FAIL("form %d misses fault %d", form, fault);
      unchecked = fault, fastp_fields[c->field] = real;
      if (ordinary(form) != MANY) FAIL("form %d does not need check %d", form, fault);
      unchecked = 0, fastp_fields[c->field] = &followed;
    }
    for (fault = MANY_STEPS; fault <= BOTH_EVEN; fault++) {
      if (fault == MANY_STEPS ? forms_of[form].comb : form < HALF_CHAIN) continue;
      undecided = 0;
      if (ordinary(form) || undecided != MANY) FAIL("form %d misses fault %d", form, fault);
    }
    /* Without F ≠ 0 compare refuses true signatures, and false claims pass where the sum is to vanish. equal_to tests F itself. */
    fault = passed = refused = 0, unchecked = NOT_ZERO;
    if (form < HALF_CHAIN) vectors("../../../code/small/testdata/edge_ecdsa.txt", form, &more_count);
    if (form == HALF_CHAIN) claims(form, &more_count);
    if (form < HALF_CHAIN ? !refused : form == HALF_CHAIN && !passed) FAIL("form %d does not need F ≠ 0", form);
    unchecked = 0;
    printf("%s, P-%d, form %d: %d cases, %d undecided\n", real->name, c->bits, form, count, met);
  }
  fastp_fields[c->field] = real;
  printf("tables of 16 and 32 entries: %d and %d multiplications\n", products_in(kept.tables[0][1]), products_in(kept.tables[0][2]));
}

static int time_verify(int i, long form) { return i %= MANY, verify((int)form, in[i].A, in[i].digest, 48, in[i].rs); }
static int time_even(int i, long form) { return i %= MANY, verify_even((int)form, in[i].A, in[i].digest, 48, in[i].rs); }
static int time_claim(int i, long form) { return i %= MANY, third = in[i].thirds + 2 * c->size, check_claim((int)form, in[i].claim); }
static int time_call(int i, long which) {
  i %= MANY;
  if (which == 0) return fastp_verify(&storage, &work, in[i].A, in[i].digest, 48, in[i].rs);
  if (which == 1) return fastp_verify_multiples(&storage, &more, &work, in[i].A, 2, in[i].digest, 48, in[i].rs);
  if (which == 2) return fastp_verify_even(&storage, &more, &work, in[i].A, in[i].digest, 48, in[i].rs);
  return fastp_check_claim(&storage, &more, &work, in[i].claim);
}
/* time_steps recodes and checks four scalars of half the size. */
static int time_steps(int i, long unused) {
  uint64_t k[4][9];
  step s[STEPS];
  int size[4] = {16, 16, (1 << G_TEETH) / 2, (1 << G_TEETH) / 2};
  for (int t = 0; t < 4; t++) fastp_set_bytes(k[t], in[i % MANY].claim + 40 * t, half(c) / 8);
  return (void)unused, !checked(s, recode(s, k, size), k, size);
}

int main(int argc, char **argv) {
  int testing = start_race(argc, argv);
  backend list[8];
  for (int b = 0, n = backends(list); b < n; b++)
    for (int bits = 384; bits <= 521; bits += 137) {
      begin_curve(bits, list[b].cpu);
      if (testing) {
        test();
        continue;
      }
      const char *one = "chain", *comb = "chain; comb of G", *call = "fastp_verify", *half_comb = "half size; comb of G";
      enter_form("one key", one, one, time_verify, ONE_CHAIN, 1, "sliding windows for A and G");
      enter_form("one key", comb, one, time_verify, ONE_COMB, 1, "sliding windows for A");
      enter_form("one key", "chain in constant time", comb, time_verify, TWIN, 1, "fixed windows by SCAN; secret comb of G");
      enter_form("one key", call, comb, time_call, 0, 1, "call of fastp.h");
      enter_form("stored multiple", "half chain", one, time_verify, STORED, 1, "sliding windows for A; A'; G; G'");
      enter_form("stored multiple", "half chain; comb of G", comb, time_verify, STORED_COMB, 1, "sliding windows for A and A'");
      enter_form("stored multiple", "fastp_verify_multiples", call, time_call, 1, 1, "call of fastp.h; two points");
      enter_form("claim", "half size", one, time_claim, HALF_CHAIN, 1, "sliding windows for A; R; G; G'");
      enter_form("claim", half_comb, comb, time_claim, HALF_COMB, 1, "sliding windows for A and R");
      enter_form("claim", "fixed places", half_comb, time_claim, PLACES, 1, "columns of five bits; comb of G");
      enter_form("claim", "third size", half_comb, time_claim, THIRD, 1, "sliding windows for A; R; a stored multiple; comb of G");
      enter_form("claim", "fastp_check_claim", call, time_call, 3, 1, "call of fastp.h");
      enter_form("even", "even by half size", one, time_even, HALF_CHAIN, 1, "root; sliding windows for A; R; G; G'");
      enter_form("even", "even by half size; comb of G", comb, time_even, HALF_COMB, 1, "root; sliding windows for A and R");
      enter_form("even", "even at fixed places", comb, time_even, PLACES, 1, "root; columns of five bits; comb of G");
      enter_form("even", "fastp_verify_even", call, time_call, 2, 1, "call of fastp.h");
      enter_form("part", "recode and check", "half size", time_steps, 0, 1, "four scalars of half the size");
      undecided = 0;
      race(bits, list[b].name, list[b].cpu);
      if (undecided) FAIL("a timed call was undecided");
    }
}
