/* The instructions on numbers, against plain arithmetic. q is the slot of the modulus, P or N. */
#include "oracle.h"

static number scale_of(int q) { return q == P ? unity : *slot(HALF); }

static void test_arithmetic(number a, int q) {
  number n = *slot(q), b = edgy(n), r = times(unity, single_bit(32 * c->words), n);
  r = times(r, r, n); /* 2^(64·words) */
  *slot(T0) = *slot(T2) = a;
  *slot(T1) = b;
  before = m;
  RUN(op(WMUL, c->words, SLOT * T2, SLOT * T1, SLOT * q));
  if (!less(*slot(T2), n) || !equal(times(*slot(T2), r, n), times(a, b, n))) FAIL("WMUL");
  RUN(op(WADD, 0, SLOT * T3, SLOT * T0, SLOT * q));
  if (!equal(*slot(T3), sum(a, n))) FAIL("WADD");
  RUN(op(REDUCE, 0, SLOT * T3, SLOT * T3, SLOT * q), op(REDUCE, 0, SLOT * T2, SLOT * T0, SLOT * q));
  if (!equal(*slot(T2), a) || !equal(*slot(T3), a)) FAIL("REDUCE");
  if (memcmp(slot(WORK), before.w + SLOT * WORK, 8 * (DIGITS_AT - SLOT * WORK))) FAIL("only INVERT works in WORK");
  for (int public = 0; public < 2; public ++) {
    RUN(op(INVERT, c->limbs | public << 4, SLOT * T2 | c->passes << 11, SLOT * T0, SLOT * q));
    number want = equal(a, nought) ? nought : scale_of(q);
    if (!less(*slot(T2), n) || !equal(times(*slot(T2), a, n), want)) FAIL("INVERT");
    if (equal(a, nought) && !equal(*slot(T2), nought)) FAIL("INVERT of zero");
  }
  unchanged(T2, 0, "arithmetic");
}

/* Two INVERTs in a row give the same under PAIRED, in either place, cut short, and if they do not match. */
static void test_pair(number a, int q) {
  int other = P + N - q, at = below(2), passes = below(2) ? c->passes : 1 + below(c->passes), odd = below(8);
  uint64_t x[2] = {op(INVERT, c->limbs | (odd == 0 || odd == 1) << 4, SLOT * T2 | passes << 11, SLOT * T0, SLOT * q),
      op(INVERT, c->limbs | (odd == 1 || odd == 2) << 4, SLOT * T1 | (odd == 3 ? 1 : passes) << 11, SLOT * T1, SLOT * other)};
  number b = edgy(*slot(other)), want[2];
  *slot(T0) = a, *slot(T1) = b;
  RUN(x[0]);
  RUN(x[1]);
  want[0] = *slot(T2), want[1] = *slot(T1);
  do {
    *slot(T1) = b, *slot(T2) = nought;
    RUN(x[at], x[!at]);
    if (!equal(*slot(T2), want[0]) || !equal(*slot(T1), want[1])) FAIL("two INVERTs");
  } while (!(m.w[PACE] & PAIRED));
}

/* step is a half-delta divstep on signed numbers; delta is doubled (chapter 7). */
static void step(number *f, number *g, int *delta) {
  if (*delta > 0 && bit(*g, 0)) {
    number t = *f;
    *f = *g;
    *g = difference(nought, t);
    *delta = -*delta;
  }
  if (bit(*g, 0)) *g = sum(*g, *f);
  uint64_t sign = g->w[8] >> 63 << 63;
  shift_right(g->w, 1);
  g->w[8] |= sign;
  *delta += 2;
}

/* step_of_three is step i by the period-three rule (chapter 7). */
static void step_of_three(int i, number *f, number *g, int *counter) {
  number next = !bit(*g, 0) ? *g : i % 3 == 2 ? sum(*g, *f) : difference(*g, *f);
  if (bit(*g, 0) && *counter >= 0) {
    *f = *g;
    *counter = -*counter;
  } else {
    *counter += i % 3 > 0;
  }
  *g = next;
  shift_right(g->w, 1);
  g->w[8] |= next.w[8] >> 63 << 63;
}

/* With IFMA and on AArch64, INVERT takes divsteps by the period-three rule, 51 or 30 at a time. */
static int arm(void) { return c->field >= KIND_NEON && c->field <= KIND_WORDS; }
static int by_threes(void) { return !strncmp(field_of(c)->name, "ifma", 4) || arm(); }
static int threes(int passes) { return arm() ? 30 * ((9 * passes + 4) / 4) : 51 * ((4 * passes + 1) / 3); }

static int explains(number f, number product, int q) {
  number n = *slot(q), want = times(scale_of(q), bit(f, 575) ? difference(nought, f) : f, n);
  return equal(want, product) || equal(plus(want, product, n), nought);
}

/* Any steps invert, but the count is proved for these. Cut short, INVERT gives ±f·scale/a for their f. A machine may
 * round the count of half-delta steps up: by a group of 27 or 30 and what rounding adds, under 80 in all. */
static void test_steps(number a, int q) {
  number f = *slot(q), g = a;
  test_pair(a, q);
  int passes = 1 + below(c->passes), counter = 0, delta = 1;
  *slot(T0) = a;
  RUN(op(INVERT, c->limbs, SLOT * T2 | passes << 11, SLOT * T0, SLOT * q));
  number product = times(*slot(T2), a, *slot(q));
  if (by_threes()) {
    for (int i = 0; i < threes(passes); i++) step_of_three(i, &f, &g, &counter);
    if (explains(f, product, q)) return;
  } else {
    for (int i = 0; i < 60 * passes; i++) step(&f, &g, &delta);
    for (int i = 0; i < 80; i++, step(&f, &g, &delta))
      if (explains(f, product, q)) return;
  }
  FAIL("the steps of INVERT");
}

/* Long runs without a swap drive the counter out of its byte, and give the largest matrices. */
static void test_runs(int q) {
  for (int i = 0; i < c->bits; i += 1 + below(8)) {
    number power = single_bit(i), near = difference(*slot(q), power), two = sum(power, single_bit(below(i + 1) / 2));
    test_arithmetic(power, q);
    test_arithmetic(near, q);
    test_steps(power, q);
    test_steps(near, q);
    test_steps(two, q);
  }
}

/* If a has the low bits of the modulus, f is a after one step and stays so, and d is the start: any number below 27
 * times the modulus, close to what d can reach in a whole inversion, comes out over ±64. */
static void test_large_start(int q) {
  enum { START = 3 }; /* as in modulus.c, in limbs of 60 bits */
  number n = *slot(q), kept = *slot(q + START), r = edgy(n), start = r;
  for (int i = below(4) ? 26 : below(26); i > 0; i--) start = sum(start, n);
  for (int i = 0; i < 9; i++) {
    slot(q + START)->w[i] = start.w[0] << 4 >> 4;
    shift_right(start.w, 60);
  }
  *slot(T0) = difference(n, single_bit(300));
  RUN(op(INVERT, c->limbs, SLOT * T2 | 1 << 11, SLOT * T0, SLOT * q));
  number got = times(*slot(T2), single_bit(6), n);
  if (!less(*slot(T2), n) || (!equal(got, r) && !equal(plus(got, r, n), nought))) FAIL("INVERT with a large d");
  *slot(q + START) = kept;
}

static void test_bytes(void) {
  uint8_t in[2][72], out[80], want[80], padded[72] = {0}, loaded[72];
  int size = below(67), which = below(2), offset = below(8);
  for (int i = 0; i < 72; i++) in[0][i] = (uint8_t)random_word(), in[1][i] = (uint8_t)random_word();
  memset(out, 7, 80);
  memset(want, 7, 80);
  memcpy(want + offset, in[which], (size_t)size);
  memcpy(padded + 72 - size, in[which], (size_t)size);
  before = m;
  int skip = below(3) ? below(65536) : 0;
  RUN_WITH(0, (const uint8_t *)((uintptr_t)in[0] - (uintptr_t)skip), out, op(LOAD, size, SLOT * T2, which, skip), op(STORE, size, offset, SLOT * T2, 0));
  to_bytes(loaded, *slot(T2), 72);
  if (memcmp(loaded, padded, 72)) FAIL("LOAD");
  if (memcmp(out, want, 80)) FAIL("STORE");
  unchanged(T2, 0, "LOAD or STORE");
}

/* The digits of all tables add up to 2k − n. */
static void test_digits(number k, const shape *s) {
  const int FROM = below(8);
  number total = *slot(N);
  *slot(T2) = sum(k, *slot(s->offset));
  for (int t = 0; t < s->count; t++) {
    int all = s->teeth + !!s->shift, lo = t * all / s->count, top = (t + 1) * all / s->count - 1;
    before = m;
    RUN(op(DIGITS, s->columns, FROM, SLOT * T2, lo | top << 8));
    for (int j = 0; j < 256; j++) /* those behind the last in its word may be lost */
      if ((j < FROM || j / 4 > (FROM + s->columns - 1) / 4) && digit(m.w, j) != digit(before.w, j))
        FAIL("DIGITS changed digit %d", j);
    for (int j = 0; j < s->columns; j++) {
      uint64_t index = digit(m.w, FROM + j) >> 1 | (uint64_t)1 << (top - lo); /* the top tooth is positive */
      if (marks_digits() && !(m.w[DIGITS_AT + (FROM + j) / 4] >> ((FROM + j) % 4 * 16 + 15) & 1))
        FAIL("digit %d has no mark", j);
      uint64_t negative = digit(m.w, FROM + j) & 1;
      for (int v = lo; v <= top; v++) {
        number place = single_bit(v < s->teeth ? s->columns * v + j : s->shift + j);
        total = (index >> (v - lo) & 1) ^ negative ? sum(total, place) : difference(total, place);
      }
    }
  }
  if (s->join == FROM_START || !s->secret) total = sum(total, single_bit(s->columns + 1));
  if (!equal(total, sum(k, k))) FAIL("DIGITS");
}

/* After a failed CHECK, STORE writes zeros and END returns 1. END clears if told to. */
static void test_check_and_end(number a, int q) {
  static const memory cleared;
  uint8_t out = 7;
  *slot(T2) = below(4) ? a : sum(a, *slot(q));
  int clears = below(2), refused = equal(*slot(T2), nought) || !less(*slot(T2), *slot(q));
  before = m;
  int status = RUN_WITH(0, 0, &out, op(CHECK, below(256), below(99), SLOT * T2, SLOT * q), op(CHECK, 0, 0, SLOT * ONE, SLOT * q),
                        op(STORE, 1, 0, SLOT * ONE, 0), op(END, clears, 0, 0, 0));
  if (status != refused || out != !refused) FAIL("CHECK");
  if (clears && memcmp(m.w, cleared.w, 8 * FIELD_AT)) FAIL("END does not clear");
  if (clears) memcpy(m.w, before.w, 8 * FIELD_AT);
  unchanged(SLOTS, 0, "END");
}

/* The words of p and n repeat. Another modulus tells them apart. */
static void test_modulus(void) {
  number q, f, g;
  int scale = below(64 * c->words), delta = 1;
  for (int i = 0; i < 9; i++) q.w[i] = i < c->bits / 64 ? random_word() | 1 : 0;
  if (c->bits == 521) q.w[8] = 256 + (uint64_t)below(256);
  else q.w[5] |= (uint64_t)1 << 63;
  *slot(N) = f = q;
  *slot(T0) = g = edgy(q);
  fastp_new_modulus(slot(N)->w, scale, c->limbs);
  RUN(op(INVERT, c->limbs | below(2) << 4, SLOT * T2 | c->passes << 11, SLOT * T0, SLOT * N));
  while (!equal(g, nought)) step(&f, &g, &delta);
  if (equal(f, unity) || equal(sum(f, unity), nought))
    if (!equal(times(*slot(T2), *slot(T0), q), times(unity, single_bit(scale), q))) FAIL("INVERT for another modulus");
  number b = edgy(q), r = times(unity, single_bit(32 * c->words), q);
  *slot(T1) = b;
  *slot(T2) = *slot(T0);
  RUN(op(WMUL, c->words, SLOT * T2, SLOT * T1, SLOT * N));
  if (!equal(times(*slot(T2), times(r, r, q), q), times(*slot(T0), b, q))) FAIL("WMUL for another modulus");
  *slot(T2) = sum(b, q);
  RUN(op(REDUCE, 0, SLOT * T2, SLOT * T2, SLOT * N));
  if (!equal(*slot(T2), b)) FAIL("REDUCE for another modulus");
  test_check_and_end(b, N);
  memcpy(m.w, c->constants, sizeof c->constants);
}

/* Words that cancel are not zero. */
static void test_equal_words(void) {
  for (int i = 0; i < c->words; i++)
    for (int j = 0; j < i; j++) {
      *slot(T2) = nought;
      slot(T2)->w[i] = slot(T2)->w[j] = 1;
      if (RUN(op(CHECK, 0, 0, SLOT * T2, SLOT * N))) FAIL("CHECK of equal words");
    }
}

static void test_number(number a, int q) {
  test_arithmetic(a, q);
  test_steps(a, q);
  test_large_start(q);
  test_bytes();
  for (int i = 0; i < 3 && q == N; i++) test_digits(a, &c->shapes[i]);
  test_check_and_end(a, q);
}

static void test(int steps) {
  char line[200];
  int numbers = 0;
  FILE *slow = fopen("testdata/slow.txt", "r");
  if (!slow) FAIL("no testdata/slow.txt");
  while (fscanf(slow, " %199[^\n]", line) == 1) {
    number a;
    if (line[0] == '#') continue;
    hex(a.w, line), numbers++;
    if (less(a, *slot(P))) test_number(a, P);
    if (less(a, *slot(N))) test_number(a, N);
  }
  fclose(slow);
  if (numbers != 62) FAIL("%d numbers in testdata/slow.txt", numbers);
  test_equal_words();
  if (by_threes() && threes(c->passes) < (c->bits == 384 ? 1014 : 1377)) FAIL("INVERT is short (chapter 7)");
  if (by_threes() && threes(c->passes) > (arm() ? 61 * 30 : 27 * 51)) FAIL("d outgrows its bound in gen/");
  if (c->passes > 27) FAIL("d outgrows its bound in gen/words_x86.go");
  test_runs(P);
  test_runs(N);
  for (int i = 26; i < c->bits; i++) { /* equal limbs are not zero either, and zero stays zero */
    if (i % 30 && i % 52) continue;
    test_arithmetic(sum(single_bit(i), unity), N);
    test_arithmetic(nought, N);
  }
  for (int i = 0; i < steps / 20; i++) {
    test_check_and_end(nought, i % 2 ? P : N); /* 0 or the modulus */
    test_number(edgy(*slot(P)), P);
    test_number(edgy(*slot(N)), N);
    test_modulus();
  }
}
