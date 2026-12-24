/* The instructions on elements, against plain arithmetic, with limbs at the edges of their ranges. */
#include "oracle.h"

/* A limb of an element: where it lies, what it weighs, and the ranges that the files of the fields state. */
typedef struct {
  int word, half; /* words behind the element's first; half is 0 for a whole word, 1 for the low half, 2 for the high */
  int place;
  int64_t least, most;
  int64_t least_carried, most_carried; /* as a product or a sum leaves it */
} limb;

static struct {
  int count;
  int canonical; /* elements are residues in plain words */
  int grows;     /* ADD does not carry, and the range grows with the weight */
  int lanes;
  int lazy;      /* STEP keeps X as a sum of two products, not carried */
  limb at[20];
} limbs;

static void describe(int k, int word, int half, int place, int64_t least, int64_t most) {
  limbs.at[k] = (limb){word, half, place, least, most, least, most};
  limbs.count = k + 1;
}

static void describe_field(void) {
  static const int neon_word[9] = {0, 1, 6, 2, 3, 7, 4, 5, 8};
  const int64_t one_ = 1;
  const char *name = field_of(c)->name;
  memset(&limbs, 0, sizeof limbs);
  limbs.lanes = field_of(c)->unit == 1;
  if (!strncmp(name, "ifma", 4) && c->bits == 384) {
    for (int k = 0; k < 8; k++) {
      describe(k, k * CAPACITY, 0, 48 * k, 0, (3 * one_ << 48) - 1);
      limbs.at[k].most_carried = 9 * one_ << 45;
    }
    limbs.lazy = 1;
  } else if (!strncmp(name, "ifma", 4)) {
    for (int k = 0; k < 11; k++) {
      int width = k < 4 ? 48 : 47;
      describe(k, k * CAPACITY, 0, (521 * (8 * k % 11) + 10) / 11, 0, (2 * one_ << width) - 2);
      limbs.at[k].most_carried = (one_ << width) + (1 << 13);
    }
  } else if (!strcmp(name, "avx2") && c->bits == 384) {
    for (int k = 0; k < 16; k++) {
      describe(k, k % 8 * CAPACITY, 1 + k / 8, 24 * k, -(1 << 24) - (1 << 18), (1 << 24) + (1 << 18));
      limbs.at[k].least_carried = -(1 << 10);
    }
  } else if (!strcmp(name, "avx2")) {
    for (int k = 0; k < 18; k++) describe(k, k % 9 * CAPACITY, 1 + k / 9, 29 * k, -(1 << 28) - (1 << 8), (1 << 28) + (1 << 8));
  } else if (!strcmp(name, "sve") && c->bits == 521) {
    for (int k = 0; k < 9; k++) describe(k, k, 0, 58 * k, -(one_ << 57) - 128, (one_ << 57) + 128);
  } else if (!strcmp(name, "sve") || (!strcmp(name, "neon") && c->bits == 384)) {
    for (int k = 0; k < 8; k++) {
      describe(k, k, 0, 48 * k, -(5 * one_ << 46), 5 * one_ << 46);
      limbs.at[k].least_carried = -(one_ << 44), limbs.at[k].most_carried = 17 * one_ << 44;
    }
  } else if (c->bits == 384) {
    limbs.canonical = 1;
    for (int k = 0; k < 6; k++) describe(k, k, 0, 64 * k, INT64_MIN, INT64_MAX);
  } else if (!strcmp(name, "neon")) {
    for (int k = 0; k < 18; k++) {
      int64_t most = (k == 17 ? 1 << 27 : 1 << 28) + (1 << 6);
      describe(k, neon_word[k % 9], 1 + k / 9, 29 * k, -most, most);
    }
  } else if (!strcmp(name, "mulx")) {
    for (int k = 0; k < 9; k++) describe(k, k % 3 * 4 + k / 3, 0, 58 * k, 0, (one_ << 58) + (1 << 7));
  } else {
    limbs.grows = 1;
    for (int k = 0; k < 9; k++) describe(k, k, 0, 58 * k, 0, ((one_ << 58) + (1 << 14)) / (k == 8 ? 2 : 1));
  }
}

static int64_t read_limb(int element, const limb *l) {
  uint64_t word = m.w[at(element) + l->word];
  if (l->half == 0) return (int64_t)word;
  return (int32_t)(l->half == 1 ? word : word >> 32);
}

static void write_limb(int element, const limb *l, int64_t x) {
  uint64_t *word = &m.w[at(element) + l->word], low = 0xffffffff;
  if (l->half == 0) *word = (uint64_t)x;
  if (l->half == 1) *word = (*word & ~low) | ((uint64_t)x & low);
  if (l->half == 2) *word = (*word & low) | (uint64_t)x << 32;
}

static int64_t top_bit(int64_t x) {
  while (x & (x - 1)) x &= x - 1;
  return x;
}

/* fill writes a new element of the weight, as a product or a sum leaves it if carried, and returns its value. */
static number fill(int element, int weight, int carried) {
  number p = *slot(P), value = nought;
  if (limbs.canonical || below(3) == 0) {
    *slot(T0) = value = edgy(p);
    RUN(op(SET, 1, at(element), SLOT * T0, 0));
    return value;
  }
  int side = below(5); /* all limbs low, all high, each low or high, anywhere, or round, so that products have no low bits */
  for (const limb *l = limbs.at; l < limbs.at + limbs.count; l++) {
    int64_t least = carried ? l->least_carried : l->least;
    int64_t most = (carried ? l->most_carried : l->most) * (limbs.grows ? weight : 1);
    int64_t x = least + (int64_t)(random_word() % (uint64_t)(most - least));
    if (side < 3) x = (side == 2 ? below(2) : side) ? most - below(2) : least + below(2);
    if (side == 4) x -= x % (top_bit(most) / 2);
    write_limb(element, l, x);
    number term = nought;
    term.w[l->place / 64] = (uint64_t)llabs(x) << l->place % 64;
    term.w[l->place / 64 + 1] = (uint64_t)llabs(x) >> 1 >> (63 - l->place % 64);
    value = x < 0 ? difference(value, term) : sum(value, term);
  }
  while (bit(value, 575)) value = sum(value, p);
  while (!less(value, p)) value = difference(value, p);
  return value;
}

static number value_of(int element) {
  RUN(op(GET, 1, SLOT * T3, at(element), below(64))); /* b means nothing */
  return *slot(T3);
}

static char written[MEMORY];

/* in_range fails if a limb of a result is out of its range, and marks the element as written. */
static void in_range(int element, int weight, int carried, const char *what) {
  for (const limb *l = limbs.at; l < limbs.at + limbs.count; l++) {
    int64_t x = read_limb(element, l);
    int64_t least = carried ? l->least_carried : l->least;
    int64_t most = (carried ? l->most_carried : l->most) * (limbs.grows ? weight : 1);
    if (x < least || x > most) FAIL("%s: a limb is out of range", what);
    written[at(element) + l->word] = 1;
  }
  if (!limbs.lanes) memset(written + at(element), 1, (size_t)field_of(c)->unit);
}

static void snapshot(void) {
  before = m;
  memset(written, 0, sizeof written);
}

/* MUL to FILL on runs in three places. An operand may be the result, or the other operand. */
static void test_arithmetic(enum code code) {
  enum { ROOM = 33 };
  static const char *const names[] = {"MUL", "MULBY", "SQR", "ADD", "SUB", "MOV", "FILL"};
  const char *name = names[code - MUL];
  number p = *slot(P), x[ROOM], y[ROOM];
  int n = 1 + below(ROOM), first = below(3), alias = below(6);
  int d = ROOM * first + below(ROOM + 1 - n);
  int a = ROOM * ((first + 1) % 3) + below(ROOM + 1 - n);
  int b = ROOM * ((first + 2) % 3) + below(ROOM + 1 - n);
  if (alias == 0 && code < MOV) a = d;
  if (alias == 1 && (code != MULBY || n == 1)) b = d;
  if (alias == 2) b = a;
  if (alias == 3 && code < MOV && (code != MULBY || n == 1)) a = b = d;
  int weight = 1 + below(code == ADD ? MAX_WEIGHT / 2 : MAX_WEIGHT);
  int other = code == ADD && a != b ? MAX_WEIGHT - weight : weight;
  for (int i = 0; i < n; i++) {
    x[i] = fill(a + i, weight, 0);
    y[i] = a == b ? x[i] : fill(b + i, other, 0);
  }
  snapshot();
  if (code == FILL) { /* the first turn of a loop reads further up, the last one at a */
    int turns = 1 + below(3), whole = below(2);
    if (turns == 1) RUN(op(FILL, n, at(d), at(a), field_of(c)->unit)); /* so does a program without a loop */
    else RUN(op(REPEAT, turns, 0, 0, 0), op(FILL, n, at(d), at(whole ? a : a + 1 - turns), field_of(c)->unit),
        op(whole ? NEXT : END, 0, 0, 0, 0));
  } else {
    RUN(op(code, n, at(d), at(a), at(b)));
  }
  for (int i = 0; i < n; i++) {
    number want = x[0];
    int grown = 1;
    switch (code) {
    case MUL: want = times(x[i], y[i], p); break;
    case MULBY: want = times(x[i], y[0], p); break;
    case SQR: want = times(x[i], x[i], p); break;
    case ADD: want = plus(x[i], y[i], p), grown = weight + other; break;
    case SUB: want = minus(x[i], y[i], p); break;
    case MOV: want = x[i], grown = weight; break;
    default: grown = weight;
    }
    in_range(d + i, grown, code <= SUB, name);
    if (!equal(value_of(d + i), want))
      FAIL("%s on %d elements at %d, %d, %d: element %d is wrong", name, n, d, a, b, i);
  }
  unchanged(T3, written, name);
}

/* PLUS and MINUS, as first factors of products in every place. */
static void test_open(void) {
  number p = *slot(P), x[4], y[4], z[4];
  enum code code = PLUS + below(2);
  int n = 1 + below(4), negated = code == PLUS && below(2);
  for (int i = 0; i < n; i++) x[i] = fill(i, 1, 0), y[i] = fill(4 + i, 1, 0), z[i] = fill(8 + i, 1, 0);
  *slot(T0) = nought;
  RUN(op(SET, 1, at(12), SLOT * T0, 0), op(FILL, n, at(16), at(12), 0));
  snapshot();
  RUN(op(code, n, at(0), at(0), at(4)), op(MINUS, n, at(negated ? 0 : 4), at(16), at(negated ? 0 : 4)),
      op(MUL, n, at(8), at(0), at(8)));
  for (int i = 0; i < n; i++) {
    number want = times(code == PLUS ? plus(x[i], y[i], p) : minus(x[i], y[i], p), z[i], p);
    in_range(8 + i, 1, 1, "a product of an open sum");
    if (!equal(value_of(8 + i), negated ? minus(nought, want, p) : want)) FAIL("PLUS or MINUS");
  }
}

static void test_less(void) {
  number x = fill(0, 1, 1), y = fill(1, 1, 1);
  RUN(op(LESS, 1, at(2), at(0), at(1)));
  in_range(2, 1, 0, "LESS");
  if (!equal(value_of(2), minus(x, y, *slot(P)))) FAIL("LESS");
}

/* A table of the points (i, 64 + i), written in two parts and read by SCAN if secret, and by pick if not. */
static void test_table(int secret) {
  enum { OFFSET_ = 8, DIGIT = 5 };
  static uint64_t table[OFFSET_ + 22 * 64];
  const char *name = secret ? "SCAN" : "pick";
  number x[64], y[64];
  int size = 1 << below(7), half = size / 2, stored = size < field_of(c)->least ? field_of(c)->least : size;
  int n = 1 + below(32), to_x = 128 + below(2), to_y = 162 + below(2);
  for (int i = 0; i < size; i++) x[i] = fill(i, 1, 1), y[i] = fill(64 + i, 1, 1);
  *slot(T0) = nought; /* words that cancel are not zero */
  slot(T0)->w[below(3)] = slot(T0)->w[below(6)] = random_word() >> 1;
  y[0] = *slot(T0);
  RUN(op(SET, 1, at(64), SLOT * T0, 0));
  for (int i = DIGIT; i < DIGIT + n; i++) {
    m.w[DIGITS_AT + i / 4] &= ~((uint64_t)65535 << i % 4 * 16);
    m.w[DIGITS_AT + i / 4] |= (uint64_t)(below(2 * size) | marks_digits() << 15) << i % 4 * 16;
  }
  memset(table, 0, sizeof table);
  field_of(c)->table(m.w, (vec){0, half}, (vec){64, half}, table + OFFSET_, 0, stored, secret);
  field_of(c)->table(m.w, (vec){half, size - half}, (vec){64 + half, size - half}, table + OFFSET_, half, stored,
                     secret);
  snapshot();
  if (secret) RUN_WITH(table, 0, 0, op(SCAN, n, at(to_x), at(to_y), DIGIT), OFFSET_ | (uint64_t)stored << 32);
  else field_of(c)->pick(m.w, (vec){to_x, n}, (vec){to_y, n}, table + OFFSET_, stored, DIGIT);
  for (int i = 0; i < n; i++) {
    uint64_t entry = digit(m.w, DIGIT + i) >> 1, negative = digit(m.w, DIGIT + i) & 1;
    in_range(to_x + i, 1, 0, name);
    in_range(to_y + i, 1, 0, name);
    number want = negative ? minus(nought, y[entry], *slot(P)) : y[entry];
    if (!equal(value_of(to_x + i), x[entry]) || !equal(value_of(to_y + i), want))
      FAIL("%s: point %d is wrong", name, i);
  }
  unchanged(T3, written, name);
}

#define M(a, b) times(a, b, *slot(P))
#define A(a, b) plus(a, b, *slot(P))
#define S(a, b) minus(a, b, *slot(P))

/* result checks the range of a product that TWICE or STEP leaves, and returns it. */
static number result_of(int element) {
  in_range(element, 1, 1, "TWICE or STEP");
  return value_of(element);
}

/* fill_sum is fill for limbs that are sums of so many products, less so many. */
static number fill_sum(int element, int added, int taken) {
  limb usual[20];
  memcpy(usual, limbs.at, sizeof usual);
  for (int k = 0; k < limbs.count; k++) {
    limbs.at[k].least = added * usual[k].least_carried - taken * usual[k].most_carried;
    limbs.at[k].most = added * usual[k].most_carried - taken * usual[k].least_carried;
  }
  number value = fill(element, 1, 0);
  memcpy(limbs.at, usual, sizeof usual);
  return value;
}

/* The product of avx2 on the factors that TWICE and STEP give it. gen/rounds_test.go compares the list with the rounds. */
static void test_wide_factors(void) {
  static const int sums[][4] = {
      {1, 0, 1, 1}, {1, 0, 1, 2}, {1, 0, 2, 0}, {1, 0, 4, 0}, {1, 1, 1, 0}, {1, 1, 1, 1}, {1, 2, 1, 0}, {1, 2, 1, 2},
      {1, 2, 2, 2}, {2, 0, 4, 0}, {2, 1, 1, 2}, {2, 1, 2, 1}, {2, 2, 3, 0}, {5, 0, 2, 0}};
  const int *r = sums[below(sizeof sums / sizeof *sums)];
  number x = fill_sum(0, r[0], r[1]), y = fill_sum(4, r[2], r[3]);
  RUN(op(MUL, 1, at(8), at(0), at(4)));
  if (!equal(result_of(8), M(x, y))) FAIL("MUL on wide factors");
}

static number put(int element, number value) {
  *slot(T0) = value;
  RUN(op(SET, 1, at(element), SLOT * T0, 0));
  return value;
}

/* power uses the machine, for speed. It only finds inputs. */
static number power(number a, number exponent) {
  enum { BASE = 70, POWER };
  put(BASE, a), put(POWER, unity);
  for (int i = c->bits - 1; i >= 0;) {
    uint64_t ops[14];
    int count = 0;
    for (; count < 13 && i >= 0; i--) {
      ops[count++] = op(SQR, 1, at(POWER), at(POWER), at(POWER));
      if (bit(exponent, i)) ops[count++] = op(MUL, 1, at(POWER), at(POWER), at(BASE));
    }
    run_ops(count, ops, 0, 0, 0);
  }
  return value_of(POWER);
}

static number over(number a, number b) { return M(a, power(b, difference(*slot(P), sum(unity, unity)))); }

/* steep returns a residue with small limbs. As the result of a product, each limb lies at one end of its range: low if it
 * exceeds the carry that it takes in, and else high. */
static number steep(void) {
  number value = nought;
  int shift = below(5);
  for (const limb *l = limbs.at; l < limbs.at + limbs.count; l++) {
    uint64_t x = random_word() % (uint64_t)(l->most_carried - top_bit(l->most_carried) + 1) >> shift;
    value.w[l->place / 64] |= x << l->place % 64;
    value.w[l->place / 64 + 1] |= x >> 1 >> (63 - l->place % 64);
  }
  return value;
}

/* spaced returns a sum of zeros and 3·2^k, one just below the top of each word of 48 or 58 bits, with both signs if
 * signs is 2. Products of such words have no low bits, so that a negative column shows in the high ones. */
static number spaced(int signs) {
  number value = nought;
  for (int width = c->bits == 384 ? 48 : 58, k = width - 2; k < c->bits - 1; k += width) {
    number digit = sum(single_bit(k), single_bit(k - 1));
    if (below(4)) value = below(signs) == 0 ? A(value, digit) : S(value, digit);
  }
  return value;
}

/* dented has such words without signs, and one of them may lack 1. */
static number dented(void) {
  number value = spaced(1);
  return below(2) ? value : S(value, single_bit((c->bits == 384 ? 48 : 58) * below(8)));
}

/* halves returns words of 48 or 58 bits that are zero or lie just below half their size. */
static number halves(void) {
  number value = nought;
  for (int width = c->bits == 384 ? 48 : 58, k = width - 1; k < c->bits - 1; k += width)
    if (below(4)) value = A(value, S(single_bit(k), single_bit(k + 1 - width + below(32))));
  return value;
}

/* sparse returns up to three units of such words, with signs. Columns of their products are zero or lie beside zeros. */
static number sparse(void) {
  number value = nought;
  for (int i = below(3); i >= 0; i--) {
    number unit = single_bit((c->bits == 384 ? 48 : 58) * below(8));
    value = below(4) ? A(value, unit) : S(value, unit);
  }
  return equal(value, nought) ? unity : value;
}

/* root_of returns a residue whose square is of the kind. */
static number root_of(number kind(void)) {
  number quarter = sum(*slot(P), unity); /* (p + 1)/4 */
  shift_right(quarter.w, 2);
  for (;;) {
    number square = kind(), root = power(square, quarter);
    if (equal(M(root, root), square)) return root;
  }
}

static void junk(int from, int to) {
  for (int i = from; i < to; i++)
    for (const limb *l = limbs.at; l < limbs.at + limbs.count; l++) write_limb(i, l, (int64_t)random_word());
}

/* The state (σ, η, t, H) in the slope plane (chapter 2). The first turn may be steered: e², w² and G are steep (1),
 * dented (4) or sparse (6), e, t, F and η are spaced (2), so are σ, t and H (5), or the new η has words just below half
 * their size (3). */
static void test_twice(int turns, int steered) {
  number sigma = fill(4, 1, 1), eta = fill(5, 1, 1), t = fill(6, 1, 1), h = fill(7, 1, 1);
  if (steered == 1 || steered == 4 || steered == 6) {
    number (*kind)(void) = steered == 1 ? steep : steered == 4 ? dented : sparse, e = root_of(kind), w = root_of(kind);
    sigma = put(4, over(kind(), e)), t = put(6, S(w, e)), h = put(7, A(w, sigma));
  } else if (steered == 5) {
    sigma = put(4, spaced(1)), t = put(6, spaced(1)), h = put(7, spaced(1));
  } else if (steered == 2) {
    number e = spaced(2), w = A(e, t = put(6, spaced(2)));
    sigma = put(4, below(2) ? spaced(2) : over(A(spaced(2), M(w, w)), e)), eta = put(5, spaced(2)), h = put(7, A(w, sigma));
  } else if (steered == 3) {
    number w = S(h, sigma);
    eta = put(5, over(halves(), S(M(sigma, S(w, t)), M(w, w))));
  }
  junk(0, 4), junk(8, 16);
  uint64_t twice = op(TWICE, turns, at(0), 0, 0);
  if (turns != 4) RUN(twice);
  else RUN(op(REPEAT, 2, 0, 0, 0), op(TWICE, 1, at(0), 0, 0), op(TWICE, 1, at(0), 0, 0), op(NEXT, 0, 0, 0, 0));
  for (int i = 0; i < 40 && !strcmp(field_of(c)->name, "words"); i++) /* halves would look like addresses (chapter 13) */
    if (m.w[SCRATCH_AT + i]) FAIL("TWICE leaves word %d of the scratch", i);
  while (turns--) {
    number w = S(h, sigma), e = S(w, t), g = M(sigma, e), f = S(g, M(w, w));
    sigma = M(M(e, e), g);
    eta = M(eta, f);
    h = M(M(t, t), f);
    t = M(f, f);
  }
  if (!equal(result_of(4), sigma) || !equal(result_of(5), eta)) FAIL("TWICE");
  if (!equal(result_of(6), t) || !equal(result_of(7), h)) FAIL("TWICE");
}

static number twice(number a) { return A(a, a); }

/* R ← 2R + T for the columns from the last down (step in formulas.c). If steered, r, 2N, 4h² and E of the first turn are
 * steep. */
static void test_step(int turns, int steered) {
  enum { XS = 75, NS = 95 };
  number x[19], n[19]; /* x[j + 1] and n[j] are column j */
  for (int i = 0; i <= turns; i++) x[i] = fill(XS - 1 + i, 1, 1), n[i] = fill(NS + i, 1, 0);
  number z = fill(15, 1, 1), e = fill(16, 1, 1), X = fill(17, 1, 1), w = fill(18, 1, 1), b = fill(19, 1, 1);
  if (steered && !equal(e, nought)) {
    number two = twice(unity), r = below(4) ? steep() : nought, N = over(steep(), two), h = over(root_of(steep), two);
    number H = over(S(M(r, r), steep()), M(twice(h), twice(h)));
    n[turns] = put(NS + turns, over(S(w, N), e));
    n[turns - 1] = put(NS + turns - 1, over(A(r, N), e));
    X = put(17, over(S(H, h), A(two, unity))), b = put(19, A(h, X));
    if (!below(4)) x[turns] = put(XS - 1 + turns, nought); /* zero products leave the signs of what is added to them */
  }
  if (limbs.lazy && below(2)) {
    X = A(X, fill(20, 1, 1));
    for (const limb *l = limbs.at; l < limbs.at + limbs.count; l++) write_limb(17, l, read_limb(17, l) + read_limb(20, l));
  }
  junk(0, 15), junk(20, 28);
  RUN(op(STEP, turns, at(0), at(XS), at(NS)));
  for (int j = turns - 1; j >= 0; j--) {
    number h = S(b, X), H = A(b, twice(X)), I = twice(M(h, h)), N = S(w, M(n[j + 1], e)), r = S(M(n[j], e), N);
    number E = S(M(r, r), twice(M(I, H))), d = twice(M(N, h)), k = A(M(r, E), M(d, I)), EE = M(E, E);
    w = M(twice(k), A(twice(M(A(k, M(d, I)), N)), EE));
    z = M(z, EE), e = M(e, M(EE, E));
    X = A(M(x[j + 1], z), M(twice(k), d)), b = M(x[j], z);
  }
  in_range(17, 1, !limbs.lazy, "STEP");
  if (!equal(result_of(15), z) || !equal(result_of(16), e) || !equal(value_of(17), X)) FAIL("STEP");
  if (!equal(result_of(18), w) || !equal(result_of(19), b)) FAIL("STEP");
}

/* The end of chords in formulas.c. */
static void test_chord(int by) {
  enum { X1 = 1, N1 = 26, X2 = 51, N2 = 76, SLOPE = 101, W = 126, C = 151 };
  int n = 4 + 4 * below(6);
  number x1[24], n1[24], x2[24], n2[24], s[24], w[24], k[24];
  for (int i = 0; i < n; i++) {
    x1[i] = fill(X1 + i, 1, 1), n1[i] = fill(N1 + i, 1, 0), x2[i] = fill(X2 + i, 1, 1), n2[i] = fill(N2 + i, 1, 0);
    s[i] = fill(SLOPE + i, 1, 1), w[i] = fill(W + i, 1, 1), k[i] = fill(C + i, 1, 1);
  }
  snapshot();
  RUN(op(by ? CHORDBY : CHORD, n, at(X1), at(SLOPE), at(W)),
      (uint64_t)at(N1) | (uint64_t)at(X2) << 16 | (uint64_t)at(N2) << 32 | (uint64_t)at(C) << 48);
  for (int i = 0; i < n; i++) {
    number t = M(w[by ? 0 : i], A(x1[i], x2[i])), X = S(M(s[i], s[i]), t);
    number N = S(M(s[i], S(twice(X), t)), M(k[by ? 0 : i], A(n1[i], n2[i])));
    in_range(X2 + i, 1, 1, "CHORD"), in_range(N2 + i, 1, 1, "CHORD");
    if (!equal(result_of(X1 + i), X) || !equal(result_of(N1 + i), N)) FAIL("CHORD");
  }
  unchanged(T3, written, "CHORD");
}

/* TWICE and STEP write their room alone, SET all of its element, and outside a loop no turn is to come for FILL. */
static void test_room(void) {
  enum { D = 8, XS = 64, NS = 84 };
  int unit = field_of(c)->unit;
  for (enum code code = TWICE; (int)code <= field_of(c)->last && code <= STEP; code++) {
    for (int i = D; i < NS + 20; i++) fill(i, 1, 1);
    snapshot();
    RUN(op(code, 2, at(D), at(XS), at(NS)), op(code, 16, at(D), at(XS), at(NS)));
    for (int i = D; i < D + (code == TWICE ? 16 : 28); i++)
      for (int k = 0; k < 12; k++) written[at(i) + (limbs.lanes ? k * CAPACITY : k % unit)] = 1;
    unchanged(T3, written, code == TWICE ? "TWICE" : "STEP");
  }
  for (int k = 0; k < 2 * unit; k++) m.w[at(D) + k] = random_word();
  RUN(op(SET, 1, at(D), SLOT * T0, 0), op(SET, 1, at(D + 1), SLOT * T0, 0));
  if (memcmp(m.w + at(D), m.w + at(D + 1), 8 * (size_t)unit)) FAIL("SET leaves a word");
  number want = fill(D, 1, 0);
  RUN(op(REPEAT, 3, 0, 0, 0)); /* leaves turns in the frame */
  RUN(op(FILL, 1, at(0), at(D), unit));
  if (!equal(value_of(0), want)) FAIL("FILL outside a loop");
}

enum { FEW = 14, LENGTH = 10 };

/* random_instruction works on the first FEW elements and on T0, and keeps track of the weights. In a loop they would
 * change from turn to turn, so there nothing adds or moves them. */
static uint64_t random_instruction(int *weight, int in_loop) {
  enum code code = below(2) ? MUL + below(3) : SET + below(FILL + 1 - SET);
  int n = code > GET ? 1 + below(below(2) ? 2 : 6) : 1, heavy = in_loop;
  int d = below(FEW + 1 - n), a = below(FEW + 1 - n), b = below(FEW + 1 - n);
  if (abs(a - d) < n) a = d;
  if (abs(b - d) < n) b = d;
  for (int i = 0; i < n; i++) heavy |= weight[a + i] + weight[b + i] > MAX_WEIGHT;
  if (heavy && (code == ADD || code == MOV || code == FILL)) code = SUB;
  if ((code == MOV || code == FILL) && a == d) code = SQR;
  if (code == MULBY && b == d) code = MUL;
  if (code == GET) return op(GET, 1, SLOT * T0, at(a), 0);
  for (int i = 0; i < n; i++) {
    int grown = 1;
    if (code == ADD) grown = weight[a + i] + weight[b + i];
    if (code == MOV) grown = weight[a + i];
    if (code == FILL) grown = weight[a];
    weight[d + i] = grown;
  }
  if (code == SET) return op(SET, 1, at(d), SLOT * T0, 0);
  return op(code, n, at(d), at(a), code == FILL ? 0 : at(b));
}

static void read_few(number *values) {
  values[FEW] = *slot(T0);
  for (int i = 0; i < FEW; i++) values[i] = value_of(i);
}

/* A machine may look ahead. So a program has to give what its instructions give one by one. */
static void test_sequence(int turns) {
  uint64_t program[LENGTH + 2] = {op(REPEAT, turns, 0, 0, 0)};
  number want[FEW + 1], got[FEW + 1];
  int weight[FEW];
  for (int i = 0; i < FEW; i++) weight[i] = 1, fill(i, 1, 0);
  for (int j = 1; j <= LENGTH; j++) program[j] = random_instruction(weight, turns > 1);
  program[LENGTH + 1] = op(NEXT, 0, 0, 0, 0);
  snapshot();
  for (int j = 0; j < turns * LENGTH; j++) RUN(program[1 + j % LENGTH]);
  read_few(want);
  m = before;
  run_ops(LENGTH + 2, program, 0, 0, 0);
  read_few(got);
  if (memcmp(want, got, sizeof want)) FAIL("a program differs from its instructions");
}

/* SET writes its element alone, at the end of the memory too. */
static void test_set(int element) {
  *slot(T0) = edgy(*slot(P));
  snapshot();
  RUN(op(SET, 1, at(element), SLOT * T0, 0));
  in_range(element, 1, 1, "SET");
  unchanged(T3, written, "SET");
}

#ifdef __aarch64__
/* Apple's M2 loads from stored words that look like addresses. Products of random elements, and of their negatives as
 * SCAN makes them, leave them only by chance in the result or in the frame of the machine, where real addresses do not change. */
static __attribute__((noinline)) void test_addresses(void) {
  enum { RUNS = 2000, WORDS = 80 };
  uint64_t firsts[8][WORDS];
  int found[WORDS + 9] = {0};
  for (int i = 0; i < RUNS; i++) {
    uint64_t *first = firsts[i & 7];
    for (int k = 0; k < 2; k++) {
      number x = nought;
      for (int j = 0; j < c->bits / 64; j++) x.w[j] = random_word() >> (j == 5);
      put(k, x);
    }
    RUN(op(MUL, 1, at(2), at(0), at(1)), op(SQR, 1, at(3), at(1), at(1)));
    for (const limb *l = limbs.at; i % 2 && !limbs.canonical && l < limbs.at + limbs.count; l++)
      write_limb(2, l, -read_limb(2, l));
    uint64_t one = op(i & 2 ? MUL : SQR, 1, at(4), at(2), at(i & 2 ? 3 : 2)), program[] = {one, i & 4 ? one : END, END};
    for (int k = 0; k < WORDS; k++) /* a half that the machine does not write makes a word an address */
      __asm__ volatile("str %0, [sp, %1]" : : "r"((uint64_t)1 << 32), "r"(-8L * (k + 1)));
    m.w[MODE] |= FASTP_PAIRS; /* two products then run as a pair on P-521 */
    field_of(c)->run(program, m.w, 0, 0, 0, 0);
    m.w[MODE] = c->constants[MODE];
    for (int k = 0; k < WORDS + field_of(c)->unit; k++) {
      uint64_t word;
      if (k < WORDS) __asm__ volatile("ldr %0, [sp, %1]" : "=r"(word) : "r"(-8L * (k + 1)));
      else word = m.w[at(4) + k - WORDS];
      if (k < WORDS && i < 16) first[k] = word; /* twice: the traps of check-coverage write there once */
      word = word << 8 >> 8;
      found[k] += word >> 32 && !(word >> 47) && (k >= WORDS || word != first[k] << 8 >> 8);
    }
  }
  for (int k = 0; k < WORDS + 9; k++) /* chance gives 1 in 512 */
    if (found[k] > RUNS / 50) FAIL("word %d looks like an address in %d runs", k, found[k]);
  /* Three products at a time, and STEP, write the scratch, and STEP its room. */
  enum { ROOM = FIELD_AT - SCRATCH_AT + 28 * 9 };
  int left[ROOM] = {0};
  memset(m.w + SCRATCH_AT, 0, 8 * ROOM);
  for (int i = 0; i < RUNS && (c->bits == 521 || limbs.canonical) && m.w[MODE] & FASTP_PAIRS; i++) {
    for (int k = 15; k < 40; k++) {
      number x = nought;
      for (int j = 0; j < c->bits / 64; j++) x.w[j] = random_word() >> (j == 5);
      put(k, x);
    }
    RUN(op(MUL, 6, at(15), at(28), at(34)), i % 2 ? op(STEP, 1 + i / 2 % 2, at(0), at(31), at(36)) : END);
    for (int k = 0; k < ROOM; k++) {
      uint64_t word = m.w[SCRATCH_AT + k] << 8 >> 8;
      left[k] += word >> 32 && !(word >> 47);
    }
  }
  for (int k = 0; k < ROOM; k++)
    if (left[k] > RUNS / 100) FAIL("word %d from the scratch on looks like an address in %d runs", k, left[k]);
}
#endif

static void test(int steps) {
  describe_field();
#ifdef __aarch64__
  if ((!strcmp(field_of(c)->name, "neon") && c->bits == 521) || !strcmp(field_of(c)->name, "words")) test_addresses();
#endif
  test_set(CAPACITY - 9); /* the last element that programs may use (program_test.c), while all words are random */
  for (int step = 0; step < steps; step++) {
    test_arithmetic(MUL + step % (FILL + 1 - MUL));
    test_sequence(1 + step % 2);
    if (step % 4 == 0) test_table(step / 4 % 2);
    if (step % 4 == 0 && field_of(c)->last >= TWICE) test_twice(1 + below(5), below(6));
    if (step % 4 == 2 && field_of(c)->last >= TWICE) test_twice(1, 6);
    if (step % 4 == 0 && field_of(c)->last >= STEP) test_step(below(4) ? 1 + below(5) : 15 + below(4), below(2));
    if (step % 4 == 1 && knows(field_of(c), CHORDBY)) test_chord(below(2));
    if (field_of(c)->last >= MINUS) test_open();
    if (field_of(c)->last >= LESS) test_less();
    if (!strcmp(field_of(c)->name, "avx2") && c->bits == 384) test_wide_factors();
    if (step % 200 == 0) test_room();
  }
}
