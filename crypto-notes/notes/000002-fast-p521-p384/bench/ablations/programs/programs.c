/* programs test: every form against the code as it stands, and its control, which has to fail.
 * programs time: the forms by turns (../turns.h), in each backend that the processor runs. */
#include "../turns.h"
#include "formulas.c"
#include "comb.c"
#include "layouts.c"

enum form { CODE, JACOBIAN_SUMS, XYZZ_SUMS, NINE_SUMS, IN_LEVEL, THEN_TREE, THREE_POINTS, PLANE, JACOBIAN, TANGENT, SEVEN, FORMS };
static enum form form;    /* the form that is being written */
static const int *layout; /* of its secret comb, if not that of the code */
static int broken;        /* the control: one difference of the form becomes a sum */
#define last_sub(f, d, a, b) fastp_linear(f, broken ? ADD : SUB, d, a, b)
static int lanes(frame f) { return field_of(f.p->c)->unit == 1; }
static const int *other_layout(const curve *c) { return layout ? layout : fastp_layout(c); }
#include "sums.h"
#include "bases.h"
#define fastp_sum other_sum
#define fastp_plane_enter other_enter
#define fastp_new_comb other_comb
#define fastp_layout other_layout
#include "curve.c"

/* Columns, tables, join and shift, by curve. */
static const int top[2][4] = {{4, 16, FROM_TOP, 3}, {10, 8, FROM_TOP, 0}}, four[2][4] = {{14, 4, TWO_SUMS, 0}, {19, 4, TWO_SUMS, 0}},
    started[2][4] = {{14, 4, FROM_START, 0}, {19, 4, FROM_START, 0}}, five[2][4] = {{11, 5, TWO_SUMS, 0}, {15, 5, TWO_SUMS, 0}},
    five_started[2][4] = {{11, 5, FROM_START, 0}, {15, 5, FROM_START, 0}},
    eight[2][4] = {{8, 8, TWO_SUMS, 0}, {11, 8, TWO_SUMS, 0}};

/* The first form of a comparison is its base. last, if given, is the last instruction that the programs may use. A row
 * is left out in backends that lack the instruction it needs. */
enum { ALL, SCALAR };
static const struct {
  const char *comparison, *name;
  enum form form;
  const int (*layout)[4];
  int where, last, needs;
} rows_timed[] = {
    {"sums", "trees", CODE, 0, ALL, 0, 0},
    {"sums", "trees without CHORD", CODE, 0, ALL, STEP, CHORD},
    {"sums", "mixed Jacobian", JACOBIAN_SUMS, 0, ALL, 0, 0},
    {"sums", "XYZZ", XYZZ_SUMS, 0, ALL, 0, 0},
    {"sums", "nine", NINE_SUMS, 0, ALL, 0, 0},
    {"columns", "two sums", CODE, four, SCALAR, 0, 0},
    {"columns", "doubling in level", IN_LEVEL, four, SCALAR, 0, 0},
    {"columns", "doubling and tree", THEN_TREE, four, SCALAR, 0, 0},
    {"columns", "tree and parabola", CODE, started, SCALAR, TWICE, 0},
    {"columns", "tree and parabola in STEP", CODE, started, SCALAR, 0, STEP},
    {"columns", "nine", NINE_SUMS, four, SCALAR, 0, 0},
    {"columns", "XYZZ", XYZZ_SUMS, four, SCALAR, 0, 0},
    {"columns", "mixed Jacobian", JACOBIAN_SUMS, four, SCALAR, 0, 0},
    {"columns", "three points on five tables", THREE_POINTS, five, SCALAR, 0, 0},
    {"columns", "tree and parabola on five tables", CODE, five_started, SCALAR, TWICE, 0},
    {"columns", "two sums on eight tables", CODE, eight, SCALAR, 0, 0},
    {"bases", "plane in bytecode", PLANE, 0, ALL, 0, 0},
    {"bases", "code", CODE, 0, ALL, 0, 0},
    {"bases", "Jacobian in bytecode", JACOBIAN, 0, ALL, 0, 0},
    {"bases", "tangent in bytecode", TANGENT, 0, ALL, 0, 0},
    {"bases", "tangent 4M+3S in bytecode", SEVEN, 0, SCALAR, 0, 0},
};
enum { ROWS = sizeof rows_timed / sizeof *rows_timed };
static struct { fastp_curve c; uint64_t more[8192]; } __attribute__((aligned(64))) curves[ROWS]; /* for longer programs */
static fastp_curve code __attribute__((aligned(64)));
static fastp_work work __attribute__((aligned(64)));
static uint8_t point[132], seed[32], out[132], keys[256][66];

static void draw(uint8_t *k, int bits) {
  for (int i = 0; i < 66; i++) k[i] = (uint8_t)random();
  if (bits == 521) k[0] &= 1;
}

/* made writes the curve of row i, and returns 0 if the row is left out in this backend. The portable code joins its
 * columns by two sums, so there the comparison of sums takes the layout FASTP_COMB_TOP. */
static int made(int i, int bits, unsigned cpu) {
  const field *real = field_of((const curve *)&code);
  int number = ((const curve *)&code)->field, last = rows_timed[i].last;
  if (rows_timed[i].where == SCALAR && real->unit == 1) return 0;
  if (rows_timed[i].needs > real->last) return 0;
  field less = *real;
  if (last) less.last = last;
  form = rows_timed[i].form;
  layout = rows_timed[i].layout ? rows_timed[i].layout[bits == 521] : number < KIND_MULX ? top[bits == 521] : 0;
  fastp_fields[number] = &less;
  fastp_init(&curves[i].c, &work, bits, cpu);
  fastp_fields[number] = real;
  form = CODE, layout = 0;
  return 1;
}

static void init(int bits, unsigned cpu) {
  fastp_init(&code, &work, bits, cpu);
  for (int i = 0; i < 256; i++) draw(keys[i], bits);
  memcpy(seed, keys[1] + 8, 32);
  if (fastp_public_key(&code, &work, point, keys[0])) abort();
}

/* The reader of programs in the tests of the code checks the bounds of the interpreter. Its bound on the length of
 * loops concerns programs that run while they are written. */
static const curve *c;
static int out_of_bounds;
static void fail(const char *what) {
  if (!strstr(what, "a loop is too long")) puts(what), out_of_bounds++;
}
#define FAIL(...) fail(#__VA_ARGS__)
#define at(element) (FIELD_AT + (element) * field_of(c)->unit)
#include "../tests/follow.h"

static int within(int i) {
  c = (const curve *)&curves[i].c;
  field followed = *(real = field_of(c));
  followed.run = follow, followed.pick = followed_pick, followed.table = followed_table;
  fastp_fields[c->field] = &followed;
  out_of_bounds = 0;
  CALL(1, fastp_public_key(&curves[i].c, &work, out, keys[2]));
  CALL(1, fastp_ecdh(&curves[i].c, &work, out, keys[2], point, seed));
  fastp_fields[c->field] = real;
  return !out_of_bounds;
}

/* wrong counts the scalars, of n random ones and 16 at the ends of the range, on which row i differs from the code. */
static int wrong(int row, int n) {
  const curve *k = (const curve *)&code;
  int count = 0;
  for (int i = 0; i < n + 16; i++) {
    uint8_t d[66], a[132], b[132];
    uint64_t small[9] = {(uint64_t)i % 8 + 1}, t[9];
    draw(d, k->bits);
    fastp_sub(t, k->constants + SLOT * N, small);
    if (i < 16) fastp_store(d, i < 8 ? small : t, k->size, -1);
    int bad = fastp_public_key(&code, &work, a, d) | fastp_public_key(&curves[row].c, &work, b, d);
    bad |= memcmp(a, b, 2 * (size_t)k->size);
    bad |= fastp_ecdh(&code, &work, a, d, point, seed) | fastp_ecdh(&curves[row].c, &work, b, d, point, seed);
    bad |= memcmp(a, b, (size_t)k->size);
    count += bad != 0;
    if (i % 8 == 0 && !fastp_public_key(&code, &work, a, d)) memcpy(point, a, 132);
  }
  return count;
}

/* meets says whether row i handles the scalar for which, on four tables, the teeth from the one given on meet an equal
 * point in the last column (exceptions.py) as it should: a form with a doubling fails, the others give the point. */
static int meets(int i, int from) {
  const curve *k = (const curve *)&code;
  int columns = four[k->bits == 521][0], f = rows_timed[i].layout == four ? (int)rows_timed[i].form : CODE;
  uint64_t half[9] = {0}, offset[9] = {0}, t[9];
  uint8_t d[66], a[132], b[132];
  offset[28 * columns / 64] = (uint64_t)1 << 28 * columns % 64;
  fastp_sub(offset, offset, k->constants + SLOT * N);
  shift_right(offset, 1);
  for (int place = from * columns; place < 28 * columns; place += columns) {
    uint64_t power[9] = {0};
    power[place / 64] = (uint64_t)1 << place % 64;
    fastp_add(t, half, offset);
    (t[place / 64] >> place % 64 & 1 ? fastp_sub : fastp_add)(half, half, power);
  }
  fastp_add(half, half, half);
  fastp_store(d, half, k->size, -1);
  int fails = from ? f >= JACOBIAN_SUMS && f <= NINE_SUMS : f == IN_LEVEL || f == THEN_TREE;
  if (fastp_public_key(&code, &work, a, d) || fastp_public_key(&curves[i].c, &work, b, d) != fails) return 0;
  return fails || !memcmp(a, b, 2 * (size_t)k->size);
}

static int test(int bits, unsigned cpu) {
  int failed = 0;
  init(bits, cpu);
  for (int i = 0; i < ROWS; i++) {
    broken = 1;
    if (!made(i, bits, cpu)) continue;
    int control = rows_timed[i].form ? wrong(i, 0) : 16;
    broken = 0;
    made(i, bits, cpu);
    int count = wrong(i, 2000), good = within(i);
    count += !meets(i, 0) + !meets(i, 21);
    printf("P-%d %s, %s, %s: %d of 2018 wrong, %s, %s\n", bits, field_of(c)->name, rows_timed[i].comparison,
        rows_timed[i].name, count, !rows_timed[i].form ? "the code's own form" : control == 16 ? "control fails" : "CONTROL PASSES", good ? "within bounds" : "OUT OF BOUNDS");
    failed |= count || control < 16 || !good;
  }
  broken = 0;
  return failed;
}

static uint8_t next_key;
static void keygen(void *curve) { if (fastp_public_key(curve, &work, out, keys[next_key++])) abort(); }
static void ecdh(void *curve) { if (fastp_ecdh(curve, &work, out, keys[next_key++], point, seed)) abort(); }
static void flush(void *storage) {
  const curve *k = storage;
  const shape *s = &k->shapes[SECRET];
  flush_bytes(k, offsetof(curve, store) + 8 * (size_t)k->base[PUBLIC]);
  flush_bytes(k->store + k->base[SECRET], 8 * (size_t)s->at[s->count + 1]);
  flush_bytes(&work, sizeof work);
}

/* Loops of bytecode: doublings of a form, inversions modulo p, and products in runs of 64. */
enum { DOUBLING, INVERSION, PRODUCT, LOOP = 200, LENGTH = 64 };
typedef struct { const curve *c; int op; uint64_t program[80]; } loop;
static void looped(void *arg) {
  loop *l = arg;
  memory *m = (l->op == DOUBLING ? memory_of : memory_for_tables)(l->c, &work);
  execute(l->c, l->program, m, 0, 0, 0, 0);
}

static loop *new_loop(int row, int op) {
  loop *l = calloc(1, sizeof *l);
  l->c = (const curve *)&curves[row].c, l->op = op;
  program p = {l->c, l->program, 0, 0, 0};
  frame f = begin(&p);
  vec a = {40, LENGTH}, b = {40 + LENGTH, LENGTH};
  fastp_set(f, elem(result, 0), HALF);
  mov(f, ((vec){16, 24 + 2 * LENGTH}), elem(result, 0));
  word_op(&p, WADD, 0, T0, HALF, ZERO);
  form = rows_timed[row].form;
  if (op == DOUBLING) {
    doublings(f, LOOP);
  } else {
    fastp_emit(&p, REPEAT, LOOP, 0, 0, 0);
    if (op == PRODUCT) mul(f, a, a, b);
    else fastp_invert(&p, T0, T0, P, 0);
    fastp_emit(&p, NEXT, 0, 0, 0, 0);
  }
  form = CODE;
  fastp_emit(&p, END, 0, 0, 0, 0);
  return l;
}

/* multiplications counts those of field elements in key generation. */
static int multiplications(const curve *k) {
  int count = 0, turns = 1;
  for (const uint64_t *op = k->store + k->start[PUBLIC_KEY]; (*op & 255) != END; op++) {
    int code = *op & 255, n = *op >> 8 & 255;
    if (code == REPEAT || code == NEXT) turns = code == REPEAT ? n : 1;
    count += turns * n * (code >= MUL && code <= SQR ? 1 : code == STEP ? 17 : code == CHORD || code == CHORDBY ? 4 : 0);
    op += code == SCAN || code == CHORD || code == CHORDBY;
  }
  return count;
}

static int timed(int bits, unsigned cpu) {
  turn_t *base = 0, *step = 0, *t;
  init(bits, cpu);
  const char *name = field_of((const curve *)&code)->name;
  for (int i = 0; i < ROWS; i++) {
    int bases = !strcmp(rows_timed[i].comparison, "bases");
    if (i && strcmp(rows_timed[i].comparison, rows_timed[i - 1].comparison)) base = 0;
    if (!made(i, bits, cpu)) continue;
    const shape *s = &((const curve *)&curves[i].c)->shapes[SECRET];
    t = turn(rows_timed[i].comparison, bits, name, bases ? "ecdh" : "keygen", rows_timed[i].name, base, bases ? ecdh : keygen, &curves[i].c);
    base = base ? base : t;
    snprintf(t->how, sizeof t->how, "whole call; cpu %u", cpu);
    if (!bases) {
      t->flush = flush;
      snprintf(t->how, sizeof t->how, "whole call; %d columns; %d tables; %d bytes; %d multiplications; cpu %u", s->columns,
          s->count, 8 * s->at[s->count], multiplications((const curve *)&curves[i].c), cpu);
      continue;
    }
    t->calls = 4;
    t = turn("doubling", bits, name, "doubling", rows_timed[i].name, step, looped, new_loop(i, DOUBLING));
    step = step ? step : t;
    t->calls = 1, t->units = LOOP;
    snprintf(t->how, sizeof t->how, "loop of 200; cpu %u", cpu);
  }
  for (int op = INVERSION; op <= PRODUCT; op++) {
    t = turn("instruction", bits, name, op == PRODUCT ? "product" : "inversion", "code", 0, looped, new_loop(0, op));
    t->calls = 1, t->units = LOOP * (op == PRODUCT ? LENGTH : 1);
    snprintf(t->how, sizeof t->how, "%s; loop of 200; cpu %u", op == PRODUCT ? "one element of MUL on 64" : "INVERT modulo p", cpu);
  }
  turns();
  return 0;
}

int main(int argc, char **argv) {
  if (argc < 2) return 1;
  unsigned all = (fastp_cpu() | (argc > 2 ? (unsigned)atoi(argv[2]) : 0)) & ~(unsigned)FASTP_TUNED; /* no routines */
  const unsigned needs[] = {FASTP_IFMA, FASTP_AVX2, FASTP_MULX, 0}, keeps[] = {-1u, FASTP_MULX | FASTP_AVX2, FASTP_MULX, FASTP_DIT | FASTP_SB};
  int failed = 0;
  srandom((unsigned)now());
  for (int bits = 384; bits <= 521; bits += 137)
    for (int i = 0; i < 4; i++)
      if ((all & needs[i]) == needs[i]) failed |= (strcmp(argv[1], "test") ? timed : test)(bits, all & keeps[i]);
  return failed;
}
