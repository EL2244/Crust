/* Other ways to multiply a point seen once, for fastp_init_with: tables of odd multiples, and a chain of doublings in
 * which the tangent is a coordinate (chapters 2 to 4). The formulas of the chains are in gen/chains.
 *
 * For 0 < k < n, S = 2k − n is a sum of ±2^i over all places i < tables·teeth·columns, with the bits of k + offset as
 * signs. A table holds the odd multiples of 2^(gap·m)·P below 2^teeth, and column j adds an entry of each, for the
 * places from gap·m + width·j on. One table gives plain windows. Two give paired windows: gap is teeth, and a column is
 * a digit of twice as many bits. Four split the scalar into four parts. Then R ← 2^width·R + T, from the top column down.
 *
 * No formula meets an exception. Take points as the integers that multiply P, whose order n is prime, and let t < n/16
 * bound the size of a column.
 * - In tables and columns, the sum or difference of two operands is a sum of ±2^i over some places: not zero, and at
 *   most t in size. So is the top column, at which R starts.
 * - When column j is added, R becomes (S − Σ 2^(width·i)·T[i])/2^(width·j), over i < j. For j ≥ 1 this R and R − 2T are
 *   odd and below n/16 + t/8 + 2t < n/2 in size. So the operands are neither opposite nor equal, and neither R nor its
 *   multiples by powers of two, which the doublings and NINE ask for, are multiples of n.
 * - The last column is added by step of formulas.c, to half the point. That fails for R = T and 2R + T = 0. But R − T is
 *   odd and below n/2 + 2t in size, and 2R + T = S.
 * - SPLIT ends with its own addition, which fails for S − 2T = ±n. There is one such pair ±S, and for it the sum is twice
 *   either operand. So both are computed, and one is selected.
 * tests/program_test.c checks the bound and the pair, and runs each chain where its own addition would fail last. */
#include "comb.h"
#include <string.h>
#define twice fastp_twice
#define keep fastp_keep

/* factors: of x and n in the columns that seam adds; turns: of twice in a window, and before leave; parts: the top
 * column is given in two; at: where enter, twice, seam and leave start in steps, and the end. */
typedef union {
  int16_t all[14];
  struct { int16_t tables, teeth, factors[2], turns[2], parts, selected, room, at[5]; } is;
} chain;
#include "chains.h"
enum { ENTER, DOUBLE, SEAM, LEAVE };
enum { GIVEN = 6, RESULTS = 12, ZERO_AT = 254 }; /* in the room, as in gen/chains.go */

static int at(frame f, vec v) { return FIELD_AT + v.at * field_of(f.p->c)->unit; }

int fastp_chains(void) { return sizeof chains / sizeof *chains; }

windowing fastp_windows(const curve *c) {
  const chain *h = &chains[(c->method & 255) - 1];
  int tables = h->is.tables, teeth = h->is.teeth, places = tables * teeth;
  windowing w = {tables, teeth, (c->bits + places - 1) / places, teeth, teeth, h->is.selected};
  if (tables == 2) w.width = 2 * teeth;
  if (tables == 4) w.gap = teeth * w.columns;
  return w;
}

/* The constants that ECDH finds in its slots: offset; for the selection, minus the square of the k at which the last
 * addition fails, as WMUL squares, and 2^540 − 1. */
void fastp_window_constants(const curve *c, uint64_t *k) {
  windowing w = fastp_windows(c);
  const uint64_t *n = c->constants + SLOT * N;
  int places = w.tables * w.teeth * w.columns;
  uint64_t all[9] = {0}, one[9] = {1}, bad[9];
  all[places / 64] = (uint64_t)1 << places % 64;
  fastp_sub(all, all, n);
  for (int i = 0; i < 9; i++) k[i] = all[i] >> 1 | (i < 8 ? all[i + 1] << 63 : 0);
  fastp_add(bad, k, n); /* the signs of S = n, which change at the places of the last column */
  for (int i = 0; i < w.tables * w.teeth; i++) {
    int place = w.gap * (i / w.teeth) + i % w.teeth;
    bad[place / 64] ^= (uint64_t)1 << place % 64;
  }
  fastp_sub(bad, bad, k);
  fastp_reduce(bad, bad, n);
  fastp_mul(bad, bad, n, c->words);
  fastp_sub(k + 9, n, bad);
  memset(k + 18, 0, 72);
  k[26] = (uint64_t)1 << 28;
  fastp_sub(k + 18, k + 18, one);
}

/* window_tables makes the entries from the state that ON_CURVE has left, over the factor in T2. They keep their F, which
 * goes to scale, and wait for write_windows at the element returned: 32 x, then 32 n. */
int fastp_window_tables(program *p) {
  windowing w = fastp_windows(p->c);
  if (w.tables == 1) { /* a comb whose teeth are neighbours */
    shape s = p->c->shapes[ONCE];
    s.columns = 1;
    return fastp_new_comb(p, &s, 0, 1);
  }
  frame f = {p, plane.at + plane.n};
  int all = w.tables * w.teeth, low = all - w.tables;
  vec over = take(&f, 2), x = take(&f, all + 1), n = take(&f, all + 1), z = take(&f, all + 1), h = take(&f, all + 1);
  for (int i = 0; i < all; i++) { /* tooth v of table m goes to row v */
    if (i > 0) twice(f, i % w.teeth ? 1 : w.gap - w.teeth + 1);
    keep(f, x, n, z, h, i % w.teeth * w.tables + i / w.teeth);
  }
  fastp_plane_leave(f, slice(x, 0, all), slice(n, 0, all), slice(z, 0, all), slice(h, 0, all));
  mov(f, elem(x, all), zero); /* the factor enters as the Z of one more point */
  mov(f, elem(n, all), zero);
  fastp_set(f, elem(z, all), T2);
  fastp_common(f, x, n, z, over);
  vec points = take(&f, 64), t[2] = {x, n};
  for (int i = 0; i < 2; i++) {
    mov(f, slice(points, 32 * i, 32 * i + w.tables), slice(t[i], low, all));
    mov(f, elem(t[i], low), elem(over, i));
  }
  fastp_grow(f, slice(points, 0, 32), slice(points, 32, 64), slice(x, 0, low + 1), slice(n, 0, low + 1), w.tables, w.teeth - 1);
  for (int i = 0; i < 2; i++) mov(f, elem(scale, i), elem(t[i], low));
  return points.at;
}

void fastp_write_windows(const curve *c, uint64_t *memory, uint64_t *tables) {
  windowing w = fastp_windows(c);
  int size = 32 / w.tables, made = (int)c->windows_made;
  if (w.tables == 1) fastp_write_once(c, memory, tables, made);
  for (int k = 0; k < 32 && w.tables > 1; k++) {
    int place = from_ends(k, 32), m = place % w.tables; /* grow sets the bits of the teeth that it takes off */
    field_of(c)->table(memory, (vec){made + place, 1}, (vec){made + 32 + place, 1},
        tables + m * size * field_of(c)->entry, size - 1 - place / w.tables, size, 1);
  }
}

static void play(frame f, vec room, const chain *h, int part, int times) {
  for (int i = 0; i < times * (h->is.at[part + 1] - h->is.at[part]); i++) {
    const uint8_t *s = steps[h->is.at[part] + i % (h->is.at[part + 1] - h->is.at[part])];
    vec a = s[3] >= ZERO_AT ? (vec){s[3] - ZERO_AT, 1} : elem(room, s[3]);
    vec b = s[4] >= ZERO_AT ? (vec){s[4] - ZERO_AT, 1} : elem(room, s[4]);
    if (s[0] == FILL) mov(f, elem(room, s[2]), a);
    else fastp_linear(f, s[0], slice(room, s[2], s[2] + s[1]), a, b);
  }
}

/* times multiplies v by k, which is not zero. */
static void scaled(frame f, vec v, int k) {
  vec was = take(&f, v.n), zeros = take(&f, v.n);
  int size = k < 0 ? -k : k, top = 0;
  if (k == 1) return;
  while (size >> top > 1) top++;
  mov(f, was, v);
  mov(f, zeros, zero);
  while (top-- > 0) {
    add(f, v, v, v);
    if (size >> top & 1) add(f, v, v, was);
    sub(f, v, v, zeros);
  }
  if (k < 0) sub(f, v, zeros, v);
}

/* choose sets (X, F²) in result to the pair at RESULTS, or to the one behind it if the k in T0 is one of the two at
 * which the last addition fails. A digit has the sign of that test, and SCAN gives it to the n of an entry. Both numbers
 * come out times twice that n, which is not zero. */
enum { SPARE = 136 }; /* behind the digits of the scalar */
static void choose(frame f, vec room) {
  program *p = f.p;
  vec sum = take(&f, 2), gap = take(&f, 2), x = take(&f, 2), n = take(&f, 2), pair = slice(room, RESULTS, RESULTS + 2);
  fastp_emit(p, WADD, 0, SLOT * T3, SLOT * T0, SLOT * ZERO);
  fastp_emit(p, WMUL, p->c->words, SLOT * T3, SLOT * T0, SLOT * N);
  fastp_emit(p, WADD, 0, SLOT * T3, SLOT * T3, SLOT * SQUARE);
  fastp_emit(p, REDUCE, 0, SLOT * T3, SLOT * T3, SLOT * N);
  fastp_emit(p, WADD, 0, SLOT * T3, SLOT * T3, SLOT * ONES); /* bit 540 is clear for 0 alone */
  fastp_emit(p, DIGITS, 1, SPARE, SLOT * T3 + 8, 28 | 28 << 8);
  fastp_emit(p, DIGITS, 3, SPARE + 1, SLOT * ONE, 0); /* the first names entry 0, not negated */
  fastp_emit(p, SCAN, 2, at(f, x), at(f, n), SPARE);
  p->op[p->length] = (uint64_t)8 << 32, p->length++; /* the first of four tables */
  add(f, sum, pair, slice(room, RESULTS + 2, RESULTS + 4));
  sub(f, gap, pair, slice(room, RESULTS + 2, RESULTS + 4));
  mul(f, sum, sum, elem(n, 1));
  mul(f, gap, gap, elem(n, 0));
  add(f, elem(result, 0), elem(sum, 0), elem(gap, 0));
  add(f, elem(result, 2), elem(sum, 1), elem(gap, 1));
}

/* fill writes digits of no use from i to the end of their word, which then has the top bit of all digits. */
static void fill(program *p, int i) {
  if (i % 4) fastp_emit(p, DIGITS, 4 - i % 4, i, SLOT * ONE, 0);
}

/* look_up reads the entries of all tables for the columns from j to j + k. Each digit has a place of its own. */
static void look_up(frame f, vec xs, vec ns, int j, int k) {
  program *p = f.p;
  windowing w = fastp_windows(p->c);
  int size = 32 / w.tables;
  for (int i = 0; i < xs.n; i++) {
    int place = w.gap * (i / k) + w.width * (j + i % k);
    fastp_emit(p, DIGITS, 1, 4 * j + i, SLOT * WORK + place / 64, place % 64 | (place % 64 + w.teeth - 1) << 8);
  }
  fill(p, xs.n);
  for (int m = 0; m < w.tables; m++) {
    fastp_emit(p, SCAN, k, at(f, elem(xs, m * k)), at(f, elem(ns, m * k)), 4 * j + m * k);
    p->op[p->length] = (uint64_t)(m * size * field_of(p->c)->entry) | (uint64_t)size << 32, p->length++;
  }
}

/* window_points leaves one or two rows of points for the k in T0. Four rows are added in pairs, on one denominator a
 * column, which stands behind the points; there is room for half of the columns at a time. window_sum then sets X and
 * F² in result to those of [2k]P. */
void fastp_window_points(program *p) {
  windowing w = fastp_windows(p->c);
  frame f = {p, POINTS};
  int c = w.columns, all = (w.tables > 1 ? 2 : 1) * c;
  vec xs = take(&f, all), ns = take(&f, all), over = take(&f, w.tables == 4 ? c : 0);
  fastp_emit(p, WADD, 0, SLOT * WORK, SLOT * T0, SLOT * T1);
  if (w.tables < 4) look_up(f, xs, ns, 0, c);
  for (int j = 0, k = c / 2; w.tables == 4 && j < c; j += k, k = c - k) {
    frame g = f;
    vec x = take(&g, 4 * k), n = take(&g, 4 * k);
    look_up(g, x, n, j, k);
    vec by = level(g, slice(x, 0, 2 * k), slice(n, 0, 2 * k), slice(x, 2 * k, 4 * k), slice(n, 2 * k, 4 * k), none, none, k);
    mov(g, slice(over, j, j + k), by);
    for (int i = 0; i < 2; i++) {
      mov(g, slice(xs, i * c + j, i * c + j + k), slice(x, i * k, i * k + k));
      mov(g, slice(ns, i * c + j, i * c + j + k), slice(n, i * k, i * k + k));
    }
  }
}

void fastp_window_sum(program *p) {
  const chain *h = &chains[(p->c->method & 255) - 1];
  windowing w = fastp_windows(p->c);
  frame f = {p, POINTS};
  int c = w.columns, all = (w.tables > 1 ? 2 : 1) * c, top = c - 1;
  vec xs = take(&f, all), ns = take(&f, all), over = take(&f, w.tables == 4 ? c : 0), z = slice(result, 2, 4);
  vec x = take(&f, 3), n = take(&f, 3);
  if (w.tables == 2) { /* the level takes along F², F³ and what it does not add: the parts of the top column */
    int k = c - h->is.parts;
    for (int i = 0; i < 2 * h->is.parts; i++) {
      mov(f, elem(x, i), elem(xs, top + i * c));
      mov(f, elem(n, i), elem(ns, top + i * c));
    }
    mov(f, elem(x, 2), elem(scale, 0));
    mov(f, elem(n, 2), elem(scale, 1));
    level(f, slice(xs, 0, k), slice(ns, 0, k), slice(xs, c, c + k), slice(ns, c, c + k), slice(x, 2 - 2 * h->is.parts, 3),
        slice(n, 2 - 2 * h->is.parts, 3), 1);
    if (h->is.parts) {
      mov(f, elem(xs, top), elem(x, 0));
      mov(f, elem(ns, top), elem(n, 0));
    }
    mov(f, elem(scale, 0), elem(x, 2));
  }
  if (w.tables == 4) {
    fastp_last_level(f, slice(xs, 0, c), slice(ns, 0, c), slice(xs, c, all), slice(ns, c, all), over, z);
    mul(f, elem(scale, 0), elem(scale, 0), elem(z, 0));
  }
  scaled(f, slice(xs, 1, c), h->is.factors[0]);
  scaled(f, slice(ns, 1, c), h->is.factors[1]);
  vec room = take(&f, h->is.room), given = slice(room, GIVEN, GIVEN + 5);
  mov(f, elem(given, 0), elem(xs, top));
  mov(f, elem(given, 1), elem(ns, top));
  if (h->is.parts) {
    mov(f, elem(given, 2), elem(x, 1));
    mov(f, elem(given, 3), elem(n, 1));
  }
  mov(f, elem(given, 4), elem(scale, 0));
  play(f, room, h, ENTER, 1);
  fastp_emit(p, REPEAT, c - 2, 0, 0, 0);
  play(f, room, h, DOUBLE, h->is.turns[0]);
  fastp_emit(p, FILL, 1, at(f, elem(given, 0)), at(f, elem(xs, 1)), field_of(p->c)->unit);
  fastp_emit(p, FILL, 1, at(f, elem(given, 1)), at(f, elem(ns, 1)), field_of(p->c)->unit);
  play(f, room, h, SEAM, 1);
  fastp_emit(p, NEXT, 0, 0, 0, 0);
  play(f, room, h, DOUBLE, h->is.turns[1]);
  mov(f, elem(given, 0), elem(xs, 0));
  mov(f, elem(given, 1), elem(ns, 0));
  play(f, room, h, LEAVE, 1);
  if (w.selected) {
    choose(f, room);
  } else {
    vec r = slice(room, RESULTS, RESULTS + 4);
    fastp_join(f, r, elem(xs, 0), elem(ns, 0), 1, 0);
    mov(f, elem(result, 0), elem(r, 0));
    mov(f, elem(result, 2), elem(r, 2));
  }
  mul(f, elem(result, 2), elem(result, 2), elem(scale, 0));
}
