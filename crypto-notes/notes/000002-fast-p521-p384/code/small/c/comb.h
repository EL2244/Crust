#ifndef FASTP_COMB_H
#define FASTP_COMB_H
#include "fastp.h"
#include "machine.h"
#pragma GCC visibility push(hidden)

/* A comb holds the tables of a point P (chapter 5), and for 0 < k < n gives [2k − n]P = [2k]P. That
 * scalar is a sum of ±2^i over the places i < columns·teeth, with the bits of k + offset as signs, and of
 * 2^(columns + 1), since sums start at 2P and double it for each column. Place columns·v + j belongs to tooth v and
 * column j, and the teeth are dealt to the tables in order. A table holds column 0 for every choice of signs with its
 * top tooth positive. In a shape, count is the number of tables, secret says that SCAN reads them and not pick, offset
 * is the slot of (2^places − 1 − n)/2 − 2^columns, and at has the words at which each table starts and the last ends.
 * A kept comb has one more table, for the start. A sum reads one comb or two (sides). Secret combs with another join
 * (layouts.c) have no start, and no 2^columns in their offset; with a shift, the last table has one more tooth. Public
 * ones keep both for ALONE. */
typedef struct { int columns, teeth, count, secret, sides, once, offset, at[18], spare, join, shift; } shape;
enum { FROM_START, FROM_TOP, TWO_SUMS };
enum {
  PUBLIC, /* two kept combs under public scalars */
  SECRET, /* a kept comb under a secret scalar */
  ONCE,   /* a point seen once, whose table SCAN reads, in verification too */
  ALONE   /* one comb of PUBLIC */
};

/* In the store, start has the places of the programs and base those of the combs of G. The comb of a point seen once is
 * made at element made. */
#define ALIAS __attribute__((may_alias)) /* lies in the words of a type of fastp.h */
typedef struct ALIAS {
  uint64_t constants[SLOT * CONSTANTS], b[9]; /* b: four times the curve's */
  int field, bits, size, words, limbs, passes, made, start[21], base[2];
  shape shapes[4];
  uint64_t stamp, method, windows_made, windows_at, padding[2], store[40880]; /* store: on a cache line */
} curve;

#ifndef FIXED
#define FIXED const /* tests put in fields of their own */
#endif
extern const field *FIXED fastp_fields[];
static inline const field *field_of(const curve *c) { return fastp_fields[c->field]; }

/* A program is being written to op. If it has memory, it makes tables and runs as it is written. */
typedef struct {
  const curve *c;
  uint64_t *op, *memory;
  int length, top; /* top: elements in use */
} program;
enum { PIECE = 512 }; /* instructions that a program with memory holds */

/* A frame hands out elements; what a function takes from its copy is free again on return. */
typedef struct { program *p; int next; } frame;

/* The first elements are constants, then two points (X, N, F², F³) for results, the (F², F³) of a comb, and its
 * start. */
enum { FIRST = 14 };
static const vec zero = {0, 1}, one = {1, 1}, result = {2, 4}, second = {6, 4}, scale = {10, 2}, start = {12, 2};
static const vec none = {0, 0};
static const vec plane = {16, 16}; /* the room of TWICE, with the state from element 4 on */
enum { POINTS = 16 }; /* where sums keep their points: on a cache line, with a free element before it for join */
static const int once_place[6] = {2, 4, 0, 3, 5, 1}; /* where once_table finds its teeth */
static inline int is_zero(const uint64_t *w) {
  uint64_t or = 0;
  for (int i = 0; i < 9; i++) or |= w[i];
  return !or;
}

static inline vec slice(vec v, int from, int to) { return (vec){v.at + from, to - from}; }
static inline vec elem(vec v, int i) { return (vec){v.at + i, 1}; }

/* from_ends counts to n from both ends in turn. Points at a random scale are written in this order, so that the loads
 * of table do not step evenly from one point to the next (chapter 13). */
static inline int from_ends(int k, int n) { return k % 2 ? n - 1 - k / 2 : k / 2; }

void fastp_emit(program *p, enum code code, int n, int d, int a, int b);
void fastp_flush(program *p);
void fastp_mul_vec(frame f, vec d, vec a, vec b);
void fastp_linear(frame f, enum code code, vec d, vec a, vec b);
void fastp_mov(frame f, vec d, vec a);
void fastp_fetch(frame f, vec d, vec a, int loop);
void fastp_set(frame f, vec d, int slot);
void fastp_get(frame f, int slot, vec a);
void fastp_invert(program *p, int d, int a, int m, int public);
vec fastp_take(frame *f, int n);
int fastp_chords(frame f);
void fastp_chord(frame f, vec x1, vec n1, vec x2, vec n2, vec m, vec w, vec c);
void fastp_affine(frame f, vec x, vec n, vec z, int public);
void fastp_factor(frame f);
int fastp_new_comb(program *p, const shape *s, uint64_t *tables, int blind);
void fastp_write_once(const curve *c, uint64_t *memory, uint64_t *tables, int made);
void fastp_twice(frame f, int n);
void fastp_keep(frame f, vec x, vec n, vec z, vec h, int i);
void fastp_join(frame f, vec r, vec xs, vec ns, int begun, int both);
int fastp_sum(program *p, const shape *s, int ua, int ub, vec r, int both, const shape *key);
void fastp_pick(const curve *c, uint64_t *memory, const shape *s, const uint64_t *a, const uint64_t *b);

void fastp_twice(frame f, int n);
void fastp_keep(frame f, vec x, vec n, vec z, vec h, int i);
int fastp_once_from(frame f, vec x, vec n, vec z, vec h, vec over);
void fastp_kept_table(frame f, const shape *s, uint64_t *tables, int m, vec tx, vec tn, vec z, int blind);
void fastp_tree(frame f, vec xs, vec ns, int c, int n, vec over, vec z);
void fastp_join(frame f, vec r, vec xs, vec ns, int begun, int both);

/* formulas.c */
void fastp_cofactors(frame f, vec l, vec q, vec h);
void fastp_common(frame f, vec x, vec n, vec z, vec q);
vec fastp_level(frame f, vec x1, vec n1, vec x2, vec n2, vec zx, vec zn, int g);
void fastp_last_level(frame f, vec x1, vec n1, vec x2, vec n2, vec over, vec z);
void fastp_grow(frame f, vec x, vec n, vec tx, vec tn, int g, int rows);
void fastp_step(frame f, vec s, vec t);
void fastp_plane_double(frame f, vec p);
void fastp_plane_enter(frame f, vec p, vec xn, vec off);
void fastp_plane_leave(frame f, vec x, vec n, vec z, vec h);

/* layouts.c */
const int *fastp_layout(const curve *c);
void fastp_two_sums(frame f, vec xs, vec ns, int c, vec D, vec r, int both);

/* public.h */
int fastp_group(const curve *c, const fastp_extra *e, fastp_work *w, fastp_room *room, const uint8_t *claims,
    const uint8_t *random, int count);

/* windows.c. ECDH finds the constants of its method in T1, SQUARE and ONES. */
typedef struct { int tables, teeth, columns, width, gap, selected; } windowing;
enum { SQUARE = WORK + 2, ONES };
int fastp_chains(void);
windowing fastp_windows(const curve *c);
void fastp_window_constants(const curve *c, uint64_t *k);
int fastp_window_tables(program *p);
void fastp_write_windows(const curve *c, uint64_t *memory, uint64_t *tables);
void fastp_window_points(program *p);
void fastp_window_sum(program *p);

#define mul fastp_mul_vec
#define sqr(f, d, a) fastp_linear(f, SQR, d, a, a)
#define add(f, d, a, b) fastp_linear(f, ADD, d, a, b)
#define sub(f, d, a, b) fastp_linear(f, SUB, d, a, b)
#define mov fastp_mov
#define fetch fastp_fetch
#define take fastp_take
#define level fastp_level
#define cofactors fastp_cofactors
#define once_from fastp_once_from
#define kept_table fastp_kept_table
#define tree fastp_tree

#pragma GCC visibility pop
#endif
