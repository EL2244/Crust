/* eight test, eight time [bits added to the CPU feature word]: ECDH for eight keys and eight points in one call, with one
 * point in each lane, as bytecode programs for the interpreter of the C implementation. */
#include "../turns.h"
#include "curve.c"

typedef union { /* as in windows.c */
  int16_t all[14];
  struct { int16_t tables, teeth, factors[2], turns[2], parts, selected, room, at[5]; } is;
} chain_of;
#define chain chain_of
#include "chains.h"
#undef chain

/* A rank is eight neighbouring elements, one for each point. Ranks 0 and 1 hold zero and one while columns are added. */
enum { LANES = 8, STATE = 8, ASIDE = 42, KEPT = 46 };
enum { Z = 2, E, X, W, B, TX, TN, TM, TV, SCALE, FREE }; /* the state and the column of fastp_step */
static vec rank(int i) { return (vec){LANES * i, LANES}; }
static vec lane(int i, int point) { return elem(rank(i), point); }

/* widen makes the instructions from the place given on, written for single elements, work on the ranks of their numbers. */
static void widen(program *p, int from) {
  for (uint64_t *op = p->op + from; op < p->op + p->length; op++) {
    uint64_t code = *op & 255, wide = LANES << 8 | (code == MULBY ? MUL : code == FILL ? MOV : code);
    if (code < MUL || code > FILL || (*op >> 8 & 255) != 1) abort();
    for (int at = 16; at < (code == FILL ? 48 : 64); at += 16)
      wide |= (FIELD_AT + LANES * ((*op >> at & 65535) - FIELD_AT)) << at;
    *op = wide;
  }
}

typedef struct {
  int stash[LANES], bases, table[LANES], sum, made;
  uint64_t op[8192], tables[LANES * ONCE_WORDS] __attribute__((aligned(64)));
} eight;
static int broken; /* the control: the states of two teeth change places */

/* teeth is fastp_new_comb up to once_from: the states of P, 2P and the teeth above go to the ranks from KEPT on. */
static void teeth(frame f, int gap) {
  for (int v = 0, done = 0; v < 7; v++) {
    int to = v < 2 ? v : gap * (v - 1), place = v == 1 ? 6 : once_place[v - (v > 1)];
    if (to > done) {
      fastp_emit(f.p, REPEAT, to - done, 0, 0, 0);
      int from = f.p->length;
      fastp_plane_double(f, (vec){STATE, 8});
      widen(f.p, from);
      fastp_emit(f.p, NEXT, 0, 0, 0, 0);
    }
    done = to;
    for (int i = 0; i < 4; i++) mov(f, rank(KEPT + 7 * i + (place ^ (broken && place < 2))), rank(STATE + i));
  }
}

/* table makes the table of one point, across the lanes as in a single call, and puts its start and scale aside. */
static int table(frame f, int point) {
  f.next = plane.at + plane.n;
  vec over = take(&f, 2), n = take(&f, 8), z = take(&f, 8), x = take(&f, 8), h = take(&f, 8), kept[4] = {n, z, x, h};
  for (int i = 0; i < 28; i++) mov(f, elem(kept[i / 7], i % 7), lane(KEPT + i, point));
  int made = once_from(f, x, n, z, h, over);
  if (f.p->top + 3 > LANES * ASIDE) abort();
  mov(f, lane(ASIDE, point), elem(start, 0));
  mov(f, lane(ASIDE + 1, point), elem(start, 1));
  mov(f, lane(ASIDE + 2, point), elem(scale, 0));
  return made;
}

/* find reads the entries of the columns from low to top, point by point, to the places from first on of each point's
 * eighth of xs and ns. gather brings one place of all points, in a loop moved up by the turns left, into a rank. */
static void find(frame f, vec xs, vec ns, int first, int low, int top) {
  program *p = f.p;
  const curve *c = p->c;
  const shape *s = &c->shapes[ONCE];
  for (int i = 0; i < LANES; i++) {
    int at = xs.n / LANES * i + first, unit = field_of(c)->unit;
    fastp_emit(p, LOAD, c->size, SLOT * T0, 0, c->size * i);
    word_op(p, CHECK, 0, 0, T0, N);
    word_op(p, WMUL, c->words, T0, HALF, N);
    word_op(p, WADD, 0, WORK, T0, c->method ? T1 : s->offset);
    if (!c->method) fastp_emit(p, DIGITS, s->columns, 0, SLOT * WORK, 5 << 8);
    for (int j = low; j < top && c->method; j++)
      fastp_emit(p, DIGITS, 1, j, SLOT * WORK + 6 * j / 64, 6 * j % 64 | (6 * j % 64 + 5) << 8);
    fastp_emit(p, SCAN, top - low, FIELD_AT + unit * (xs.at + at), FIELD_AT + unit * (ns.at + at), low);
    p->op[p->length++] = (uint64_t)(ONCE_WORDS * i) | (uint64_t)32 << 32;
  }
}
static void gather(frame f, int to, vec from, int place, int loop) {
  for (int i = 0; i < LANES; i++) fetch(f, lane(to, i), elem(from, from.n / LANES * i + place), loop);
}

static void step(program *p) {
  int from = p->length;
  fastp_step((frame){p, FREE}, (vec){Z, 5}, (vec){TX, 4});
  widen(p, from);
}

/* comb is the chain of fastp_sum for a point seen once. A step looks ahead to the x of the column below. */
static void comb(frame f, int columns) {
  vec xs = {LANES * 26, LANES * 24}, ns = {xs.at + xs.n, xs.n};
  mov(f, rank(Z), rank(1));
  mov(f, rank(E), rank(1));
  mov(f, rank(X), rank(ASIDE));
  mov(f, rank(W), rank(ASIDE + 1));
  mov(f, rank(TN), zero);
  for (int top = columns, low; top > 0; top = low) {
    low = top > 23 ? top - 23 : 0;
    find(f, xs, ns, !low, low - !!low, top);
    for (int i = 0; i < LANES && !low; i++) mov(f, elem(xs, 24 * i), zero);
    if (top == columns) {
      gather(f, TV, xs, top - low, 0);
      mov(f, rank(B), rank(TV));
    }
    fastp_emit(f.p, REPEAT, top - low, 0, 0, 0);
    mov(f, rank(TX), rank(TV));
    mov(f, rank(TM), rank(TN));
    gather(f, TN, ns, 1, 1);
    gather(f, TV, xs, 0, 1);
    step(f.p);
    fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  }
}

/* play and windows are play and fastp_window_sum of windows.c, for chains on one table that take it as it is. */
enum { ENTER, DOUBLE, SEAM, LEAVE, GIVEN = FREE + 6, RESULTS = FREE + 12, ZERO_AT = 254 };
static void play(frame f, int part, int times) {
  const chain_of *h = &chains[f.p->c->method - 1];
  int from = f.p->length;
  for (; times > 0; times--)
    for (int i = h->is.at[part]; i < h->is.at[part + 1]; i++) {
      vec v[3];
      for (int j = 0; j < 3; j++) v[j] = (vec){steps[i][2 + j] >= ZERO_AT ? steps[i][2 + j] - ZERO_AT : FREE + steps[i][2 + j], 1};
      if (steps[i][0] == FILL) mov(f, v[0], v[1]);
      else fastp_linear(f, steps[i][0], v[0], v[1], v[2]);
    }
  widen(f.p, from);
}

static void windows(frame f, int columns) {
  vec xs = {LANES * 40, LANES * 16}, ns = {xs.at + xs.n, xs.n};
  mov(f, rank(GIVEN + 4), rank(SCALE));
  for (int top = columns, low; top > 0; top = low) {
    low = top > 16 ? top - 16 : 0;
    find(f, xs, ns, 0, low, top);
    if (top == columns) {
      gather(f, GIVEN, xs, --top - low, 0);
      gather(f, GIVEN + 1, ns, top - low, 0);
      play(f, ENTER, 1);
    }
    fastp_emit(f.p, REPEAT, top - low - !low, 0, 0, 0);
    play(f, DOUBLE, 5);
    gather(f, GIVEN, xs, !low, 1);
    gather(f, GIVEN + 1, ns, !low, 1);
    play(f, SEAM, 1);
    fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  }
  play(f, DOUBLE, 5);
  play(f, LEAVE, 1);
  for (int i = 0; i < 4; i++) mov(f, rank(Z + i), rank(RESULTS + (i ^ 2)));
  gather(f, TX, xs, 0, 0);
  gather(f, TN, ns, 0, 0);
  mov(f, ((vec){LANES * TM, 2 * LANES}), zero);
  mul(f, rank(B), rank(TX), rank(Z));
  step(f.p);
}

/* sum ends as multiple does, with one inversion for all. */
static void sum(frame f) {
  program *p = f.p;
  mov(f, rank(Z), one);
  mov(f, rank(1), rank(Z));
  mov(f, slice(rank(0), 1, LANES), zero);
  mov(f, rank(SCALE), rank(ASIDE + 2));
  (p->c->method ? windows : comb)(f, p->c->shapes[ONCE].columns);
  f.next = LANES * FREE;
  mul(f, rank(Z), rank(Z), rank(SCALE));
  cofactors(f, rank(E), lane(W, 0), rank(Z));
  fastp_get(f, T3, lane(W, 0));
  word_op(p, CHECK, 0, 0, T3, P);
  fastp_invert(p, T3, T3, P, 0);
  fastp_set(f, lane(W, 0), T3);
  mul(f, rank(E), rank(E), lane(W, 0));
  mul(f, rank(X), rank(X), rank(E));
  for (int i = 0; i < LANES; i++) {
    fastp_get(f, T0, lane(X, i));
    fastp_emit(p, STORE, p->c->size, p->c->size * i, SLOT * T0, 0);
  }
  clear_all(f);
}

static void write_all(const curve *c, eight *e) {
  program p = {c, e->op, 0, 0, 0};
  frame f = {&p, FIRST};
  for (int i = 0; i < LANES; i++) {
    e->stash[i] = p.length;
    for (int j = 0; j < 4; j++) mov(f, lane(STATE + j, i), elem(plane, 4 + j));
    fastp_emit(&p, END, 0, 0, 0, 0);
    e->table[i] = p.length;
    e->made = table(f, i);
    fastp_emit(&p, END, 0, 0, 0, 0);
  }
  e->bases = p.length;
  teeth(f, c->method ? 1 : c->shapes[ONCE].columns);
  fastp_emit(&p, END, 0, 0, 0, 0);
  e->sum = p.length;
  sum(f);
  if (p.length > 8192) abort();
}

/* ecdh8 fails for all if a key or a point is refused. One seed serves the eight points. */
static int ecdh8(const fastp_curve *storage, eight *e, fastp_work *w, uint8_t *shared, const uint8_t *d, const uint8_t *points,
    const uint8_t *seed) {
  drain();
  const curve *c = (const curve *)storage;
  memory *m = memory_of(c, w);
  for (int i = 0; i < LANES; i++) {
    fastp_set_bytes(SLOT_AT(m, T0), points + 2 * i * c->size, c->size);
    fastp_set_bytes(SLOT_AT(m, T1), points + (2 * i + 1) * c->size, c->size);
    if (!seed || enter(c, m, seed, 0)) return clear(c, m), memset(shared, 0, (size_t)(LANES * c->size)), 1;
    execute(c, e->op + e->stash[i], m, 0, 0, 0, 0);
  }
  execute(c, e->op + e->bases, m, 0, 0, 0, 0);
  for (int i = 0; i < LANES; i++) {
    execute(c, e->op + e->table[i], m, 0, 0, 0, 0);
    fastp_write_once(c, m->w, e->tables + ONCE_WORDS * i, e->made);
  }
  if (c->method) memcpy(SLOT_AT(m, T1), c->store + c->windows_at - 27, 72); /* the offset of the windows */
  return execute(c, e->op + e->sum, m, e->tables, d, 0, shared);
}

typedef struct { fastp_curve c __attribute__((aligned(64))); eight e; } setting;
static fastp_work work __attribute__((aligned(64)));
static uint8_t keys[LANES * 66], points[LANES * 132], seed[32], out[LANES * 66];

static setting *set(int bits, unsigned cpu, unsigned method) {
  setting *s = aligned_alloc(64, sizeof *s);
  fastp_init_with(&s->c, &work, bits, cpu, method);
  write_all((const curve *)&s->c, &s->e);
  return s;
}

/* The reader of programs of the tests. These programs read keys and write digits once for each band, in long loops. */
static const curve *c;
static int loads;
static void fail(const char *text, ...) {
  loads = 0;
  if (strstr(text, "read twice") || strstr(text, "written again") || strstr(text, "too long")) return;
  puts(text), exit(1);
}
#define FAIL fail
#define at(element) (FIELD_AT + (element) * real->unit)
#include "../tests/follow.h"

static void draw(const fastp_curve *storage) {
  const curve *c = (const curve *)storage;
  for (int pass = 0; pass < 2; pass++)
    for (int i = 0; i < LANES; i++) {
      uint8_t *k = keys + i * c->size;
      for (int j = 0; j < c->size; j++) k[j] = (uint8_t)random();
      if (c->bits == 521) k[0] &= 1;
      if (!pass && fastp_public_key(storage, &work, points + 2 * i * c->size, k)) abort();
    }
  for (int i = 0; i < 32; i++) seed[i] = (uint8_t)random();
}

/* wrong counts the calls that differ from eight calls of the portable code. The first two take the keys 1 to 8 and n − 8
 * to n − 1, and the third one point eight times. In the next 32 a key is 0 or n, a point is off the curve or its x is p,
 * in each lane; then the seed is missing. Every call runs under the reader. */
static int wrong(setting *s, const fastp_curve *plain, int calls) {
  field followed = *(real = field_of(c = (const curve *)s));
  followed.run = follow, followed.table = followed_table;
  int count = 0;
  for (int call = 0; call < calls; call++) {
    uint8_t want[LANES * 66];
    int refused = 0;
    draw(plain);
    for (int i = 0; i < LANES; i++) {
      uint64_t small[9] = {(uint64_t)i + 1}, t[9];
      fastp_sub(t, c->constants + SLOT * N, small);
      if (call < 2) fastp_store(keys + i * c->size, call ? t : small, c->size, -1);
      if (call == 2) memmove(points + 2 * i * c->size, points, 2 * (size_t)c->size);
      if (call == 3 + i || call == 11 + i) fastp_store(keys + i * c->size, c->constants + SLOT * N, c->size, -(call > 10));
      if (call == 19 + i) points[2 * i * c->size + 9] ^= 1;
      if (call == 27 + i) fastp_store(points + 2 * i * c->size, c->constants + SLOT * P, c->size, -1);
      refused |= fastp_ecdh(plain, &work, want + i * c->size, keys + i * c->size, points + 2 * i * c->size, call == 35 ? 0 : seed);
    }
    if (refused) memset(want, 0, sizeof want);
    fastp_fields[c->field] = &followed;
    int status = CALL(1, ecdh8(&s->c, &s->e, &work, out, keys, points, call == 35 ? 0 : seed));
    fastp_fields[c->field] = real;
    count += status != refused || refused != (call >= 3 && call <= 35) || memcmp(out, want, (size_t)(LANES * c->size));
  }
  return count;
}

static void one_call(void *s) { keys[20]++, fastp_ecdh(s, &work, out, keys, points, seed); }
static void eight_calls(void *s) { keys[20]++, ecdh8(s, &((setting *)s)->e, &work, out, keys, points, seed); }

int main(int argc, char **argv) {
  unsigned all = fastp_cpu() | (argc > 2 ? (unsigned)atoi(argv[2]) : 0), failed = 0;
  const unsigned off[] = {0, FASTP_IFMA, FASTP_IFMA | FASTP_AVX2, ~0u};
  int test = argc > 1 && !strcmp(argv[1], "test");
  srandom((unsigned)now());
  for (int bits = 384; bits <= 521; bits += 137)
    for (int i = 0, last = -1; i < 4; i++) {
      unsigned cpu = all & ~off[i] & (i ? ~(unsigned)FASTP_TUNED : ~0u);
      setting *own = set(bits, cpu, 0), *plain = set(bits, 0, 0);
      const curve *c = (const curve *)own;
      if (c->field == last) continue;
      last = c->field;
      draw(&plain->c);
      turn_t *base = test ? 0 : turn("eight", bits, field_of(c)->name, "ecdh", "single call", 0, one_call, own);
      if (base && routine(c, TIMES))
        turn("eight", bits, field_of(c)->name, "ecdh", "single call without routines", base, one_call, set(bits, cpu & ~FASTP_TUNED, 0));
      for (int form = 0; form < 3 * (1 + divides(c)); form++) {
        static const char *const names[] = {"comb", "windows in seven", "windows in eight"};
        static const unsigned methods[] = {0, FASTP_MUL_SEVEN, FASTP_MUL_EIGHT};
        unsigned with = (cpu & ~(unsigned)FASTP_WIDE) | (form / 3 ? FASTP_WIDE : 0), method = methods[form % 3];
        char name[64];
        snprintf(name, sizeof name, "one of eight by %s%s", names[form % 3], !divides(c) ? "" : form / 3 ? " at 512 bits" : " at 256 bits");
        if (test) {
          int bad = wrong(set(bits, with, method), &plain->c, 100);
          broken = 1;
          int control = wrong(set(bits, with, method), &plain->c, 3);
          broken = 0;
          printf("P-%d %s, %s: %d of 100 wrong, control %d of 3\n", bits, field_of(c)->name, name, bad, control);
          failed |= bad || control < 3;
        } else {
          turn_t *t = turn("eight", bits, field_of(c)->name, "ecdh", name, base, eight_calls, set(bits, with, method));
          t->units = LANES, t->calls = 2;
        }
      }
      for (int t = 0; t < turn_count; t++) all_turns[t].settle = 3000; /* each form runs at the clock that it causes */
      if (!test) turns();
    }
  return (int)failed;
}
