/* layouts test | list | time: key generation and ECDH of the C implementation on x86-64, cut short, with other scans and
 * with other comb layouts. All steps test the forms; list prints the layouts for code/small/tools/schedules.py. */
#define FIXED
#include "../turns.h"
#include "comb.h"
#include <setjmp.h>
#include <stdarg.h>

/* The layout that fastp_init takes, if chosen, and the places in PUBLIC_KEY and ECDH where joins begin and sums end. */
static const int *chosen;
static int written, joins[2], ends[2];
static const int *layout(const curve *c) { return chosen ? chosen : fastp_layout(c); }
static void two_sums(frame f, vec xs, vec ns, int c, vec D, vec r, int both) {
  if (written < 2) joins[written] = f.p->length;
  fastp_two_sums(f, xs, ns, c, D, r, both);
}
#define fastp_two_sums two_sums
#include "comb.c"
static int sum(program *p, const shape *s, int ua, int ub, vec r, int both, const shape *key) {
  int resume = fastp_sum(p, s, ua, ub, r, both, key);
  if (written < 2) ends[written++] = p->length;
  return resume;
}
#define fastp_sum sum
#define fastp_layout layout
#include "curve.c"

/* The reader of programs of the tests. A layout that finds no room is left out, and tables of 128 entries pass. */
static const curve *c;
static jmp_buf no_room;
static int admitted(const curve *k);
static void fail(const char *text, ...) {
  if (!strncmp(text, "SCAN does not take", 18)) return;
  if (!admitted(c) || !strcmp(text, "out of elements") || !strcmp(text, "too many digits")) longjmp(no_room, 1);
  va_list v;
  va_start(v, text);
  vfprintf(stderr, text, v);
  exit(1);
}
#define FAIL fail
#define at(element) (FIELD_AT + (element) * real->unit)
#include "../tests/follow.h"
#undef at

typedef struct {
  curve *c;
  const uint64_t *program;
  int ecdh, by;          /* the call, and whether it runs a routine */
  const uint64_t *first; /* a run before the program, if any */
  void (*masks)(uint64_t *, const uint64_t *, uint64_t, uint64_t); /* lookups between the two, if any */
} form;
static fastp_work work __attribute__((aligned(64)));
static fastp_curve reference;
static uint8_t secret[66], peer_point[132], seed[32], out[132];
static int listing, timing;

/* The usual lookup: a masked pass over entries that lie one after the other, in vectors of 256 or 512 bits. */
#define MASKS(words, lanes, features)                                                                       \
  static __attribute__((target(features))) void masks##words##x##lanes(uint64_t *entry, const uint64_t *t, \
      uint64_t size, uint64_t index) {                                                                      \
    typedef uint64_t vector __attribute__((vector_size(8 * lanes), aligned(8), may_alias));                 \
    enum { PARTS = (words + lanes - 1) / lanes };                                                           \
    vector total[PARTS] = {0}, number = {0}, wanted = number + index;                                       \
    for (; size; size--, t += words, number += 1) {                                                         \
      vector mask = (vector)(number == wanted);                                                             \
      UNROLL for (int i = 0; i < PARTS; i++) total[i] |= mask & ((const vector *)t)[i];                     \
    }                                                                                                       \
    UNROLL for (int i = 0; i < PARTS; i++) ((vector *)entry)[i] = total[i];                                 \
  }
MASKS(12, 4, "avx2") MASKS(18, 4, "avx2") MASKS(16, 4, "avx512vl") MASKS(22, 4, "avx512vl") MASKS(16, 8, "avx512f") MASKS(22, 8, "avx512f")

/* masked does what the SCANs of key generation do. pick moves an entry into the elements, and negates under a mask. */
static void masked(const form *f, memory *m) {
  const field *k = field_of(f->c);
  for (const uint64_t *op = f->c->store + f->c->start[PUBLIC_KEY]; (*op & 255) <= GET || (*op & 255) == SCAN; op++) {
    if ((*op & 255) != SCAN) continue;
    int x = ((*op >> 16 & 65535) - FIELD_AT) / k->unit, n = ((*op >> 32 & 65535) - FIELD_AT) / k->unit, from = *op >> 48;
    for (int i = 0; i < (*op >> 8 & 255); i++) {
      uint64_t entry[24];
      f->masks(entry, f->c->store + f->c->base[SECRET] + (uint32_t)op[1], op[1] >> 32, digit(m->w, from + i) >> 1);
      k->pick(m->w, (vec){x + i, 1}, (vec){n + i, 1}, entry, 1, from + i);
    }
    op++;
  }
  __asm__ volatile("vzeroupper");
}

/* call is fastp_public_key or fastp_ecdh on the program of the form. */
static void call(void *arg) {
  const form *f = arg;
  const curve *k = f->c;
  secret[20]++;
  drain();
  memory *m = f->by ? memory_for_routines(k, &work, NO_INVERT) : f->ecdh ? memory_of(k, &work) : memory_for_tables(k, &work);
  if (f->ecdh) comb_of_bytes(k, m, f->by ? 0 : &k->shapes[ONCE], m->tables, peer_point, seed), run_if(f->by, k, POINT_CHECK, m);
  if (f->first) execute(k, f->first, m, k->store + k->base[SECRET], secret, 0, out);
  if (f->masks) masked(f, m);
  for (int i = 0; i < 256; i += 8) __builtin_prefetch(f->program + i);
  execute(k, f->program, m, f->ecdh ? m->tables : f->by ? text_of(k) : k->store + k->base[SECRET], secret, 0, out);
}

static void flush(void *arg) {
  const curve *k = ((form *)arg)->c;
  flush_bytes(k, offsetof(curve, store) + 8 * (size_t)k->base[PUBLIC]);
  flush_bytes(k->store + k->base[SECRET], 8 * (size_t)k->shapes[SECRET].at[k->shapes[SECRET].count + 1]);
  flush_bytes(&work, sizeof work);
}

/* wrong counts the scalars, of 16 at the ends of the range and 16 random ones, on which f differs from the portable code. */
static int wrong(form *f) {
  int count = 0, size = f->c->size;
  for (int i = 0; i < 32; i++) {
    uint8_t expected[132];
    uint64_t small[9] = {(uint64_t)i % 8 + 1}, t[9];
    fastp_sub(t, f->c->constants + SLOT * N, small);
    for (int j = 0; j < size; j++) secret[j] = (uint8_t)random();
    secret[0] = size == 66 ? secret[0] & 1 : secret[0] % 255;
    if (i < 16) fastp_store(secret, i < 8 ? small : t, size, -1);
    if (f->ecdh ? fastp_ecdh(&reference, &work, expected, secret, peer_point, seed) : fastp_public_key(&reference, &work, expected, secret)) abort();
    secret[20]--;
    call(f);
    count += memcmp(out, expected, (size_t)(f->ecdh ? size : 2 * size)) != 0;
  }
  return count;
}

static form *new_form(curve *k, const uint64_t *program, int ecdh, int by, int whole) {
  form *f = malloc(sizeof *f);
  *f = (form){k, program, ecdh, by, 0, 0};
  if (whole && wrong(f)) fprintf(stderr, "WRONG %s P-%d\n", field_of(k)->name, k->bits), exit(1);
  return f;
}

static turn_t *timed(const char *comparison, const char *backend, const char *name, const turn_t *base, form *f) {
  turn_t *t = turn(comparison, f->c->bits, backend, f->ecdh ? "ecdh" : "keygen", name, base, call, f);
  t->calls = f->ecdh ? 2 : 6;
  return t;
}

/* admitted tests the conditions at the heads of curve.c and layouts.c, as tests/program_test.c does. */
static int admitted(const curve *k) {
  const shape *s = &k->shapes[SECRET];
  uint64_t t[9] = {0}, bound[9], d[9];
  for (int v = 0; v < s->teeth; v++) t[s->columns * v / 64] |= 1ull << s->columns * v % 64;
  if (s->shift) t[0] |= 1ull << s->shift;
  fastp_add(t, t, t), fastp_add(t, t, t);
  memcpy(bound, k->constants + SLOT * N, 72);
  if (s->join != TWO_SUMS) fastp_add(d, bound, bound), fastp_add(bound, bound, d);
  int rows = s->count, places = s->columns * s->teeth;
  while (rows > 4) rows -= rows / 2;
  if (s->join == TWO_SUMS && (rows != 4 || s->columns < 3)) return 0;
  if (s->join == FROM_TOP && !s->shift && s->columns * (s->teeth - 1) < k->bits - 1) return 0;
  if (s->shift && (k->constants[SLOT * s->offset + places / 64] >> places % 64 & 1 || places + s->columns >= 575)) return 0;
  return fastp_sub(d, t, bound) != 0;
}

/* laid_out makes a curve with the layout (columns, tables, join, shift), or that of the code if null, under the reader
 * of programs. If PLAIN_CODE, the backend knows no STEP and no CHORD while the programs are written. If ROWS, the tables
 * are laid out for masked. */
enum { PLAIN_CODE = 1, ROWS };
static void in_rows(uint64_t *w, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  followed_table(w, x, n, t, first, size, secret && 0);
}
static curve *laid_out(int bits, unsigned cpu, const int *given, int kind) {
  static field followed;
  static curve *k;
  int number = choose(bits, cpu);
  k = memset(aligned_alloc(64, 1 << 20), 0, 1 << 20);
  c = k, chosen = given, written = 0, joins[0] = joins[1] = 0;
  real = fastp_fields[number], followed = *real;
  followed.run = follow, followed.table = kind == ROWS ? in_rows : followed_table;
  if (kind == PLAIN_CODE) followed.last = TWICE;
  fastp_fields[number] = &followed;
  int good = !setjmp(no_room);
  if (good) {
    uint8_t one_[66] = {[47] = 1};
    CALL(0, fastp_init((fastp_curve *)k, &work, bits, cpu));
    CALL(1, fastp_public_key((fastp_curve *)k, &work, out, one_));
  }
  fastp_fields[number] = real;
  if (good && admitted(k)) return k;
  free(k);
  return 0;
}

static const char *named(const curve *k) {
  static char name[24];
  const shape *s = &k->shapes[SECRET];
  snprintf(name, sizeof name, "%dx%d %s", s->columns, s->count, (const char *[]){"start", "top", "sums"}[s->join]);
  return name;
}

/* place returns that of the first instruction with a code from a to b, or of the one behind the last if after. */
static int place(const uint64_t *op, enum code a, enum code b, int after) {
  int found = -1;
  for (int i = 0;; i++) {
    enum code code = op[i] & 255;
    int two = code == SCAN || code == CHORD || code == CHORDBY;
    if (code >= a && code <= b && (after || found < 0)) found = i + after * (1 + two);
    if (code == END) return found;
    i += two;
  }
}

/* cut times the program up to a place, without the clearing of END. */
static void cut(const char *backend, const char *name, const turn_t *base, int at) {
  const form *f = base->arg;
  uint64_t *op = aligned_alloc(64, 8 * 4096);
  memcpy(op, f->program, 8 * (size_t)at);
  op[at] = END;
  timed("cut", backend, name, base, new_form(f->c, op, f->ecdh, f->by, (f->program[at] & 255) == END));
}

/* phases cuts a call where its phases begin ("+") and end; phases.py takes the differences. */
static turn_t *phases(const char *backend, curve *k, int ecdh, int by) {
  int first = k->start[by ? KEY_BY + ecdh : PUBLIC_KEY + ecdh];
  const uint64_t *op = k->store + first;
  turn_t *whole = timed("cut", backend, "call", 0, new_form(k, op, ecdh, by, 1));
  snprintf(whole->how, sizeof whole->how, "%s", by ? "routine" : ecdh ? "six bases" : named(k));
  enum code inversion = place(op, INVERT, INVERT, 0) < 0 ? DIVIDE : INVERT;
  if (by) {
    cut(backend, "+routine", whole, place(op, BASE, TIMES, 0));
    cut(backend, "routine", whole, place(op, BASE, TIMES, 1));
  } else {
    int step = place(op, STEP, STEP, 0), join = joins[ecdh] ? joins[ecdh] - first : step < 0 ? place(op, REPEAT, REPEAT, 0) : step;
    if (ecdh) cut(backend, "table", whole, 0);
    cut(backend, "+scans", whole, place(op, DIGITS, DIGITS, 0));
    cut(backend, "scans", whole, place(op, SCAN, SCAN, 1));
    if (!ecdh) cut(backend, "trees", whole, join);
    cut(backend, "steps", whole, ends[ecdh] - first);
  }
  cut(backend, "+inversion", whole, place(op, inversion, inversion, 0));
  cut(backend, "inversion", whole, place(op, inversion, inversion, 1));
  cut(backend, "+clearing", whole, place(op, END, END, 0));
  return whole;
}

/* singly times key generation with one SCAN for each digit. */
static void singly(const char *backend, curve *k) {
  const uint64_t *op = k->store + k->start[PUBLIC_KEY], step = 1ull << 48 | (uint64_t)field_of(k)->unit * (1ull << 32 | 1 << 16);
  turn_t *base = timed("passes", backend, "shared", 0, new_form(k, op, 0, 0, 0));
  uint64_t *first = aligned_alloc(64, 8 * 4096), *to = first;
  for (enum code code = SCAN; code != END; op++) {
    code = *op & 255;
    for (uint64_t i = 0; code == SCAN && i < (*op >> 8 & 255); i++) *to++ = ((*op & ~0xff00ull) | 1 << 8) + i * step, *to++ = op[1];
    if (code != SCAN) *to++ = *op;
    if (code == CHORD || code == CHORDBY) *to++ = op[1];
    op += code == SCAN || code == CHORD || code == CHORDBY;
  }
  timed("passes", backend, "one", base, new_form(k, first, 0, 0, 1));
}

/* in_two has f run in two parts, with the lookups at the end of the first, or between the two if masked. */
static form *in_two(curve *k, int masked) {
  const uint64_t *op = k->store + k->start[PUBLIC_KEY];
  int end = place(op, SCAN, SCAN, 1), eight = k->constants[CPU] & FASTP_WIDE, large = k->bits == 521;
  uint64_t *first = aligned_alloc(64, 8 * 256), *to = first;
  for (int i = 0; i < end; i++)
    if ((op[i] & 255) != SCAN) *to++ = op[i];
    else if (i++, !masked) *to++ = op[i - 1], *to++ = op[i];
  *to = END;
  form *f = new_form(k, op + end, 0, 0, 0);
  f->first = first;
  if (masked) f->masks = !divides(k) ? (large ? masks18x4 : masks12x4) : eight ? (large ? masks22x8 : masks16x8) : large ? masks22x4 : masks16x4;
  if (wrong(f)) fprintf(stderr, "WRONG masks\n"), exit(1);
  return f;
}

/* other times key generation under another layout, if that is admitted. A top column without spare places takes a shift. */
static turn_t *other(const char *comparison, const char *backend, const turn_t *base, int bits, unsigned cpu, int columns,
    int tables, int join, int kind) {
  int teeth = (bits + columns - 1) / columns, shift = join == FROM_TOP && columns * (teeth - 1) < bits - 1 ? columns - 1 : 0;
  int low = (teeth + !!shift) / tables, high = (teeth + !!shift + tables - 1) / tables, number = choose(bits, cpu);
  int most = number / 2 == KIND_AVX2 / 2 || number == KIND_MULX ? 7 : 8; /* byte shuffles there count 64 entries */
  if (low < 1 || 1 << (low - 1) < fastp_fields[number]->least || high > most) return 0;
  curve *k = laid_out(bits, cpu, (int[]){columns, tables, join, shift}, kind);
  if (!k || (base && !strcmp(named(k), base->form))) return free(k), (turn_t *)0;
  if (listing && join != FROM_START) printf("%d %d %d %d %d\n", bits, columns, tables, join, shift);
  turn_t *t = timed(comparison, backend, named(k), base,
      kind == ROWS ? in_two(k, 1) : new_form(k, k->store + k->start[PUBLIC_KEY], 0, 0, 1));
  snprintf(t->how, sizeof t->how, "whole call; %d bytes; %d to %d teeth", 8 * k->shapes[SECRET].at[tables], low, high);
  return t;
}

static void finish(void) {
  if (timing) turns();
  turn_count = 0;
}

static void backend(const char *name, int bits, unsigned cpu, int sizes) {
  curve *k = laid_out(bits, cpu, 0, 0);
  const shape *s = &k->shapes[SECRET];
  int lanes = field_of(k)->unit == 1, assembly = k->field >= KIND_MULX;
  phases(name, k, 0, 0);
  if (!(cpu & FASTP_WIDE) || fastp_cpu() & FASTP_WIDE) phases(name, k, 1, 0);
  if (assembly) singly(name, k);
  finish();
  k->constants[SLOT * s->offset]++; /* the control */
  if (wrong(&(form){k, k->store + k->start[PUBLIC_KEY], 0, 0, 0, 0}) < 32) fprintf(stderr, "the control passes\n"), exit(1);
  k->constants[SLOT * s->offset]--;

  static const int joined[2][2][2] = {{{4, 16}, {8, 8}}, {{6, 15}, {12, 8}}};
  for (int plain = 0; plain <= assembly; plain++)
    for (int i = 0; i < 2; i++) {
      const int *l = joined[bits == 521][i];
      const char *comparison = plain ? "joins in bytecode" : "joins";
      turn_t *base = other(comparison, name, 0, bits, cpu, l[0], l[1], FROM_TOP, plain);
      other(comparison, name, base, bits, cpu, l[0], l[1], FROM_START, plain);
      other(comparison, name, base, bits, cpu, l[0], l[1], TWO_SUMS, plain);
    }
  finish();
  if (!sizes) return;
  for (int kind = 0; kind <= (assembly && k->field / 2 != KIND_AVX2 / 2 ? ROWS : 0); kind += ROWS) {
    const char *comparison = kind ? "masks" : "size";
    turn_t *base = kind ? timed(comparison, name, "shared scans", 0, in_two(k, 0))
                        : other(comparison, name, 0, bits, cpu, s->columns, s->count, s->join, 0);
    base->flush = flush;
    static const int columns[] = {3, 4, 5, 6, 8, 10, 12, 14, 16, 19, 20, 24, 28, 32};
    for (size_t i = 0; i < sizeof columns / sizeof *columns; i++)
      for (int tables = 3; tables <= 16 && !(lanes && columns[i] % 4); tables++)
        for (int join = FROM_START + !assembly; join <= TWO_SUMS - (lanes || kind); join++) {
          turn_t *t = other(comparison, name, base, bits, cpu, columns[i], tables, join, kind);
          if (t) t->flush = flush;
        }
    finish();
  }
}

/* routine times the call by the routine of a set of cores, whichever core this is. */
static void by_set(const char *name, int bits, unsigned cpu, int set, int ecdh) {
  curve *k = laid_out(bits, cpu, 0, 0);
  k->constants[CHOICE] = choice(set, bits);
  phases(name, k, ecdh, 1);
  finish();
}

int main(int argc, char **argv) {
  if (argc < 2) return 1;
  listing = !strcmp(argv[1], "list"), timing = !strcmp(argv[1], "time");
  srandom((unsigned)getpid());
  unsigned all = fastp_cpu() | (argc > 2 ? (unsigned)atoi(argv[2]) : 0), amd = all & FASTP_AVX2;
  unsigned four = all & ~(FASTP_TUNED | FASTP_WIDE | FASTP_SHORT | FASTP_MIXED), avx2 = FASTP_MULX | FASTP_AVX2;
  unsigned eight = four | FASTP_WIDE | (amd ? 0 : FASTP_SPACED); /* as on Zen 5, and on Emerald and Granite Rapids */
  for (int bits = 384; bits <= 521; bits += 137) {
    chosen = 0;
    fastp_init(&reference, &work, bits, 0);
    secret[0] = 0;
    for (int i = 0; i < 32; i++) seed[i] = secret[i + 9] = (uint8_t)random();
    if (fastp_public_key(&reference, &work, peer_point, secret)) return 1;
    backend("portable", bits, 0, 1);
    backend("mulx", bits, FASTP_MULX, 1);
    backend("avx2", bits, avx2, amd != 0);
    if (bits == 384) by_set("mulx", bits, FASTP_MULX, SKYLAKE, 0);
    by_set("mulx", bits, FASTP_MULX, SKYLAKE, 1);
    if (bits == 521) by_set("avx2", bits, avx2, ZEN3, 1);
    if (!(all & FASTP_IFMA)) continue;
    backend("ifma128", bits, four | FASTP_NARROW, 0);
    backend("ifma-4", bits, four, 1);
    backend("ifma-8", bits, eight, 1);
    by_set("ifma-4", bits, four, bits == 521 ? EMERALD : amd ? ZEN4 : ICE_LAKE, 0);
    by_set("ifma-4", bits, four, bits == 521 ? GRANITE : SAPPHIRE, 1);
    if (bits == 521) by_set("ifma-8", bits, eight, ZEN5, 0);
  }
}
