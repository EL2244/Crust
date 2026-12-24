/* Combs: how programs are written, then tables and sums from the formulas of formulas.c. The functions here see no
 * key or nonce; points over the factor of a seed pass through write_entry. */
#include "comb.h"
#define twice fastp_twice
#define keep fastp_keep

void fastp_flush(program *p) {
  p->op[p->length] = END;
  fastp_clear_x18();
  field_of(p->c)->run(p->op, p->memory, 0, 0, 0, 0);
  p->length = 0;
}

void fastp_emit(program *p, enum code code, int n, int d, int a, int b) {
  /* A loop has fewer than 64 instructions, and is not cut. */
  if (p->memory && p->length >= PIECE - (code == REPEAT ? 128 : 2)) fastp_flush(p);
  p->op[p->length] = code | (uint64_t)n << 8 | (uint64_t)d << 16 | (uint64_t)a << 32 | (uint64_t)b << 48;
  p->length++;
}

static int at(frame f, vec v) { return FIELD_AT + v.at * field_of(f.p->c)->unit; }

void fastp_linear(frame f, enum code code, vec d, vec a, vec b) {
  if (code >= PLUS && (int)code > field_of(f.p->c)->last) code = code == PLUS ? ADD : SUB; /* such a field carries */
  if (d.n > 0) fastp_emit(f.p, code, d.n, at(f, d), at(f, a), at(f, b));
}

/* mul sets d[i] = a[i]·b[i mod b.n], where b.n divides d.n. */
void fastp_mul_vec(frame f, vec d, vec a, vec b) {
  if (b.n == 1) fastp_linear(f, MULBY, d, a, b);
  for (int i = 0; i < d.n && b.n > 1; i += b.n) fastp_linear(f, MUL, slice(d, i, i + b.n), slice(a, i, i + b.n), b);
}

/* mov sets d[i] = a[i mod a.n], where a.n divides d.n. */
void fastp_mov(frame f, vec d, vec a) {
  if (a.n == 1 && d.n > 0) fastp_emit(f.p, FILL, d.n, at(f, d), at(f, a), 0);
  for (int i = 0; i < d.n && a.n > 1; i += a.n) fastp_emit(f.p, MOV, a.n, at(f, elem(d, i)), at(f, a), 0);
}

/* fetch sets d = a, and in a loop to the element so many places above a as there are turns left. */
void fastp_fetch(frame f, vec d, vec a, int loop) {
  fastp_emit(f.p, FILL, 1, at(f, d), at(f, a), loop ? field_of(f.p->c)->unit : 0);
}

/* chord is the end of chords in formulas.c, one instruction for each run of pairs, if the machine has it. */
int fastp_chords(frame f) { return knows(field_of(f.p->c), CHORDBY); }
void fastp_chord(frame f, vec x1, vec n1, vec x2, vec n2, vec m, vec w, vec c) {
  for (int i = 0, n = w.n > 1 ? w.n : x1.n; i < x1.n; i += n) {
    fastp_emit(f.p, w.n > 1 ? CHORD : CHORDBY, n, at(f, elem(x1, i)), at(f, elem(m, i)), at(f, w));
    f.p->op[f.p->length] = (uint64_t)at(f, elem(n1, i)) | (uint64_t)at(f, elem(x2, i)) << 16 |
        (uint64_t)at(f, elem(n2, i)) << 32 | (uint64_t)at(f, c) << 48;
    f.p->length++;
  }
}

void fastp_set(frame f, vec d, int slot) { fastp_emit(f.p, SET, 1, at(f, d), SLOT * slot, 0); }
void fastp_get(frame f, int slot, vec a) { fastp_emit(f.p, GET, 1, SLOT * slot, at(f, a), 0); }

void fastp_invert(program *p, int d, int a, int m, int public) {
  fastp_emit(p, INVERT, p->c->limbs | public << 4, SLOT * d | p->c->passes << 11, SLOT * a, SLOT * m);
}

vec fastp_take(frame *f, int n) {
  if (n >= 8) f->next = (f->next + 7) & ~7; /* long runs start on a cache line of a field with lanes */
  f->next += n;
  if (f->p->top < f->next) f->p->top = f->next;
  return (vec){f->next - n, n};
}

/* affine brings the points (x[i], n[i]) over F, with z = (F², F³), over 1. */
void fastp_affine(frame f, vec x, vec n, vec z, int public) {
  fastp_get(f, T3, elem(z, 1));
  if (!public) fastp_emit(f.p, CHECK, 0, 0, SLOT * T3, SLOT * P);
  fastp_invert(f.p, T3, T3, P, public);
  fastp_set(f, elem(z, 1), T3); /* 1/F³ */
  if (n.at + n.n == z.at) {     /* neighbours take one call */
    vec nz = {n.at, n.n + 1};
    mul(f, nz, nz, elem(z, 1));
  } else {
    mul(f, n, n, elem(z, 1));
    mul(f, elem(z, 0), elem(z, 0), elem(z, 1)); /* 1/F */
  }
  sqr(f, elem(z, 0), elem(z, 0));
  mul(f, x, x, elem(z, 0));
}

/* factor sets scale = (F², F³) for the F in the slot T2. */
void fastp_factor(frame f) {
  fastp_set(f, elem(scale, 1), T2);
  sqr(f, elem(scale, 0), elem(scale, 1));
  mul(f, elem(scale, 1), elem(scale, 1), elem(scale, 0));
}

/* first returns the lowest tooth of table m. That of a shift counts as the last. */
static int first(const shape *s, int m) { return m * (s->teeth + !!s->shift) / s->count; }
static int entries(const curve *c, const shape *s, int m) { return (s->at[m + 1] - s->at[m]) / field_of(c)->entry; }

static void write_entry(const curve *c, uint64_t *memory, const shape *s, uint64_t *tables, int m, int index, int x,
    int n) {
  field_of(c)->table(memory, (vec){x, 1}, (vec){n, 1}, tables + s->at[m], index, entries(c, s, m), s->secret);
}

/* over_scale brings affine points over the F of scale = (F², F³). */
static void over_scale(frame f, vec x, vec n) {
  mul(f, x, x, elem(scale, 0));
  mul(f, n, n, elem(scale, 1));
}

/* kept_table writes table m, the points T[top] ± … ± T[0] for teeth T over z, up to 32 at a time. Bit v of an index is set
 * if T[v] is added. The points are affine, or over the F of scale if blind. */
void kept_table(frame f, const shape *s, uint64_t *tables, int m, vec tx, vec tn, vec z, int blind) {
  int top = tx.n - 1, low = top < 5 ? top : 5, high = top - low;
  vec t[2] = {tx, tn}, rows[2], heads[2], points[2], copies[2];
  for (int i = 0; i < 2; i++) { /* x, then n: the high teeth go first, and take along the low ones and z */
    rows[i] = take(&f, top + 1);
    heads[i] = take(&f, 1 << high);
    points[i] = take(&f, 1 << low);
    copies[i] = take(&f, low + 1);
    mov(f, slice(rows[i], 0, high), slice(t[i], low, top));
    mov(f, slice(rows[i], high, top), slice(t[i], 0, low));
    mov(f, elem(rows[i], top), elem(z, i));
    mov(f, elem(heads[i], 0), elem(t[i], top));
  }
  vec over = take(&f, 2);
  fastp_grow(f, heads[0], heads[1], rows[0], rows[1], 1, high);
  for (int j = 0; j < 1 << high; j++) {
    for (int i = 0; i < 2; i++) {
      mov(f, elem(points[i], 0), elem(heads[i], j));
      mov(f, copies[i], slice(rows[i], high, top + 1));
    }
    fastp_grow(f, points[0], points[1], copies[0], copies[1], 1, low);
    for (int i = 0; i < 2; i++) mov(f, elem(over, i), elem(copies[i], low));
    fastp_affine(f, points[0], points[1], over, 1);
    if (blind) over_scale(f, points[0], points[1]);
    fastp_flush(f.p);
    for (int k = 0; k < 1 << low; k++) {
      int i = from_ends(k, 1 << low), taken = j << low | i; /* grow sets the bits of the teeth that it takes off */
      write_entry(f.p->c, f.p->memory, s, tables, m, (1 << top) - 1 - taken, points[0].at + i, points[1].at + i);
    }
  }
}

/* kept_start fills the last table with the point (x, n) over z, since SCAN reads all of a table. It uses up z. */
static void kept_start(frame f, const shape *s, uint64_t *tables, vec x, vec n, vec z, int blind) {
  fastp_affine(f, x, n, z, 1);
  if (blind) over_scale(f, x, n);
  fastp_flush(f.p);
  for (int i = 0; i < entries(f.p->c, s, s->count); i++)
    write_entry(f.p->c, f.p->memory, s, tables, s->count, i, x.at, n.at);
}

/* once_table makes the table of a point seen once as U ± V, for the four points U = T5 ± T4 ± T3 and V = T2 ± T1 ± T0,
 * in three levels where grow takes five. tx and tn hold T2, T5, T0, T3, T1, T4, the start, and the (F², F³) of all.
 * The points keep their F, which goes to scale, and wait for write_once at the element returned: U[i] + V[j] at 4j + i,
 * then the differences, then the n of all. */
static int once_table(frame f, vec tx, vec tn) {
  vec t[2] = {tx, tn}, points = take(&f, 64), u[2] = {slice(points, 0, 32), slice(points, 32, 64)}, v[2], halves[2];
  for (int i = 0; i < 2; i++) {
    halves[i] = take(&f, 8);
    v[i] = take(&f, 16);
    mov(f, slice(halves[i], 0, 2), slice(t[i], 0, 2));
  }
  fastp_grow(f, halves[0], halves[1], slice(tx, 2, 8), slice(tn, 2, 8), 2, 2);
  for (int i = 0; i < 2; i++) {
    for (int j = 0; j < 4; j++) {
      mov(f, slice(v[i], 4 * j, 4 * j + 4), elem(halves[i], 2 * j));
      mov(f, elem(u[i], j), elem(halves[i], 2 * j + 1));
    }
    mov(f, slice(u[i], 4, 8), slice(u[i], 0, 4));
    mov(f, slice(u[i], 8, 16), slice(u[i], 0, 8));
  }
  level(f, u[0], u[1], v[0], v[1], slice(tx, 6, 8), slice(tn, 6, 8), 1);
  for (int i = 0; i < 2; i++) {
    mov(f, elem(start, i), elem(t[i], 6));
    mov(f, elem(scale, i), elem(t[i], 7));
  }
  return points.at;
}

void fastp_write_once(const curve *c, uint64_t *memory, uint64_t *tables, int made) {
  for (int k = 0; k < 32; k++) {
    int place = from_ends(k, 32);
    int i = place % 4, j = place / 4 % 4, index = 8 * (3 - i) + (place < 16 ? 7 - j : j);
    write_entry(c, memory, &c->shapes[ONCE], tables, 0, index, made + place, made + 32 + place);
  }
}

/* twice doubles the state in plane n times. */
void fastp_twice(frame f, int n) {
  if (field_of(f.p->c)->last >= TWICE) {
    fastp_emit(f.p, TWICE, n, at(f, plane), 0, 0);
    return;
  }
  fastp_emit(f.p, REPEAT, n, 0, 0, 0);
  fastp_plane_double(f, slice(plane, 4, 12));
  fastp_emit(f.p, NEXT, 0, 0, 0, 0);
}

/* keep copies the state in plane to place i of the runs that plane_leave takes. */
void fastp_keep(frame f, vec x, vec n, vec z, vec h, int i) {
  mov(f, elem(n, i), elem(plane, 4));
  mov(f, elem(z, i), elem(plane, 5));
  mov(f, elem(x, i), elem(plane, 6));
  mov(f, elem(h, i), elem(plane, 7));
}

/* once_from makes the table of ONCE from the states of its six teeth and the start, as keep has left them. The factor in
 * T2 enters as the Z of one more point. It returns what once_table returns. */
int once_from(frame f, vec x, vec n, vec z, vec h, vec over) {
  fastp_plane_leave(f, slice(x, 0, 7), slice(n, 0, 7), slice(z, 0, 7), slice(h, 0, 7));
  mov(f, elem(x, 7), zero);
  mov(f, elem(n, 7), zero);
  fastp_set(f, elem(z, 7), T2);
  fastp_common(f, x, n, z, over);
  mov(f, elem(x, 7), elem(over, 0));
  mov(f, elem(n, 7), elem(over, 1));
  return once_table(f, x, n);
}

/* new_comb makes the tables of the public point P whose state ON_CURVE has left in plane. If blind (always, for a point
 * seen once) they lie over the factor in T2, which is not zero. It returns what once_table returns. */
int fastp_new_comb(program *p, const shape *s, uint64_t *tables, int blind) {
  frame f = {p, plane.at + plane.n};
  vec over = take(&f, 2), shifted = take(&f, s->shift ? 4 : 0);
  if (blind && !s->once) fastp_factor(f);
  for (int m = 0; m < s->count; m++) {
    /* The teeth [2^(columns·v)]P, and behind those of the first table the start 2P, if any, each over its own Z. */
    frame g = f;
    int teeth = first(s, m + 1) - first(s, m), started = m == 0 && (s->join == FROM_START || !s->secret);
    int all = teeth + started, more = s->shift && m == s->count - 1;
    vec x = take(&g, all + 1), n = take(&g, all + 1), z = take(&g, all + 1), h = take(&g, all + 1);
    for (int v = 0; v < teeth - more; v++) {
      if (started && v == 1) {
        twice(g, 1);
        keep(g, x, n, z, h, teeth);
        if (s->columns > 1) twice(g, s->columns - 1);
      } else if (s->shift && m == 0 && v == 1) {
        twice(g, s->shift);
        mov(g, shifted, slice(plane, 4, 8));
        twice(g, s->columns - s->shift);
      } else if (m > 0 || v > 0) {
        twice(g, s->columns);
      }
      keep(g, x, n, z, h, s->once ? once_place[v] : v);
    }
    if (s->once) return once_from(g, x, n, z, h, over);
    if (more) { /* the last table has [2^shift]P as its top tooth */
      mov(g, slice(plane, 4, 8), shifted);
      keep(g, x, n, z, h, teeth - 1);
    }
    fastp_plane_leave(g, slice(x, 0, all), slice(n, 0, all), slice(z, 0, all), slice(h, 0, all));
    fastp_common(g, slice(x, 0, all), slice(n, 0, all), slice(z, 0, all), over);
    kept_table(g, s, tables, m, slice(x, 0, teeth), slice(n, 0, teeth), over, blind);
    if (started) kept_start(g, s, tables, elem(x, teeth), elem(n, teeth), over, blind);
  }
  return 0;
}

/* A sum has rows of points, one for each table of one comb or of two. The digit behind the last names the start. */
static int rows(const shape *s) { return s->count * s->sides; }
static int last(const shape *s) { return s->columns * rows(s); }

/* pick reads the points of a public sum, from the combs a and b. A short loop ahead has many cache misses in flight. */
void fastp_pick(const curve *c, uint64_t *memory, const shape *s, const uint64_t *a, const uint64_t *b) {
  vec r = s->sides == 2 ? result : second; /* the r that curve.c gives to sum; unread if sum had a key */
  int k = s->columns, all = k * rows(s), entry = field_of(c)->entry;
  for (int i = 0; i < rows(s); i++)
    for (int j = 0, m = i % s->count; j < k; j++) {
      uint64_t index = digit(memory, i * k + j) >> 1 & (uint64_t)(entries(c, s, m) - 1);
      const uint64_t *e = (i < s->count ? a : b) + s->at[m] + entry * index;
      for (int l = 0; l < entry; l += 8) __builtin_prefetch(e + l);
      __builtin_prefetch(e + entry - 1);
    }
  for (int i = 0; i < rows(s); i++)
    field_of(c)->pick(memory, (vec){POINTS + i * k, k}, (vec){POINTS + all + i * k, k},
        (i < s->count ? a : b) + s->at[i % s->count], entries(c, s, i % s->count), i * k);
  if (s->join == FROM_START) field_of(c)->pick(memory, elem(r, 0), elem(r, 1), a + s->at[s->count], 1, last(s));
}

/* join sets R ← 2R + T for the columns T = (xs[j], ns[j]) over 1, from the last down. R = (X, N, F², F³), with F = 1
 * unless begun. N is left out unless both. It overwrites xs[−1] and ns[c], which sum has free or is done with. */
void fastp_join(frame f, vec r, vec xs, vec ns, int begun, int both) {
  int c = xs.n;
  vec d = take(&f, 28), s = slice(d, 15, 20), e = elem(s, 1), X = elem(s, 2), w = elem(s, 3), b = elem(s, 4);
  mov(f, elem(xs, -1), zero); /* no column follows the last, */
  mov(f, elem(ns, c), zero);  /* and none goes before the first */
  mov(f, slice(s, 0, 2), slice(r, 2, 4));
  add(f, X, elem(r, 0), zero); /* STEP takes limbs as a sum leaves them */
  add(f, w, elem(r, 1), zero);
  if (begun) mul(f, b, elem(xs, c - 1), elem(r, 2));
  else mov(f, b, elem(xs, c - 1));
  if (field_of(f.p->c)->last >= STEP) {
    fastp_emit(f.p, STEP, c, at(f, d), at(f, xs), at(f, ns));
  } else {
    const vec column[4] = {elem(xs, 0), elem(ns, 0), elem(ns, 1), elem(xs, -1)};
    fastp_emit(f.p, REPEAT, c, 0, 0, 0);
    for (int i = 0; i < 4; i++) fetch(f, elem(d, i), column[i], 1);
    fastp_step(f, s, slice(d, 0, 4));
    fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  }
  mov(f, elem(r, 0), X);
  if (both) {
    mul(f, elem(r, 1), elem(ns, 0), e);
    sub(f, elem(r, 1), w, elem(r, 1));
  }
  mov(f, slice(r, 2, 4), slice(s, 0, 2));
}

static void scan(frame f, const shape *s, int m, vec x, vec n, int digit) {
  fastp_emit(f.p, SCAN, x.n, at(f, x), at(f, n), digit);
  f.p->op[f.p->length] = (uint64_t)s->at[m] | (uint64_t)entries(f.p->c, s, m) << 32;
  f.p->length++;
}

/* look_up makes the digits of the numbers in the slots ua and ub, and reads the points, and a kept start into r, unless
 * they are left to pick. The digits for ua allow for the start if started. */
static void look_up(frame f, const shape *s, int ua, int ub, int started, vec xs, vec ns, vec r) {
  program *p = f.p;
  int c = s->columns;
  fastp_emit(p, WADD, 0, SLOT * WORK, SLOT * ua, SLOT * (started ? s->offset : BARE));
  if (s->sides == 2) fastp_emit(p, WADD, 0, SLOT * (WORK + 1), SLOT * ub, SLOT * BARE);
  for (int i = 0; i < rows(s); i++) {
    int m = i % s->count;
    fastp_emit(p, DIGITS, c, i * c, SLOT * (WORK + i / s->count), first(s, m) | (first(s, m + 1) - 1) << 8);
    if (s->secret) scan(f, s, m, slice(xs, i * c, i * c + c), slice(ns, i * c, i * c + c), i * c);
  }
  if (s->once || s->join != FROM_START) return;
  fastp_emit(p, DIGITS, 1, last(s), SLOT * ONE, 0); /* entry 0, not negated */
  if (s->secret) scan(f, s, s->count, elem(r, 0), elem(r, 1), last(s));
}

/* levels adds n rows of c points, column by column, on one denominator a column and level, until no more than left are
 * left. The sums take the place of the first rows, and over gets the F of each column. */
static void levels(frame f, vec xs, vec ns, int c, int n, int left, vec over) {
  for (int top = n; n > left; n -= n / 2) { /* of an odd number, the row in the middle waits */
    int k = n / 2 * c, o = n * c - k;
    vec by = level(f, slice(xs, 0, k), slice(ns, 0, k), slice(xs, o, o + k), slice(ns, o, o + k), slice(xs, k, o),
        slice(ns, k, o), c);
    if (n == top) mov(f, over, by);
    else mul(f, over, over, by);
  }
}

/* tree adds the n ≥ 3 rows up. The sums take the place of the first row, over one F, and z = (F², F³). */
void tree(frame f, vec xs, vec ns, int c, int n, vec over, vec z) {
  levels(f, xs, ns, c, n, 2, over);
  fastp_last_level(f, slice(xs, 0, c), slice(ns, 0, c), slice(xs, c, 2 * c), slice(ns, c, 2 * c), over, z);
}

/* sum sets r = (X, N, F², F³) to [2a]A + [2b]B for the numbers a and b in the slots ua and ub, and A of shape s. A
 * shape with one side has no B, unless key is the shape of a point seen once: then the columns of A join the lowest of
 * B. N is left out unless both. F is zero if a level or a step failed, which for one point alone takes a = 0
 * (curve.c, shapes). For a public shape the program stops for pick, and goes on at the instruction returned. */
int fastp_sum(program *p, const shape *s, int ua, int ub, vec r, int both, const shape *key) {
  frame f = {p, POINTS};
  int c = s->columns, all = c * rows(s), resume = 0;
  vec points = {f.next, 2 * all}, xs = slice(points, 0, all), ns = slice(points, all, 2 * all), z = slice(r, 2, 4);
  take(&f, points.n + s->once); /* join writes behind the first row */
  vec over = take(&f, s->once ? 0 : c), R = take(&f, 4);
  look_up(f, s, ua, ub, !key && (s->secret || s->join == FROM_START), xs, ns, r);
  if (!s->secret) {
    fastp_emit(p, END, 0, 0, 0, 0);
    resume = p->length;
  }
  if (s->join == TWO_SUMS) {
    levels(f, xs, ns, c, rows(s), 4, over);
    fastp_two_sums(f, xs, ns, c, rows(s) > 4 ? over : none, r, both);
    return resume;
  }
  if (s->join == FROM_TOP) {
    tree(f, xs, ns, c, rows(s), over, z);
    mov(f, elem(R, 0), elem(xs, c - 1));
    mov(f, elem(R, 1), elem(ns, c - 1));
    mov(f, slice(R, 2, 4), one);
    fastp_join(f, R, slice(xs, 0, c - 1), slice(ns, 0, c - 1), 0, both);
    mul(f, z, z, slice(R, 2, 4));
    mov(f, slice(r, 0, 2), slice(R, 0, 2));
    return resume;
  }
  int made = s->once || key; /* the start was made in this call */
  mov(f, slice(R, 0, 2), made ? start : slice(r, 0, 2));
  mov(f, slice(R, 2, 4), one);
  if (!s->once) tree(f, xs, ns, c, rows(s), over, z);
  xs = slice(xs, 0, c);
  ns = slice(ns, 0, c);
  if (key) {
    vec kx = take(&f, key->columns), kn = take(&f, key->columns + 1);
    look_up(f, key, ub, ub, 1, kx, kn, none);
    /* The key's columns are over the F of scale, those of A over that of z. The lowest of both are brought over the
     * product and added, which changes z. R begins over the F of scale alone. */
    over_scale(f, xs, ns);
    mul(f, slice(kx, 0, c), slice(kx, 0, c), elem(z, 0));
    mul(f, slice(kn, 0, c), slice(kn, 0, c), elem(z, 1));
    level(f, xs, ns, slice(kx, 0, c), slice(kn, 0, c), elem(z, 0), elem(z, 1), 1);
    fastp_join(f, R, slice(kx, c, kx.n), slice(kn, c, kx.n), 0, 1);
  }
  if (!s->once) mul(f, slice(R, 0, 2), slice(R, 0, 2), z); /* on the curve where the columns are affine */
  fastp_join(f, R, xs, ns, key != 0, both);
  if (key) mul(f, z, z, scale);
  mul(f, z, s->once ? scale : z, slice(R, 2, 4));
  mov(f, slice(r, 0, 2), slice(R, 0, 2));
  return resume;
}
