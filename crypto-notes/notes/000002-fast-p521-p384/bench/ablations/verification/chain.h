/* Verification on one chain of doublings and mixed additions, for chains.c, which includes curve.c before this file.
 * All data is public. A function that returns UNKNOWN leaves the verdict to the calls of fastp.h. */

/* The state of the chain is X, N, Z, U, V, F (catalogue, dbl-tangent-uvf-4m3s), placed so that rounds need few moves. */
enum { U = 16, Y, Z, GIVEN, V, B1, B2, B3, G2, X, L, P3, S0, S1, S2, S3, R0, R1, R2, R3, F, D, T, E, OWN = 48 };
enum { MOST_OWN = 32, G_AT = OWN + 2 * MOST_OWN, MOST_G = 96, STEPS = 200, G_TEETH = 8, MARK = 500 };
#define AT(i) ((vec){i, 1})
#define ADD_(d, a, b) add(f, AT(d), AT(a), AT(b))
#define SUB_(d, a, b) sub(f, AT(d), AT(a), AT(b))

/* products sets d[i] = a[i]·b[i] for runs of g elements: with lanes in one instruction, on factors gathered from places
 * ra and rb on and with results from rd on, and else one by one from the last. */
static void products(frame f, int n, int g, int ra, int rb, int rd, const int *d, const int *a, const int *b) {
  if (field_of(f.p->c)->unit > 1) {
    for (int i = n - 1; i >= 0; i--) fastp_linear(f, a[i] == b[i] ? SQR : MUL, (vec){d[i], g}, (vec){a[i], g}, (vec){b[i], g});
    return;
  }
  int by = g == 1;
  for (int i = 1; i < n; i++) by &= b[i] == b[0];
  for (int i = 0, k; i < 2 * n - by * n; i += k) {
    int from = i < n ? a[i] : b[i - n], to = i < n ? ra + g * i : rb + g * (i - n);
    for (k = 1; g == 1 && (i + k) % n && (i < n ? a : b - n)[i + k] == from;) k++;
    if (from == to && k > 1) k = 1;
    if (from != to) mov(f, ((vec){to, g * k}), ((vec){from, g}));
  }
  fastp_linear(f, by ? MULBY : MUL, (vec){rd, n * g}, (vec){ra, n * g}, (vec){by ? b[0] : rb, by ? 1 : n * g});
  for (int i = 0; i < n; i++)
    if (d[i] != rd + g * i) mov(f, ((vec){d[i], g}), ((vec){rd + g * i, g}));
}
#define LIST(...) ((const int[]){__VA_ARGS__})

/* doubling turns R into −2R. */
static void doubling(frame f) {
  products(f, 3, 1, U, V, U, LIST(U, Y, Z), LIST(U, Y, Z), LIST(V, Y, Y)); /* U·V, g = N², Z */
  ADD_(T, U, Y), SUB_(L, T, F);
  products(f, 3, 1, G2, S0, R0, LIST(R0, R1, R2), LIST(Y, X, L), LIST(Y, Y, L)); /* g², v = X·g, L² */
  ADD_(T, R1, R1), SUB_(X, R2, T), ADD_(T, T, R1), SUB_(D, R2, T);
  fastp_linear(f, MUL, AT(F), AT(L), AT(D));
  ADD_(T, F, F), ADD_(Y, T, R0), ADD_(U, D, Y), ADD_(T, D, L), SUB_(V, T, Y);
}

/* addition turns R into −(R + T) for T = (x, GIVEN), as madd-tangent-neg-7m4s with Z' = 2hZ as a product. */
static void addition(frame f, int x) {
  products(f, 2, 1, Z, 0, S0, LIST(S0, S1), LIST(Z, GIVEN), LIST(Z, Z));
  products(f, 2, 1, S1, 0, S1, LIST(S1, S2), LIST(S1, x), LIST(S0, S0));
  SUB_(S1, S1, Y), SUB_(S2, S2, X), ADD_(B2, Z, Z); /* r, h */
  products(f, 3, 1, S1, V, R0, LIST(R0, R1, Z), LIST(S1, S2, S2), LIST(S1, S2, B2));
  ADD_(R1, R1, R1), ADD_(R1, R1, R1);
  products(f, 2, 1, G2, 0, G2, LIST(G2, X), LIST(S2, X), LIST(R1, R1)); /* J, W */
  ADD_(T, X, X), ADD_(T, T, X), ADD_(T, T, G2), SUB_(E, R0, T);
  ADD_(X, X, E), ADD_(V, Y, E), SUB_(B1, S1, G2);
  products(f, 2, 1, R0, V, R0, LIST(R0, R1), LIST(G2, E), LIST(V, B1)); /* c, d */
  ADD_(Y, R0, R1), ADD_(Y, Y, Y), SUB_(U, E, Y), ADD_(T, E, Y), SUB_(V, T, S1), SUB_(F, zero.at, R1);
}

/* odd_multiples checks count points, in the slots from WORK on, against 4b in T3, and writes their odd multiples by co-Z
 * additions of the double (chapter 3): x of entry i of point j at OWN + count·i + j, the n behind all x, over scale. */
static void odd_multiples(program *p, int count, int size) {
  frame f = begin(p);
  int g = count, all = g * size, x = OWN, n = x + all, w = n + all, t = w + all;
  int a = t + all, b = a + 4 * g, r = b + 4 * g, dx = r + 4 * g, dn = dx + g, h = dn + g, m = h + g, z = m + g, s = z + g;
#define RUN_(i) ((vec){i, g})
  for (int j = 0; j < g; j++) fastp_set(f, AT(x + j), WORK + 2 * j), fastp_set(f, AT(n + j), WORK + 2 * j + 1);
  fastp_set(f, AT(T), T3), ADD_(D, one.at, one.at), ADD_(D, D, one.at);
  add(f, RUN_(z), RUN_(n), RUN_(n)), mov(f, RUN_(s), AT(D)), mov(f, RUN_(m), AT(T));
  products(f, 2, g, a, b, r, LIST(r, r + g), LIST(x, z), LIST(x, z)); /* x², g = (2y)² */
  add(f, RUN_(h), RUN_(r), RUN_(r)), add(f, RUN_(h), RUN_(h), RUN_(r)), sub(f, RUN_(h), RUN_(h), RUN_(s)); /* L */
  sub(f, RUN_(r), RUN_(r), RUN_(s)), sub(f, RUN_(m), RUN_(r + g), RUN_(m));
  products(f, 4, g, a, b, r, LIST(x, r, n, dx), LIST(r + g, r, r + g, h), LIST(x, x, r + g, h));
  for (int i = 0; i < 2; i++) add(f, RUN_(r), RUN_(r), RUN_(r));
  sub(f, RUN_(m), RUN_(m), RUN_(r)), all_zero(f, RUN_(m)), fastp_get(f, T3, AT(m));
  add(f, RUN_(s), RUN_(x), RUN_(x)), sub(f, RUN_(dx), RUN_(dx), RUN_(s)); /* over 2y, P = (x·g, g²), 2P = (dx, dn) */
  sub(f, RUN_(s), RUN_(x), RUN_(dx)), mul(f, RUN_(s), RUN_(s), RUN_(h));
  add(f, RUN_(s), RUN_(s), RUN_(s)), sub(f, RUN_(dn), RUN_(s), RUN_(n));
  for (int i = g; i < all; i += g) { /* the denominator grows by 2h, of which w and t get the square and the cube */
    sub(f, RUN_(h), RUN_(x + i - g), RUN_(dx)), add(f, RUN_(h), RUN_(h), RUN_(h)), sub(f, RUN_(m), RUN_(n + i - g), RUN_(dn));
    products(f, 3, g, a, b, r, LIST(w + i, s, z), LIST(h, m, h), LIST(h, m, z));
    products(f, 3, g, a, b, r, LIST(dx, r + g, t + i), LIST(dx, x + i - g, h), LIST(w + i, w + i, w + i));
    add(f, RUN_(r + g), RUN_(r + g), RUN_(dx)), sub(f, RUN_(x + i), RUN_(s), RUN_(r + g));
    sub(f, RUN_(s), RUN_(dx), RUN_(x + i)), add(f, RUN_(m), RUN_(m), RUN_(m));
    products(f, 2, g, a, b, r, LIST(dn, s), LIST(dn, m), LIST(t + i, s));
    sub(f, RUN_(n + i), RUN_(s), RUN_(dn));
  }
  if (g > 1) { /* each point takes the denominators of the others too */
    f.next = s + g, cofactors(f, RUN_(h), AT(m), RUN_(z)), mov(f, AT(z), AT(m));
    sqr(f, RUN_(dx), RUN_(h)), mul(f, RUN_(dn), RUN_(dx), RUN_(h));
    products(f, 4, g, a, b, r, LIST(x + all - g, n + all - g, w + all - g, t + all - g),
        LIST(x + all - g, n + all - g, w + all - g, t + all - g), LIST(dx, dn, dx, dn));
  }
  for (int i = all - 2 * g; i >= 0; i -= g)
    products(f, i ? 4 : 2, g, a, b, r, LIST(x + i, n + i, w + i, t + i), LIST(x + i, n + i, w + i, t + i),
        LIST(w + i + g, t + i + g, w + i + g, t + i + g));
  sqr(f, elem(scale, 0), AT(z)), mul(f, elem(scale, 1), elem(scale, 0), AT(z));
  fastp_emit(p, END, 0, 0, 0, 0);
}

/* The chain is written from two pieces, which are copied; of the second, one word names x. */
static struct { uint64_t doubling[32], addition[48]; int doublings, additions, x; } pieces;
static void cut_pieces(const curve *c) {
  program p = {c, pieces.doubling, 0, 0, 0}, q = {c, pieces.addition, 0, 0, 0};
  doubling((frame){&p, 0}), addition((frame){&q, 0}, MARK);
  pieces.doublings = p.length, pieces.additions = q.length;
  for (pieces.x = 0; (pieces.addition[pieces.x] >> 32 & 65535) != (uint64_t)(FIELD_AT + MARK * field_of(c)->unit);) pieces.x++;
}

/* The state holds R or −R, and turned says which. */
static int turned;
static void doublings(frame f, int k) {
  turned ^= k & 1;
  for (int n; k > 0; k -= n) {
    n = k < 255 ? k : 255;
    fastp_emit(f.p, REPEAT, n, 0, 0, 0);
    memcpy(f.p->op + f.p->length, pieces.doubling, sizeof pieces.doubling), f.p->length += pieces.doublings;
    fastp_emit(f.p, NEXT, 0, 0, 0, 0);
  }
}

/* plus adds ±(x, n), or begins with it. The points are affine on the curve with a = −3F⁴ for scale = (F², F³). */
enum { GOES_ON, BEGINS, ENDS };
static void plus(frame f, int x, int n, int negated, int where) {
  if (where == BEGINS) turned = 0;
  if (negated != turned) SUB_(where == BEGINS ? Y : GIVEN, zero.at, n);
  else mov(f, AT(where == BEGINS ? Y : GIVEN), AT(n));
  if (where == ENDS) { /* no addition: T1 is zero if the sum would vanish (catalogue, test-opposite) */
    sqr(f, AT(S0), AT(Z)), mul(f, AT(S1), AT(GIVEN), AT(Z)), mul(f, AT(S1), AT(S1), AT(S0)), mul(f, AT(S2), AT(x), AT(S0));
    ADD_(S1, S1, Y), SUB_(S2, S2, X), both_zero(f, AT(S1), AT(S2)), fastp_get(f, T1, AT(S1));
    return;
  }
  if (where == BEGINS) {
    mov(f, AT(X), AT(x)), mov(f, AT(V), AT(x)), mov(f, AT(Z), one), ADD_(U, X, X), ADD_(U, U, X);
    sqr(f, AT(F), AT(Y)), sqr(f, AT(T), elem(scale, 0)), ADD_(D, T, T), ADD_(D, D, T), ADD_(F, F, D), SUB_(F, F, zero.at);
    return;
  }
  uint64_t *to = f.p->op + f.p->length;
  memcpy(to, pieces.addition, sizeof pieces.addition), f.p->length += pieces.additions;
  to[pieces.x] += (uint64_t)((int64_t)(x - MARK) * field_of(f.p->c)->unit) << 32;
  turned ^= 1;
}

/* leave sets result, with F² in T3. F is zero if an addition has failed. */
static void leave(frame f) {
  if (turned) sub(f, elem(result, 1), zero, AT(Y));
  else mov(f, elem(result, 1), AT(Y));
  mov(f, elem(result, 0), AT(X)), sqr(f, elem(result, 2), AT(Z)), mul(f, elem(result, 3), elem(result, 2), AT(Z));
  mul(f, slice(result, 2, 4), slice(result, 2, 4), scale), fastp_get(f, T3, elem(result, 2));
  fastp_emit(f.p, END, 0, 0, 0, 0);
}

/* A step adds ±(2·index + 1)·2^place times the point of a table. The first tables are made in the call. Unless G has its
 * comb, tables 2 and 3 are those of G and G' = [2^h]G. Scalars have a sign, as in public.h. */
typedef struct { int place, table, index, negated; } step;
static int fault, unchecked; /* of the tests */
static int planted(step *s, int n, int size);

static uint64_t bits_from(const uint64_t *x, int k) { return k < 512 ? bits_at(x, k) : k < 576 ? x[8] >> (k - 512) : 0; }

/* split moves the bits of x from place h on to high. */
static void split(uint64_t *x, uint64_t *high, int h) {
  for (int i = 0; i < 9; i++) high[i] = bits_from(x, h + 64 * i);
  for (int i = h / 64; i < 9; i++) x[i] &= i == h / 64 ? ((uint64_t)1 << h % 64) - 1 : 0;
}

/* recode writes the steps from the lowest place up, by sliding windows. It is not trusted. */
static int recode(step *s, uint64_t k[4][9], const int *size) {
  uint64_t x[4][9], carry[4] = {0};
  int place[4], n = 0;
  for (int t = 0; t < 4; t++) {
    memcpy(x[t], k[t], 72);
    if (negative(k[t])) negate(x[t]);
    place[t] = -1;
  }
  for (int t = 0, from = 0, begun = 0; n < STEPS; begun++) {
    if (begun < 4) t = begun, from = 0;
    uint64_t differ = 0; /* the next place of table t is where its bits differ from the carry */
    while (from < 576 && !(differ = bits_from(x[t], from) ^ -carry[t])) from += 64;
    place[t] = differ ? from + __builtin_ctzll(differ) : 999;
    if (begun < 3) continue;
    for (int i = t = 0; i < 4; i++)
      if (place[i] < place[t]) t = i;
    if (place[t] == 999) break;
    uint64_t digit = (bits_from(x[t], place[t]) & (uint64_t)(4 * size[t] - 1)) + carry[t];
    carry[t] = digit > (uint64_t)(2 * size[t]);
    if (carry[t]) digit = (uint64_t)(4 * size[t]) - digit;
    s[n++] = (step){place[t], t, (int)digit / 2, (int)carry[t] ^ negative(k[t])};
    from = place[t] + __builtin_ctz((unsigned)size[t]) + 2;
  }
  return n;
}

/* checked is checkSteps of Steps.lean, with the room of this program: places do not fall, indices lie in their tables,
 * and the digits of each table add up to its scalar. The sums stay below 2^575 in size. */
enum { IN_ORDER = 1, IN_TABLE, SUM_RIGHT, PAIR_RIGHT, NOT_ZERO };
static int checked(const step *s, int n, uint64_t k[4][9], const int *size) {
  uint64_t sums[4][2][9] = {{{0}}};
  int of_g = 0;
  for (int i = 0; i < n; i++) {
    if ((unsigned)s[i].place > 540 || (unsigned)s[i].table > 3 || (unsigned)s[i].negated > 1) return 0;
    if (i && s[i].place < s[i - 1].place && unchecked != IN_ORDER) return 0;
    if ((unsigned)s[i].index >= (unsigned)size[s[i].table] && unchecked != IN_TABLE) return 0;
    uint64_t *sum = sums[s[i].table][s[i].negated];
    u128 carry = (u128)(2 * s[i].index + 1) << s[i].place % 64;
    for (int j = s[i].place / 64; carry && j < 9; j++, carry >>= 64) sum[j] = (uint64_t)(carry += sum[j]);
    of_g += s[i].table > 1;
  }
  for (int t = 0; t < 4 && unchecked != SUM_RIGHT; t++) {
    fastp_sub(sums[t][0], sums[t][0], sums[t][1]);
    if (memcmp(sums[t][0], k[t], 72)) return 0;
  }
  return n > 0 && of_g <= MOST_G;
}

/* What a curve needs besides: the tables of G and G', and the fixed programs. */
enum { SLIDING, FIXED_PLACES, SCANNED };
typedef struct { int points, size, chain, comb, to_zero; } calling; /* comb: G is added by its comb; to_zero: see plus */
static struct {
  uint64_t g[2][22 * ((1 << G_TEETH) / 2 + 1)], tables[3][3][2400], columns[6000], scanned[9000], secret_g[2000], offset[9];
  uint64_t written[STEPS * 84 + 64], own[32 * 22];
} kept;
static int half(const curve *c) { return 3 * columns_once(c); }
static int fives(const curve *c) { return (half(c) + 5) / 5; }

static void slide(const curve *c, memory *m, const step *s, int n, calling how) {
  program p = {c, kept.written, 0, 0, 0};
  frame f = {&p, 0};
  int picked = 0;
  for (int i = 0; i < n; i++) picked += s[i].table >= how.points;
  mul(f, ((vec){G_AT, picked}), ((vec){G_AT, picked}), elem(scale, 0));
  mul(f, ((vec){G_AT + MOST_G, picked}), ((vec){G_AT + MOST_G, picked}), elem(scale, 1));
  for (int i = n - 1; i >= 0; i--) {
    int x = OWN + how.points * s[i].index + s[i].table, y = x + how.points * how.size;
    if (s[i].table >= how.points) {
      x = G_AT + --picked, y = x + MOST_G, m->w[DIGITS_AT] = 2 * (uint64_t)s[i].index;
      field_of(c)->pick(m->w, AT(x), AT(y), kept.g[s[i].table - 2], (1 << G_TEETH) / 2, 0);
    }
    plus(f, x, y, s[i].negated, i == n - 1 ? BEGINS : i || !how.to_zero ? GOES_ON : ENDS);
    if (i || !how.to_zero) doublings(f, s[i].place - (i ? s[i - 1].place : 0));
  }
  leave(f);
  execute(c, p.op, m, 0, 0, 0, 0);
}

/* fixed_chain writes the chain over columns at fixed places, width doublings apart. */
static void fixed_chain(frame f, vec xs, vec ns, int width) {
  for (int j = xs.n - 1; j >= 0; j--) {
    plus(f, xs.at + j, ns.at + j, 0, j == xs.n - 1 ? BEGINS : GOES_ON);
    if (j) doublings(f, width);
  }
  leave(f);
}

/* at_fixed_places gives the odd scalars of tables 0 and 1 an odd digit at every fifth place, and sums the columns first. */
static void at_fixed_places(const curve *c, memory *m, uint64_t k[4][9]) {
  int count = fives(c), entry = field_of(c)->entry;
  uint64_t power[9] = {0};
  set_bit(power, 5 * count);
  for (int i = 0; i < 32; i++) field_of(c)->table(m->w, AT(OWN + i), AT(OWN + 32 + i), kept.own + i % 2 * 16 * entry, i / 2, 16, 0);
  for (int t = 0; t < 2; t++) {
    signs(k[t], power);
    for (int j = 0; j < count; j++) {
      uint64_t bits = bits_at(k[t], 5 * j) & 31, d = bits & 16 ? 2 * (bits & 15) : 2 * (15 - bits) + 1;
      m->w[DIGITS_AT + j / 4] = (j % 4 ? m->w[DIGITS_AT + j / 4] : 0) | d << j % 4 * 16;
    }
    field_of(c)->pick(m->w, (vec){OWN + count * t, count}, (vec){OWN + count * (2 + t), count}, kept.own + t * 16 * entry, 16, 0);
  }
  execute(c, kept.columns, m, 0, 0, 0, 0);
}

static void prepare(const fastp_curve *storage, const fastp_extra *e, fastp_work *w) {
  const curve *c = (const curve *)storage;
  memory *m = memory_of(c, w);
  uint8_t both[2 * 132];
  shape odd = {1, G_TEETH, 1, 0, 1, 0, 0, {0, field_of(c)->entry << (G_TEETH - 1), field_of(c)->entry * ((1 << G_TEETH) / 2 + 1)}, 0, 0, 0};
  set_generator(c, m, T0);
  fastp_store(both, SLOT_AT(m, T0), c->size, ~(uint64_t)0), fastp_store(both + c->size, SLOT_AT(m, T1), c->size, ~(uint64_t)0);
  fastp_multiples(storage, e, w, both, both, 2);
  for (int i = 0; i < 2; i++) comb_of_bytes(c, memory_of(c, w), &odd, kept.g[i], both + 2 * c->size * i, 0);
  cut_pieces(c);
  for (int points = 1; points <= 3; points++)
    for (int i = 0; points << i <= 4; i++) odd_multiples(&(program){c, kept.tables[points - 1][i], 0, 0, 0}, points, 8 << i);

  int k = fives(c);
  program p = {c, kept.columns, 0, 0, 0};
  frame f = {&p, OWN + 4 * k};
  vec xs = {OWN, k}, ns = {OWN + 2 * k, k};
  level(f, xs, ns, (vec){OWN + k, k}, (vec){OWN + 3 * k, k}, elem(scale, 0), elem(scale, 1), 1);
  fixed_chain(f, xs, ns, 5);

  k = columns_once(c); /* in constant time: windows of six bits, as windows.c has them, and the secret comb of G */
  p = (program){c, kept.scanned, 0, 0, 0};
  xs = (vec){OWN, k}, ns = (vec){OWN + 88, k};
  word_op(&p, WADD, 0, WORK, T1, WORK);
  for (int j = 0; j < k; j++) fastp_emit(&p, DIGITS, 1, j, SLOT * WORK + 6 * j / 64, 6 * j % 64 | (6 * j % 64 + 5) << 8);
  fastp_emit(&p, SCAN, k, FIELD_AT + xs.at * field_of(c)->unit, FIELD_AT + ns.at * field_of(c)->unit, 0);
  p.op[p.length++] = (uint64_t)32 << 32;
  fixed_chain(f, xs, ns, 6);
  memset(kept.offset, 0, 72), set_bit(kept.offset, 6 * k);
  fastp_sub(kept.offset, kept.offset, c->constants + SLOT * N), shift_right(kept.offset, 1);
  p = (program){c, kept.secret_g, 0, 0, 0};
  fastp_sum(&p, &c->shapes[SECRET], T2, T2, second, 1, 0);
  join_points(f);
  fastp_emit(&p, END, 0, 0, 0, 0);
}

/* sum_of sets result to the sum of the points times k and [g]G for g/2 in T2. It returns DIFFERENT if a point is not on the
 * curve. */
static int sum_of(const curve *c, memory *m, calling how, const uint8_t *const *points, uint64_t k[4][9]) {
  for (int j = 0; j < how.points; j++) set_point(c, m, WORK + 2 * j, points[j]);
  for (int j = 0; j < 2 * how.points; j++)
    if (!under(SLOT_AT(m, WORK + j), SLOT_AT(m, P))) return DIFFERENT;
  memcpy(SLOT_AT(m, T3), c->b, 72);
  execute(c, kept.tables[how.points - 1][how.size / 16], m, 0, 0, 0, 0);
  if (!is_zero(SLOT_AT(m, T3))) return DIFFERENT;
  if (how.chain == SCANNED) {
    for (int i = 0; i < 32; i++) field_of(c)->table(m->w, AT(OWN + i), AT(OWN + 32 + i), m->tables, i, 32, 1);
    memcpy(SLOT_AT(m, WORK), kept.offset, 72);
    execute(c, kept.scanned, m, m->tables, 0, 0, 0);
    if (execute(c, kept.secret_g, m, c->store + c->base[SECRET], 0, 0, 0)) return UNKNOWN;
  } else if (how.chain == FIXED_PLACES) {
    at_fixed_places(c, m, k);
  } else {
    step s[STEPS];
    int size[4];
    for (int t = 0; t < 4; t++) size[t] = t < how.points ? how.size : t > 1 && !how.comb ? (1 << G_TEETH) / 2 : 0;
    if (!how.comb) {
      fastp_add(k[2], SLOT_AT(m, T2), SLOT_AT(m, T2));
      fastp_reduce(k[2], k[2], SLOT_AT(m, N));
      if (how.points == 2) split(k[2], k[3], half(c));
    }
    int n = recode(s, k, size);
    if (fault) n = planted(s, n, how.size);
    if (!checked(s, n, k, size) || n <= how.to_zero) return UNKNOWN;
    slide(c, m, s, n, how);
  }
  if (how.comb && how.chain != SCANNED) {
    run(c, ONCE_G, m, 0, 0, 0, 0);
    fastp_pick(c, m->w, &c->shapes[ALONE], c->store + c->base[PUBLIC], c->store + c->base[PUBLIC]);
    if (run(c, ONCE_G_SUM, m, 0, 0, 0, 0)) return UNKNOWN;
  }
  return is_zero(SLOT_AT(m, T3)) && unchecked != NOT_ZERO ? UNKNOWN : SAME;
}

/* by_chain verifies an ECDSA signature under A, which [2^h]A follows if the call has two points. */
static int by_chain(const curve *c, fastp_work *w, calling how, const uint8_t *A, const uint8_t *digest, size_t length,
    const uint8_t *signature) {
  memory *m = memory_of(c, w);
  uint64_t k[4][9] = {{0}};
  if (scalars(c, m, digest, length, signature)) return DIFFERENT;
  fastp_add(k[0], SLOT_AT(m, T1), SLOT_AT(m, T1));
  fastp_reduce(k[0], k[0], SLOT_AT(m, N));
  if (how.points == 2) split(k[0], k[1], half(c));
  int outcome = sum_of(c, m, how, (const uint8_t *[]){A, A + 2 * c->size}, k);
  return outcome == SAME ? compare(c, m) : outcome;
}

/* by_halves compares [2·k1]G + [2·k2]A with R as half_size of public.h does. With G on the chain the sum is to vanish.
 * With three points the third is [2^t]A for a third t of the length, and u has two thirds. */
static int by_halves(const curve *c, const fastp_extra *e, memory *m, calling how, const uint8_t *A, const uint8_t *R,
    const uint8_t *third, const uint64_t *k1, const uint64_t *k2) {
  const uint8_t *points[3] = {A, R, third};
  const uint64_t *n = SLOT_AT(m, N);
  uint64_t u[2][9], v[2][9] = {{0}, {1}}, k[4][9] = {{0}}, twice_k2[9], size[9], *g = SLOT_AT(m, T2);
  fastp_add(twice_k2, k2, k2), fastp_reduce(twice_k2, twice_k2, n);
  memcpy(u[0], n, 72), memcpy(u[1], twice_k2, 72);
  shorten(u, v, (how.points + 1) * columns_once(c));
  if (fault == PAIR_RIGHT) u[1][0] ^= 2;
  memcpy(k[0], u[1], 72), memcpy(k[1], v[1], 72), memcpy(size, v[1], 72), memcpy(g, k1, 72);
  negate(k[1]);
  if (negative(size)) negate(size), opposite(c, twice_k2), opposite(c, g);
  if (length_of(size) >= 5 * fives(c) || length_of(k[0]) > (how.points + 1) * columns_once(c) || !(odd(size) | odd(k[0]))) return UNKNOWN;
  fastp_mul(size, SLOT_AT(m, RR), n, c->words), fastp_mul(twice_k2, size, n, c->words), fastp_mul(g, size, n, c->words);
  if (memcmp(twice_k2, k[0], 72) && unchecked != PAIR_RIGHT) return UNKNOWN;
  if (how.points == 3) split(k[0], k[2], 2 * columns_once(c));
  if (how.to_zero) {
    int outcome = sum_of(c, m, how, points, k);
    return outcome == SAME ? !is_zero(SLOT_AT(m, T1)) : outcome;
  }
  int grown = odd(k[0]) ? odd(k[1]) ? 2 : 1 : 0;
  if (grown < 2) k[grown][0] |= 1;
  else fastp_add(size, n, SLOT_AT(m, ONE)), shift_right(size, 1), fastp_add(g, g, size), fastp_reduce(g, g, n);
  int outcome = sum_of(c, m, how, points, k);
  if (outcome != SAME) return outcome;
  if (grown == 2) set_generator(c, m, T0);
  else set_point(c, m, T0, grown ? R : A);
  return equal_to(c, e, m);
}
