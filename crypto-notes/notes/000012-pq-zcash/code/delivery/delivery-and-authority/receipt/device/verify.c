// The device's check of a receipt: the verifier of shared/sealed-cells/reference for one hiding shape with one lane and one level.
// Input: the 44 public words, then the proof. Each word is read once. Nothing here is secret, so tables and branches may depend on the data.
#include "device.h"
#include "tables.h"   // shape, keys, constants and the glue, from run.py
typedef struct { u32 w[6]; } F;   // K[y]/(y^3 + y + 1) over K = GF(2^64)
void fm(F *o, const F *a, const F *b, const F *c), fk(F *o, const F *a, const u32 *k, const F *c);   // o = a b + c
static const F ZERO = {{0}}, ONE = {{1}};
#define FOR(i, n) for (u32 i = 0; i < (n); i++)
#define NI static __attribute__((noinline))
static inline void add(F *o, const F *a) { FOR(i, 6) o->w[i] ^= a->w[i]; }
static inline F sum(const F *a, const F *b) { F o = *a; add(&o, b); return o; }
static inline F not(const F *a) { F o = *a; o.w[0] ^= 1; return o; }
static inline void mul(F *o, const F *a, const F *b) { fm(o, a, b, &ZERO); }
static inline void mad(F *o, const F *a, const F *b) { fm(o, a, b, o); }
static inline u32 zero(const F *a) { u32 x = 0; FOR(i, 6) x |= a->w[i]; return !x; }
static inline void ksq(u32 *o, u32 a, u32 b) {
  u32 p = SPREAD[a & 255] | SPREAD[a >> 8 & 255] << 16, q = SPREAD[a >> 16 & 255] | SPREAD[a >> 24] << 16, r = SPREAD[b & 255] | SPREAD[b >> 8 & 255] << 16, s = SPREAD[b >> 16 & 255] | SPREAD[b >> 24] << 16;
  q ^= s ^ s << 1 ^ s << 3 ^ s << 4; r ^= s >> 29 ^ s >> 28; o[0] = p ^ r ^ r << 1 ^ r << 3 ^ r << 4; o[1] = q ^ r >> 31 ^ r >> 29 ^ r >> 28; }   // bit 31 of s is clear
NI void sq(F *o, const F *a) { u32 b[2]; ksq(o->w, a->w[0], a->w[1]); ksq(b, a->w[2], a->w[3]); ksq(o->w + 2, a->w[4], a->w[5]); o->w[4] = b[0] ^ o->w[2]; o->w[5] = b[1] ^ o->w[3]; }
static inline void times_x(F *a) { for (u32 i = 0; i < 6; i += 2) { u32 t = (i32)a->w[i + 1] >> 31; a->w[i + 1] = a->w[i + 1] << 1 | a->w[i] >> 31; a->w[i] = a->w[i] << 1 ^ (t & 27); } }
static inline F times_y(const F *a) { return (F){{a->w[4], a->w[5], a->w[0] ^ a->w[4], a->w[1] ^ a->w[5], a->w[2], a->w[3]}}; }
NI void eq_table(F *t, const F *r, u32 n, u32 need) { t[0] = ONE; FOR(b, n) { u32 h = 1 << b; FOR(i, h) { F u; mul(&u, t + i, r + b); add(t + i, &u); if (h + i < need) t[h + i] = u; } } }
NI void eq_at(F *o, const F *r, u32 n, u32 p) { *o = ONE; FOR(b, n) { F t = r[b]; t.w[0] ^= ~p >> b & 1; mul(o, o, &t); } }
typedef struct { F lo[16], hi[16]; } split;   // eq over eight variables
static void split_eq(split *s, const F *r) { eq_table(s->lo, r, 4, 16); eq_table(s->hi, r + 4, 4, 16); }
static void at(F *o, const split *s, u32 p) { mul(o, s->lo + p % 16, s->hi + p / 16); }

// The transcript
static const u32 *in; static u32 state[8], cv[8], block[16], lf, step;
static void chunk(const u32 *key, const u32 *head, const u32 *m, u32 n) {   // keyed hash of head (8 words, or none) and n words, up to its last block
  u32 f = B3_KEYED | B3_START, k = 0; copy(cv, key, 32); if (head) copy(block, head, 32), k = 8;
  for (;;) { u32 c = n < 16 - k ? n : 16 - k; copy(block + k, m, 4 * c); m += c; n -= c; k += c; if (!n) break; b3_short(cv, cv, block, 0, B3_LF(64, f)); f = B3_KEYED; k = 0; }
  wipe(block + k, 64 - 4 * k); lf = B3_LF(4 * k, f | B3_END | B3_ROOT); }
static void absorb(const u32 *m, u32 n) { for (u32 c; n; m += c, n -= c) { c = n < 248 ? n : 248; chunk(STEP_KEY[step++], state, m, c); b3_short(state, cv, block, 0, lf); } }
static void take(void *to, u32 n) { copy(to, in, 4 * n); in += n; }
static void words(void *to, u32 n) { take(to, n); absorb(to, n); }
static void more(u32 *o) { b3_short(o, cv, block, 1, lf | B3_WIDE); }
#define elements(to, n) words(to, 6 * (n))
#define challenge(x) copy(x, state, 24)
static F claim;
static void round(F *x) { F h[2]; elements(h, 2); challenge(x); add(&claim, h + 1); fm(&claim, x, h + 1, &claim); fm(&claim, &claim, x, h); }

static F z, xz[14], rl[8], rows[5], rp[9], al[9], mu[3], rho, lam[3], sigma[2], s6, sums[64], lag[64];
static union {
  struct { F v[5][2][32], e[194]; } a;                                   // the block's matrices
  struct { F last[K + 1]; } b;
  struct { F eb[32], ew[28]; split row; } c;
} u;
static split ew; static u32 hankel[2 * (ROWS + 10)];

// v1. A half is 32 bits of a word. C[h][g][d] = sum over i of lag[32h + i] sums[32g + (i + d) mod 32] prices every rotated copy of a half.
NI void product(F *o, const F *a, const F *b, u32 n, F *t) {   // o[0..2n-1] = a b as polynomials
  if (n == 1) { mul(o, a, b); o[1] = ZERO; return; }
  u32 h = n / 2; product(o, a, b, h, t); product(o + n, a + h, b + h, h, t);
  FOR(i, h) t[i] = sum(a + i, a + h + i), t[h + i] = sum(b + i, b + h + i);
  product(t + n, t, t + h, h, t + 2 * n); FOR(i, n - 1) add(t + n + i, o + i), add(t + n + i, o + n + i);
  FOR(i, n - 1) add(o + h + i, t + n + i); }
typedef struct { u16 half[30]; u8 turn[30], n, turned; } form;   // the halves that a state word XORs, each rotated
static void put(form *f, u32 half) { f->half[f->n] = half; f->turn[f->n++] = -f->turned; }
enum { CONTROL = 167, MASKED = 2 * CONTROL, Q0, UNUSED };
NI void dot(F *o, const form *f, F t[2][32], const F *bits) { FOR(i, f->n) { u32 q = f->half[i], d = f->turn[i] + f->turned & 31;
  if (q / 2 != CONTROL) { mad(o, u.a.e + q / 2, &t[q & 1][d]); continue; }
  F s = ZERO; FOR(b, 8) mad(&s, bits + (b - d & 31), sums + 32 * (q & 1) + b); mad(o, u.a.e + CONTROL, &s); } }   // eight bits of the control word
static u32 stored(u32 n) { return n >= 312 ? n - (n - 312) / 6 : n; }
static const u8 G[8][4] = {{0, 4, 8, 12}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 11, 15}, {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}}, PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
static form fs[8];
static void start_forms(void) { FOR(i, 8) fs[i].n = fs[i].turned = 0, put(fs + i, i < 4 ? 356 + i : 328 + i); }
static void enter(u32 n, u32 c, form *f) { if (n >= 312 && n % 6 == 5) put(f, 368 + c - 8), put(f, stored(316 + 6 * (c - 8))); else put(f, stored(n)); }
static void row(F *total, u32 word, F *s) { F w; at(&w, &ew, word); mad(total, &w, s); *s = ZERO; }
NI void block_weight(F *v1) { F (*v)[2][32] = u.a.v, *e = u.a.e, s = ZERO, t, w, a1 = not(al + 1), a2 = not(al + 2), a3 = sum(&a1, al + 2), D, D1;
  F kA[2][2], kC[2][2], kX[2][2], kR[2][2], kO[2][2], kT[2][2], iv[4];
  // C[h] is stored in v[3 + h], where Q[h] will lie
  FOR(h, 2) FOR(g, 2) { F *o = e, *r = e + 64; FOR(i, 32) r[i] = lag[32 * h + (-i & 31)]; product(o, r, sums + 32 * g, 32, v[0][0]); FOR(i, 32) v[3 + h][g][i] = sum(o + i, o + 32 + i); }
  eq_table(e, rl, 8, 194); split_eq(&ew, xz); *v1 = ZERO;
  // the last state of each word, for the rows of the output
  u32 va[4], vc[4][2]; start_forms();
  for (u32 n = 0; n < 336; n += 3) { const u8 *q = G[n / 6 % 8]; form *b = fs + q[1] - 4, *d = fs + q[3] - 8; put(d, va[q[0]] = stored(n + 1)); d->turned += n & 1 ? 8 : 16; enter(n + 2, q[2], b); b->turned += n & 1 ? 7 : 12; }
  FOR(i, 4) vc[i][0] = 368 + i, vc[i][1] = stored(316 + 6 * i);
  FOR(h, 8) { F (*c)[32] = v[3 + h % 2]; t = ZERO;   // t prices word h + 8 of the state
    if (h < 4) FOR(i, 2) mad(&t, e + vc[h][i] / 2, c[vc[h][i] & 1]); else dot(&t, fs + h, c, lag + 32 * (h % 2));
    s = t; mad(&s, e + 184 + h / 2, c[h % 2]); if (h < 4) mad(&s, e + va[h] / 2, c[va[h] & 1]); else dot(&s, fs + h - 4, c, 0);
    row(v1, 180 + h / 2, &s);
    w = sum(e + 180 + h / 2, e + 176 + h / 2); mad(&t, &w, c[h % 2]); mul(&s, &t, al + 2);
    w = ZERO; FOR(i, 32) add(&w, lag + 32 * (h % 2) + i); mul(&w, &w, sums + 63); mul(&w, &w, e + CONTROL); mad(&s, &w, al + 1); row(v1, 187 + h / 2, &s); }
  // selector, adder and AND
  D = sum(v[3][0], v[4][1]); D1 = sum(v[3][0] + 1, v[4][1] + 1); t = sum(sums, sums + 32); mad(&D1, lag + 31, &t); mad(&D1, lag + 63, sums + 32);
  FOR(i, 12) { mul(&t, e + CONTROL, sums + 57 + i / 2); mul(&s, &t, al + 1); t = sum(e + (i < 4 ? 176 + i : 164 + i), e + 180 + i % 4); mul(&t, &t, &D); mad(&s, &t, al + 2); row(v1, 168 + i, &s); }
  mul(&t, e + 188, al + 1); mad(&t, e + 189, al + 2); w = sum(&t, e + 192); mul(&s, &w, &D); row(v1, 186, &s);
  mad(&t, e + 190, &a3); mul(&s, &t, &D); mad(&s, e + 190, &D1); mul(&t, lag + 63, sums); mad(&s, &t, e + 191); row(v1, 184, &s);
  fm(&t, lag, sums, &D); mul(&s, &t, e + 191); mul(&t, lag + 1, sums); mad(&s, &t, e + 190); row(v1, 185, &s);
  // In a sum o = s + y with carries c = s + y + o, the rows i < 31 read y + o, s + o and c_i + c_(i+1), and row 31 reads c_0.
  FOR(h, 2) FOR(g, 2) { F *c = v[3 + h][g], p; mul(kA[h] + g, c, al + 1); kC[h][g] = *c; mul(kX[h] + g, c, &a3);
    fm(&p, lag + 32 * h + 31, sums + 32 * g + 31, c); fm(kR[h] + g, &p, &a2, c + 1); fm(kO[h] + g, &p, &a3, c + 1);
    fm(&p, lag + 32 * h + 31, sums + 32 * g + 30, c + 31); fm(kT[h] + g, &p, &a1, c); fm(&p, lag + 32 * h, &a1, lag + 32 * h + 31); mad(kT[h] + g, &p, sums + 32 * g + 31); }
  FOR(i, 4) { t = w = ZERO; FOR(b, 32) if (B3_IV[i] >> b & 1) { if (b < 31) add(&t, lag + b); add(&w, lag + (b - 1 & 31)); } fm(iv + i, &t, &a2, &w); mul(iv + i, iv + i, sums + 56); }
  FOR(g, 2) { F c0 = v[3][g][0], c1 = v[4][g][0]; FOR(d, 32) { F p0, p1; const F *n0 = d < 31 ? v[3][g] + d + 1 : &c0, *n1 = d < 31 ? v[4][g] + d + 1 : &c1, *x = sums + 32 * g + (d + 31 & 31);
    fm(&p0, lag + 31, x, v[3][g] + d); fm(&p1, lag + 63, x, v[4][g] + d);
    t = sum(v[3][g] + d, &p1); w = sum(&p1, n1); fm(v[0][g] + d, &t, al + 2, &w);   // first half of G: rows n and n + 1 share a word
    mul(v[1][g] + d, v[4][g] + d, al + 2); fm(v[2][g] + d, &p0, &a2, n0); fm(v[3][g] + d, &p0, &a1, n0); fm(v[4][g] + d, &p1, &a1, n1); } }
  FOR(h, 2) { F *l = lag + 32 * h, top = l[31]; l[31] = l[30]; for (u32 i = 30; i; i--) fm(l + i, l + i, &a1, l + i - 1); fm(l, l, &a1, &top); }
  u8 m[16], k[16]; u32 c1[4]; FOR(i, 16) m[i] = i; FOR(i, 4) va[i] = 352 + i; start_forms(); s = ZERO;
#define TERM(q, c) mad(&s, e + (q) / 2, c + ((q) & 1))
  for (u32 n = 0; n < 336; n += 3) { const u8 *q = G[n / 6 % 8]; u32 h = n & 1, x = 336 + m[n / 3 % 16], a = va[q[0]], maj = stored(n), o = stored(n + 1), c = q[2] - 8; form *b = fs + q[1] - 4, *d = fs + q[3] - 8;
    TERM(a, kA[h]); TERM(x, kX[h]); TERM(maj, kC[h]); dot(&s, b, v[h], 0);
    if (h) row(v1, n / 2, &s), dot(&s, b, v[2], 0);
    TERM(a, kR[!h]); TERM(x, kR[!h]); TERM(maj, kT[!h]); TERM(o, kO[!h]);
    if (!h) row(v1, n / 2, &s);
    va[q[0]] = o; put(d, o); d->turned += h ? 8 : 16; dot(&s, d, v[3 + h], lag + 32 * h);
    if (n < 24 && !h) mad(&s, e + CONTROL, iv + c); else TERM(c1[c], kR[h]);
    u32 from = b->n; enter(n + 2, q[2], b); for (u32 i = from; i < b->n; i++) TERM(b->half[i], kO[h]);
    c1[c] = b->half[from]; b->turned += h ? 7 : 12;
    if (h) row(v1, n / 2 + 1, &s);
    if (n % 48 == 45) { FOR(i, 16) k[i] = m[PERM[i]]; copy(m, k, 16); } } }

// v2: the glue, row by row
NI void glue_weight(F *v2, const F *p) { const F *factor[4] = {al + 3, al + 4, mu + 1, al + 5}; F t, s, w, part[4] = {0}; const u16 *g = GLUE;
  eq_table(u.c.eb, p + 8, 5, 32); mul(&t, &ONE, p + 13); FOR(i, 27) mul(u.c.eb + i, u.c.eb + i, &t);   // blocks 32 to 58
  split_eq(&u.c.row, p); FOR(i, 27) at(u.c.ew + i, &u.c.row, 166 + i); split_eq(&u.c.row, xz + 6);
  while (*g != 0xffff) { u32 head = *g++; s = ZERO;   // row, matrix, count; then block, word and kind of coefficient
    for (u32 n = head >> 10; n--;) { u32 x = *g++; mul(&t, u.c.eb + (x & 31), u.c.ew + (x >> 5 & 31)); x >>= 10;
      if (x == 3) mad(&s, &t, (const F *)COEFFICIENT[*g++]); else { while (x--) t = times_y(&t); add(&s, &t); } }
    at(&w, &u.c.row, head & 255); mad(part + (head >> 8 & 3), &w, &s); }
  *v2 = ZERO; FOR(i, 4) mad(v2, part + i, factor[i]); }

static u32 pad_at(u32 n) { return n < 31 ? 97 + n : 160 + n; }
NI u32 verify(void) { F h[6], t, w, x, v1, gamma, r; u32 x8[16] = {1}, root[8], d[24], bad = 0, index[T];
  { u32 p[44], st[20] = {ID}; take(p, 44); chunk(KEY_RC, 0, p, 44); b3_short(st + 12, cv, block, 0, lf); copy(st + 4, REG, 32); chunk(KEY_AGG, 0, st, 20); b3_short(x8 + 2, cv, block, 0, lf); x8[10] = ID; }
  copy(state, START, 32); absorb(x8, 16);
  { u32 head[8 + 2 * (ROWS + 10)]; words(head, 8 + 2 * (ROWS + 10)); copy(root, head, 32); copy(hankel, head + 8, sizeof hankel); } challenge(&rho);
  mu[0] = ONE; mu[1] = rho; FOR(i, 8) sq(mu + 1, mu + 1); sq(mu + 2, mu + 1);
  elements(sums, 63); challenge(&z); s6 = z; FOR(i, 6) sq(&t, &s6), add(&s6, &t); bad |= zero(&s6);
  claim = sums[62]; for (u32 i = 62; i--;) fm(&claim, &claim, &z, sums + i); mul(&claim, &claim, &s6);
  r = rho; FOR(b, 14) { elements(h, 2); challenge(xz + b); F q = b < 6 ? (F){{FIXED[b][0], FIXED[b][1]}} : r; t = sum(&q, xz + b); mad(&claim, &t, h); sq(&t, xz + b); add(&t, &q); mad(&claim, &t, h + 1); if (b >= 6) sq(&r, &r); }
  elements(h, 2); challenge(lam); fm(&t, lam, h + 1, h); mad(&claim, lam, &t);
  elements(h, 6); challenge(al + 1); al[0] = ONE; FOR(i, 7) mul(al + i + 2, al + i + 1, al + 1);
  static const u8 E[3] = {1, 3, 6}; FOR(l, 3) { fm(&t, mu + l, h + 2 * l + 1, al + E[l]); mad(&claim, &t, h + 2 * l); mad(&claim, al + E[l] + 1, h + 2 * l + 1); }
  eq_table(lag, xz, 3, 8); t = ZERO; FOR(i, 6) fk(&t, lag + i, x8 + 2 * i, &t); mad(&claim, &t, al + 8);
  FOR(i, 8) round(rl + i);
  elements(h, 1); challenge(lam + 1); mad(&claim, lam + 1, h);
  elements(sums, 64); challenge(sigma); more(d); copy(sigma + 1, d, 24);
  { F *dz = u.a.e; FOR(i, 64) { dz[i] = z; FOR(b, 6) if (i >> b & 1) dz[i].w[0] ^= CANTOR[b][0], dz[i].w[1] ^= CANTOR[b][1]; }
    lag[0] = ONE; FOR(i, 63) mul(lag + i + 1, lag + i, dz + i); t = dz[63]; for (u32 i = 63; i--;) mul(lag + i, lag + i, &t), mul(&t, &t, dz + i); }
  MARK(1); block_weight(&v1); add(&claim, &v1); MARK(2);
  h[0] = sigma[0]; h[1] = sigma[1]; FOR(i, 32) sq(h + 1, h + 1);
  FOR(j, 64) { t = sums[63]; for (u32 i = 63; i--;) times_x(&t), add(&t, sums + i); mad(&claim, h + j / 32, &t); sq(h + j / 32, h + j / 32); if (j < 63) FOR(i, 64) sq(sums + i, sums + i); }
  MARK(3); FOR(i, 5) round(rows + i);
  elements(h, 2); challenge(lam + 2); fm(&t, lam + 2, h + 1, &claim); fm(&claim, &t, lam + 2, h);
  // the one level: the last row, grinding, and the columns
  words(u.b.last, 6 * K + 2); copy(d, state, 32); more(d + 8); bad |= d[0] & (1 << GRIND) - 1; copy(&gamma, d + 2 * DRAWN, 24);
  F *rw = lag, *salt = lag + 32; u32 *col = (u32 *)sums; b3_state tops; eq_table(rw, rows, 5, ROWS);
  FOR(j, 8) { mul(salt + j, lam + 2, (F *)(hankel + 2 * (ROWS + j))); FOR(i, ROWS) fk(salt + j, rw + i, hankel + 2 * (i + j), salt + j); }
  FOR(i, 8) x8[i] = TREE_KEY[D][i]; b3_init(&tops, x8, B3_KEYED); x = gamma;
  FOR(j, T) { u32 o = GRIND + j * D, n = index[j] = j << D | (u32)(((u64)d[o / 32 + 1] << 32 | d[o / 32]) >> o % 32) & (1 << D) - 1, pair[16], c = 2 * (ROWS + 11);
    take(col, c); col[c] = n; col[c + 1] = 0; chunk(TREE_KEY[0], 0, col, c + 2); b3_short(pair + 8 * (n & 1), cv, block, 0, lf);
    for (u32 i = 1;; i++) { take(pair + 8 * (~n >> (i - 1) & 1), 8); if (i == D) break; b3_short(pair + 8 * (n >> i & 1), TREE_KEY[i], pair, 0, B3_LF(64, B3_KEYED | B3_START | B3_END | B3_ROOT)); }
    b3_update(&tops, pair, 64);
    mul(&t, lam + 2, (F *)(col + 16 + 2 * ROWS)); FOR(i, ROWS) fk(&t, rw + i, col + 16 + 2 * i, &t); FOR(i, 8) fk(&t, salt + i, col + 2 * i, &t);
    mad(&claim, &t, &x); mul(&x, &x, &gamma); }
  b3_final(&tops, x8, 32); bad |= differ(x8, root, 32);
  FOR(i, 9) round(rp + i), bad |= zero(rp + i);
  MARK(4); for (u32 b = 0, n = K; b < 9; b++, n = (n + 1) / 2) FOR(i, (n + 1) / 2) { F *p = u.b.last + 2 * i; t = 2 * i + 1 < n ? sum(p, p + 1) : *p; fm(u.b.last + i, &t, rp + b, p); }
  F folded = u.b.last[0], *p = sums, *a = sums + 14, weight;   // the point reached, and the conjugates of rl and of the block's challenges
  copy(p, rp, 72); copy(p + 3, rows, 120); copy(p + 8, rp + 3, 144); MARK(5); glue_weight(&weight, p); MARK(6);
  eq_at(&t, p + 3, 11, (256 * 32 + 168) / 8); FOR(i, 3) w = sum(xz + i, p + i), w.w[0] ^= 1, mul(&t, &t, &w); mad(&weight, &t, al + 8); FOR(i, 8) mul(&weight, &weight, rl + i);
  F zone = not(p + 13), k2; eq_at(&k2, p + 10, 3, 2); mul(&k2, &k2, &zone);
  copy(a, rl, 192); copy(a + 8, xz + 8, 144); a[14] = not(xz + 13); a[15] = lam[1]; a[16] = sigma[0]; a[17] = sigma[1]; FOR(i, 14) p[i].w[0] ^= 1;
  FOR(j, 64) { t = sum(a + 13, p + 13); mad(&t, &zone, a + 14); for (u32 i = 10; i < 13; i++) w = sum(a + i, p + i), mul(&t, &t, &w);
    mad(&t, a + 15, &k2); FOR(i, 10) w = sum(a + i, p + i), mul(&t, &t, &w);
    mad(&weight, &t, a + 16 + j / 32); FOR(i, 18) if (i != 16 || j < 32) sq(a + i, a + i); }
  MARK(7); split_eq(&ew, rp); at(&t, &ew, 96); mul(&t, &t, rw + (166 >> 3) + 1); mul(&t, &t, lam + 1); mad(&weight, &t, &zone); mul(&weight, &weight, lam + 2);
  // the pads
  F g = ONE; x = z; FOR(b, 6) { t = not(&x); mul(&t, &t, rp + b); t.w[0] ^= 1; mul(&g, &g, &t); sq(&x, &x); }                 // the sum of z^i eq(rp, i) over i < 64
  x = z; w = z; FOR(b, 5) sq(&x, &x), mul(&w, &w, &x); FOR(b, 6) mul(&w, &w, rp + b); add(&g, &w);                              // less the term i = 63
  eq_at(&t, rp + 6, 2, 2); mul(&g, &g, &t); mul(&g, &g, &s6); u32 n = 0;
#define PAD(y) at(&w, &ew, pad_at(n++)), mad(&g, &w, y)
  r = rho; FOR(b, 14) { F q = b < 6 ? (F){{FIXED[b][0], FIXED[b][1]}} : r; t = sum(&q, xz + b); PAD(&t); sq(&t, xz + b); add(&t, &q); PAD(&t); if (b >= 6) sq(&r, &r); }
  PAD(lam); sq(&t, lam); PAD(&t); FOR(l, 3) FOR(i, 2) mul(&t, lam, al + E[l] + i), PAD(&t);
  FOR(i, 13) { const F *y = i < 8 ? rl + i : rows + i - 8; if (i == 8) PAD(lam + 1); mul(&g, &g, y); at(&w, &ew, pad_at(n++)); add(&g, &w); sq(&t, y); add(&t, y); PAD(&t); }
  mad(&weight, &g, &zone); x = gamma;
  FOR(j, T) { u32 s[2] = {0}, q[2]; FOR(b, D + 5) if (index[j] >> b & 1) s[0] ^= CANTOR[b][0], s[1] ^= CANTOR[b][1];
    t = x; FOR(b, 9) { w = not(rp + b); fk(&w, rp + b, s, &w); mul(&t, &t, &w); ksq(q, s[0], s[1]); s[0] ^= q[0]; s[1] ^= q[1]; }
    add(&weight, &t); mul(&x, &x, &gamma); }
  mad(&claim, &folded, &weight); return bad | !zero(&claim); }
void _start(void) { MARK(0); in = (const u32 *)HOST; u32 bad = verify(); COUNT(!bad); COUNT((u32)in - (u32)HOST); MARK(99); }
