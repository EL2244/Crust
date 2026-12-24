// The device signer: two runs from the seed, and a gate that sends what they agree on. T is the number of opened columns.
#include "signer.h"
#include "field.h"
#include "tables.h"
#include "hash.h"
enum { KP = T + 19, H0 = T + 1, Z0 = T + 9, REPLY = 4 * (32 * T + 7 * KP + 166 + 2 * KP + T * (16 + 4 * SIBLINGS)) * 2, CHUNKS = (REPLY + 511) / 512 };
enum { GAVE_UP = 1, TRACE, CLAIM, GATE };
#ifndef PHASE
#define PHASE(n) MARK(10 + 20 * run + (n))
#endif
#ifndef TRIES
#define TRIES(n)   // for tests: reports the length of a search
#endif
#ifndef CHALLENGE
#define CHALLENGE(o)   // for tests: spoils a challenge before it is tested
#endif
#ifndef BEFORE
#define BEFORE   // for tests: runs before signing
#endif
#ifndef CHECKS
#define CHECKS 1   // 0, for tests: no trace check and no check of (V1)
#endif
// ---- memory. The rounds and the opening's messages reuse the space of the committed rows and of the transform.
typedef u32 slot[4];
struct rounds { u64 W[18][16]; E G[18];   // the data and zone columns
  union { u64 R[7 * KP];
    struct { E a[128], b[128], er[64]; union { struct { E A[64], B[64]; }; }; };
    struct { E A2[64], B2[64], tmp[128]; };
    struct { E gam[13][32], er5[64]; };
    struct { E xt[64][4], lam[64], x1[64], pad_, er6[64]; };
    struct { E om[18][16]; E c[64], t0[64], t1[64]; }; }; };
struct small { slot x[64]; E ta[6], rho[6], rq[6], s[7], r[7], sg[6], u[4], th[7], ab[2], claim, la, cross[2];
  union { struct { E lo[32], X[32], edge[24], hi[4]; u32 words[56]; }; struct { E pair[13][2][4]; }; struct { E e[55], bw[18], tm[32]; }; struct { E wv[18], eu[16], Y[KP + 8]; }; }; };
struct arena { union { sliced coef[KP]; struct rounds r; }; union { sliced buf[16]; struct small s; }; };
_Static_assert(sizeof(struct rounds) <= 256 * KP && sizeof(struct small) <= 4096, "overlay");
u32 signer_work[sizeof(struct arena) / 4] __attribute__((aligned(256))); const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define A_ ((struct arena *)signer_work)
#define R_ (&A_->r)
#define S_ (&A_->s)
static u32 path[8];   // latched once, like the seed, the message and the randomness, which the caller holds
static struct { u32 m_rnd[16], ask_cs[16], ak_beta[16], kc[8], first[8]; E tied[7];   // one run's inputs, keys, trace hash and tied pads
  u32 tag[8], chunk[128], words[64]; u64 lane[32]; digest low[9], high[9]; } V;
static u32 tags[CHUNKS][4], run, held, chunks; static u32 escape[10];
u32 arm(u32 *) __attribute__((returns_twice)); void leave(u32 *, u32) __attribute__((noreturn));   // setjmp and longjmp
#define stop(why) leave(escape, why)
// ---- the gate
static __attribute__((noinline)) void gate(void) { u32 n = (held + 15) / 16;
  if (chunks >= CHUNKS || held != (chunks + 1 < CHUNKS ? 128 : (REPLY / 4 - 1) % 128 + 1)) stop(GATE);
  for (u32 i = held; i < 16 * n; i++) V.chunk[i] = 0;
  gate_tag(V.tag, V.chunk, chunks, n);
  if (!run) copy(tags[chunks], V.tag, 16);
  else { if (differ(tags[chunks], V.tag, 16)) stop(GATE); port_send(V.chunk, 4 * held); }
  chunks++; held = 0; }
static void emit(const void *p, u32 n) { for (const u32 *w = p; n--;) { V.chunk[held++] = *w++; if (held == 128) gate(); } }
static void say(const void *p, u32 n) { absorb(p, n); emit(p, n); }
// Ends a message: the first nonce that is live and gives a good challenge r. Test 1: r != 0 and p != r q. Test 2: also r outside K.
static __attribute__((noinline)) void grind(E *r, u32 g, u32 test, const E *p, const E *q) { u32 o[8], n[2] = {0, 0}; E d;
  for (u32 i = 0;; i++) { if (i >> (g + 7)) stop(GAVE_UP);
    try_nonce(o, n[0] = NONCE(i)); if (o[6] << (32 - g)) continue;
    if (!test) break;
    CHALLENGE(o);
    em(&d, (E *)o, q, p); if (!zero(&d) && (o[2] | o[3] | (test == 1 ? o[0] | o[1] : 0))) break; }
  copy(st, o, 32); steps++; fill = 0;
#if STANDARD
  room = 0;
#endif
  TRIES(n[0]); emit(n, 2); copy(r, o, 16); }
// ---- the trace
#define ROL(x, n) ((x) << (n) | (x) >> (32 - (n)))
#define ROR(x, n) ROL(x, 32 - (n))
static const u8 PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
static u32 place(u32 h, u32 g, u32 k) { return 4 * k + ((g + (h & 1 ? 0 : k)) & 3); }             // state position k of slot 4h + g
static u32 owner(u32 i, u32 t) { return !t ? i : (i & ~3) - 4 + ((i + (i & 4 ? 1 - t : t - 1)) & 3); }   // the slot that wrote input t - 1 of slot i
static u32 top(u32 i, u32 n) { u32 j = 2 * (i & 3) + (i & 4 ? 0 : 8) + n; for (u32 r = (i / 4 - 1) / 2; r--;) j = PERM[j]; return (u32)(M0 >> j) << 31; }   // message word n of slot i
static const u32 PARAM[4] = {0, 0, M0_LEN, 27};
static __attribute__((noinline)) void trace(slot *x, const u32 *key, u32 *ak) { u32 s[16];
  copy(s, key, 32); copy(s + 8, B3_IV, 16); copy(s + 12, PARAM, 16);
  for (u32 i = 0; i < 60; i++) { u32 h = i / 4, *pa = s + place(h, i, 0), *pb = s + place(h, i, 1), *pc = s + place(h, i, 2), *pd = s + place(h, i, 3), a = *pa, b = *pb, c = *pc, d = *pd, d1, b1;
    if (!h) d1 = a ^ ROL(d, 8), b1 = c ^ ROL(b, 7);
    else { a = (a + b) ^ top(i, 0); d1 = ROR(d ^ a, 16); c += d1; b1 = ROR(b ^ c, 12); *pa = a = (a + b1) ^ top(i, 1); *pd = d = ROR(d1 ^ a, 8); *pc = c += d; *pb = b = ROR(b1 ^ c, 7); }
    x[i][0] = d1; x[i][1] = b1; x[i][2] = d; x[i][3] = b; }
  wipe(x + 60, 64); if (ak) for (u32 i = 0; i < 8; i++) ak[i] = s[i] ^ s[i + 8];
  wipe(s, 64); }
static void trace_again(void) { u32 h[8]; trace(S_->x, V.ask_cs, 0); trace_hash(h, S_->x[0]); if (CHECKS && differ(h, V.first, 32)) stop(TRACE); }
// ---- the rows. Coefficient c of the 25 rows: masks, with the trace in the data columns and the tied pads in the zone.
static __attribute__((noinline)) void column(u64 *v, u32 c) { u32 d = c - H0, z = c - Z0;
  for (u32 j = d < 8 ? 16 / CELL : 0; CELL * j < 25; j++) mask_cell(v + CELL * j, V.kc, V.m_rnd, c, j);
  if (d < 8) { const u8 *l = DUAL; const u16 *x = (u16 *)S_->x + d;
    for (u32 m = 0; m < 64; m++) { u32 w = 0, j; do w ^= x[8 * ((j = *l++) & 63)]; while (j < 128); V.words[m] = w; }
    unslice(V.lane, V.words); copy(v, V.lane, 128); }
  if (z < 10) { if (z >= 2) v[9] = ((u64 *)V.tied)[z - 2]; if (z < 4) v[10] = ((u64 *)V.tied)[z + 8]; if (z >= 8) v[10] = ((u64 *)V.tied)[z + 4]; } }
static void tie(void) { u64 v[8], p[3][10];   // pads 40 to 54 are the zones of rows 8 to 10
  for (u32 z = 0; z < 10; z++) { mask_cell(v, V.kc, V.m_rnd, Z0 + z, 8 / CELL); for (u32 i = 0; i < 3; i++) p[i][z] = v[i]; }
  for (u32 b = 0; b < 6; b++) efrob(V.tied + b, (E *)p + b, 1 << b);
  mul(V.tied + 6, (E *)p + 12, (E *)p + 13); wipe(v, sizeof v); wipe(p, sizeof p); }
static void store(u32 c, const u64 *v) { wipe(V.lane, 224); for (u32 r = 0; r < 25; r++) V.lane[LANE[r]] = v[r]; slice(V.words, V.lane); to_tower(A_->coef[c], V.words); }
// ---- evaluation. The rows are moved from one stratum to the next, so that the transform has the same twiddles in every stratum.
static void next_stratum(u32 s) { sliced *a = A_->coef; twiddle *const *f = MAC + 6 * __builtin_ctz(s);
  for (u32 i = 0; i < 6; i++) for (u32 h = 1 << i, c = 0; c + h < KP; c += 2 * h) f[i](a + c, a + c + h, KP - c - h < h ? KP - c - h : h); }
static void quarter(u32 q) { sliced *a = A_->coef, *b = A_->buf; copy_elements(b, a, 16); if (q) MAC[29 + q](b, a + 16, 16); if (q > 1) MAC[30](b, a + 32, KP - 32); FLY[q](b, b + 8, 8); }
static void eighth(u32 y) { for (u32 h = 4; h; h >>= 1) for (u32 j = y; j < y + 8; j += 2 * h) FLY[j / (2 * h)](A_->buf + (j & 15), A_->buf + (j & 15) + h, h); }
static __attribute__((noinline)) void point(u32 y) {
#if TABLES
  unslice(V.lane, A_->buf[y & 15]); lanes_to_poly(V.lane, STANDARD ? 25 : 17); if (!STANDARD) lanes_to_poly(V.lane + 20, 8);
#else
  to_poly(V.words, A_->buf[y & 15]); unslice(V.lane, V.words);
#endif
}
static __attribute__((noinline)) void commit(void) {
  for (u32 s = 0; s < T; s++) { if (s) next_stratum(s);
    for (u32 g = 0; g < 8; g++) { if (!(g & 1)) quarter(g / 2);
      eighth(8 * g); for (u32 i = 0; i < 8; i++) { point(8 * g + i); leaf(V.low[PLACE[i]], V.lane, 64 * s + 8 * g + i); }
      group(V.high[PLACE[g]], V.low, 0, 8 * s + g); emit(V.high[PLACE[g]], 8); }
    cap(V.low, V.high, s); absorb(V.low[0], 8 * CAP); } }
static __attribute__((noinline)) void open(const u32 *q) {   // q: the chain's last value and its squeeze
  for (u32 s = 0; s < T; s++) { u32 y = 0; digest o[SIBLINGS];
    for (u32 i = 0; i < 6; i++) { u32 n = 6 * s + i + G_LAST; y |= (q[(n < 64 ? 6 : n < 128 ? 2 : 10) + n / 32] >> n % 32 & 1) << i; }
    if (s) next_stratum(s);
    quarter(y >> 4); eighth(y & ~7);
    for (u32 i = 0; i < 8; i++) { u32 j = (y & ~7) + i; point(j);
      if (j == y) for (u32 r = 0; r < 16; r++) emit(V.lane + LANE[r], 2); else leaf(V.low[PLACE[i]], V.lane, 64 * s + j); }
    siblings(o, V.low, 8 * s + y / 8, y & 7); emit(o, 8 * SIBLINGS); } }
// ---- the rounds
static const E *pad_at(E *o, u32 n) { u64 *w = (u64 *)o; w[0] = R_->W[8 + 2 * (n % 5)][n / 5]; w[1] = R_->W[9 + 2 * (n % 5)][n / 5]; return o; }
static void pads(E *m, u32 n) { pad_at(m, n); pad_at(m + 1, n + 1); }
static void inner(E *m, const E *a, const E *b, u32 n) { E p, q; for (u32 i = 0; i < n; i += 2) { em(m, a + i, b + i, m); add(&p, a + i, a + i + 1); add(&q, b + i, b + i + 1); em(m + 1, &p, &q, m + 1); } }
static void halve(E *a, u32 n, const E *r) { E d; for (u32 i = 0; i < n; i += 2) { add(&d, a + i, a + i + 1); em_fixed(a + i / 2, &d, r, a + i); } }   // r: the last challenge
static void plain(const E *m, E *r, u32 test, const E *p, const E *q) { E t; say(m, 8); grind(r, G_ROUND, test, p, q); add(&t, &S_->claim, m + 1); em(&t, r, m + 1, &t); em(&S_->claim, r, &t, m); fix(r); }
static void weights(E *e, const E *r, u32 n, E *s) { while (n--) { e[2 * n] = *s; mul(s, s, r + n); em(e + 2 * n + 1, s, r + n, s); } }   // pad weights after plain rounds; s: the product of all later challenges
static __attribute__((noinline)) void step1(void) { u64 g[8], v[32], a[3], *R = R_->R;
  copy(g, st, 32); squeeze((u32 *)(g + 4), 0);
  for (u32 c = 0; c < KP; c++) { column(v, c);
    if (c >= H0) { copy(R_->W[c - H0], v, 128); copy(R_->G + c - H0, v + 16, 16); }
    for (u32 e = 0; e < 2; e++) { copy(a, v + 15, 24); for (u32 j = 5; j--;) fm(a, a, g + 3 * e, v + 3 * j); fm(R + 3 * (KP * e + c), a, g + 3 * e, v + 18 + 3 * e); }
    a[0] = v[17]; for (u32 j = 17; j--;) km(a, a, g + 6, v + j); km(R + 6 * KP + c, a, g + 6, v + 24); }
  wipe(v, sizeof v); say(R, 14 * KP); grind(S_->ta, G_TAU, 0, 0, 0); for (u32 b = 1; b < 6; b++) efrob(S_->ta + b, S_->ta + b - 1, 1); }
static void constraints(E *A, E *B) { slot *x = S_->x; wipe(A, 1024); wipe(B, 1024);
  for (u32 i = 4; i < 60; i++) { u32 *p = x[owner(i, 1)], *q = x[owner(i, 3)], a = p[0] ^ ROL(p[2], 8), b = x[owner(i, 2)][3], c = q[1] ^ ROL(q[3], 7), d = x[owner(i, 4)][2];
    u32 d1 = x[i][0], b1 = x[i][1], d2 = x[i][2], a1 = d ^ ROL(d1, 16), c1 = b ^ ROL(b1, 12), a2 = d1 ^ ROL(d2, 8), c2 = b1 ^ ROL(x[i][3], 7), m = 0x7fffffff;
    A[i] = (E){{(a1 ^ b) & m, (c1 ^ d1) & m, (a2 ^ b1) & m, (c2 ^ d2) & m}}; B[i] = (E){{(a1 ^ a) & m, (c1 ^ c) & m, (a2 ^ a1) & m, (c2 ^ c1) & m}}; } }
// The short form of step 2. Over the bound variables A and B are multilinear, so their product is fixed by its values at 0, 1 and infinity, where it is an AND of bit strings.
// o[0]: Q at X = 0 plus Q at X = 1 (Q vanishes on Boolean points); o[1]: the coefficient of X^2. The entries for X = 1 lie at distance d.
static void grid(E *o, const E *a, const E *b, u32 d, u32 level, E *t, u32 boolean) {
  if (!level--) { for (u32 i = 0; i < 4; i++) { u32 p = a->w[i], q = a[d].w[i], r = b->w[i], s = b[d].w[i]; o[0].w[i] = boolean ? 0 : (p & r) ^ (q & s); o[1].w[i] = (p ^ q) & (r ^ s); } return; }
  u32 h = 1 << level; E v[2], w[2];
  grid(o, a, b, d, level, t, boolean); grid(v, a + h, b + h, d, level, t, boolean);
  for (u32 i = 0; i < h; i++) { add(t + i, a + i, a + h + i); add(t + h + i, a + d + i, a + d + h + i); add(t + 2 * h + i, b + i, b + h + i); add(t + 3 * h + i, b + d + i, b + d + h + i); }
  grid(w, t, t + 2 * h, h, level, t + 4 * h, 0);
  for (u32 i = 0; i < 2; i++) { add(v + i, v + i, o + i); em(o + i, v + i, S_->rho + level, o + i); em(o + i, w + i, S_->rq + level, o + i); } }
static __attribute__((noinline)) void step2(void) { struct small *s = S_; struct rounds *r = R_; E m[2], o[2], t; constraints(r->A2, r->B2); s->claim = ZERO;
  for (u32 b = 0; b < 6; b++) { eq_table(s->lo, s->ta + b + 1, 5 - b); pads(m, 2 * b);
    for (u32 i = 0; i < 64; i += 2 << b) { grid(o, r->A2 + i, r->B2 + i, 1 << b, b, r->tmp, 1); add(o, o, o + 1); em(m, o, s->lo + (i >> (b + 1)), m); em(m + 1, o + 1, s->lo + (i >> (b + 1)), m + 1); }
    say(m, 8); grind(s->rho + b, G_ROUND, 0, 0, 0); efrob(o, s->rho + b, 1); add(s->rq + b, o, s->rho + b);
    add(&t, s->ta + b, s->rho + b); em(&s->claim, m, &t, &s->claim); add(&t, s->ta + b, o); em(&s->claim, m + 1, &t, &s->claim); } }
static __attribute__((noinline)) void step3(void) { struct small *s = S_; struct rounds *r = R_; E m[2];
  constraints(r->A, r->B); eq_table(r->er, s->rho, 6);
  for (u32 k = 0; k < 8; k++) { for (u32 i = 4; i < 60; i++) s->words[i - 4] = r->A[64 * (k / 4) + i].w[k & 3]; by_words(r->a + 32 * k, r->er + 4, s->words, 56); }
  for (u32 j = 1; j < 128; j++) times_nu(r->a + j, j);
  for (u32 b = 0, n = 128; b < 7; b++, n /= 2) { pads(m, 12 + 2 * b); inner(m, r->a, r->b, n); plain(m, s->s + b, 0, 0, 0); halve(r->a, n, s->s + b); halve(r->b, n, s->s + b); }
  pads(s->ab, 52); add(s->ab, s->ab, r->a); add(s->ab + 1, s->ab + 1, r->b); say(s->ab, 8); grind(s->th + 1, G_THETA, 0, 0, 0);
  for (u32 i = 2; i < 7; i++) mul(s->th + i, s->th + i - 1, s->th + 1);
  add(m, s->ab + 1, s->th + 1); em(&s->claim, s->ab, m, &s->claim); em(&s->claim, s->th + 2, s->ab + 1, &s->claim); }
// Step 5 never holds the table Lambda. It is a sum of 13 products of a weight per slot and a weight per bit: ten for the additions, by (input, word), and three for the two ends, by rotation.
static const u8 INPUT[10] = {0, 0, 0, 0, 1, 1, 2, 3, 3, 4}, WORD[10] = {0, 1, 2, 3, 0, 2, 3, 1, 3, 2};
#define AT(block, rot) ((block) << 5 | (rot))
static const u16 TERM[4][3][2] = {   // the words w3, w1, w2 of each addition
  {{AT(9, 0), AT(0, 16)}, {AT(4, 0), AT(5, 8)}, {AT(6, 0), 0xffff}}, {{AT(6, 0), AT(1, 12)}, {AT(7, 0), AT(8, 7)}, {AT(0, 0), 0xffff}},
  {{AT(0, 0), AT(2, 8)}, {AT(9, 0), AT(0, 16)}, {AT(1, 0), 0xffff}}, {{AT(1, 0), AT(3, 7)}, {AT(6, 0), AT(1, 12)}, {AT(2, 0), 0xffff}}};
static const u8 END_POWER[6] = {3, 4, 5, 6, 5, 6}, END_OUT[6] = {2, 3, 0, 1, 2, 3}, OUT_WORD[4] = {0, 3, 1, 2}, ROT[3] = {0, 8, 7};   // six groups of four words at the two ends
static u32 end_slot(u32 n) { return (n < 8 ? 0 : 56) + (n & 3); }
static void bits_of(E *X, u32 k) { struct small *s = S_;
  if (k < 10) { for (u32 i = 4; i < 60; i++) s->words[i - 4] = s->x[owner(i, INPUT[k])][WORD[k]]; by_words(X, R_->er5 + 4, s->words, 56); }
  else { for (u32 n = 0; n < 24; n++) { u32 o = END_OUT[n / 4]; s->words[n] = k == 10 ? s->x[end_slot(n)][OUT_WORD[o]] : o == 2 * (k - 11) ? s->x[end_slot(n)][k - 9] : 0; } by_words(X, s->edge, s->words, 24); } }
static __attribute__((noinline)) void step5(void) { struct small *s = S_; struct rounds *r = R_; E m[2], w[3], c, last, al, be, t, *gam = (E *)V.low, *known = gam + 13, *edge = (E *)V.words;
  eq_table(r->er5, s->rho, 6); eq_table(s->lo, s->s, 5); eq_table(s->hi, s->s + 5, 2); wipe(r->gam, 10 * 512); mul(&t, s->lo + 31, s->hi + 3); m[0] = ZERO;
  for (u32 q = 0; q < 4; q++) { c = t; times_nu(&c, 32 * q); last = c; shift(&last, 31); mul(&al, s->th + 1, s->hi + q); times_nu(&al, 32 * q); mul(&be, s->th + 2, s->hi + q);
    for (u32 l = 0; l < 32; l++) { w[0] = last;
      if (l < 31) { add(w, w, &c); em(w + 1, &be, s->lo + l, w); em(w + 2, &al, s->lo + l, w); add(w, w, w + 1); add(w, w, w + 2); step(&al); last = c; step(&c); } else w[1] = w[2] = w[0];
      for (u32 k = 0; k < 3; k++) for (u32 i = 0; i < 2; i++) { u32 a = TERM[q][k][i]; if (a != 0xffff) { E *g = r->gam[a >> 5] + ((l - a) & 31); add(g, g, w + k); } } }
    if (!(q & 1)) { E sum = ZERO; for (u32 i = 4; i < 60; i++) if (top(i, q / 2)) add(&sum, &sum, r->er5 + i); em(&s->claim, &sum, w, &s->claim); } }
  em(&s->claim, s->th + 3, (E *)B3_IV, &s->claim); em(&s->claim, s->th + 4, (E *)PARAM, &s->claim); em(&s->claim, s->th + 5, (E *)V.ak_beta, &s->claim); em(&s->claim, s->th + 6, (E *)V.ak_beta + 1, &s->claim);
  for (u32 n = 0; n < 24; n++) { s->edge[n] = s->th[END_POWER[n / 4]]; times_nu(s->edge + n, 32 * (place(0, n, END_OUT[n / 4]) & 3)); }
  for (u32 k = 0; k < 3; k++) for (u32 l = 0; l < 32; l++) r->gam[10 + k][l] = (E){{1u << ((l + ROT[k]) & 31)}};
  PHASE(6); pads(m, 26); for (u32 k = 0; k < 13; k++) { bits_of(s->X, k); inner(m, r->gam[k], s->X, 32); }
  plain(m, s->r, 0, 0, 0);
  for (u32 k = 0; k < 13; k++) { bits_of(s->X, k); halve(r->gam[k], 32, s->r); halve(s->X, 32, s->r); copy(r->gam[k] + 16, s->X, 256); }
  for (u32 b = 1, n = 16; b < 5; b++, n /= 2) { pads(m, 26 + 2 * b); for (u32 k = 0; k < 13; k++) inner(m, r->gam[k], r->gam[k] + 16, n);
    plain(m, s->r + b, 0, 0, 0); for (u32 k = 0; k < 13; k++) { halve(r->gam[k], n, s->r + b); halve(r->gam[k] + 16, n, s->r + b); } }
  // The last two rounds run over the word: five pairs by input, and eight for the slots at the ends.
  PHASE(7); for (u32 k = 0; k < 13; k++) { gam[k] = r->gam[k][0]; if (k < 10) known[k] = r->gam[k][16]; }
  copy(edge, s->edge, sizeof s->edge); eq_table(s->lo, s->r, 5); for (u32 i = 0; i < 64; i++) for (u32 j = 0; j < 4; j++) by_bits(r->xt[i] + j, s->lo, s->x[i][j]);
  eq_table(r->er6, s->rho, 6); wipe(s->pair, sizeof s->pair);
  for (u32 k = 0, i = 0; i < 5; i++) for (u32 j = 0; j < 4; j++) { E *p = s->pair[i][0] + j;
    if (k < 10 && INPUT[k] == i && WORD[k] == j) { p[0] = gam[k]; p[4] = known[k++]; } else for (u32 n = 4; n < 60; n++) em(p + 4, r->er6 + n, r->xt[owner(n, i)] + j, p + 4); }
  for (u32 n = 0; n < 24; n++) { u32 o = END_OUT[n / 4]; E *p = s->pair[(n < 8 ? 5 : 9) + (n & 3)][0]; em(p + OUT_WORD[o], edge + n, gam + 10, p + OUT_WORD[o]); if (!(o & 1)) em(p + 2 + o / 2, edge + n, gam + 11 + o / 2, p + 2 + o / 2); }
  for (u32 g = 0; g < 8; g++) copy(s->pair[5 + g][1], r->xt[end_slot(g + (g & 4))], 64);
  for (u32 b = 5, n = 4; b < 7; b++, n /= 2) { pads(m, 26 + 2 * b); for (u32 k = 0; k < 13; k++) inner(m, s->pair[k][0], s->pair[k][1], n);
    plain(m, s->r + b, 0, 0, 0); for (u32 k = 0; k < 13; k++) { halve(s->pair[k][0], n, s->r + b); halve(s->pair[k][1], n, s->r + b); }
    for (u32 i = 0; i < 60; i++) halve(r->xt[i], n, s->r + b); }
  wipe(r->lam, 1024); for (u32 n = 4; n < 60; n++) for (u32 i = 0; i < 5; i++) em(r->lam + owner(n, i), r->er6 + n, s->pair[i][0], r->lam + owner(n, i));
  for (u32 g = 0; g < 8; g++) { E *p = r->lam + end_slot(g + (g & 4)); add(p, p, s->pair[5 + g][0]); }
  for (u32 i = 0; i < 64; i++) r->x1[i] = r->xt[i][0]; }
// o[-s mod 64] = the sum of p[m] (xi^m)^(2^s). Squaring acts on the index m as a sparse map.
static void conjugates(E *o, E *p, E *t) { for (u32 s = 0; s < 64; s++) { E a = p[63], *x; for (u32 m = 63; m--;) { step(&a); add(&a, &a, p + m); } o[-s & 63] = a; gather(t, p, SQUARE); x = p; p = t; t = x; } }
// The transposed map: the images of xi^m under v -> sum of c[k] v^(2^k), left in p
static void images(E *p, E *t, const E *c) { wipe(p, 1024); for (u32 s = 64; s--;) { E a = c[s], *x; gather(t, p, SQUARE_T); for (u32 m = 0; m < 64; m++) { add(t + m, t + m, &a); step(&a); } x = p; p = t; t = x; } }
static __attribute__((noinline)) void step6(void) { struct small *s = S_; struct rounds *r = R_; E m, t, *y = r->om[4], *w = r->om[0], *eq = r->om[8];
  // r->lam and r->x1 lie in om[16..], c and t0
  copy(w, r->x1, 1024); copy(r->t1, r->lam, 1024); conjugates(r->c, r->t1, r->t0); for (u32 k = 0; k < 64; k++) ek(r->c + k, r->c + k, KAPPA + (-k & 63), &ZERO);
  gather(r->t1, w, DUAL); conjugates(y, r->t1, r->t0); for (u32 k = 0; k < 64; k++) mul(y + k, y + k, r->c + k);
  for (u32 b = 0, n = 64; b < 6; b++, n /= 2) { pad_at(&m, 40 + b); for (u32 i = 1; i < n; i += 2) add(&m, &m, y + i);
    say(&m, 4); grind(s->sg + b, G_SWITCH, 0, 0, 0); efrob(&t, &m, 1 << b); em(&m, s->sg + b, &t, &m); add(&s->claim, &s->claim, &m);
    for (u32 i = 0; i < n; i += 2) { efrob(&t, y + i + 1, 1 << b); em(y + i / 2, s->sg + b, &t, y + i); } }
  // The weights on the data: v -> T((c_k v)_k) is additive, so it is tabulated on a basis and applied to eq(r, j).
  PHASE(9); for (u32 k = 1; k < 64; k++) for (u32 b = 0; b < 6; b++) if (k >> b & 1) { efrob(r->c + k, r->c + k, 1 << b); mul(r->c + k, r->c + k, s->sg + b); }
  eq_table(eq, s->r, 7); wipe(w, 2048);
  for (u32 h = 0; h < 2; h++) { images(r->t0, r->t1, r->c);
    for (u32 j = 0; j < 128; j++) for (u32 i = 0; i < 2; i++) for (u32 v = eq[j].w[2 * h + i]; v; v &= v - 1) add(w + j, w + j, r->t0 + 32 * i + __builtin_ctz(v));
    if (!h) { t = ZED; for (u32 k = 0; k < 64; k++) { mul(r->c + k, r->c + k, &t); efrob(&t, &t, 1); } } }
  t = ONE; weights(s->e + 26, s->r, 7, &t); s->e[54] = t; add(&m, s->ab + 1, s->th + 1); mul(s->e + 52, &m, &t); add(&m, s->ab, s->th + 2); mul(s->e + 53, &m, &t);
  weights(s->e + 12, s->s, 7, &t);
  for (u32 b = 0; b < 6; b++) { add(&m, s->ta + b, s->rho + b); mul(s->e + 2 * b, &m, &t); add(&m, &m, s->rq + b); mul(s->e + 2 * b + 1, &m, &t); s->e[40 + b] = ONE; s->e[46 + b] = s->sg[b]; }
  wipe(eq, 2560); for (u32 n = 0; n < 55; n++) { E *p = r->om[8 + 2 * (n % 5)] + n / 5; p[0] = p[16] = s->e[n]; times_nu(p + 16, 64); } }
static __attribute__((noinline)) void step7(void) { struct small *s = S_; struct rounds *r = R_; E m[2], p, q, al[2][3], t; static const u8 Z[3] = {13, 15, 16};
  for (u32 b = 0, n = 16; b < 4; b++, n /= 2) { E *z = r->om[16] + (8 >> b & ~1); m[0] = r->G[8 + 2 * b]; m[1] = r->G[9 + 2 * b];
    if (b >= 2) for (u32 i = 0; i < 3; i++) { if (b == 2) al[0][i] = r->om[Z[i]][2]; else add(al[1] + i, r->om[Z[i]], r->om[Z[i]] + 1); }
    for (u32 k = 0; k < 18; k++) { E *a = r->om[k]; u64 *w = r->W[k], d;
      if (b) inner(m, a, (E *)w, n); else for (u32 i = 0; i < (k < 8 ? 16 : 12); i += 2) { ek(m, a + i, w + i, m); add(&p, a + i, a + i + 1); d = w[i] ^ w[i + 1]; ek(m + 1, &p, &d, m + 1); } }
    p = z[0]; add(&q, z, z + 1); plain(m, s->u + b, b ? 1 : 2, &p, &q);
    for (u32 k = 0; k < 18; k++) { u64 *w = r->W[k], d; halve(r->om[k], n, s->u + b);
      if (b) halve((E *)w, n, s->u + b); else for (u32 i = 0; i < 16; i += 2) { d = w[i] ^ w[i + 1]; w[i + 1] = 0; ek((E *)(w + i), s->u, &d, (E *)(w + i)); } } }
  E *u = s->u; mul(&p, u + 2, u + 3); mul(&p, &p, r->om[16]); mul(&q, al[0] + 1, al[1] + 2); em(&q, al[1] + 1, al[0] + 2, &q); em(&t, u + 2, u + 2, u + 2); mul(&q, &q, &t);
  mul(m, al[0], al[1] + 2); em(m, al[1], al[0] + 2, m); add(&t, u + 3, &ONE); em(&q, m, &t, &q);
  wipe(s->bw, sizeof s->bw); t = ONE; weights(s->bw + 8, u, 4, &t); s->cross[0] = s->cross[1] = ZERO;
  for (u32 k = 0; k < 18; k++) { em(s->cross, s->bw + k, (E *)r->W[k], s->cross); em(s->cross + 1, r->om[k], r->G + k, s->cross + 1); }
  say(s->cross, 8); grind(&s->la, G_ROUND, 1, &p, &q); em(&t, &s->la, s->cross + 1, &s->claim); em(&s->claim, &s->la, &t, s->cross);
  for (u32 k = 0; k < 18; k++) em(s->wv + k, &s->la, r->om[k], s->bw + k);
  for (u32 k = 0; k < 8; k++) s->Y[KP + k] = r->om[k][0];
  eq_table(s->eu, u, 4); }
static __attribute__((noinline)) void step9(u32 *q) { struct small *s = S_; u64 v[32]; E t;
  for (u32 c = 0; c < KP; c++) { column(v, c); mul(s->Y + c, &s->la, (E *)(v + 16)); for (u32 l = 0; l < 16; l++) ek(s->Y + c, s->eu + l, v + l, s->Y + c); store(c, v); }
  wipe(v, sizeof v); for (u32 k = 0; k < 18; k++) em(&s->claim, s->wv + k, s->Y + H0 + k, &s->claim);
  if (CHECKS && !zero(&s->claim)) stop(CLAIM);
  for (u32 i = 0; i < KP + 8; i++) say(s->Y + (!STANDARD ? i : i >= 32 ? i - 8 : i % 4 ? i - i / 4 - 1 : KP + i / 4), 4);
  grind(&t, G_LAST, 0, 0, 0); copy(q, st, 32); squeeze(q + 8, 1); }
static __attribute__((noinline)) void build(void) { u64 v[32]; for (u32 c = 0; c < KP; c++) { column(v, c); store(c, v); } wipe(v, sizeof v); }
static __attribute__((noinline)) void prove(const struct sign_in *in) { u32 q[16];
  PHASE(0); held = chunks = 0; copy(V.m_rnd, in->msg, 32); copy(V.m_rnd + 8, in->noise, 32); derive(V.ask_cs, in->seed, path);
#ifdef BUILD_ID
  for (u32 i = 8; i < 16; i++) V.ak_beta[i] = BUILD_ID;   // for tests: a constant in place of the firmware digest
#else
  firmware(V.ak_beta + 8);
#endif
  PHASE(1); trace(S_->x, V.ask_cs, V.ak_beta); trace_hash(V.first, S_->x[0]); mask_key(V.kc, V.ask_cs + 8, V.ak_beta); gate_key(V.tag, V.kc, V.m_rnd); tie();
  build(); copy(V.low[8], P, 32); copy(V.high[8], P, 32); copy(q, V.ak_beta, 32); copy(q + 8, V.m_rnd, 32); chain_start();
  PHASE(2); if (!STANDARD) absorb(q, 16);
  commit(); if (STANDARD) absorb(q, 16);
  absorb_end(); PHASE(3); trace_again(); step1(); PHASE(4); step2(); PHASE(5); step3(); step5(); PHASE(8); step6(); PHASE(10); step7();
  PHASE(11); trace_again(); step9(q); PHASE(12); copy(V.low[8], P, 32); wipe(V.lane, 256); open(q); if (held) gate();
  if (chunks != CHUNKS) stop(GATE); }
static const u32 ZERO8[8] = {0}, PATH[8] = {1};   // the first account, unless the request names a path
u32 signer_sign(const struct sign_in *in) {
#ifdef ONE_ACCOUNT   // under a shell that gives each account its own seed, the host cannot name another key
  copy(path, PATH, 32);
#else
  BEFORE; copy(path, in->aux_len == 32 ? in->aux : (const u8 *)PATH, 32);
#endif
  u32 verdict = arm(escape); if (!verdict) for (run = 0; run < 2; run++) { wipe(&V, sizeof V); wipe(signer_work, sizeof signer_work); prove(in); }
  wipe(&V, sizeof V); wipe(tags, sizeof tags); wipe(block, 64); wipe(signer_work, sizeof signer_work); return verdict; }
void signer_key(const u32 *seed, u8 *key) { derive(V.ask_cs, seed, PATH); trace(S_->x, V.ask_cs, V.ak_beta); copy(key, V.ak_beta, 32); wipe(&V, sizeof V); wipe(S_->x, 1024); }
// The key of the zero seed, one value of a row that is built from it, and one chain of field products
u32 signer_kat(void) { u32 k[8]; u64 v[25]; E a; signer_key(ZERO8, (u8 *)k); copy(&a, k, 16);
  for (u32 c = 0; c < KP; c++) { for (u32 r = 0; r < 25; r++) v[r] = a.w[0] | (u64)a.w[3] << 32; store(c, v); em(&a, &a, (E *)k + 1, &ONE); }
  next_stratum(16); quarter(3); eighth(56); point(61); ek(&a, &a, V.lane + LANE[24], &ZERO); efrob(&a, &a, 3); fm(v, k, k + 2, k); km(&a, &a, v + 2, v);
  u32 d = differ(k, KAT, 32) | differ(&a, KAT + 8, 16); wipe(&V, sizeof V); return d; }
