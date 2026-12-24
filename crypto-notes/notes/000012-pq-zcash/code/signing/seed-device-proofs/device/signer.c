// The device prover: two runs from the seed, and a gate that sends what they agree on. T is the number of opened columns.
#include "signer.h"
#include "field.h"
#include "tables.h"
enum { KP = T + 45, D0 = T + 1, Z0 = T + 33, REPLY = 8 * (40 + 16 * T + 12 * KP + 3 * 94 + 1 + 48 * T), CHUNKS = (REPLY + 1023) / 1024 };
enum { GAVE_UP = 1, GATE, REQUEST, NOT_LISTED };
#ifndef PHASE
#define PHASE(n) MARK(10 + 20 * run + (n))
#endif
#ifndef NONCE0
#define NONCE0 0
#endif
// ---- memory. One arena serves all the steps. A step that needs more room than big runs over the trace, which is cheap to compute again.
typedef u32 slot[32];
struct arena { u32 big[96 * KP]; slot x[64]; struct under u; F t[256]; };
u32 signer_work[sizeof(struct arena) / 4] __attribute__((aligned(128))); const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define A ((struct arena *)signer_work)
#define U (&A->u)
#define COEF ((element *)A->big)
#define BUF ((element *)A->x)
#define BIG ((F *)A->big)
static struct { u32 seed[8], path[16], msg[8], rnd[8], rho[32];                        // latched once
  u32 keys[32], stmt[80], beta[8], ks[8], st[8], key[8], block[16], fill, steps;       // one run's keys (zk, ask, nk, cs), statement, mask seed and chain
  u64 zone[12][32]; F tau[8], z[8], r[8], th[5], v[16], sg[6], u[5], la;
  u32 chunk[256], dg[8], table[CHUNKS][8], count; } V;
static u32 run, held, chunks, calls; static void *escape[5]; static volatile u32 verdict; static const u32 NIL[16];
static __attribute__((noreturn)) void stop(u32 why) { verdict = why; __builtin_longjmp(escape, 1); }
// ---- calls
#define HI(class, kind, set) (11u << 22 | 45u << 12 | (class) << 9 | (kind) << 6 | (set))
static inline void H(u32 *o, const void *k, const void *m, u32 hi, u32 i) { b3_compress(o, k, m, i, hi, B3_LF(64, 27)); }
static inline void Hwide(void *o, const void *k, const void *m, u32 hi, u32 i) { b3_compress(o, k, m, i, hi, B3_LF(64, 27 | B3_WIDE)); }
#ifdef COUNT_CALLS
#define PROOF(n) (calls += (n))
#else
#define PROOF(n)
#endif
static void digest(u32 *o, const u32 *p, u32 blocks, u32 kind, u32 base) { wipe(o, 32); for (u32 i = 0; i < blocks; i++) H(o, o, p + 16 * i, HI(1, kind, 0), base + i); }
// ---- the gate
static NOINLINE void gate(void) { for (u32 i = held; i < 256; i++) V.chunk[i] = 0;
  digest(V.dg, V.chunk, 16, 7, 16 * chunks);
#ifdef NO_GATE
  port_send(V.chunk, 4 * held);
#else
  if (!run) copy(V.table[chunks], V.dg, 32);
  else { if (chunks >= V.count || differ(V.table[chunks], V.dg, 32)) stop(GATE); port_send(V.chunk, 4 * held); }
#endif
  chunks++; held = 0; }
static void emit(const void *p, u32 n) { for (const u32 *w = p; n--;) { V.chunk[held++] = *w++; if (held == 256) gate(); } }
// ---- the transcript chain
#ifndef FIXED
#define FIXED 0   // for the timing test: 1 makes the statement and the challenges constant
#endif
static NOINLINE void link(void) { if (FIXED) V.fill = 0; while (V.fill < 16) V.block[V.fill++] = 0; copy(V.key, V.st, 32); H(V.st, V.key, V.block, HI(2, 2, T), V.steps++ << 2); V.fill = 0; PROOF(1); }
static void sibling(u32 *o, u32 s) { H(o, V.key, V.block, HI(2, 2, T), (V.steps - 1) << 2 | s); PROOF(1); }
static void say(const void *p, u32 n) { emit(p, n); for (const u32 *w = p; n--;) { V.block[V.fill++] = *w++; if (V.fill == 16) link(); } }
static void ask(F *r, const F *m, u32 n) { say(m, 6 * n); if (V.fill) link(); copy(r, V.st, 24); }
// ---- keys, statement and trace
#define ROR(x, n) ((x) >> (n) | (x) << (32 - (n)))
static const u8 POS[16] = {16, 17, 18, 19, 27, 24, 25, 26, 22, 23, 20, 21, 29, 30, 31, 28}, PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8}, SHIFT[4] = {0, 2, 1, 3};
static u32 prev(u32 h, u32 j, u32 q) { return 16 + 4 * q + ((h & 1 ? j - SHIFT[q] : j + SHIFT[q]) & 3); }
static u32 sched(u32 h, u32 j, u32 k) { u32 i = 2 * j + k + (h & 1 ? 0 : 8); for (u32 r = (h - 1) / 2; r--;) i = PERM[i]; return i; }
static NOINLINE void call(slot *x, const u32 *key, u32 role, const u32 *lo, const u32 *hi) { u8 s[16], t[16];
  copy(x[0], lo, 32); copy(x[0] + 8, hi, 32); for (u32 i = 0; i < 8; i++) x[0][POS[i]] = key[i];
  for (u32 i = 0; i < 4; i++) x[0][POS[8 + i]] = B3_IV[i];
  x[0][POS[12]] = 0; x[0][POS[13]] = HI(0, role, 0); x[0][POS[14]] = 64; x[0][POS[15]] = 27; for (u32 i = 0; i < 16; i++) s[i] = i;
  for (u32 h = 1; h < 15; h++) { u32 *p = x[h - 1], *o = x[h];
    for (u32 j = 0; j < 4; j++) { u32 a = p[prev(h, j, 0)], c = p[prev(h, j, 1)], b = p[prev(h, j, 2)], d = p[prev(h, j, 3)]; const u8 *m = s + 2 * j + (h & 1 ? 0 : 8);
      o[j] = a += b; o[4 + j] = a += x[0][m[0]]; d = ROR(d ^ a, 16); o[8 + j] = c += d; b = ROR(b ^ c, 12);
      o[12 + j] = a += b; o[16 + j] = a += x[0][m[1]]; o[28 + j] = d = ROR(d ^ a, 8); o[20 + j] = c += d; o[24 + j] = ROR(b ^ c, 7); }
    if (!(h & 1)) { for (u32 i = 0; i < 16; i++) t[i] = s[PERM[i]]; copy(s, t, 16); } }
  wipe(x[15], 128); }
static void trace(void) { slot *x = A->x; u32 *k = V.keys; call(x, k, 0, k + 8, k + 16); call(x + 16, k + 8, 1, V.msg, TARGET); call(x + 32, k + 16, 2, V.rho, V.rho + 8); call(x + 48, k + 16, 2, V.rho + 16, V.rho + 24); }
static void transpose(void) { for (u32 i = 0; i < 64; i++) flip(A->x[i & 32] + (i & 31)); }   // bit i of x[32 h + l][w] changes place with bit l of x[32 h + i][w]
static void derive(const u32 *seed, const u32 *path) { Hwide(V.keys, seed, path, HI(4, 0, 0), 0); Hwide(V.keys + 16, seed, path, HI(4, 0, 0), 1); }
static void out(u32 *o, const u32 *s) { for (u32 j = 0; j < 8; j++) o[j] = s[POS[j]] ^ s[POS[j + 8]]; }
static NOINLINE void statement(void) { u32 *s = V.stmt; slot *x = A->x; out(s, x[14]); copy(s + 8, V.msg, 32); copy(s + 16, TARGET, 32); out(s + 24, x[30]);
  copy(s + 32, V.rho, 64); out(s + 48, x[46]); copy(s + 56, V.rho + 16, 64); out(s + 72, x[62]);
  copy(V.block, V.beta, 32); copy(V.block + 8, V.rnd, 32); H(V.ks, V.keys + 24, V.block, HI(3, 0, 0), 0); for (u32 i = 0; i < 5; i++) H(V.ks, V.ks, s + 16 * i, HI(3, 0, 0), i + 1);
  PROOF(6); }
// ---- masks and rows
static void mask(void *o, u32 i, u32 n) { for (u32 *p = o; n--; p += 16) Hwide(p, V.ks, NIL, HI(3, 1, 0), i++); }
static u64 *extras(u64 *b, u32 c, u32 n) { u32 w = 32 * (T + 13) + 12 * c; mask(b, w / 8, n); PROOF(n); b += w % 8;   // G in one call, or G and the D_e in two
#ifdef SWAP
  if (n == 2) for (u32 i = 3; i < 6; i++) { u64 t = b[i]; b[i] = b[i + 3]; b[i + 3] = t; }   // for experiments: another layout of the masks
#endif
  return b; }
static void pad(F *p, u32 n) { for (u32 i = 0; i < 3; i++) ((u64 *)p)[i] = V.zone[3 * (n % 4) + i][n / 4]; }
static void pads(F *m, u32 n) { pad(m, n); pad(m + 1, n + 1); }
static void tie(u32 n, const F *p) { for (u32 i = 0; i < 3; i++) V.zone[3 * (n % 4) + i][n / 4] = ((const u64 *)p)[i]; }
static NOINLINE void zone(void) { F m[2]; mask(V.zone, 4 * D0, 48); PROOF(48); pads(m, 32); mul(m, m, m + 1); tie(34, m); for (u32 b = 0; b < 6; b++) { pad(m, 68 + 2 * b); fsq(m, m, 1 << b); tie(69 + 2 * b, m); } }
static void packed(u32 *w, u32 d) { const u8 *l = DUAL; for (u32 m = 0; m < 64; m++) { u32 s = 0; for (u32 j; (j = *l++) != 255;) s ^= A->x[j / 3][d]; w[m] = s; } }   // data position d, sliced
// Position c of W_0 to W_31 as long words; w is room for 64 words.
static const u64 *rows(u64 *v, u32 *w, u32 c) { if (c >= Z0) return V.zone[c - Z0]; if (c < D0) { mask(v, 4 * c, 4); PROOF(4); } else { packed(w, c - D0); unslice(v, w); } return v; }
static NOINLINE void store(u32 c, const u64 *v, const u64 *e) { u32 *w = U->tab, *s = w + 64; u64 *l = (u64 *)(w + 128);   // v = 0 at a data position
  if (v) slice(w, v); else packed(w, c - D0);
  to_tower(COEF[c], w); copy(l, e + 4, 64); copy(l + 8, e, 32); slice(w, l); to_tower(s, w);
  for (u32 k = 0; k < 16; k++) { u32 a = s[k], b = s[16 + k], d = s[32 + k], f = s[48 + k];
    COEF[c][64 + k] = (a & 255) | (b & 255) << 8 | (d & 255) << 16 | f << 24; COEF[c][80 + k] = (a >> 8 & 15) | (b & 0xf00) | (d & 0xf00) << 8 | (f & 0xf00) << 16; } }
// ---- Step 0. The first 32 coefficients are kept reduced to the current stratum.
static void butterflies(element *a, u32 n, u32 c) { if (c >> 7) MAC[5 + (c >> 7)](a, a + n, 3 * n); FLY[c >> 1 & 63](a, a + n, 3 * n); }
static void stratum(u32 s) { if (s) { MAC[__builtin_ctz(s)](COEF, COEF + 32, 96); if (!(s & 1)) MAC[__builtin_ctz(s) - 1](COEF, COEF + 64, 3 * (KP - 64)); } copy64(BUF, COEF, 192); butterflies(BUF, 16, 2 * s); }
INLINE void turn(u32 *o, u32 a, u32 b, u32 c, u32 d) { u32 p = (a & 0xff00ff) | (b & 0xff00ff) << 8, q = (a >> 8 & 0xff00ff) | (b & 0xff00ff00), r = (c & 0xff00ff) | (d & 0xff00ff) << 8, s = (c >> 8 & 0xff00ff) | (d & 0xff00ff00);
  o[0] = (p & 0xffff) | r << 16; o[16] = (q & 0xffff) | s << 16; o[32] = p >> 16 | (r & 0xffff0000); o[48] = q >> 16 | (s & 0xffff0000); }
struct leaves { u32 w[64], s[64], d[9][8], n[3][8], root[8]; u64 row[40], ex[3][32]; };
#define L ((struct leaves *)A->t)
static const u8 PLACE[8] = {0, 1, 3, 4, 2, 5, 6, 7};
static NOINLINE void nodes(u32 g, u32 omit) { wipe(L->d[8], 32); for (u32 s = 0; s < 3; s++) if (s != omit) { H(L->n[s], L->d[3 * s], L->d[3 * s + 1], HI(2, 1, T), g << 2 | s); PROOF(1); } }
// The eight columns of group g and their tree. Column y, if it is among them, is sent and not hashed.
static NOINLINE void group(u32 g, u32 y) { element *e = BUF + 8 * (g & 3); struct leaves *l = L;
  butterflies(e, 4, 2 * g); for (u32 i = 0; i < 2; i++) butterflies(e + 4 * i, 2, 4 * g + 2 * i);
  for (u32 i = 0; i < 4; i++) butterflies(e + 2 * i, 1, 8 * g + 2 * i);
  for (u32 q = 0; q < 3; q++) { for (u32 k = 0; k < 16; k++) { u32 *p = e[q & 1 ? 4 : 0] + 64 + k;
      if (q < 2) turn(l->s + k, p[0], p[96], p[192], p[288]); else { p += 16; turn(l->s + k, p[0] | p[384] << 4, p[96] | p[480] << 4, p[192] | p[576] << 4, p[288] | p[672] << 4); } }
    to_poly(l->w, l->s); unslice(l->ex[q], l->w); }
  for (u32 i = 0; i < 8; i++) { u32 c = 8 * g + i, *d = l->d[PLACE[i]]; to_poly(l->w, e[i]); unslice(l->row, l->w);
    if (c == y) { emit(l->row, 64); continue; }
    copy(l->row + 32, l->ex[2] + 8 * (i & 3) + (i & 4), 32); H(d, l->row, l->row + 4, HI(2, 0, T), c << 3);
    for (u32 s = 1; s < 4; s++) H(d, d, l->row + 4 + 8 * s, HI(2, 0, T), c << 3 | s);
    H(d, d, l->ex[i / 4] + 8 * (i & 3), HI(2, 0, T), c << 3 | 4); PROOF(5); }
  nodes(g, y / 8 == g ? PLACE[y & 7] / 3 : 3); }
static NOINLINE void commit(void) {
  for (u32 s = 0; s < T; s++) { stratum(s); for (u32 i = 0; i < 2; i++) butterflies(BUF + 16 * i, 8, 4 * s + 2 * i);
    for (u32 g = 4 * s; g < 4 * s + 4; g++) { group(g, ~0u); H(L->root, L->n[0], L->n[1], HI(2, 1, T), g << 2 | 3); PROOF(1); say(L->root, 8); } } }
static NOINLINE void open(const u32 *q) {   // q: the last word pair of the state, then its sibling
  for (u32 s = 0; s < T; s++) { u32 y = 32 * s; for (u32 i = 0; i < 5; i++) { u32 n = 5 * s + i + 10; y |= (q[n / 32] >> n % 32 & 1) << i; }
    stratum(s); butterflies(BUF + (y & 16), 8, y >> 3 & ~1); group(y >> 3, y); u32 k = PLACE[y & 7];
    for (u32 i = k / 3 * 3; i < k / 3 * 3 + 3; i++) if (i != k) emit(L->d[i], 8);
    for (u32 i = 0; i < 3; i++) if (i != k / 3) emit(L->n[i], 8); } }
#include "rounds.h"
static NOINLINE void prove(void) { u32 q[10]; u64 *v = (u64 *)A->t;
  PHASE(0); held = chunks = calls = 0; derive(V.seed, V.path);
#ifdef BUILD_ID
  for (u32 i = 0; i < 8; i++) V.beta[i] = BUILD_ID;   // for experiments: a constant in place of the firmware digest
#else
  extern const u32 etx[]; digest(V.beta, (const u32 *)0x08000000, ((u32)etx - 0x08000000) / 64, 6, 0);
#endif
  PHASE(1); trace(); statement(); if (FIXED) wipe(V.stmt, 320);
  zone(); for (u32 c = 0; c < KP; c++) store(c, c - D0 < 32 ? 0 : rows(v, 0, c), extras(v + 32, c, 2));
  static const u32 START[8] = {0x64656573, 0x31667270, T | KP << 16, 32 * T, 10}; copy(V.st, START, 32); V.fill = V.steps = 0; say(V.stmt, 80);
  PHASE(2); commit(); PHASE(3); trace(); step1(); PHASE(4); step2(); PHASE(5); step3(); PHASE(6); trace(); step5a(); PHASE(7); step5b(); PHASE(8); step6(); PHASE(9); step7(); PHASE(10); step9();
  PHASE(11); copy(V.key, V.st, 32); wipe(V.block, 64);
  for (u32 i = 0;; i++) { if (i >> 17) stop(GAVE_UP); V.block[0] = NONCE0 + i; H(V.st, V.key, V.block, HI(2, 2, T), V.steps << 2); PROOF(1); if (FIXED || !(V.st[6] & 1023)) break; }
  V.steps++; emit(V.block, 2); q[0] = V.st[6]; q[1] = V.st[7]; sibling(q + 2, 1);
  PHASE(12); open(q); if (held) gate(); if (!run) V.count = chunks; PHASE(13); }
// Approve. The request holds network, account, k, the number of notes, the salt, two notes (r, psi, value, position) and the signed data, which start with the input digest.
// The device computes the identifiers under its own key, the input digest and the sighash. It reads each byte from the host once.
static NOINLINE u32 approve(const u8 *q, u32 len) { u32 *w = signer_work, *b = w + 1024, *l = b + 16, *ak = l + 16, *e = ak + 8;
  if (len < 432 || len > 4096 || (len - 368) % 64) return REQUEST;
  copy(w, q, len); u32 k = w[2], n = w[3]; if (k > 8 || n - 1 > 1) return REQUEST;
  copy(V.path, w, 8); derive(V.seed, V.path); H(ak, V.keys, V.keys + 8, HI(0, 0, 0), 0); wipe(l, 64);
  for (u32 i = 0; i < n; i++) { u32 *note = w + 12 + 40 * i; wipe(b, 64); copy(b, ak, 32); H(b, note, b, HI(1, 0, 0), 0); copy(b + 8, note + 16, 8); H(b, note + 8, b, HI(1, 3, 0), 0);
    copy(b + 8, note + 18, 32); b3_compress(e, KEY_LEAF, b, 0, 0, B3_LF(64, B3_KEYED | B3_START)); copy(b, note + 26, 56); b[14] = b[15] = 0; b3_compress(l + 8 * i, e, b, 0, 0, B3_LF(56, B3_KEYED | B3_END | B3_ROOT));
    for (u32 j = i; j < 2; j++) { copy(V.rho + 16 * j, note + 8, 32); copy(V.rho + 16 * j + 8, l + 8 * i, 32); } }
  H(e, w + 4, l, HI(1, 4, 0), 255 << k & 255); wipe(b, 64);
  while (k--) { b[0] = k; copy(b + 2, e, 32); b3_compress(e, KEY_LADDER, b, 0, 0, B3_LF(40, 27)); }
  if (differ(e, w + 92, 32)) return NOT_LISTED;
  digest(V.msg, w + 92, (len - 368) / 64, 4, 256); return 0; }
u32 signer_sign(const struct sign_in *in) { wipe(&V, sizeof V); copy(V.seed, in->seed, 32); copy(V.rnd, in->noise, 32);
  if (!(verdict = approve(in->aux, in->aux_len))) {
#ifdef NO_GATE
  if (!__builtin_setjmp(escape)) prove();
#else
  if (!__builtin_setjmp(escape)) for (run = 0; run < 2; run++) prove();
#endif
  }
#ifdef COUNT_CALLS
  COUNT(calls);
#endif
  wipe(&V, sizeof V); wipe(signer_work, sizeof signer_work); return verdict; }
void signer_key(const u32 *seed, u8 *key) { static const u32 PATH[16] = {1}; derive(seed, PATH); H((u32 *)key, V.keys, V.keys + 8, HI(0, 0, 0), 0); wipe(V.keys, 128); }
u32 signer_kat(void) { u32 o[8]; H(o, NIL, NIL, 0, 0); return o[0] ^ KAT; }
