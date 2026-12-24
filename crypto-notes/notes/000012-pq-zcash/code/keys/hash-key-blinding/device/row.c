// The key proof (row) for a small device: one source for the SHAKE128 and BLAKE3 formats, and for the host.
// No branch and no address depends on a secret. All large data live in one arena:
//   table   coefficient c of the eight polynomials, as two groups of 16 bit planes; the sumcheck borrows this room and the table is then rebuilt
//   coset   32 columns; between commitment and openings it keeps the messages and challenges
#include "signer.h"
#include "field.h"
#include "hash.h"
#include "shake.h"
#include "row.h"
#ifndef FIXED   // 1: challenges that ignore the messages, to compare the traces of two keys
#define FIXED 0
#endif
#if defined(__arm__) && defined(PROFILE)
#define STAGE(n) MARK(n)
#else
#define STAGE(n)
#endif
enum { H = NQ + 1, K0 = H + NM, K1 = K0 + RHO - 1, NS = (NROW + 1) * NM, ND = NROW * NM, NJ = NW / 2, L0 = 1 + 2 * LR, NDEF = NW - 16, NMSG = 56 + 2 * LR, NCOIN = 33 + LR,
       oG = 0, oMSG = K1, oNONCE = oMSG + NMSG, oDER = oNONCE + 10, oTAU = oDER + 8, oRHO = oTAU + 9, oS = oRHO + 9, oTH = oS + 6, oR = oTH + 1, oSG = oR + 7, oU = oSG + 7, oE = oU + 3, oGK = oE + 38, oY = oDER };
_Static_assert(oGK + NKS <= 256 && oY + K0 <= 256 && NM <= L0 + 46 && 3 * NM <= 8 * H && NJ + 418 <= 8 * K1 && NW <= 16 * H && NM <= 38 + NKS && (!SHAKE || LGS & 1) && 3 * NJ + 64 <= 8 * K1 && 2 * ND + 128 <= 8 * K1 && NKS <= 12, "room");
u32 signer_work[32 * (K1 + 32)] __attribute__((aligned(8))); const u32 signer_work_len = sizeof signer_work;
#define TABLE ((u32(*)[32])signer_work)
#define COSET (TABLE + K1)
#define ROOM ((F *)signer_work)
#define KEEP ((F *)COSET)
#define NONCE ((u32 *)(KEEP + oNONCE))
static struct { u32 head[BLK], secret[32], key[8 + BLK], cap[8], first[8], st[8], out[SHAKE ? 50 : 16], n, msg, coin, strata, bad; u16 place[NQ];
  u32 tops[BLK], stack[(FAN - 1) * LEVELS + 1][8], open[OPENW + 8 * ((FAN - 1) * LEVELS + TOPS - 1)];
#if CHECK
  u32 seen[NQ][2];
#endif
} S;   // head: message, public words, label; secret: the 16 input words; key: what the mask calls read; out: the last answer
#define ANS (S.out + 8 * SHAKE)

// ---- the word program
typedef struct { u32 lo, hi; } Word;
static Word word(const u32 *w, u32 i) { const u32 *p = i < NW ? w + 2 * i : i < NW + NPI ? S.head + 8 + 2 * (i - NW) : CON + 2 * (i - NW - NPI); return (Word){p[0], p[1]}; }
static inline Word move(Word x, u32 k) { u32 r = k >> 4 & 31;
  switch (k >> 9) { case 0: return (Word){x.lo >> r | x.lo << (-r & 31), x.hi >> r | x.hi << (-r & 31)}; case 1: return (Word){x.hi, 0}; case 2: return (Word){0, x.lo}; default: return (Word){0, x.hi}; } }
// sums the terms of a row by flags: v[0], v[1], v[2] for 13, 14, 15 and v[3] for 8
static NI const u16 *terms(Word *v, const u32 *w, const u16 *t, u32 n) { FOR(i, 4) v[i] = (Word){0, 0};
  for (; n--; t++) { u32 k = KIND[*t >> 9], f = k & 8 && !(k & 4) ? 3 : (k & 15) - 13; Word y = move(word(w, *t & 511), k); v[f].lo ^= y.lo; v[f].hi ^= y.hi; }
  return t; }
static NI void trace(u32 *w) { const u16 *t = TERM; Word v[4]; copy(w + 2 * NDEF, S.secret, 128);
  FOR(c, NDEF) { t = terms(v, w, t + 1, TERMS[c] - 1); w[2 * c] = (v[0].lo + v[1].lo) ^ v[2].lo; w[2 * c + 1] = (v[0].hi + v[1].hi) ^ v[2].hi; } }
static const u16 *start(u32 c) { const u16 *t = TERM; FOR(i, c < NR ? c : NR) t += TERMS[i]; return t; }
// the two operands of row c, whose terms begin at *t
static NI void operands(u32 *a, u32 *b, const u32 *w, const u16 **t, u32 c) { Word v[4];
  if (c >= NR) { a[0] = a[1] = b[0] = b[1] = 0; return; }
  *t = terms(v, w, *t, TERMS[c]); u32 m = 0x7fffffff;
  a[0] = (v[0].lo ^ v[2].lo) & m; a[1] = (v[0].hi ^ v[2].hi) & m; b[0] = (v[1].lo ^ v[2].lo) & m; b[1] = (v[1].hi ^ v[2].hi) & m;
#if CHECK   // the row holds
  u32 l = v[0].lo ^ v[1].lo ^ v[2].lo, h = v[0].hi ^ v[1].hi ^ v[2].hi, p = l ^ v[3].lo, q = h ^ v[3].hi;
  S.bad |= ((a[0] & b[0]) ^ (l & m) ^ (p >> 1 | q << 31)) | ((a[1] & b[1]) ^ (h & m) ^ (q >> 1 | p << 31));
#endif
}

// ---- masks and the table
static NI void masks(u32 i) {   // the symbols of mask call i
#if SHAKE
  blocks(ks, S.key, 5); tag(MASK, 0, i); kfo(S.out, ks, 25); ul(ANS, ANS, 16);
#else
  call(ANS, MASK, 0, i, S.key, S.key + 8, B3_WIDE);
#endif
}
enum { PER = BLK / 4, DATA0 = SHAKE ? 4 : 0 };
static u32 *place(u32 row, u32 c) { return TABLE[c] + row / 4 * 16; }
// symbols NJ .. end - 1 (extra symbols and pads) go to f; derive: compute the pads that are products and powers
static NI void pads(u32 end, u32 derive, void (*f)(u32, F *)) { F *b = (F *)ANS, *d = KEEP + oDER;
  for (u32 j = end; j-- > NJ;) { u32 n = j + DATA0, k = NS - 1 - L0 - j; if (n % PER == PER - 1 || j == end - 1) masks(n / PER);
    F *x = b + n % PER;
    if (derive && (k == 44 || k == 45 || k - 47 < 7)) { F y = *x; val(&y);
      if (k == 44) d[7] = y; else if (k == 45) mul(d + 7, d + 7, &y), unval(d + 7); else sqr(&y, 1 << (k - 47)), unval(&y), d[k - 47] = y; }
    f(j, k == 46 ? d + 7 : k - 54 < 7 ? d + k - 54 : x); } }
static void to_table(u32 j, F *x) { put(place(j / NM, H + j % NM), j / NM % 4, x); }
static NI void coefficients(u32 from, u32 to) { F *b = (F *)ANS; u32 have = -1;   // the mask coefficients of rows from .. to - 1 of the table
  for (u32 c = from; c < to; c++) FOR(g, 2) { F *x = b;
    if (c >= H && !g) { if (c >= K0) wipe(TABLE[c], 64); continue; }
#if SHAKE
    u32 n = 4 * ((NS + 3) / 4 + 1) + 8 * c + 4 * g; if (n / 8 != have) masks(have = n / 8); x += n % 8;
#else
    masks((NS + 7) / 8 * 2 + 256 * g + c);
#endif
    FOR(k, 4) { u32 i = 4 * g + k; if (i > NROW + 2 || (c >= K0 && i != NROW + 2)) put(place(i, c), k, &ZERO); else if (c < H || i > NROW) put(place(i, c), k, x + k); } } }
static NI void data(u32 derive) { u32 *w = signer_work; trace(w); FOR(j, NJ) to_table(j, (F *)w + j); wipe(w, 8 * NW); pads(NS, derive, to_table); coefficients(H, K1); }
static void symbol(F *r, u32 row, u32 c) { get(r, place(row, c), row % 4); val(r); }

// ---- columns and trees
static void shift(u32 *m, u32 i) { FOR(p, 16) m[p] ^= CANTOR[16 * i + p]; }
static NI void twiddle(u32 *m, u32 x) { FOR(p, 16) m[p] = 0xc0804000; for (u32 i = 0; x; x >>= 1, i++) if (x & 1) shift(m, i); }   // the product by omega(x)
static NI void columns(u32 x) { u32 m[16];   // the values at the points x .. x + 31; blocks of a layer go in Gray order
  blocks(COSET, TABLE, 128); twiddle(m, x >> 5); planes(COSET[0], TABLE[32], 64, m, 2); twiddle(m, x >> 6); planes(COSET[0], TABLE[64], 2 * (K1 - 64), m, 2);
  for (u32 l = 5; l--;) { twiddle(m, x >> l);
    FOR(i, 16 >> l) { u32 b = (i ^ i >> 1) << (l + 1); if (i) shift(m, 1 + __builtin_ctz(i)); planes(COSET[b], COSET[b + (1 << l)], 2 << l, m, x >> l < 256 ? 3 : 1); } }
#if !SHAKE
  FOR(i, 16) polys(COSET[2 * i]);
#endif
}
static NI void step(const u32 *m) {   // one step of the chain on a full block of digests
#if SHAKE
  copy(ks, S.st, 32); copy(ks + 8, m, 128); tag(STEP, S.n++, 0); kfo(S.st, ks, 4);
#else
  call(S.st, STEP, ++S.n, 0, S.st, m, 0);
#endif
}
// hashes stratum j; its top digests go to tops, and the opening of column x, if it lies here, to S.open
static NI void stratum(u32 j, u32 x, u32 *tops) { u32 *d = S.stack[0];
  for (u32 i = j << LGS; i < (j + 1) << LGS; i++) { u32 *c = COSET[i % 32], n = i, *sib = S.open + OPENW;
    if (i % 32 == 0) columns(i);
    if (i == x) copy(S.open, c, 4 * OPENW);
#if SHAKE
    blocks(ks, S.first, 1); is(ks + 8, c, 16); tag(COLUMN, 0, i); kfo(d, ks, 4);
#else
    call(d, COLUMN, 0, i, S.head, c, 0); call(d, COLUMN, 1, i, d, c + 16, 0);
#endif
    for (u32 l = 0, y = x;; l++, n /= FAN, y /= FAN, sib += 8 * (FAN - 1)) {
      if ((n ^ y) - 1 < (l < LEVELS ? FAN : TOPS) - 1) to_wire(sib + 8 * ((n ^ y) - 1), d);
      if (l == LEVELS) { copy(tops + n % TOPS * 8, d, 32); break; }
      if (n % FAN != FAN - 1) { d += 8; break; }
      d -= 8 * (FAN - 1);
#if SHAKE
      blocks(ks, d, 4); wipe(ks + 32, 32); tag(NODE, l + 1, n / 4); kfo(d, ks, 4);
#else
      call(d, NODE, l + 1, n / 2, S.first, d, 0);
#endif
    } } }
static NI void commit(void) { from_wire(S.st, CID);
#if SHAKE
  is(S.tops, S.head, 16); S.n = 0;
#else
  copy(S.tops, S.head, 64); S.n = -1;
#endif
  step(S.tops); copy(S.first, SHAKE ? S.tops : S.st, 32);   // the key of columns or of nodes
  for (u32 j = NQ - S.strata; j < NQ; j++) { u32 *t = S.tops + j % 2 * (BLK / 2); stratum(j, -1, t);
#if CHECK
    FOR(i, 2) S.seen[j][i] = t[i] ^ t[BLK / 2 - 8 + 2 + i];
#endif
    if (j % 2) step(S.tops); }
  copy(S.cap, S.st, 32); }
static NI void squeeze(u32 *o, u32 j, u32 words) {   // side calls on the state
#if SHAKE
  copy(ks, S.st, 32); wipe(ks + 8, 128); tag(SQUEEZE, j, 0); kfo(S.out, ks, 25); ul(o, S.out, words / 2);
#else
  static const u32 zero[16]; call(S.out, SQUEEZE, S.n, j, S.st, zero, B3_WIDE); copy(o, S.out, 4 * words);
#endif
}
// absorbs n elements, finds the least nonce with the given zero bits and returns the challenge; whole: keep the whole answer
static NI void send(const F *m, u32 n, u32 bits, F *coin, u32 whole) { u32 words = 4 * n, *nonce = NONCE + S.coin++, mask = S.strata < NQ || FIXED ? 0 : (1 << bits) - 1, c = 0, end = 128 << bits, *a = S.out;
  const u32 *p = m->w;
#if SHAKE
  u32 z[2];
  for (;; p += 32, words -= 32) { copy(ks, S.st, 32); if (words < 32) wipe(ks + 8, 128); is(ks + 8, p, words < 32 ? words / 2 : 16); if (words <= 32) break; tag(STEP, S.n++, 0); kfo(S.st, ks, 4); }
  for (;; c++) { if (c == end) { S.bad |= 1; break; } tag(STEP, S.n, c); kfo(a, ks, 8); ul(z, a + 40, 1); if (!(z[0] & mask)) break; }
  if (whole) kfo(a, ks, 25);
  S.n++; copy(S.st, a, 32); ul(a + 8, a + 8, whole ? 16 : 2);
#else
  u32 b[16];
  for (; words > 16; p += 16, words -= 16) step(p);
  wipe(b, 64); copy(b, p, 4 * words); S.n++;
  for (;; c++) { if (c == end) { S.bad |= 1; break; } call(a, STEP, S.n, c, S.st, b, B3_WIDE); if (!(a[15] & mask)) break; }
  copy(S.st, a, 32);
#endif
  if (FIXED) copy(a + 8, TF + 63 + S.coin, 32 << 2 * SHAKE), copy(S.st, CID, 32);
  *nonce = c; if (coin) copy(coin, a + 8, 16); }
static void answer(const F *h, u32 n, u32 bits, F *coin) { F *m = KEEP + oMSG + S.msg; FOR(i, n) add(m + i, h + i); S.msg += n; send(m, n, bits + GX - 2, coin, 0); }

// ---- the masked combination g = V + sum of z_i U_i
static void basis(F *g, const F *t, u32 c, u32 q, u32 j) {   // g += t N_c N_q y_j (j = 7: no factor); y_j^2 = y_j + y_(j+1)
  if (j == 7) { if (!q) { add(g + c, t); return; } j = __builtin_ctz(q); q &= q - 1; }
  if (c >> j & 1) basis(g, t, c, q, 7), basis(g, t, c ^ 1 << j, q, j + 1); else basis(g, t, c | 1 << j, q, 7); }
static NI void combination(void) { F *g = KEEP + oG, *z = KEEP + oTAU, u[NROW + 2], t; wipe(g, 16 * K1);
  FOR(j, SHAKE ? 1 + (RHO > 5) : (RHO + 1) / 2) squeeze(z[(SHAKE ? 10 : 4) * j].w, j, SHAKE ? 40 : 16);
  FOR(c, K1) { symbol(&t, NROW + 2, c); add(g + c, &t); if (c >= K0) continue;
    FOR(i, NROW + 2) symbol(u + i, i, c);
    FOR(q, RHO) { t = u[NROW + 1]; for (u32 i = NROW + 1; i--;) mul(&t, &t, z + 2 * q + 1), add(&t, u + i);
      mul(&t, &t, z + 2 * q); basis(g, &t, c, q, 7); } }
  wipe(u, sizeof u); }

// ---- sumcheck
static NI void eq(F *e, const F *r, u32 n) { e[0] = ONE; FOR(j, n) FOR(i, 1 << j) mul(e + (1 << j) + i, e + i, r + j), add(e + i, e + (1 << j) + i); }
static void fold(F *o, const F *a, const F *b, const F *r) { F t = sum(a, b); mul(&t, &t, r); *o = sum(a, &t); }
// n rounds from the values g on the grid {0, 1, infinity}^n; tau: the weights of the later variables, or none
static NI void grid(F *g, u32 n, const F *tau, F *coins) { u32 size = 1; FOR(i, n) size *= 3;
  FOR(j, n) { F *e = KEEP + oE + 32, p[3] = {0}, h[2], *r = coins + j, q; u32 k = n - 1 - j; size /= 3; if (tau) eq(e, tau + j + 1, k);
    FOR(y, 1 << k) { u32 i = 0; for (u32 b = k; b--;) i = 3 * i + (y >> b & 1); FOR(x, 3) if (tau) mad(p + x, e + y, g + 3 * i + x); else add(p + x, g + 3 * i + x); }
    h[0] = p[0]; h[1] = p[2]; if (tau) add(h, p + 1), add(h, p + 2);
    answer(h, 2, 3, r); q = *r; sqr(&q, 1); add(&q, r);
    FOR(i, size) { F t; fold(&t, g + 3 * i, g + 3 * i + 1, r); mad(&t, &q, g + 3 * i + 2); g[i] = t; } } }
// plain rounds on the sum of a[i][c] b[i][c], over i < rows and c < cols
static NI void plain(F *a, F *b, u32 rows, u32 cols, F *coins) {
  for (; rows > 1; rows = (rows + 1) / 2, coins++) { F h[2] = {0};
    FOR(i, rows / 2) FOR(c, cols) { F *x = a + 2 * i * cols + c, *y = b + 2 * i * cols + c, u = sum(x, x + cols), v = sum(y, y + cols); mad(h, x, y); mad(h + 1, &u, &v); }
    if (rows & 1) FOR(c, cols) { F t; mul(&t, a + (rows - 1) * cols + c, b + (rows - 1) * cols + c); add(h, &t); add(h + 1, &t); }
    answer(h, 2, 3, coins);
    FOR(s, 2) { F *x = s ? b : a; FOR(i, (rows + 1) / 2) FOR(c, cols) fold(x + i * cols + c, x + 2 * i * cols + c, 2 * i + 1 < rows ? x + (2 * i + 1) * cols + c : &ZERO, coins); } } }
// g[point] += e (a & b) at the points of the grid over 2^l pairs of rows; the Boolean points cancel against the third operand
static void spread(F *g, const F *e, const F *a, const F *b, F *t, u32 l, u32 size, u32 inf) {
  if (!l) { if (inf) { F x; FOR(i, 4) x.w[i] = a->w[i] & b->w[i]; mad(g, e, &x); } return; }
  u32 h = 1 << --l; size /= 3; spread(g, e, a, b, t, l, size, inf); spread(g + size, e, a + h, b + h, t, l, size, inf);
  FOR(i, h) t[i] = sum(a + i, a + h + i), t[h + i] = sum(b + i, b + h + i);
  spread(g + 2 * size, e, t, t + h, t + 2 * h, l, size, 1); }
// s[point] = x^n s[point] + sum over l of x^l a b, on the grid over four entries a[0..3][l]; blocks: how many are not zero
static NI void quad(F *s, const F *a, const F *b, u32 n, u32 blocks) {
  for (u32 l = n; l--;) { F v[2][9];
    FOR(k, 2) { F *y = v[k]; const F *x = (k ? b : a) + l; FOR(i, 4) y[i / 2 * 3 + i % 2] = i < blocks ? x[i * n] : ZERO;
      y[2] = sum(y, y + 1); y[5] = sum(y + 3, y + 4); FOR(i, 3) y[6 + i] = sum(y + i, y + 3 + i); }
    FOR(i, 9) mulx(s + i), mad(s + i, v[0] + i, v[1] + i); } }
static NI void rows(u32 *w) { F *R = ROOM + NJ, *tau = KEEP + oTAU, *rho = KEEP + oRHO, *e = KEEP + oE, *d = R + 384, *g = d + 12, *s = g + 9, *w78 = s + 9, t; const u16 *p, *q, *at[3];
  // variables 0 to 4: products of bits. The weight tau_6 lets rows c and c + 64 share one element.
  F *a = R + 243, *b = a + 32; wipe(R, 16 * 243); eq(e, tau + 5, 4);
  FOR(k, 6) { u32 blk = k / 2 * 4 + k % 2, c = 32 * blk; p = start(c); q = start(c + 64);
    FOR(i, 32) operands(a[i].w, b[i].w, w, &p, c + i), operands(a[i].w + 2, b[i].w + 2, w, &q, c + 64 + i);
    spread(R, e + blk, a, b, b + 32, 5, 243, 0); }
  STAGE(20); grid(R, 5, tau, rho); STAGE(21);
  // variables 5 and 6
  wipe(d, 16 * 21); eq(e, rho, 5); eq(w78, tau + 7, 2); a = R; b = R + 128;
  FOR(k, 3) { wipe(s, 144);
    for (u32 h = 2; h--;) { wipe(R, 4096); p = start(128 * k);
      FOR(i, 128) { F x = ZERO; u32 y[2], c = 128 * k + i; if (c >= NR) break; operands(x.w, y, w, &p, c); scatter(a + i / 32 * 32, x.w[h], e + i % 32); scatter(b + i / 32 * 32, y[h], e + i % 32);
        if (h) x.w[0] &= y[0], x.w[1] &= y[1], mad(d + c / 32, e + i % 32, &x); }
      quad(s, a, b, 32, k < 2 ? 4 : 3); }
    FOR(i, 4) add(s + i / 2 * 3 + i % 2, d + 4 * k + i);
    FOR(i, 9) mad(g + i, w78 + k, s + i); }
  grid(g, 2, tau + 5, rho + 5); STAGE(22);
  // variables 7 and 8
  eq(w78, rho + 5, 2); wipe(R, 16 * 384); wipe(s, 144); b = R + 192;
  FOR(k, 3) { at[k] = start(128 * k); g[k] = ZERO; FOR(i, 4) mad(g + k, w78 + i, d + 4 * k + i); }
  FOR(i, 128) { mul(&t, e + i % 32, w78 + i / 32);
    FOR(k, 3) if (128 * k + i < NR) { u32 x[2], y[2]; operands(x, y, w, at + k, 128 * k + i); FOR(h, 2) scatter(a + 64 * k + 32 * h, x[h], &t), scatter(b + 64 * k + 32 * h, y[h], &t); } }
  quad(s, a, b, 64, 3); add(s, g); add(s + 1, g + 1); add(s + 3, g + 2); grid(s, 2, tau + 7, rho + 7);
  eq(w78, rho + 7, 2); FOR(k, 2) FOR(l, 64) { F *x = (k ? b : a) + l; mul(x, x, w78); mad(x, x + 64, w78 + 1); mad(x, x + 128, w78 + 2); }
  STAGE(23);
  // the bits of a word, then the two operands
  t = ONE; FOR(l, 64) mul(a + l, a + l, &t), mulx(&t);
  plain(a, b, 64, 1, KEEP + oS); a[1] = *b; answer(a, 2, 3, KEEP + oTH); }
static void weight(F *e, u32 c) { mul(e, KEEP + oE + c % 16, KEEP + oE + 16 + c / 16); }   // eq(rho, c)
static NI void collect(F *p, const u32 *w, u32 k) { const u16 *t = TERM; wipe(p, 1024);     // p[l] = sum of eq(rho, c) times bit l, over the terms of kind k
  FOR(c, NR) FOR(i, TERMS[c]) { u32 x = *t++; if (x >> 9 == k && (x &= 511) < NW) { F e; weight(&e, c); scatter(p, w[2 * x], &e); scatter(p + 32, w[2 * x + 1], &e); } } }
static const F *side(const F *gy, u32 k, u32 l) { k = KIND[k]; gy += 64 * ((k & 15) - 13); return k >> 9 ? l < 32 ? &ZERO : gy + l - 32 : gy + ((l & 32) | ((l - (k >> 4)) & 31)); }
static void cube(F *g, const F *a, const F *b, F *t, u32 l, u32 size) {   // g[point] += a b on the grid over 2^l entries
  if (!l) { mad(g, a, b); return; }
  u32 h = 1 << --l; size /= 3; cube(g, a, b, t, l, size); cube(g + size, a + h, b + h, t, l, size);
  FOR(i, h) t[i] = sum(a + i, a + h + i), t[h + i] = sum(b + i, b + h + i);
  cube(g + 2 * size, t, t + h, t + 2 * h, l, size); }
static NI void bits(u32 *w) { F *gy = ROOM + NJ, *x = gy + 192, *y = x + 96, *r = KEEP + oR, *th = KEEP + oTH, *e = y + 96, t, u, c;
  // weights of the bits of a row, for the flags 13, 14 and 15
  eq(x, KEEP + oS, 6); eq(e, KEEP + oRHO + 4, 5); eq(KEEP + oE, KEEP + oRHO, 4); copy(KEEP + oE + 16, e, 16 * 22);
  t = *th; u = *th; sqr(&u, 1); c = x[63];
  FOR(l, 64) { F *a = gy + l, *b = a + 64; mul(a, x + l, &t); mul(b, x + l, &u); gy[128 + l] = sum(a, b); FOR(i, 3) add(a + 64 * i, &c);
    if (l % 32 == 31) FOR(i, 3) a[64 * i] = ZERO;
    mulx(&t); x[l] = c; mulx(&c); }
  FOR(l, 64) FOR(i, 3) add(gy + 64 * i + l, x + ((l - 1) & 63));
  F *g = x + 64; wipe(g, 16 * 27);
  FOR(k, NKS) { collect(x, w, k); FOR(o, 8) { FOR(i, 8) e[i] = *side(gy, k, 8 * o + i); cube(g, e, x + 8 * o, e + 8, 3, 27); } }
  STAGE(25); grid(g, 3, 0, r); eq(e, r, 3); wipe(x, 16 * 192);
  FOR(k, NKS) FOR(l, 64) mad(x + l / 8 * NKS + k, e + l % 8, side(gy, k, l));
  FOR(k, NKS) { collect(gy, w, k); FOR(l, 64) mad(y + l / 8 * NKS + k, e + l % 8, gy + l); }
  plain(x, y, 8, NKS, r + 3); copy(KEEP + oGK, x, 16 * NKS); STAGE(26);
  // the last variable chooses a word of the symbol
  F *a = gy + 64, h[2] = {0}; const u16 *p = TERM; eq(gy, r, 6); wipe(a, 16 * NW);
  FOR(c, NR) { weight(&t, c); FOR(i, TERMS[c]) { u32 z = *p++; if ((z & 511) < NW) mad(a + (z & 511), &t, KEEP + oGK + (z >> 9)); } }
  FOR(j, NJ) { gather(&t, gy, w + 4 * j, 2); gather(&u, gy, w + 4 * j + 2, 2); mad(h, a + 2 * j, &t); add(&t, &u); u = sum(a + 2 * j, a + 2 * j + 1); mad(h + 1, &u, &t); }
  answer(h, 2, 3, r + 6); FOR(j, NJ) fold(gy + j, a + 2 * j, a + 2 * j + 1, r + 6); }
static F tower(u32 i, u32 k) { F t = TF[(1 << i) - 1 + (k & ((1 << i) - 1))]; t.w[0] ^= k >> i & 1; return t; }   // t_i^(2^k)
static u32 turn(u32 i) { return (i << 3 | i >> 4) & 127; }   // the bit of a symbol that names the product of the t_i over the bits of i
static NI void pad_weights(F *a, F *e, F q) {   // weights of the pads in the data rows (a) or in the pad row (e), times q
  F *m = KEEP + oMSG + 30, *th = KEEP + oTH, t;
#define SET(k, v) ((k) >= NM ? a && (a[NS - 1 - (k)] = v, 0) : e && (e[NM - 1 - (k)] = v, 0))
  FOR(b, 7) SET(L0 + 47 + b, ONE), SET(L0 + 54 + b, KEEP[oSG + b]);
  for (u32 j = 22; j--;) { const F *r = KEEP + (j >= 15 ? oR + j - 15 : j >= 9 ? oS + j - 9 : oRHO + j); F s = *r; sqr(&s, 1);
    if (j == 14) { t = sum(m + 1, th); mul(&t, &t, &q); SET(L0 + 44, t); t = *th; sqr(&t, 1); add(&t, m); mul(&t, &t, &q); SET(L0 + 45, t); SET(L0 + 46, q); }
    if (j >= 9) { add(&s, r); mul(&t, &s, &q); SET(L0 + 2 * j, q); SET(L0 + 2 * j + 1, t); mul(&q, &q, r); }
    else { t = sum(r, KEEP + oTAU + j); mul(&t, &t, &q); SET(L0 + 2 * j, t); add(&s, KEEP + oTAU + j); mul(&t, &s, &q); SET(L0 + 2 * j + 1, t); } } }
static void to_room(u32 j, F *x) { ROOM[ND + j] = *x; }
static NI void symbols(u32 *w) { F *mu = ROOM + NJ, *s = mu + NJ, *a = ROOM, *c = ROOM + 2 * ND, *sg = KEEP + oSG, t, u;
  // a_k = c_k sum over j of mu_j W_j^(2^-k): sums over the bits of W_j, then one butterfly for each generator of the tower
  wipe(s, 2048); FOR(j, NJ) FOR(h, 4) scatter(s + 32 * h, w[4 * j + h], mu + j);
  FOR(i, 128) a[i] = s[turn(i)];
  c[0] = ONE;
  FOR(i, 7) { u32 h = 1 << i; F r = sum(&ONE, KEEP + oR + (i + 3) % 7);
    FOR(k, h) { t = tower(i, -k); for (u32 n = k; n < 128; n += 2 * h) mad(a + n, &t, a + n + h), add(a + n + h, a + n);
      mul(&t, &t, &r); add(&t, &ONE); u = sum(&t, &r); mul(c + h + k, c + k, &u); mul(c + k, c + k, &t); } }
  FOR(k, 128) mul(a + k, a + k, c + k);
  FOR(b, 7) { t = ZERO; FOR(k, 64 >> b) add(&t, a + 2 * k + 1);
    answer(&t, 1, 2, sg + b);
    FOR(k, 64 >> b) { t = a[2 * k + 1]; sqr(&t, 1 << b); mul(&t, &t, sg + b); a[k] = sum(a + 2 * k, &t); }
    FOR(k, 128) if (k >> b & 1) sqr(c + k, 1 << b), mul(c + k, c + k, sg + b); }
  STAGE(28);
  // the weight of symbol j is the sum of c_k mu_j^(2^k), a linear map given by its values on the tower basis
  for (u32 i = 7; i--;) { u32 h = 1 << i; FOR(k, h) { t = tower(i, k); for (u32 n = k; n < 128; n += 2 * h) add(c + n, c + n + h), mad(c + n + h, &t, c + n); } }
  FOR(i, 128) a[turn(i)] = c[i];
  copy(c, a, 2048); FOR(j, NJ) t = mu[j], unval(&t), gather(a + j, c, t.w, 4);
  wipe(a + NJ, 16 * (ND - NJ)); pad_weights(a, 0, ONE);
  F *d = ROOM + ND; trace(d->w); pads(ND, 0, to_room); FOR(j, ND) val(d + j);
  STAGE(29); plain(a, d, NROW, NM, KEEP + oU); }
static NI void row_weights(F *e) { F *u = KEEP + oU, q = ONE, t;   // weights of the pad row
  wipe(e, 16 * NM); for (u32 j = LR; j--;) { t = u[j]; sqr(&t, 1); add(&t, u + j); e[NM - 2 - 2 * j] = q; mul(e + NM - 3 - 2 * j, &t, &q); mul(&q, &q, u + j); }
  pad_weights(0, e, q); }
static NI void last(void) { F *a = KEEP + oE, *e = ROOM, *n = e + NM, *co = (F *)S.stack, x = ZERO, be, t, y;
  copy(a, ROOM, 16 * NM); row_weights(e); FOR(c, NM) mad(&x, e + c, ROOM + ND + c);
  data(0); row_weights(e); wipe(n, 48); n[1] = x;
  FOR(c, NM) { symbol(&t, NROW + 1, H + c); mad(n, e + c, &t); mad(n + 1, a + c, &t); symbol(&t, NROW, H + c); mad(n + 2, a + c, &t); }
  answer(n, 3, 4, &be); t = e[NJ % NM]; mad(&t, &be, a + NJ % NM); eq(co, KEEP + oU, LR);
  S.bad |= !nonzero(a + NM - 1) | !nonzero(co + NJ / NM) | !nonzero(&be) | !nonzero(&t);
  FOR(i, NROW) mul(co + i, co + i, &be);
  co[NROW] = be; sqr(co + NROW, 1); coefficients(0, H);
  FOR(c, K0) { symbol(&y, NROW + 1, c); FOR(i, NROW + 1) symbol(&t, i, c), mad(&y, co + i, &t); KEEP[oY + c] = y; }
  send(KEEP + oY, K0, GQ, 0, 1);
#if SHAKE
  copy(S.place, ANS + 4, 2 * NQ);
#else
  squeeze((u32 *)S.place, 0, NQ / 2);
#endif
}
// everything between the commitment and the openings
static NI void messages(void) { F *m = KEEP + oMSG, *tau = KEEP + oTAU; u32 *w = signer_work;
  copy(S.st, S.cap, 32); S.n = SHAKE + S.strata / 2; S.coin = S.msg = 0;
  combination(); STAGE(11); send(KEEP + oG, K1, 5 + GX - 2, 0, 1);
#if SHAKE
  copy(tau, ANS, 128); tau[8] = tau[6];
#else
  FOR(j, 3) squeeze(tau[4 * j].w, j, j < 2 ? 16 : 4);
#endif
  tau[6] = TAU6;
  FOR(i, NMSG) { u32 j = NS - 1 - (i < 30 ? L0 + i : i < 32 ? L0 + 14 + i : i < 46 ? L0 - 2 + i : i < 53 ? L0 + 1 + i : i - 52); if (i < NMSG - 3) symbol(m + i, j / NM, H + j % NM); else m[i] = ZERO; }
  FOR(i, 8) { u32 j = NS - 1 - L0 - (i < 7 ? 54 + i : 46); get(KEEP + oDER + i, place(j / NM, H + j % NM), j / NM % 4); }
  trace(w); STAGE(12); rows(w); STAGE(24); bits(w); STAGE(27); symbols(w); STAGE(30); last(); STAGE(31); }

// ---- the signer
const u8 *row_id; const u32 signer_key_len = 32;
#define SPONGE ((sponge *)(signer_work + 64))
static void keyed(const u32 *seed, u32 use) { static const u32 zero[20]; u32 n[2] = {use}; kmac256_init(SPONGE, (const u8 *)seed, 32, "pq eo"); sp_absorb(SPONGE, n, 8);
#ifdef KEY_PROOF   // the wallet shell passes the seed, the label, then kind and algorithm
  extern const u32 CHAINID[8]; sp_absorb(SPONGE, CHAINID, 32); sp_absorb(SPONGE, S.strata == NQ ? seed + 16 : zero, 16); sp_absorb(SPONGE, S.strata == NQ ? seed + 8 : zero, 32);
#else
  sp_absorb(SPONGE, row_id && S.strata != 2 ? row_id : (const u8 *)zero, 80);
#endif
}
static NI void secret(u32 *a, u32 *y, const u32 *seed) { keyed(seed, 0); kmac256_end(SPONGE, a, 64); b3_short(y, CVK, a, 0, B3_LF(64, B3_END | B3_ROOT)); }
void signer_key(const u32 *seed, u8 *key) { secret(signer_work, signer_work + 16, seed); copy(key, signer_work + 16, 32); wipe(signer_work, 512); }
// keys, statement and table, from the copy of the request
static NI void derive(const struct sign_in *in) { const struct row_request *r = (void *)S.open; u32 *a = signer_work, *b = a + 16, *h = S.head;
  secret(a, b + 8, in->seed); copy(b, r->alpha, 32); FOR(i, 16) S.secret[2 * i] = a[i], S.secret[2 * i + 1] = b[i];
  copy(h, in->msg, 32); keyed(in->seed, 1); sp_absorb(SPONGE, CID, 32); sp_absorb(SPONGE, in->image, 32); sp_absorb(SPONGE, in->noise, 32);
#if SHAKE
  copy(h + 8, r->v, 32); b3_short(h + 16, r->v, b, 0, B3_LF(64, 0)); copy(h + 24, r->psi, 32);
#else
  b3_short(h + 8, CVB, b, 0, B3_LF(64, B3_END | B3_ROOT));
#endif
  sp_absorb(SPONGE, h + 8, 32 << SHAKE); sp_absorb(SPONGE, r, 64); sp_absorb(SPONGE, h, 32); sp_absorb(SPONGE, h + 24, 32 * SHAKE); kmac256_end(SPONGE, S.key, 64); copy(S.key + 16, r->omega, 32);
#if SHAKE
  copy(S.key + 24, in->noise, 32); copy(S.key + 32, in->image, 32); is(S.key, S.key, 20);
#endif
  data(1); coefficients(0, H); }
static NI void out(const void *p, u32 n) { if (S.strata == NQ) port_send(p, n); else FOR(i, n / 4) S.st[i % 8] = (S.st[i % 8] ^ ((const u32 *)p)[i]) * 0x9e3779b1; }
static NI u32 run(const struct sign_in *in, u32 strata) { u32 x[8], *r = S.open; S.strata = strata; S.bad = 0;
#ifdef KEY_PROOF   // the shell holds alpha and omega; in the BLAKE3 format, zero noise marks a host's dummy
  if (in->aux_len != AUX || !(SHAKE || nonzero((const F *)in->noise) | nonzero((const F *)in->noise + 1))) return 2;
  copy(r, in->seed + 24, 32); copy(r + 8, in->msg + 24, 32); copy(r + 16, in->aux, AUX);
#else
  if (in->aux_len != AUX) return 2;
  copy(r, in->aux, AUX);
#endif
  derive(in); STAGE(9); commit(); STAGE(10); messages();
#if CHECK   // all of it again, from the seed: the chain must end in the same state and name the same columns
  if (strata == NQ) { copy(x, S.st, 32); copy(r + 32, S.place, 2 * NQ); derive(in); commit(); messages(); S.bad |= differ(x, S.st, 32) | differ(r + 32, S.place, 2 * NQ); }
#endif
  if (S.bad) return 1;
  STAGE(40); const F *m = KEEP + oMSG; wipe(S.st, 32); out(S.head + 8 + 8 * SHAKE, 32); to_wire(x, S.cap); out(x, 32);
  FOR(i, NCOIN) { u32 n = i == NCOIN - 2 ? 3 : i - 24 < 7 ? 1 : 2;
    if (!i) out(KEEP + oG, 16 * K1); else if (i == NCOIN - 1) out(KEEP + oY, 16 * K0); else out(m, 16 * n), m += n;
    out(NONCE + i, 4); }
  for (u32 j = NQ - strata; j < NQ; j++) { u32 *t = S.tops; stratum(j, j << LGS | (S.place[j] & ((1 << LGS) - 1)), t);
#if CHECK   // the tree of this stratum must be the one committed to
    FOR(i, 2) S.bad |= S.seen[j][i] ^ t[i] ^ t[BLK / 2 - 8 + 2 + i];
    if (S.bad) return 1;
#endif
    out(S.open, sizeof S.open); }
  return 0; }
static NI u32 clear(u32 r) { wipe(&S, sizeof S);
#if SHAKE
  wipe(ks, 200);
#endif
  wipe(signer_work, sizeof signer_work); return r; }
u32 signer_sign(const struct sign_in *in) { return clear(run(in, NQ)); }
// known answer: a fixed request, the last two strata and no grinding; the reply is folded into eight words
u32 row_kat(u32 *digest) { static const u32 *const z = TF[63].w; struct sign_in in = {z, z, z, z, (const u8 *)z, AUX};
  u32 r = run(&in, 2); copy(digest, S.st, 32); return clear(r); }
#ifdef KAT
u32 signer_kat(void) { static const u32 want[8] = {KAT}; u32 d[8]; return row_kat(d) | differ(d, want, 32); }
#endif
