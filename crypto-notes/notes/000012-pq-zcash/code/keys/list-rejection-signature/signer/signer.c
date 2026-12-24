// The device: KeyGen, the trial, the loops and Sign of section C.
// Request (aux): id, counter of Rand's try (4 bytes each), index to sign, entries in the group, actions in all, 0 (2 bytes each), rs, salt (64 bytes each),
// the derived tags, then for each entry: index (2), type (1), zeros (5), value (8), psi, nk or payee, rho, theta. The message holds the other fields of the sighash.
#include "scheme.h"
enum { SPEND, CHANGE, PAY };
enum { FORMAT = 1, RAND, TAG, ACTION, DECLINED, RECHECK, NOKEY };
struct head { u32 id, try; u16 index, entries, actions, zero; u8 rs[64], salt[64], tags[]; };
enum { FILL = SHAKE ? (272 - 16 - 3 * LAM) % 136 : (256 - 16 - 3 * LAM - THETA) % 64 };   // theta ends the last block of BLAKE3, and starts that of SHAKE256
static const u32 zero[28];
const u32 signer_key_len = LAM;
__attribute__((weak)) u32 show(const u8 *ak, const u8 *entries, u32 n, i64 residual) { return 1; }   // the display; 1 if the owner approves

static u32 keygen(const u32 *seed, u32 id, u8 *ak) {
  u32 c[2] = {id, 0};
  for (;; c[1]++) {
    if (c[1] >> 16) return 0;
    STAT(keys++); h_start('k'); h_in(seed, 32); h_in(c, 8); h_end(); h_words(TAB, NS / 8);
    for (int i = 0; i < NS / 8; i++) {
      u32 v = TAB[i]; v -= v >> 1 & 0x55555555; v = (v & 0x33333333) + (v >> 2 & 0x33333333);
      for (int j = 0; j < 8; j++) S->s[8 * i + j] = (v >> 4 * j & 7) - 2;
    }
    if (filter()) break;
  }
  for (int i = 0; i < M1; i++) S->y[i] = i < LK * D ? S->s[i] : 0;
  amul(S->u, S->y, BV);
  u32 a = 0, n = 0, *p = TAB;
  for (int i = 0; i < N; i++) {
    u32 t = S->u[i] = modq(modq(S->u[i] + BV[i]) + S->s[LK * D + i]);
    a |= t << n; n += QBITS; if (n >= 32) { *p++ = a; n -= 32; a = t >> (QBITS - n); }
  }
  h_two(ak, 'K', TAB, N * QBITS / 8, 0, 0);
  return 1;
}
void signer_key(const u32 *seed, u8 *key) { keygen(seed, 0, key); }

// Exact decisions. A number has seven limbs.
static void times(u32 *a, const u32 *b) {   // a b / 2^223, rounded down
  u32 t[14];
  for (int i = 0; i < 7; i++) { u64 c = 0; for (int j = 0; j < 7; j++) { c += (u64)a[i] * b[j] + (i ? t[i + j] : 0); t[i + j] = c; c >>= 32; } t[i + 7] = c; }
  for (int i = 0; i < 7; i++) a[i] = t[i + 6] >> 31 | t[i + 7] << 1;
}
static i32 power(u32 *a, i64 e) {   // multiplies a by 2^(-e / 2^28); returns the whole part of the exponent
  for (int i = 0; i < 7; i++) times(a, EXP2 + 7 * (16 * i + (e >> 4 * i & 15)));
  return -(e >> 28);
}
static u32 below(const u32 *u, const u32 *den, const u32 *num, i32 sh) {   // (u + 1) den <= num 2^(sh + 192), with u of 192 bits
  u32 a[16], b[16] = {0}; u64 c;
#ifdef OPERANDS
  port_send(den, 28); port_send(num, 28); port_send(&sh, 4);
#endif
  sh += 224; sh &= ~(sh >> 31); sh -= (sh - 227) & (227 - sh) >> 31;
  a[0] = 0; copy(a + 1, den, 28);
  for (int i = 0; i < 6; i++) { c = 0; for (int j = 0; j < 7; j++) { c += (u64)u[i] * den[j] + a[1 + i + j]; a[1 + i + j] = c; c >>= 32; } a[8 + i] = c; }
  a[14] = 0; c = 0;
  for (int i = 0; i < 7; i++) { c |= (u64)num[i] << (sh & 31); b[(sh >> 5) + i] = c; c >>= 32; }
  b[(sh >> 5) + 7] = c; c = 0;
  for (int i = 0; i < 15; i++) c = (u64)b[i] - a[i] - (c >> 63);
  return 1 - (c >> 63);
}

static u32 nonce(u32 n) {   // draws y and w of trial n; 1 if it passes the weight test
  u32 c[2] = {n, 0}, den[8] = {0, 0, 0, 0, 0, 0, 1 << 15, -207}, num[7]; i64 e1 = 0, e2 = 0;
  h_start('s'); h_in(S->ck, 64); h_in(S->mu, 2 * LAM); h_in(c, 8); h_end(); h_words(S->head, 64);
  for (int i = 0; i < L1; i++) { h_words((u32 *)S->row, D); draw1(S->y + i * D, (u32 *)S->row, S->head + i * D / 32); product(den, (u32 *)S->row, D); }
  amul(S->u, S->y, BP);
  for (int i = 0; i < L2; i++) { h_words((u32 *)S->row, D); draw2(S->u + i * D, (u32 *)S->row, S->w + i * D); product(den, (u32 *)S->row, D); }
  for (int i = 0; i < M1; i++) e1 += S->y[i] * S->y[i];
  for (int i = 0; i < N; i++) e2 += (i64)S->u[i] * S->u[i];
  copy(num, KW, 28);
  i32 sh = power(num, e1 * W1 + e2 * W2) + KE - den[7];
  return below(S->head + 40, den, num, sh);
}
static void table(void) {   // g in units of 2^-10 bits, and for each term x^e the pair (<g, x^e>, <g, iota x^e>)
  i32 *g = S->row, *a = S->work + (L1 - 1) * D, *b = a - D; i16 f[D];
  for (int e = 0; e < 2; e++) {
    wipe(g, 4 * D);
    if (!e) for (int i = LK - 1; i >= 0; i--) { i32 t[D]; load8(t, S->s + i * D); ntt(t, ZF); gather(g, t, S->work + i * D, ZF); }
    else for (int i = 0; i < L2; i++) { load8(a, S->s + (LK + i) * D); ntt(a, ZF); copy(b, S->u + i * D, 4 * D); ntt(b, ZF); gather(g, a, b, ZF); }
    finish(g, 0);
    if (!e) for (int i = 0; i < D; i++) S->work[i] = center0(g[i]);
    else for (int i = 0; i < D; i++) f[i] = ((i64)S->work[i] * W1 + (i64)center0(g[i]) * W2 + (1 << 16)) >> 17;
  }
  for (int i = 0; i < D; i++) {
    i32 lo = f[i], hi = i < D / 2 ? f[i + D / 2] : -f[i - D / 2];
    TAB[D == 128 ? i : 2 * i] = (u16)lo | hi << 16; TAB[D == 128 ? i + D : 2 * i + 1] = (u16)-lo | -hi << 16;
  }
}
static u32 picked;
static u32 list(void) {   // pick and ratio test; 1 if the trial accepts, with c s left in work
  u64 c = 0; for (int i = 0; i < 7; i++) c = (u64)S->head[46 + i] * SEG + (c >> 32);
  struct pick k = {TAB, MARKS, 0, c >> 32, 0, 0, 0};
  STAT(if (stuck) k.point = 0);
  table(); list_start(); MARK(21);
  for (u32 n = 0; n < NL; n += 3) { list_out((u32 *)LIST, n / 3, OUT); scan(&k, LIST, n, n + 3 < NL ? n + 3 : NL); }
  MARK(22);
  i32 point = k.point, before = k.before; u32 j = k.j, hit = -(j < NL), any = S->head[53] % (4 * NL), g = 0, u = 0, open = -1;
  j = (j & hit) | (any / 4 & ~hit); query(j, k.epoch + 1);
  i32 h[2] = {0, 0};
  for (int i = 0; i < K; i++) { u32 e = S->e[i], t = TAB[D == 128 ? e : 2 * (e % D) + e / D]; h[0] += (i16)t; h[1] += (i32)t >> 16; }
  for (u32 i = 0; i < 4; i++) {   // entries c, iota c, -c, -iota c
    i32 v = (i16)h[i & 1], t = CELL(v); u32 flip = v >> 31 ^ -(i >> 1), ua = (UP[t] & ~flip) | ((PAIR[t] - UP[t]) & flip);
    before = sat(before, ua);
    u32 m = open & ((hit & (point - before) >> 31) | (~hit & -(i == any % 4))); g |= i & m; u |= ua & m; open &= ~m;
  }
  dense(g); picked = j;
  i8 *cs = (i8 *)S->work; i64 e1 = 0, e2 = 0;
  for (int a = 0; a < LK + L2; a++) TIMES(i8, sparse8, cs + a * D, S->s[a * D + i]);
  for (int i = 0; i < LK * D; i++) e1 += cs[i] * (2 * S->y[i] + cs[i]);
  for (int i = 0; i < N; i++) e2 += cs[LK * D + i] * (2 * S->u[i] + cs[LK * D + i]);
  u32 den[7] = {0, 0, 0, 0, 0, 0, u}, num[7] = {0, 0, 0, 0, 0, 0, 1u << 31};
  i32 sh = power(num, e1 * W1 + e2 * W2) + 14 - 223 + 192;
  return below(S->head + 54, den, num, sh) & hit;
}
static u32 trial(u32 n) { MARK(10); STAT(trials++); if (!nonce(n)) return 0; MARK(20); STAT(lists++); return list(); }
static u32 shift(u8 *sig) {   // Z = y + c s + c r, and its encoding; 1 if it passes
  i8 *cs = (i8 *)S->work; i16 *cr = (i16 *)S->row;
  MARK(30); STAT(loops_++);
  for (int i = 0; i < LK * D; i++) S->y[i] += cs[i];
  for (int i = 0; i < N; i++) S->u[i] += cs[LK * D + i];
  STAT(response());
  for (int a = 0; a < L1 + L2; a++) {
    TIMES(i16, sparse16, cr, S->r[a * D + i]);
    if (a < L1) for (int i = 0; i < D; i++) S->y[a * D + i] = clip(S->y[a * D + i] + cr[i]); else for (int i = 0; i < D; i++) S->u[(a - L1) * D + i] += cr[i];
  }
  if (norm() > (i64)BN * BN) return 0;
  MARK(31); return encode(sig, picked);
}
static u32 loops(void) {   // steps 5 and 6: the number of the released trial plus one, or 0
  u32 n = 0;
  for (int l = 0; l < 8; l++) {
    u32 t = 0; while (t < NT && !trial(n + t)) t++;
    if (t == NT) return 0;
    n += t + 1; if (shift(S->sig)) return n;
  }
  return 0;
}
static void nonce_key(const u32 *seed, u32 id, const u8 *salt, const u32 *rnd, const u32 *tables) {
  u32 c[2] = {VER, id};
  h_start('c'); if (seed) h_in(seed, 32);
  h_in(c, 8); h_in(S->s, NS); h_in(S->r, 2 * M); h_in(S->mu, 2 * LAM); h_in(salt, 64); h_in(rnd, 32); h_in(tables, 32); h_out(S->ck, 64);
}

u32 signer_sign(const struct sign_in *in) {
  const struct head *h = (const void *)in->aux; u32 ak[LAM / 4], rho[LAM / 4], nk[LAM / 4], pk[LAM / 4], gd[LAM / 4], t[LAM / 4];
  if (in->aux_len < sizeof *h || !h->entries || h->entries > GROUP || h->try >> 16 || h->zero || in->aux_len != sizeof *h + h->actions * LAM + h->entries * ENTRY) return FORMAT;
  const u8 *entries = h->tags + h->actions * LAM, *e; u8 *cm = (u8 *)S->work;
  MARK(1); if (!keygen(in->seed, h->id, (u8 *)ak)) return NOKEY;
  MARK(2); h_two(nk, 'n', in->seed, 32, &h->id, 4);
  rand_draw(h->rs, h->try);
  for (int i = 0; i < M1; i++) S->y[i] += S->r[i];
  amul(S->u, S->y, BV);
  for (int i = 0; i < N; i++) S->u[i] = modq(S->u[i] + S->s[LK * D + i]);
  if (!rand_stop()) return RAND;
  MARK(3); tau_pack(TAB); h_two(rho, 'R', TAB, TAULEN, 0, 0);
  MARK(4); i64 residual = 0; i32 last = -1; u32 found = 0;
  e = entries;
  for (u32 i = 0; i < h->entries; i++, e += ENTRY) {
    u32 index = *(const u16 *)e, type = e[2]; u64 value = *(const u64 *)(e + 8);
    if ((i32)index <= last || index >= h->actions || type > PAY || e[3] || *(const u32 *)(e + 4) || value >> 56) return FORMAT;
    if (type == PAY) copy(pk, e + 16 + LAM, LAM); else h_two(pk, 'P', ak, LAM, type == SPEND ? e + 16 + LAM : (u8 *)nk, LAM);
    h_two(cm + i * LAM, 'C', pk, LAM, e + 8, 8 + LAM);
    last = index; residual += type == SPEND ? value : -value;
    if (index == h->index) found = type == SPEND && !differ(rho, e + 16 + 2 * LAM, LAM);
  }
  h_start('D'); e = entries;
  for (u32 i = 0; i < h->entries; i++, e += ENTRY) { h_in(e, 8); h_in(cm + i * LAM, LAM); }
  h_out(gd, LAM); e = entries;
  for (u32 i = 0; i < h->entries; i++, e += ENTRY) {
    h_start('G'); h_in(e, 8); h_in(cm + i * LAM, LAM); h_in(gd, LAM); h_in(zero, FILL); h_in(e + 16 + 3 * LAM, THETA); h_out(t, LAM);
    h_two(t, 'T', e + 16 + 2 * LAM, LAM, t, LAM);
    if (differ(t, h->tags + *(const u16 *)e * LAM, LAM)) return TAG;
  }
  if (!found) return ACTION;
  copy(S->mu, h->tags + h->index * LAM, LAM); h_two(S->mu + LAM, 'M', h->tags, h->actions * LAM, in->msg, 32);
  if (!show((u8 *)ak, entries, h->entries, residual)) return DECLINED;
  MARK(5); nonce_key(in->seed, h->id, h->salt, in->noise, in->image);
  u32 n = loops();
  MARK(40);
  if (!n) wipe(S->sig, SIGLEN);
  else {
    if (!trial(n - 1) || !shift((u8 *)S->work) || differ(S->work, S->sig, SIGLEN)) return RECHECK;
    MARK(50); if (!verify(S->sig)) return RECHECK;
  }
  MARK(60); u32 c[2] = {VER, h->id};
  h_start('x'); h_in(c, 8); h_in(h->rs, 128); h_in(in->noise, 32); h_in(S->mu, 2 * LAM); h_end(); h_words(TAB, (SIGLEN + 63) / 64 * 16);
  for (int i = 0; i < (SIGLEN + 3) / 4; i++) TAB[i] ^= ((u32 *)S->sig)[i];
  port_send(in->noise, 32); port_send(TAB, SIGLEN); wipe(&hs, sizeof hs);
  return 0;
}
u32 signer_kat(void) {   // the key digest of the zero seed runs the hash, both transforms and the filter
  u8 k[LAM]; keygen(zero, 0, k); return differ(k, KAT, LAM);
}
