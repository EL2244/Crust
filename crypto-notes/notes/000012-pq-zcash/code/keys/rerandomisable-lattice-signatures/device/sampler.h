// One trial, by the rules of Appendix B, up to the exact test.
enum { FAILED = 1, LATER, OVER };   // the trial fails; it passes but its signature fails a test; w > W0
static inline u32 series(u32 f) { u32 y = EC[7];
#pragma unroll
  for (int i = 6; i >= 0; i--) y = EC[i] - ((u64)y * f >> 32);
  return y; }
#ifndef NEXT_BLOCK
#define NEXT_BLOCK sp_block(&W->s, W->block, 17)   // test.c puts crafted randomness here, reads num and den at SHOW, and can spoil the mask at DAMAGE
#define SHOW(num, den)
#define DAMAGE(y, q, i)
#endif
static void refill(void) { if (W->at == 34) NEXT_BLOCK, W->at = 0; }

#include "big.h"
// 2^(-e / 2^30), with the 192 bits of the table
NI void power(big *y, i64 e) {
  u32 f = (u32)e << 6 - SH, *m = y->m + 1; y->m[0] = 0; copy(m, EH[41], 24);
  for (int i = 40; i >= 0; i--) {
    u64 t = (u64)m[0] * f >> 32; i64 b = 0;
    for (int j = 0; j < 6; j++) { if (j < 5) t += (u64)m[j + 1] * f; b += (i64)EH[i][j] - (u32)t; m[j] = b; b >>= 32; t >>= 32; }
  }
  y->e = 1 - (i32)(e >> 26 + SH); normal(y);
}

// A draw's high part: each power of two holds at most one end of a cell, apart from the 22 cells of weight 1 at the bottom.
NI void make_cells(void) {
  u64 end = 22;
  for (int b = 0, x = 9; b < 32; b++) { u32 *c = W->cells[31 - b]; c[1] = x; c[0] = -1; if (x && end + MX[x] >> b + 1 == 0) c[0] = (end += MX[x--]) - 1; }
}
// One polynomial of the mask into y, and its weights n into q
NI void mask(i32 *y, u32 *q) {
  for (u32 n = 0; n < 256;) {
    refill(); const u32 *r = W->block + W->at, *e = W->block + 34;
    for (; r < e && n < 256; r += 2) {
      u32 u = r[0], b = r[1]; const u32 *c = W->cells[__clz(u | 1)];
      u32 x = c[1] - (u > c[0]) + (22 - u & -(u < 22)), v = b & 8191, neg = -(b >> 13 & 1), z = x << 13 | v;
      u64 t = (u64)(WT * v) * (z + (x << 13)); u32 k = __usat((series((u32)t << 2 & ~63) >> 13 >> (u32)(t >> 30)) + 1, 18);
      y[n] = (z ^ neg) - neg; q[n] = k + 1; n += (b >> 14 <= k) & ((z | ~neg) != 0);
    }
    W->at = r - W->block;
  }
}
// The norm of y, and the count of its high parts
NI u64 survey(const i32 *y) {
  u64 s = 0;
  for (int n = 0; n < 256; n++) { u32 m = y[n] >> 31; __asm__("" : "+r"(m)); u32 v = (y[n] ^ m) - m; s += (u64)v * v; W->count[v >> 13 & 31]++; }   // the empty statement keeps the compiler from branching on the sign
  return s;
}
static inline u32 next(void) { refill(); return W->block[W->at++]; }

NI u32 sweep(big *num, big *den, i64 *ey, const u8 *c) {
  i64 *g = (i64 *)W->p; i32 *k = W->t, v = W->k.gamma[0], v4 = v >> SH; u32 bad = 0, rv = W->k.rv, ie = W->k.ie, *tm = W->count, *kb = W->cells[0], *hb = kb + 16;
  for (int n = 0; n < 256; n++) g[n] = WT * inner(n) + (i64)WZ * W->y0[n];
  wipe(k, 1024); tm[17] = 0;
  for (int i = 0; i < 256; i++) {
    i32 j = W->y0[i]; i64 gi = g[i] + moved(W->k.gamma + i, k, i + 3 & ~3), a = gi - (i64)j * v;
    u32 far = (u64)(a + (1LL << 35) - 1) >= (1ULL << 36) - 1; bad |= far; a &= (i64)far - 1;
    i32 t = (i64)(i32)(a >> SH) * (i32)(rv >> 1) + (1LL << 55) >> 56, ap = (i32)((u32)a - t * v) >> SH;
    u32 c0 = ((u64)(u32)((u64)((i64)ap * ap) >> 20) * rv >> 37) + 2, rest = 0;
    for (int d = -8; d <= 8; d++) {
      u32 e = v4 * d * d + 2 * ap * d + c0; e = (e | (i32)e >> 31) & 0x7fffffff;
      u32 w = tm[d + 8] = (u64)(series(e << 6) >> (e >> 26)) * ie >> 31;
      if (d) rest -= w - DK & -(w > DK);
    }
    // tm is 0 beyond 8 steps from the center: entry 17
    u32 at = j + t + 8, kj = tm[at > 16 ? 17 : at], mode = -(at == 8); kj = kj - DK & -(kj > DK) & ~mode | rest & mode;
    u32 u = next(), cum = 0, hs = 0; i32 to = j, jj = -8 + (c[i >> 3] >> (i & 7) & 1);
    for (int s = 0; s < 8; s++, jj += 2) {
      at = jj + t + 8; u32 h = ((u64)tm[at > 16 ? 17 : at] * C2C >> 31) + DH, m = -(u - cum < h);
      to ^= (to ^ jj) & m; hs |= h & m; cum += h;
    }
    u32 none = hs == 0 | kj == 0; bad |= none; kb[i & 15] = kj | none; hb[i & 15] = hs | none;
    if ((i & 15) == 15) product(num, kb, 16), product(den, hb, 16);
    i32 step = k[i] = to - j; *ey += (2 * gi + (i64)step * v) * step;
  }
  return bad;
}
// The exact test: 0 to pass
NI u32 coin(big *num, big *den) {
  u32 u[7] = {0}, n[14] = {0}; i64 c = 0;
  for (int i = 1; i < 7; i++) u[i] = next();
  num->m[0] = den->m[0] = 0;
  for (int i = 1; i < 7; i++) c = c + den->m[i] - num->m[i] >> 32;
  i32 s = den->e - num->e; u32 over = s < 0 | s == 0 & c < 0;
  mantissas(den->m, u); s = __usat(s, 8); u32 far = s > 191; s &= far - 1; copy(n, num->m + 1, 24); c = 1;
  for (int i = 0; i < 6; i++) { const u32 *w = n + i + (s >> 5); c = c + den->m[i + 1] - (w[0] >> (s & 31) | w[1] << 1 << 31 - (s & 31)) >> 32; }
  return OVER & -over | FAILED & -(!over & (far | c >= 0));
}
// Leaves the transforms of y1 and y0 in h, w1, y0, and the steps in t.
NI u32 trial(u32 j) {
  big num = {{0, 0, 0, 0, 0, 0, 1u << 31}, 1}, den = num, f = num; u32 *q = (u32 *)W->t, c[8], n0 = 0; u64 n1 = 0;
  sp_seed(&W->s, SHAKE256, (u8 *)W->k.co, 64, j); W->at = 34; make_cells(); wipe(W->count, sizeof W->count); wipe(W->a, 2048);
  for (int n = 0; n < 256; n++) {   // 22 cells of weight 1 at the bottom, 21 in the middle and 21 of weight 1 at the top
    u32 u = next(), i = u & -(u < 22) | 22 & -(u >= 22), top = u + 21;
    for (int m = 0; m < 20; m++) i += u >= Y0_ENDS[m];
    i += top + 1 & -(top < 21);
    q[n] = M0[i]; W->h[L][n] = W->y0[n] = i - 32; n0 += (i - 32) * (i - 32);
  }
  product(&den, q, 256); ntt(W->h[L]);
  sp_init(&W->c, SHAKE256); sp_absorb(&W->c, W->k.mu, 64);
  for (int i = 0; i < K + L; i++) {
    i32 *y = i < L ? W->h[i] : W->y;
    mask(y, q); DAMAGE(y, q, i); product(&den, q, 256); n1 += survey(y);
    if (i >= L) { key_row(i - L); u8 *w = W->w1[i - L]; for (int n = 0; n < 256; n++) w[n] = high(lift(reduce(W->p[n] + y[n]))); sp_absorb(&W->c, w, 256); }
    add_inner(y, i);
  }
  sp_end(&W->c, PAD_SHAKE); sp_squeeze(&W->c, c, 32);
  for (int b = 12; b >= 0; b--) {   // the weights of the high parts, raised to their counts
    u32 *v = W->cells[0]; times(&f, &f);
    for (int i = 0; i < 16; i++) v[i] = 1 + (MX[i] - 1 & -(W->count[i] >> b & 1));
    product(&f, v, 16);
  }
  times(&den, &f); close_inner();
  i64 ey = WT * n1 + (u64)WZ * n0; u32 bad = n1 + n0 > 1ULL << 40 | sweep(&num, &den, &ey, (u8 *)c);
  power(&f, ey); times(&num, &f); f.m[0] = 0; copy(f.m + 1, KM, 24); f.e = KE; times(&num, &f);
  SHOW(num, den); u32 r = coin(&num, &den);
  return r & bad - 1 | FAILED & -bad;
}
