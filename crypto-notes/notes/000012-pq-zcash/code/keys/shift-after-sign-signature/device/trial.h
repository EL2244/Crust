// One trial, and the reply.
// The nonce is proposed from 32-bit tables whose weights are known exactly, and kept with probability D(y) / (nu proposal(y)). What is kept follows D within 2^-165.
static inline u32 series(u32 f) { static const u32 EC[8] = {2147483648u, 1488522228, 515882323, 119192779, 20649271, 2851416, 316243, 23239}; u32 y = EC[7];
#pragma unroll
  for (int i = 6; i >= 0; i--) y = EC[i] - ((u64)y * f >> 32);
  return y; }
#ifndef NEXT_BLOCK
#define NEXT_BLOCK sp_block(&W->s, W->block, 17)   // test.c puts crafted randomness here, and reads the numbers of the two tests at SHOW
#define SHOW(num, den)
#endif
static void refill(void) { if (W->at == 34) NEXT_BLOCK, W->at = 0; }
// D coordinates into y, and their weights n into q
static inline __attribute__((always_inline)) void draw(i32 *y, u32 *q, const u32 (*cells)[2], u32 kb, u32 c, u32 ones) {
  for (u32 n = 0; n < D;) {
    refill(); const u32 *r = W->block + W->at, *e = W->block + 34;
    for (; r < e && n < D; r += 2) {
      u32 u = r[0], b = r[1]; const u32 *cell = cells[__clz(u | 1)];
      u32 x = cell[1] - (u > cell[0]) + (ones - u & -(u < ones)), v = b & (1 << kb) - 1, neg = -(b >> kb & 1), z = x << kb | v;
      u32 t = (u64)(c * v) * (z + (x << kb)) >> 16; t = (t | (i32)t >> 31) & 0x7fffffff;
      u32 k = __usat((series(t << 6) >> kb >> (t >> 26)) + 1, 31 - KB);
      y[n] = (z ^ neg) - neg; q[n] = k + 1; n += (b >> kb + 1 <= k) & ((z | ~neg) != 0);
    }
    W->at = r - W->block;
  }
}
NI void draw1(i32 *y, u32 *q) { draw(y, q, W->cells[0], KB, C1, ONES1); }
NI void draw2(i32 *y, u32 *q) { draw(y, q, W->cells[1], KB, C2, ONES2); }
// f = BETA1^a BETA2^b, where BETA = exp(-1 / (2 sigma^2))
NI void powers(big *f, u64 a, u64 b, int bits) {
  big g; *f = ONE;
  while (bits--) {
    times(f, f);
    for (int i = 0; i < 2; i++) { u32 m = -(u32)((i ? b : a) >> bits & 1); for (int k = 0; k < 8; k++) ((u32 *)&g)[k] = ((const u32 *)&BETA[i])[k] & m | ((const u32 *)&ONE)[k] & ~m; times(f, &g); }
  }
}
// 0 with probability min(1, num / den). A uniform value in a window of at most 2^-166 around the bound is neither: GAP.
NI u32 coin(big *num, big *den) {
  u32 u[7] = {0}, n[14] = {0}, d[6], low = 0, high = -1; i64 c = 0; SHOW(num, den);
  for (int i = 1; i < 7; i++) refill(), u[i] = W->block[W->at++];
  for (int i = 1; i < 7; i++) c = c + den->m[i] - num->m[i] >> 32;
  i32 s = den->e - num->e; u32 over = s < 0 | s == 0 & c < 0;
  den->m[0] = 0; mantissas(den->m, u); s = __usat(s, 8); u32 far = s > 191; s &= far - 1; copy(n, num->m + 1, 24); c = 0;
  for (int i = 0; i < 6; i++) { const u32 *w = n + i + (s >> 5); c = (c >> 32) + (w[0] >> (s & 31) | w[1] << 1 << 31 - (s & 31)) - den->m[i + 1]; d[i] = c; }
  d[0] >>= 24;   // the difference from 2^24 up
  for (int i = 1; i < 6; i++) low |= d[i], high &= d[i];
  u32 neg = c >> 32 & 1, near = !neg & !(low | d[0]) | neg & high == -1 & d[0] == 255;
  return -(!over) & (FAILED & -(far | neg & !near) | GAP & -(!far & near));
}
NI void challenge(void) {
  sponge *o = &W->o; u32 h = 'H', sign[2], *l = W->list; u8 *v = (u8 *)W->p; signed char *c = W->c;
  sp_init(o, SHAKE256); sp_absorb(o, &h, 1); sp_absorb(o, PID, LAM); sp_absorb(o, W->w, M2); sp_absorb(o, W->k.slice, 3 * LAM); sp_end(o, PAD_SHAKE);
  sp_block(o, (u32 *)v, 17); copy(sign, v, 8); wipe(c, D);
  for (u32 i = D - KC, t = 0, at = 8, j; i < D; i++, t++) {
    do { if (at == 136) sp_block(o, (u32 *)v, 17), at = 0; j = v[at++] & D - 1; } while (j > i);
    c[i] = c[j]; c[j] = 1 - 2 * (sign[t >> 5] >> (t & 31) & 1);
  }
  for (u32 b = 4; b--;) { for (u32 i = 0; i < D; i++) if (c[i] && (STEP * i & 3) == b) *l++ = (u32)W->p + (c[i] > 0 ? 512 : 256) - (STEP * i - b); *l++ = 0; }
}
// block j of c s, in signed bytes at p + 768
NI const signed char *times_c(int j) {
  u32 *t = (u32 *)W->p, *r = t + 192;
  for (int i = 0; i < 32; i++) {
    u32 a = W->k.x[j][i] & 0x0f0f0f0f, b = W->k.x[j][i] >> 4 & 0x0f0f0f0f;
    t[i] = t[128 + i] = __usub8(a, 0x04040404); t[64 + i] = __usub8(0x04040404, a);
    t[32 + i] = t[160 + i] = __usub8(b, 0x04040404); t[96 + i] = __usub8(0x04040404, b); r[i] = r[32 + i] = 0;
  }
  small_mul(r, W->list); return (signed char *)r;
}
NI u32 trial(u32 j) {
  big num, den = ONE, f = ONE; u64 norm[2] = {0}; i64 e[2] = {0}; u32 *q = (u32 *)W->h[0];
  sp_seed(&W->s, SHAKE256, (u8 *)W->k.seed, 64, j); W->at = 34; copy(W->cells, CELLS, sizeof CELLS); wipe(W->count, sizeof W->count); wipe(W->y, sizeof W->y);
  for (int i = 0; i < L1 + L2; i++) {
    int part = i >= L1; coef *y = W->y[0] + (part ? AT(B1, i - L1, 0) : AT(0, i, 0)); u64 s = 0;
    (part ? draw2 : draw1)(W->p, q); product(&den, q, D);
    for (int n = 0; n < D; n++) {   // the empty statement keeps the compiler from branching on the sign
      u32 m = W->p[n] >> 31; __asm__("" : "+r"(m)); u32 v = (W->p[n] ^ m) - m, x = __usat(v >> KB, 4); s += (u64)v * v; W->count[part][x]++; y[STEP * n] = W->p[n];
    }
    norm[part] += s;
  }
  for (int b = 10; b >= 0; b--) {   // the weights of the high parts, raised to their counts
    times(&f, &f);
    for (int i = 0; i < 32; i++) q[i] = 1 + (WEIGHT[0][i] - 1 & -(W->count[0][i] >> b & 1));
    product(&f, q, 32);
  }
  times(&den, &f); u32 far = (norm[0] | norm[1]) >> 36 != 0; powers(&num, norm[0], norm[1], 36); times(&num, &KEEP);
  u32 r = coin(&num, &den) | far;
  apply();
  for (int i = 0; i < L2; i++) for (int u = 0; u < D; u++) { int at = AT(0, i, u); W->w[D * i + u] = high(plus(W->a[0][at], W->y[B1][at])); }
  challenge();
  for (int i = 0; i < B1 + B2; i++) { const signed char *v = times_c(i); const coef *y = W->y[i]; i64 s = 0; for (int n = 0; n < 256; n++) s += (i64)v[n] * (2 * y[n] + v[n]); e[i >= B1] += s; }
  i64 m0 = e[0] >> 63, m1 = e[1] >> 63;
  powers(&num, e[0] & ~m0, e[1] & ~m1, 33); powers(&den, -e[0] & m0, -e[1] & m1, 33); times(&den, &RATE);
  r |= coin(&num, &den);
  return r & GAP ? GAP : r;
}

// rANS with a state of 40 bits, written backwards
struct coder { u64 x; u8 *out; };
static inline void code(struct coder *c, const u32 *cum, u32 s) {
  u32 f = cum[s + 1] - cum[s]; while (c->x >> 16 >= f) *--c->out = c->x, c->x >>= 8;
  u32 hi = c->x >> 8, a = hi / f, v = hi - a * f << 8 | (u8)c->x, b = v / f; c->x = ((u64)(a << 8 | b) << 24) + (v - b * f) + cum[s];
}
// The index of c among the challenges, at o
NI void rank(u8 *o) {
  u32 r[9] = {0}, sign[2] = {0};
  for (u32 p = 0, i = 0; p < D; p++) if (W->c[p]) {
    u32 b[9] = {p > i};   // the binomial coefficient of p and i + 1
    sign[i >> 5] |= (W->c[p] < 0) << (i & 31); i++;
    for (u32 t = 1; t <= i && p >= i; t++) {
      u32 c = 0; for (int k = 0; k < 8; k++) { u64 v = (u64)b[k] * (p - i + t) + c; b[k] = v; c = v >> 32; }
      c = 0; for (int k = 8; k--;) { u32 h = c << 16 | b[k] >> 16, x = h / t, l = h - x * t << 16 | b[k] & 0xffff; b[k] = x << 16 | l / t; c = l % t; }
    }
    u64 c = 0; for (int k = 0; k < 8; k++) c += (u64)r[k] + b[k], r[k] = c, c >>= 32;
  }
  wipe(o, CBYTES); for (u32 i = 0; i < 8 * CBYTES; i++) o[i >> 3] |= (i < KC ? sign[i >> 5] >> (i & 31) & 1 : r[i - KC >> 5] >> (i - KC & 31) & 1) << (i & 7);
}
// The bytes of (c, z1, hint) at the start of h. A z1 - c t is A y1 - c s2. Returns the length, or 0 if a value is out of range.
NI u32 reply(void) {
  u8 *o = (u8 *)W->h, *end = (u8 *)W->p; struct coder k = {1ull << 32, end}; u32 bad = 0;
  for (int i = 0; i < B1 + B2; i++) { const signed char *v = times_c(i); for (int n = 0; n < 256; n++) if (i < B1) W->y[i][n] += v[n]; else W->a[i - B1][n] = plus(W->a[i - B1][n], -v[n]); }
  for (int i = M2; i--;) {
    u32 u = W->a[0][AT(0, i / D, i % D)], s = (W->w[i] - high(u) + J) % J; s = (s > J / 2 ? s - J : s) - H_LO;
    if (s >= H_NS) return 0;
    code(&k, HINT[(2 * u * J + Q) % (2 * Q) * 128 / (2 * Q)], s);
  }
  for (int i = M1; i--;) { i32 z = W->y[0][AT(0, i / D, i % D)]; u32 s = (z >> 8) - Z_LO; if (s >= Z_NS) return 0; o[CBYTES + i] = z; code(&k, HIGH[z >> 6 & 3], s); }
  for (int i = 0; i < 5; i++) *--k.out = k.x, k.x >>= 8;
  u32 len = end - k.out + CBYTES + M1; if (len > ROOM) return 0;
  rank(o); copy(o + CBYTES + M1, k.out, end - k.out); wipe(o + len, ROOM - len); return len;
}
