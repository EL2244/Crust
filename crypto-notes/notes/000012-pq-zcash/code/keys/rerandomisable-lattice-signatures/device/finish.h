// From a trial that passed to the signature, at the start of h. After z is formed, this reads only z and the shifted key.
// The spectral test. The four turns of z0 share each cosine, and the forms a and 127 - a share their even and odd halves.
NI u32 spectral(const signed char *z) {
  short (*f)[4] = (void *)W->p; u32 bad = 0;
#define TURN(j, t) ((j) >= 64 * (t) ? z[(j) - 64 * (t)] : -z[(j) - 64 * (t) + 256])
  for (int j = 0; j < 128; j++) for (int t = 0; t < 4; t++) f[j][t] = TURN(j, t) - (j ? TURN(256 - j, t) : 0);
  for (int m = 1; m < 128; m += 2) {
    i32 e[4] = {0}, o[4] = {0}; const u32 *w = (u32 *)f;
    for (u32 j = 0, at = 0; j < 64; j++, w += 4) {
      i32 c = COS[at], d = COS[at + m & 511]; at = at + 2 * m & 511;
      e[0] = __smlabb(w[0], c, e[0]); e[1] = __smlatb(w[0], c, e[1]); e[2] = __smlabb(w[1], c, e[2]); e[3] = __smlatb(w[1], c, e[3]);
      o[0] = __smlabb(w[2], d, o[0]); o[1] = __smlatb(w[2], d, o[1]); o[2] = __smlabb(w[3], d, o[2]); o[3] = __smlatb(w[3], d, o[3]);
    }
    for (int t = 0; t < 4; t++) bad |= T1C - e[t] - o[t] | T1C + e[t] + o[t] | T1C - e[t] + o[t] | T1C + e[t] - o[t];
  }
  return bad >> 31;
}
// rANS, written backwards from out
struct coder { u32 x; u8 *out; };
static inline void code(struct coder *c, const u16 *f, u32 s) { u32 q = f[s + 1] - f[s]; while (c->x >= q << 16) *--c->out = c->x, c->x >>= 8; c->x = (c->x / q << 15) + c->x % q + f[s]; }
NI u32 finish(void) {
  i32 *p = W->p, *t = W->t; signed char *z0 = W->y0; u8 *cell = (u8 *)W->a, *top = (u8 *)W->p; u32 bad = 0, c[8]; u64 norm = 0;
  for (int n = 0; n < 256; n++) W->h[L][n] = z0[n] += t[n];
  if (spectral(z0)) return LATER;
  ntt(W->h[L]); ntt(t); for (int n = 0; n < 256; n++) t[n] = mont((i64)t[n] * R2);
  for (int j = 0; j < L; j++) { load_x(p, j); ntt(p); for (int n = 0; n < 256; n++) W->h[j][n] += mont((i64)p[n] * t[n]); }
  for (int i = 0; i < K; i++) {   // the verifier's equation gives u, the hints and their contexts
    key_row(i);
    for (int n = 0; n < 256; n++) {
      i32 v = lift(p[n]), w = W->w1[i][n], hi = high(v), u = reduce(GAM * w - v), h = (signed char)(w - hi) + 4, b = (reduce(v - GAM * hi) + GAM / 2 + 1) * 16 / (GAM + 2);
      norm += (i64)u * u; bad |= (u32)(u + (1 << 17)) >> 18 | (u32)h >> 3; cell[256 * i + n] = (b < 0 ? 0 : b) << 3 | h & 7;
    }
  }
  for (int j = 0; j < L; j++) {   // low bits to the front of h, high parts to p, y and t
    i32 *z = W->h[j]; for (int n = 0; n < 256; n++) z[n] = mont(z[n]);
    intt(z);
    for (int n = 0; n < 256; n++) { i32 v = reduce(z[n]); norm += (i64)v * v; bad |= (u32)(v + (1 << 16)) >> 17; top[256 * j + n] = (v >> KC) + 16 & 31; z[n] = v & 4095; }
    pack((u32 *)W->h + 96 * j, z, 12);
  }
  if (bad || norm > B2S) return LATER;
  u8 *front = (u8 *)W->h + 3840, *end = (u8 *)W->p; struct coder k = {1 << 23, end};
  for (int n = K * 256; n--;) code(&k, HINT[cell[n] >> 3], cell[n] & 7);
  for (int n = L * 256; n--;) code(&k, HIGH, top[n]);
  for (int n = 256; n--;) code(&k, SMALL, z0[n] + 8);
  for (int i = 0; i < 4; i++) *--k.out = k.x, k.x >>= 8;
  u32 len = end - k.out; if (len > CODE) return LATER;
  copy(front, k.out, len); wipe(front + len, CODE - len); copy(front + CODE, W->k.tag, 64);
  // the parities of z0 against the challenge, once more
  sp_init(&W->c, SHAKE256); sp_absorb(&W->c, W->k.mu, 64); sp_absorb(&W->c, W->w1, sizeof W->w1); sp_end(&W->c, PAD_SHAKE); sp_squeeze(&W->c, c, 32);
  for (int n = 0; n < 256; n++) bad |= (z0[n] ^ c[n >> 5] >> (n & 31)) & 1;
  return bad ? OVER : 0;
}
