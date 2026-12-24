// Parts that the signers share. W is the work area, with a sponge s and a polynomial p.
// A 64-bit check sum: multiply with carry, which evaluates a polynomial modulo a 64-bit prime.
NI void sum(u32 s[2], const void *p, u32 bytes) {
  const u32 *w = p; u32 lo = 1, hi = bytes;
  for (u32 i = 0; i < bytes / 4; i++) { u64 t = (u64)lo * 4294957665u + hi + w[i]; lo = t; hi = t >> 32; }
  s[0] = lo; s[1] = hi;
}
static void put(const void *p, u32 n) { sp_absorb(&W->s, p, n); }
static void get(void *p, u32 n) { sp_squeeze(&W->s, p, n); }
#define F(tag) cshake256_init(&W->s, "", "shifted-keys/" tag)
static void f_close(void *p, u32 n) { sp_end(&W->s, PAD_CSHAKE); get(p, n); }
static void s_close(void *p, u32 n) { sp_end(&W->s, PAD_SHAKE); get(p, n); }
// The ledger's hash. Its state lives in h[3].
#define B3 ((b3_state *)W->h[3])
NI void h_open(u32 tag, const void *chain) {
  u32 b[8] = {0x682d7170, 0x00687361, 0, 0, tag, 0, LEDGER[0], LEDGER[1]};
  b3_init(B3, 0, 0); b3_update(B3, b, 32); b3_update(B3, chain, 32);
}
NI void h_pair(u32 *out, u32 tag, const void *a, const void *b) { h_open(tag, LEDGER + 2); b3_update(B3, a, 32); b3_update(B3, b, 32); b3_final(B3, out, 32); }
// o may be p
NI void pack(u32 *o, const i32 *p, u32 bits) {
  u32 a = 0, c = 0;
  for (int n = 0; n < 256; n++) { u32 v = p[n]; a |= v << c; c += bits; if (c >= 32) { *o++ = a; c -= 32; a = c ? v >> bits - c : 0; } }
}

// One polynomial of ExpandS, plus 2, into out[0..255]; out has room for 680 bytes. It reads two blocks, and its time does not depend on them.
NI void short_poly(u8 *out, const u32 *seed, int j) {
  u32 *in = (u32 *)(out + 544);
  sp_seed(&W->s, SHAKE256, (const u8 *)seed, 64, j);
  for (u32 b = 0, n = 0; b < 2 || n < 256; b++) {
    sp_block(&W->s, in, 17);
    for (int i = 0; i < 34; i++) {
      u32 v[2];
#pragma unroll
      for (int half = 0; half < 2; half++) {   // 4 - t mod 5 in each byte, or 255 for t = 15
        u32 t = in[i] >> 4 * half & 0x0f0f0f0f, over = (t + 0x0b0b0b0b >> 4 & 0x01010101) + (t + 0x06060606 >> 4 & 0x01010101);
        v[half] = __usub8(0x04040404 + 5 * over, t);
      }
#pragma unroll
      for (int m = 0; m < 8; m++) { u32 a = v[m & 1] >> 8 * (m >> 1); out[n++] = a; n -= a >> 7 & 1; }
    }
  }
}
// The digest of a shifted key as a chain of SHAKE128 calls, one for each block of 128 bytes.
NI void key_chain(u32 *kd, const u32 *planes, u32 blocks, u32 row) {
  copy(kd, PID, 32);
  for (u32 i = 0; i < blocks; i++) { u32 t[2] = {16 | row << 8 | i << 16, 0}; sp_init(&W->s, SHAKE128); put(kd, 32); put(planes + 32 * i, 128); put(t, 7); s_close(kd, 32); }
}
