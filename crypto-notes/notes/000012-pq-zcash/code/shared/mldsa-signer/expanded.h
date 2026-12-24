// Exp(pk) of Appendix E.1 of the standard-parts design, for ML-DSA-87, fed to a BLAKE3 state that lies outside x->p. Include after mldsa.h.
NI void transpose(u32 *rows) {   // bit j of word i moves to bit i of word j
  for (u32 h = 16; h > 0; h /= 2) {
    const u32 clear = ~0u / ((1u << h) + 1);
    for (u32 p = 0; p < 16; p++) { const u32 lo = p + (p & -h), d = (rows[lo] >> h ^ rows[lo + h]) & clear; rows[lo] ^= d << h; rows[lo + h] ^= d; } }
}
NI void hash_expanded(mldsa *x, b3_state *s) {
  static const u32 masks[8] = {0x700000, 0x000fff, 0x7fff00, 0x700000, 0x000fff, 0x7fff00, 0x700000, 0x700fff};
  u32 lo[32], hi[46];
  for (int i = 0; i < K; i++) for (int j = 0; j <= L; j++) {
    if (j < L) {
#if MATRIX
      for (int n = 0; n < 256; n++) x->p[n] = get24(STORED(i, j), n);
#else
      entry(x, i, j, x->p);
#endif
    } else {
      const u8 *t1 = t1_row(x, i);
      for (int n = 0; n < 256; n++) x->p[n] = -(field(t1, n, 10) << 13);
      ntt(x->p); for (int n = 0; n < 256; n++) x->p[n] = lift(reduce(x->p[n]));
    }
    for (int n = 0; n < 256; n++) x->p[n] = lift(x->p[n] + masks[j] % Q - Q) ^ masks[j];
    for (int u = 0; u < 4; u++) {
      for (int l = 0; l < 32; l++) { lo[l] = x->p[4 * l + u]; hi[l] = x->p[128 + 4 * l + u]; }
      transpose(lo); transpose(hi);
      for (int b = 22; b >= 0; b--) { hi[2 * b + 1] = hi[b]; hi[2 * b] = lo[b]; }
      b3_update(s, hi, 184);
    }
  }
}
