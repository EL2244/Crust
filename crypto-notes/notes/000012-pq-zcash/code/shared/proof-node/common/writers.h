// calls, hints and operands of one client written by whole registers
typedef struct {
  const Pg *P;
  u32 *cw, *hw, *pw, np;
} Gw;
static Gw GW_;
static void gw_init(const Pg *P) {
  Gw *g = &GW_;
  if (g->P == P) return;
  g->P = P;
  long n = 6144L * P->C, m = 8192L * P->H;
  g->cw = malloc(4 * n);
  g->hw = malloc(4 * m);
  g->pw = malloc(4L * P->npub);
  g->np = 0;
  R(i, n) g->cw[i] = P->nword;
  R(i, m) g->hw[i] = P->nword;
  for (const u32 *p = P->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5)
    if (*p == 6) memcpy(g->cw + 6 * ((p[1] & -16) + 2 * (p[1] & 7) + (p[1] >> 3 & 1)), p + 2, 24);
  R(i, P->nword) {
    u32 o = P->loc[i] >> 12, p = P->loc[i] & 4095;
    if (p > 52)
      g->pw[g->np++] = i;
    else if (p >= 20 && p < 52) {
      long j = ((2 * ((o >> 9) - P->C) + (p - 20 >> 4)) * 64 + (o & 63)) * 128 + 8 * (p - 20 & 15) + (o >> 6 & 7);
      if (j >= m) abort();
      g->hw[j] = i;
    }
  }
}
AI V gw4(const F *b, const u32 *i) {
  return _mm512_mask_broadcast_i32x4(
      _mm512_mask_broadcast_i32x4(_mm512_mask_broadcast_i32x4(BF(b[i[0]]), 0xf0, b[i[1]]), 0xf00, b[i[2]]), 0xf000,
      b[i[3]]);
}
static void gw_put(const Pg *P, V *IN, long k, const F *w, V *op, const u32 *of, long nop) {
  const u32 *c = GW_.cw, *h = GW_.hw;
  R(j, 64 * P->C) {
    V a[32], t[16], *o = gk_raw + ((j >> 6 << Gg) + k) * TS + 32 * (j & 63);
    R(i, 16) {
      F *y = (F *)(a + i);
      y[0] = w[c[0]];
      y[1] = w[c[1]];
      memcpy(y + 2, P->ct + 16 * j + 8 * (i & 1), 32);
      a[16 + i] = gw4(w, c + 2);
      c += 6;
    }
    R(u, 2) {
      b3t16((u8 *)(a + 16 * u), 64, t);
      U for (int i = 0; i < 16; i++) _mm512_stream_si512(o + 16 * u + i, t[i]);
    }
  }
  R(b, P->H) {
    V *o = BLK(IN, 4 * GnEu + b, k);
    R(j, 1024) {
      V x = gw4(w, h), y = gw4(w, h + 4);
      h += 8;
      _mm512_stream_si512(o + 2 * j, _mm512_permutex2var_epi64(x, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), y));
      _mm512_stream_si512(o + 2 * j + 1, _mm512_permutex2var_epi64(x, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), y));
    }
  }
  R(i, nop / 4) _mm512_stream_si512(op + i, gw4(w + P->nword, of + 4 * i));
  _mm_sfence();
}
