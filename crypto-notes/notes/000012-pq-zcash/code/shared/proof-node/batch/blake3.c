// BLAKE3 and the node transcript
#include "interface.h"
#include "blake3.h"
static void xof(const u32 *cv, const u32 *m, u32 len, u32 fl, u8 *o, size_t ol) {
  u64 c = 0;
  if (ol >= 256) {
    V k[8], w[16], r[16], t[16];
    for (int i = 0; i < 8; i++) k[i] = _mm512_set1_epi32(cv[i]);
    for (int i = 0; i < 16; i++) w[i] = _mm512_set1_epi32(m[i]);
    while (ol) {
      b3c16(k, w, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(c)), len, fl | B3R, r, r + 8);
      b3t16((u8 *)r, 64, t);
      size_t q = ol < 1024 ? ol : 1024;
      memcpy(o, t, q);
      o += q;
      ol -= q;
      c += 16;
    }
    return;
  }
  while (ol) {
    u32 r[16];
    b3c(cv, m, c++, len, fl | B3R, r);
    size_t q = ol < 64 ? ol : 64;
    memcpy(o, r, q);
    o += q;
    ol -= q;
  }
}
// last block of a chunk left uncompressed
static u32 chunk(const u32 *K, u32 kf, const u8 *p, size_t n, u64 ctr, u32 *cv, u32 *m, u32 *len) {
  u32 r[16], fl = B3S | kf;
  memcpy(cv, K, 32);
  while (n > 64) {
    memcpy(m, p, 64);
    b3c(cv, m, ctr, 64, fl, r);
    memcpy(cv, r, 32);
    fl = kf;
    p += 64;
    n -= 64;
  }
  memset(m, 0, 64);
  memcpy(m, p, n);
  *len = n;
  return fl | B3E;
}
static void b3x(const u32 *K, u32 kf, void *out, size_t ol, const void *in, size_t n) {
  const u8 *p = in;
  u32 cv[8], m[16], r[16], len, fl;
  if (n <= 1024) {
    fl = chunk(K, kf, p, n, 0, cv, m, &len);
    xof(cv, m, len, fl, out, ol);
    return;
  }
  size_t k = (n + 1023) / 1024, c = 0;
  u32 sb[8 * 64 + 16], *t = k <= 64 ? sb : malloc(32 * k + 64);
  for (; (c + 16) * 1024 <= n; c += 16) {
    V v[16], w[16];
    for (int i = 0; i < 8; i++) v[i] = _mm512_set1_epi32(K[i]);
    for (int j = 0; j < 16; j++) {
      b3t16(p + c * 1024 + 64 * j, 1024, w);
      b3c16(v, w, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(c)), 64, kf | (j ? 0 : B3S) | (j == 15 ? B3E : 0), v, 0);
    }
    for (int l = 0; l < 16; l++)
      for (int i = 0; i < 8; i++) t[8 * (c + l) + i] = ((u32 *)(v + i))[l];
  }
  for (; c < k; c++) {
    size_t q = n - c * 1024;
    fl = chunk(K, kf, p + c * 1024, q < 1024 ? q : 1024, c, cv, m, &len);
    b3c(cv, m, c, len, fl, r);
    memcpy(t + 8 * c, r, 32);
  }
  while (k > 2) {
    size_t i = 0;
    for (; i + 16 <= k / 2; i += 16) {
      V v[8], w[16];
      for (int j = 0; j < 8; j++) v[j] = _mm512_set1_epi32(K[j]);
      b3t16((u8 *)(t + 16 * i), 64, w);
      b3c16(v, w, _mm512_setzero_si512(), 64, B3P | kf, v, 0);
      for (int l = 0; l < 16; l++)
        for (int j = 0; j < 8; j++) t[8 * (i + l) + j] = ((u32 *)(v + j))[l];
    }
    for (; i < k / 2; i++) {
      b3c(K, t + 16 * i, 0, 64, B3P | kf, r);
      memcpy(t + 8 * i, r, 32);
    }
    if (k & 1) memmove(t + 8 * (k / 2), t + 8 * (k - 1), 32);
    k = (k + 1) / 2;
  }
  xof(K, t, 64, B3P | kf, out, ol);
  if (t != sb) free(t);
}
void b3(void *out, size_t ol, const void *in, size_t n) { b3x(B3IV, 0, out, ol, in, n); }
u32 tr_n0, tr_nn;
NOT_BLOCK(int tr_gx; double tr_gt, tr_ge, tr_gn;)
u32 g_fd[8], g_rank, g_sm[8];
#if FORM != 4 // the block proof brings its own transcript
__attribute__((constructor)) static void fg0(void) {
  u8 b[704] = "\0\0\0\0pq/proof/node/sha";
  memcpy(g_sm, B3IV, 32);
  for (int i = 0; i < 11; i++) shc(g_sm, b + 64 * i);
}
static void need(Tr *t, size_t n) {
  size_t *c = (size_t *)(t->buf - 64);
  if (t->nb + n + 160 > *c) {
    size_t q = 2 * (t->nb + n + 160);
    c = realloc(c, q + 64);
    *c = q;
    t->buf = (u8 *)c + 64;
  }
}
void tr_init(Tr *t, u8 *pf, size_t len, int ver) {
  memset(t, 0, sizeof *t);
  t->pf = pf;
  t->len = len;
  size_t *c = malloc((1 << 18) + 64);
  *c = 1 << 18;
  t->buf = (u8 *)c + 64;
  memcpy(t->st, g_fd, 32);
}
void tr_pub(Tr *t, const void *p, size_t n) {
  need(t, n);
  memcpy(t->buf + t->nb, p, n);
  t->nb += n;
}
void tr_raw(Tr *t, void *p, size_t n) {
  if (t->n + n > t->len) abort();
  memcpy(t->pf + t->n, p, n);
  t->n += n;
}
// tr_pl selects the one-time pads of a masked proof: 0 sends a message as it is, and 1 or 2 adds the next pads of
// tr_pad[tr_pl]. Either way, tr_sendb appends what is sent to the proof (tr_raw) and to the Fiat-Shamir input (tr_pub).
int tr_ov, Gmo, tr_pl, tr_np[3];
F *tr_pad[3], tr_true[4096];
void tr_sendb(Tr *t, void *p, size_t n) {
  F y[256];
  if (tr_pl) {
    memcpy(y, p, n);
    if (tr_pl == 1) memcpy(tr_true + tr_np[1], p, n);
    for (int i = 0; i < n / 16; i++) y[i] ^= tr_pad[tr_pl][tr_np[tr_pl]++];
    p = y;
  }
  tr_raw(t, p, n);
  tr_pub(t, p, n);
  if (n & 15) {
    u64 z = 0;
    tr_raw(t, &z, 8);
    tr_pub(t, &z, 8);
  }
}
void tr_pair(Tr *t, const F *m) { tr_sendb(t, (void *)m, 32); }
// chain digest of n words under a constant key
void g_dig(const F *w, long n, u32 rank, u8 *o) {
  u32 h[16], m[16];
  memcpy(h, B3IV, 32);
  h[7] ^= n;
  for (long i = 0; i < n; i += 4) {
    memset(m, 0, 64);
    memcpy(m, w + i, n - i < 4 ? 16 * (n - i) : 64);
    G1(h, m, KD_K | rank << 16, h);
  }
  memcpy(o, h, 32);
}
int tr_lazy; // tests: the prover skips its grinding
void tr_xof(Tr *t, int g, F *o, size_t n) {
  g = g == -99 ? 0 : g + tr_gx;
  if (g < 0 || g > 30) abort();
  u32 h[16], m[16] = {0}, rd = t->rd++, nn = tr_n0, mk = g && !tr_lazy ? ~0u >> 32 - g : 0;
  size_t p = 0;
  memcpy(h, t->st, 32);
  for (; t->nb - p >= 64; p += 64) G1(h, (u32 *)(t->buf + p), GCT(KA_K, !rd && !p), h), t->calls++;
  memcpy(m, t->buf + p, t->nb - p);
  t->nb = 0;
  m[13] = rd;
  m[14] = g;
  V k[8], w[16], r[16], u[16];
  if (g) {
    for (int i = 0; i < 8; i++) k[i] = _mm512_set1_epi32(h[i]);
    for (int i = 0; i < 16; i++) w[i] = _mm512_set1_epi32(m[i]);
    double t0 = g > 11 ? now() : 0;
    if (g > 15)
      for (;; nn += 64 << 11) {
        u32 f = -1;
        _Pragma("omp parallel for schedule(dynamic)")
        for (int c = 0; c < 64; c++) {
          V x[16], y[16];
          memcpy(x, w, 1024);
          for (u32 e = nn + (c << 11); e < nn + (c + 1 << 11) && e < *(volatile u32 *)&f; e += 16) {
            x[12] = _mm512_add_epi32(IOTA16, _mm512_set1_epi32(e));
            G16(k, x, KB_K, !rd && !p, y, y + 8);
            if (_mm512_testn_epi32_mask(y[12], _mm512_set1_epi32(mk))) {
              _Pragma("omp critical")
              if (e < f) f = e;
              break;
            }
          }
        }
        if (~f) {
          nn = f;
          break;
        }
      }
    for (;; nn += 16) {
      w[12] = _mm512_add_epi32(IOTA16, _mm512_set1_epi32(nn));
      G16(k, w, KB_K, !rd && !p, r, r + 8);
      __mmask16 q = _mm512_testn_epi32_mask(r[12], _mm512_set1_epi32(mk));
      if (q) {
        nn += __builtin_ctz(q);
        tr_nn = nn;
        break;
      }
    }
    if (g > 11) tr_gt += now() - t0, tr_ge += 1L << g, tr_gn += nn + 16;
    int nz = g <= 10 ? 2 : g <= 18 ? 3 : 4;
    if (nz < 4 && nn >> 8 * nz) IF_TOP(tr_ov = 1) NOT_TOP(abort());
    tr_raw(t, &nn, nz);
    m[12] = nn;
  }
  G1(h, m, GCT(KB_K, !rd && !p), h);
  t->calls++;
  memcpy(t->st, h, 32);
  size_t q = g || n < 2 ? 1 : 2;
  memcpy(o, h + 8, 16 * q);
  for (int i = 0; i < 16; i++) w[i] = _mm512_set1_epi32(i < 8 ? h[i] : 0);
  for (u32 j = 0; q < n; j += 16) {
    gk16(k, rd, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(j)));
    G16(k, w, KS_K, 0, r, r + 8);
    b3t16((u8 *)r, 64, u);
    size_t c = n - q < 64 ? n - q : 64;
    memcpy(o + q, u, 16 * c);
    q += c;
    t->calls += (c + 3) / 4;
  }
}
void tr_free(Tr *t) {
  free(t->buf - 64);
  t->buf = 0;
}
#endif
