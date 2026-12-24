// GF(2^127) = GF(2)[psi]/(psi^127 + psi + 1), scalar and eight at once, and exponents modulo P = 2^127 - 1.
// Include after proof-node's interface.h. An element is an F whose top bit is 0.
#pragma once
#define CLM _mm_clmulepi64_si128
#define CLV _mm512_clmulepi64_epi128
static const u128 P127 = ((u128)1 << 127) - 1;
AI F gred(F l, F h) { // l + X^128 h, of degree at most 252
  u64 a = l[1] >> 63 & 1 | (u64)h[0] << 1, b = (u64)h[0] >> 63 | (u64)h[1] << 1;
  return _mm_set_epi64x((l[1] & ~(1ULL << 63)) ^ b ^ (b << 1 | a >> 63), l[0] ^ a ^ a << 1);
}
AI F gm(F a, F b) {
  F m = CLM(a, b, 1) ^ CLM(a, b, 16);
  return gred(CLM(a, b, 0) ^ _mm_slli_si128(m, 8), CLM(a, b, 17) ^ _mm_srli_si128(m, 8));
}
AI F gs(F a) { return gred(CLM(a, a, 0), CLM(a, a, 17)); }
AI F gfrob(F a, int j) { // a^(2^j), j modulo 127
  for (j = (j % 127 + 127) % 127; j--;) a = gs(a);
  return a;
}
static F ginv(F a) {
  F r = F1;
  for (int i = 1; i < 127; i++) a = gs(a), r = gm(r, a);
  return r;
}
static void ginvn(F *a, long n) {
  F *p = (F *)malloc(16 * n), c = F1;
  for (long i = 0; i < n; i++) p[i] = c, c = gm(c, a[i]);
  c = ginv(c);
  for (long i = n; i--;) {
    F t = gm(c, p[i]);
    c = gm(c, a[i]);
    a[i] = t;
  }
  free(p);
}
AI F gmask(F a) { return a & _mm_set_epi64x(~(1ULL << 63), -1); }
// psi^e by bytes of e
static F GP[16][256];
static void g_init(void) {
  F b = uf(2);
  for (int k = 0; k < 16; k++) {
    GP[k][0] = F1;
    for (int u = 0; u < 8; u++, b = gs(b))
      for (int i = 0; i < 1 << u; i++) GP[k][(1 << u) + i] = gm(GP[k][i], b);
  }
}
static F gexp(u128 e) {
  F r = GP[0][e & 255];
  for (int k = 1; k < 16; k++) r = gm(r, GP[k][(e >> 8 * k) & 255]);
  return r;
}
static F gpow(F b, u128 e) {
  F r = F1;
  for (; e; e >>= 1, b = gs(b))
    if (e & 1) r = gm(r, b);
  return r;
}
// eq table; coordinate b of r goes with bit b of the index
static void geq(const F *r, int n, F *o, F c) {
  o[0] = c;
  for (int b = 0; b < n; b++)
    for (long i = 0; i < 1L << b; i++) {
      F x = gm(o[i], r[b]);
      o[i + (1L << b)] = x;
      o[i] ^= x;
    }
}
// integers modulo P
AI u128 pred(u128 a) {
  a = (a & P127) + (a >> 127);
  return a >= P127 ? a - P127 : a;
}
AI u128 padd(u128 a, u128 b) { return pred(a + b); }
AI u128 pneg(u128 a) { return a ? P127 - a : 0; }
AI u128 psub(u128 a, u128 b) { return pred(a + (P127 - b)); }
AI u128 pmul(u128 a, u128 b) {
  u64 a0 = a, a1 = a >> 64, b0 = b, b1 = b >> 64;
  u128 l = (u128)a0 * b0, m = (u128)a0 * b1 + (u128)a1 * b0, h = (u128)a1 * b1, t = l + (m << 64);
  h += (m >> 64) + (t < l);
  return pred((t & P127) + (h << 1 | t >> 127));
}
AI u128 pshl(u128 a, int k) { return k %= 127, k ? (a << k & P127) | a >> (127 - k) : a; } // 2^k a rotates the bits
AI u128 pint(__int128 x) { return x < 0 ? pneg(pred(-x)) : pred(x); }
static u128 ppow(u128 b, u128 e) {
  u128 r = 1;
  for (; e; e >>= 1, b = pmul(b, b))
    if (e & 1) r = pmul(r, b);
  return r;
}
// eight elements, low and high halves apart; A8 is an unreduced sum of products
typedef struct {
  V l, h;
} E8;
typedef struct {
  V l0, l1, h0, h1, m0, m1;
} A8;
#define ZV _mm512_setzero_si512()
AI E8 e8x(E8 a, E8 b) { return (E8){vx(a.l, b.l), vx(a.h, b.h)}; }
AI E8 e8b(F a) { return (E8){_mm512_set1_epi64(a[0]), _mm512_set1_epi64(a[1])}; }
AI A8 e8p(E8 a, E8 b) {
  V x = vx(a.l, a.h), y = vx(b.l, b.h);
  return (A8){CLV(a.l, b.l, 0), CLV(a.l, b.l, 17), CLV(a.h, b.h, 0), CLV(a.h, b.h, 17), CLV(x, y, 0), CLV(x, y, 17)};
}
AI A8 a8x(A8 a, A8 b) {
  return (A8){vx(a.l0, b.l0), vx(a.l1, b.l1), vx(a.h0, b.h0), vx(a.h1, b.h1), vx(a.m0, b.m0), vx(a.m1, b.m1)};
}
AI void a8acc(A8 *c, A8 a, A8 b) {
  *c = (A8){vx3(c->l0, a.l0, b.l0), vx3(c->l1, a.l1, b.l1), vx3(c->h0, a.h0, b.h0),
            vx3(c->h1, a.h1, b.h1), vx3(c->m0, a.m0, b.m0), vx3(c->m1, a.m1, b.m1)};
}
#define A8WORDS \
  V m0 = vx3(c.m0, c.l0, c.h0), m1 = vx3(c.m1, c.l1, c.h1), w0 = _mm512_unpacklo_epi64(c.l0, c.l1), \
    w1 = vx(_mm512_unpackhi_epi64(c.l0, c.l1), _mm512_unpacklo_epi64(m0, m1)), \
    w2 = vx(_mm512_unpacklo_epi64(c.h0, c.h1), _mm512_unpackhi_epi64(m0, m1)), w3 = _mm512_unpackhi_epi64(c.h0, c.h1);
AI E8 g8r(A8 c) { // modulo psi^127 + psi + 1
  A8WORDS
  V a = _mm512_shldi_epi64(w2, w1, 1), b = _mm512_shldi_epi64(w3, w2, 1);
  return (E8){vx3(w0, a, _mm512_add_epi64(a, a)),
              vx3(_mm512_and_si512(w1, _mm512_set1_epi64(~(1ULL << 63))), b, _mm512_shldi_epi64(b, a, 1))};
}
AI E8 f8r(A8 c) { // modulo x^128 + x^7 + x^2 + x + 1
  A8WORDS
  w2 = vx3(vx(w2, _mm512_srli_epi64(w3, 63)), _mm512_srli_epi64(w3, 62), _mm512_srli_epi64(w3, 57));
  return (E8){vx3(vx3(w0, w2, _mm512_slli_epi64(w2, 1)), _mm512_slli_epi64(w2, 2), _mm512_slli_epi64(w2, 7)),
              vx3(vx3(w1, w3, _mm512_shldi_epi64(w3, w2, 1)), _mm512_shldi_epi64(w3, w2, 2), _mm512_shldi_epi64(w3, w2, 7))};
}
AI E8 g8m(E8 a, E8 b) { return g8r(e8p(a, b)); }
AI E8 f8m(E8 a, E8 b) { return f8r(e8p(a, b)); }
AI E8 g8s(E8 a) {
  V l0 = CLV(a.l, a.l, 0), l1 = CLV(a.l, a.l, 17), h0 = CLV(a.h, a.h, 0), h1 = CLV(a.h, a.h, 17);
  return g8r((A8){l0, l1, h0, h1, vx(l0, h0), vx(l1, h1)});
}
AI F e8get(const E8 *a, long i) { return _mm_set_epi64x(((u64 *)&a[i >> 3].h)[i & 7], ((u64 *)&a[i >> 3].l)[i & 7]); }
AI void e8put(E8 *a, long i, F x) { ((u64 *)&a[i >> 3].l)[i & 7] = x[0], ((u64 *)&a[i >> 3].h)[i & 7] = x[1]; }
AI E8 e8load(const F *p) { // eight consecutive elements
  V x = VL(p), y = VL(p + 4);
  return (E8){_mm512_permutex2var_epi64(x, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), y),
              _mm512_permutex2var_epi64(x, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), y)};
}
AI void e8store(F *p, E8 a) {
  VS(p, _mm512_permutex2var_epi64(a.l, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), a.h));
  VS(p + 4, _mm512_permutex2var_epi64(a.l, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), a.h));
}
AI F e8sum(E8 a) {
  F l = vh(a.l), h = vh(a.h);
  return _mm_set_epi64x(h[0] ^ h[1], l[0] ^ l[1]);
}
