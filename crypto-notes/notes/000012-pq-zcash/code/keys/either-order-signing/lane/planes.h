// Kernels for the trees: grids of points {0, 1, infinity}^s, and sums of field elements selected by bits.
#pragma once
#include "fields.h"
namespace sig {
typedef std::vector<u128> KV;
constexpr int pow3(int s) { return s ? 3 * pow3(s - 1) : 1; }
// Point number p has the digits of p in base 3, with 2 for infinity. At a point with a digit 2, a multilinear table is the sum of two earlier points.
struct Points {
  int n;
  short a[729], b[729]; // b < 0: the Boolean point a
  constexpr Points(int s) : n(pow3(s)), a(), b() {
    for (int p = 0; p < n; p++) {
      int t = 1, u = 0, i = 0;
      for (; i < s && p / t % 3 < 2; i++, t *= 3) u |= p / t % 3 << i;
      a[p] = i < s ? p - 2 * t : u, b[p] = i < s ? p - t : -1;
    }
  }
};
template <int S> AI void extend(const E *x, E *o) {
  constexpr Points P(S);
  U_ for (int p = 0; p < P.n; p++) o[p] = P.b[p] < 0 ? x[P.a[p]] : ex(o[P.a[p]], o[P.b[p]]);
}
AI u128 kred(A3 c) {
  F l = vh(c.l), h = vh(c.h), m = fx(vh(c.m), fx(l, h));
  return kfold(fx(l, _mm_slli_si128(m, 8)), fx(h, _mm_srli_si128(m, 8)));
}
// The values of a polynomial of degree 2 in each of s variables serve s eq rounds.
struct Grid {
  KV q;
  int s = 0;
  void reset(int s_) { s = s_, q.assign(pow3(s), 0); }
  void message(const u128 *r, u128 *m) { // r[i]: the old coordinate of variable 1 + i
    KV x = q;
    for (int i = s - 1, n = pow3(s - 1); i; i--, n /= 3) for (int p = 0; p < n; p++) x[p] = kmix(x[p], x[p + n], r[i - 1]);
    m[0] = x[0] ^ x[1] ^ x[2], m[1] = x[2];
  }
  void fold(u128 y) { s--; for (int p = 0; p < pow3(s); p++) { u128 *x = &q[3 * p]; q[p] = x[0] ^ kmul(y, x[0] ^ x[1] ^ x[2] ^ kmul(y, x[2])); } }
};
// in each 64-bit lane, the transpose of the 8 x 8 bytes of eight vectors
AI void bytes8(V *x) {
  const V up[3] = {_mm512_set4_epi32(0x0e0e0c0c, 0x0a0a0808, 0x06060404, 0x02020000), _mm512_set4_epi32(0x0d0c0d0c, 0x09080908, 0x05040504, 0x01000100), _mm512_set4_epi32(0x0b0a0908, 0x0b0a0908, 0x03020100, 0x03020100)},
          down[3] = {_mm512_set4_epi32(0x0f0f0d0d, 0x0b0b0909, 0x07070505, 0x03030101), _mm512_set4_epi32(0x0f0e0f0e, 0x0b0a0b0a, 0x07060706, 0x03020302), _mm512_set4_epi32(0x0f0e0d0c, 0x0f0e0d0c, 0x07060504, 0x07060504)};
  const u64 high[3] = {0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0};
  U_ for (int s = 0; s < 3; s++) U_ for (int i = 0; i < 8; i++)
    if (!(i >> s & 1)) { V a = x[i], b = x[i + (1 << s)]; x[i] = _mm512_mask_shuffle_epi8(a, high[s], b, up[s]), x[i + (1 << s)] = _mm512_mask_shuffle_epi8(b, ~high[s], a, down[s]); }
}
// byte l of word k <- byte k of word l, or of word 7 - l
AI V across(V x) { return _mm512_permutexvar_epi8(_mm512_set_epi64(0x3f372f271f170f07, 0x3e362e261e160e06, 0x3d352d251d150d05, 0x3c342c241c140c04, 0x3b332b231b130b03, 0x3a322a221a120a02, 0x3931292119110901, 0x3830282018100800), x); }
AI V across_back(V x) { return _mm512_permutexvar_epi8(_mm512_set_epi64(0x070f171f272f373f, 0x060e161e262e363e, 0x050d151d252d353d, 0x040c141c242c343c, 0x030b131b232b333b, 0x020a121a222a323a, 0x0109111921293139, 0x0008101820283038), x); }
// word o: the matrix that maps a byte to byte o (of the low or high half) of the sum of the values that its bits select
AI E matrices(E c) { V i = _mm512_set1_epi64(0x0102040810204080); return (E){AF(i, across_back(c.l)), AF(i, across_back(c.h))}; }
// for 64 values, one for each bit of a word: word k of m[o] serves byte k
AI void matrices64(const u128 *c, V *m) { U_ for (int k = 0; k < 8; k++) { E x = matrices(kload(c + 8 * k)); m[k] = x.l, m[8 + k] = x.h; } t8(m), t8(m + 8); }
// acc[o] += sum over units u of the plane o of what y[u] selects under m[u]; n is even
AI void planes(V *acc, const V *y, const V (*m)[16], int n) {
  V s[16];
  U_ for (int o = 0; o < 16; o++) s[o] = acc[o], _mm_prefetch((const char *)(acc + 16 + o), _MM_HINT_T0);
  for (int u = 0; u < n; u += 2) U_ for (int o = 0; o < 16; o++) s[o] = vx3(s[o], AF(y[u], m[u][o]), AF(y[u + 1], m[u + 1][o]));
  U_ for (int o = 0; o < 16; o++) acc[o] = s[o];
}
// the eight values, one for each lane, in sixteen planes that are still spread over the words
static E gather(const V *p) {
  alignas(64) u64 w[16];
  for (int o = 0; o < 16; o++) { F x = vh(p[o]); w[o] = x[0] ^ x[1]; }
  return (E){across(VL(w)), across(VL(w + 8))};
}
AI void ahead(const E *p) { _mm_prefetch((const char *)(p + 16), _MM_HINT_T0), _mm_prefetch((const char *)(p + 16) + 64, _MM_HINT_T0); }
AI void mac2(Ac *c, E a, E b, E d, E e) {
  V x = vx(a.l, a.h), y = vx(b.l, b.h), z = vx(d.l, d.h), w = vx(e.l, e.h);
  c->l0 = vx3(c->l0, CL(a.l, b.l, 0), CL(d.l, e.l, 0)), c->l1 = vx3(c->l1, CL(a.l, b.l, 0x11), CL(d.l, e.l, 0x11)), c->h0 = vx3(c->h0, CL(a.h, b.h, 0), CL(d.h, e.h, 0));
  c->h1 = vx3(c->h1, CL(a.h, b.h, 0x11), CL(d.h, e.h, 0x11)), c->m0 = vx3(c->m0, CL(x, y, 0), CL(z, w, 0)), c->m1 = vx3(c->m1, CL(x, y, 0x11), CL(z, w, 0x11));
}
AI void stream(E *p, E x) { _mm512_stream_si512(&p->l, x.l), _mm512_stream_si512(&p->h, x.h); }
} // namespace sig
