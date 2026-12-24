// The lane's two fields besides GF(2^128): the prime field of order M = 2^127 - 1, and K' = GF(2)[X]/(X^127 + X + 1),
// in which g = X has order M. Include after binary-kernels/field.h and field8.h.
#pragma once
#include <vector>
namespace sig {
typedef __int128 i128;
typedef int64_t i64;
static const u128 M = ~(u128)0 >> 1;

// the prime field, values in [0, M)
AI u128 pcut(u128 a) { a &= M; return a == M ? 0 : a; }                    // a challenge, cut to 127 bits
AI u128 pfix(u128 a) { a = (a & M) + (a >> 127); return a >= M ? a - M : a; }
AI u128 padd(u128 a, u128 b) { return pfix(a + b); }
AI u128 pneg(u128 a) { return a ? M - a : 0; }
AI u128 psub(u128 a, u128 b) { return pfix(a + M - b); }
AI u128 pmul(u128 a, u128 b) {
  u64 a0 = a, a1 = a >> 64, b0 = b, b1 = b >> 64;
  u128 l = (u128)a0 * b0, m = (u128)a0 * b1 + (u128)a1 * b0, h = (u128)a1 * b1, lo = l + (m << 64);
  h += (m >> 64) + (lo < l);
  return pfix((lo & M) + (h << 1 | lo >> 127));
}
AI u128 pint(i128 a) { return a < 0 ? M - (u128)-a : (u128)a; }             // |a| < M
AI u128 pmix(u128 a, u128 b, u128 x) { return padd(a, pmul(x, psub(b, a))); } // (1 - x) a + x b
// sum of products of field elements and 32-bit integers, reduced once
struct PSum {
  i128 l = 0, h = 0;
  void add(u128 a, i64 s) { l += (i128)(u64)a * s, h += (i128)(u64)(a >> 64) * s; }
  u128 get() const { return padd(pint(l), pmul(pint(h), (u128)1 << 64)); }
};
// o[i] = eq(r, i); r[0] belongs to the lowest bit of i
static std::vector<u128> peq(const u128 *r, int n) {
  std::vector<u128> o(1ul << n);
  o[0] = 1;
  for (int t = 0; t < n; t++)
    for (long i = 0; i < 1l << t; i++) o[i + (1l << t)] = pmul(o[i], r[t]), o[i] = psub(o[i], o[i + (1l << t)]);
  return o;
}
// a 128-bit word as a polynomial with sixteen signed bytes as coefficients
AI int sbyte(u128 w, int k) { return (int8_t)(w >> 8 * k); }
static u128 pbytes(u128 w, u128 x) {
  u128 v = 0;
  for (int k = 16; k--;) v = padd(pmul(v, x), pint(sbyte(w, k)));
  return v;
}

// K', values of degree below 127
AI u128 kcan(u128 a) { return (a & M) ^ (a >> 127) * 3; }
AI void clmul(u128 a, u128 b, u128 &lo, u128 &hi) {
  F x = uf(a), y = uf(b), m = fx(_mm_clmulepi64_si128(x, y, 1), _mm_clmulepi64_si128(x, y, 0x10));
  lo = fu(fx(_mm_clmulepi64_si128(x, y, 0), _mm_slli_si128(m, 8)));
  hi = fu(fx(_mm_clmulepi64_si128(x, y, 0x11), _mm_srli_si128(m, 8)));
}
AI u128 kfold(F lo, F hi) {
  F h = _mm_shldi_epi64(hi, _mm_alignr_epi8(hi, lo, 8), 1);
  return fu(_mm_ternarylogic_epi64(_mm_and_si128(lo, _mm_set_epi64x(~0ull >> 1, -1)), h, _mm_shldi_epi64(h, _mm_slli_si128(h, 8), 1), 0x96));
}
AI u128 kmul(u128 a, u128 b) {
  F x = uf(a), y = uf(b), m = fx(_mm_clmulepi64_si128(x, y, 1), _mm_clmulepi64_si128(x, y, 0x10));
  return kfold(fx(_mm_clmulepi64_si128(x, y, 0), _mm_slli_si128(m, 8)), fx(_mm_clmulepi64_si128(x, y, 0x11), _mm_srli_si128(m, 8)));
}
AI u128 kfrob(u128 a, int j) { for (j = (j % 127 + 127) % 127; j--;) a = kmul(a, a); return a; }
static u128 kpow(u128 a, u128 e) {
  u128 t[16] = {1, a}, r = 1;
  for (int i = 2; i < 16; i++) t[i] = kmul(t[i - 1], a);
  for (int i = 32; i--;) r = kmul(kfrob(r, 4), t[e >> 4 * i & 15]);
  return r;
}
AI u128 kinv(u128 a) { return kpow(a, M - 1); }
AI u128 kmix(u128 a, u128 b, u128 x) { return a ^ kmul(x, a ^ b); }
// g^e
static u128 gpow(u128 e) {
  static u128 t[16][256];
  if (!t[0][0]) {
    u128 b = 2;
    for (int i = 0; i < 16; i++) {
      t[i][0] = 1;
      for (int j = 1; j < 256; j++) t[i][j] = kmul(t[i][j - 1], b);
      b = kfrob(b, 8);
    }
  }
  u128 r = t[0][(u8)e], s = t[1][(u8)(e >> 8)];
  for (int i = 2; i < 16; i += 2) r = kmul(r, t[i][(u8)(e >> 8 * i)]), s = kmul(s, t[i + 1][(u8)(e >> 8 * i + 8)]);
  return kmul(r, s);
}
// o[i] = eq(r, i); r[0] belongs to the highest bit of i
static std::vector<u128> keq(const u128 *r, int n) {
  std::vector<u128> o(1ul << n);
  o[0] = 1;
  for (int t = 0; t < n; t++)
    for (long i = (1l << t) - 1; i >= 0; i--) { u128 x = kmul(o[i], r[t]); o[2 * i] = o[i] ^ x, o[2 * i + 1] = x; }
  return o;
}
// eight values at once, in the split form of field8.h
AI E kred(Ac c) {
  V m0 = vx3(c.m0, c.l0, c.h0), m1 = vx3(c.m1, c.l1, c.h1), w1 = vx(UH(c.l0, c.l1), UL(m0, m1)),
    w2 = vx(UL(c.h0, c.h1), UH(m0, m1)), w3 = UH(c.h0, c.h1), a = _mm512_shldi_epi64(w2, w1, 1), b = _mm512_shldi_epi64(w3, w2, 1);
  return (E){vx3(UL(c.l0, c.l1), a, _mm512_slli_epi64(a, 1)),
             vx3(_mm512_and_si512(w1, _mm512_set1_epi64(~0ull >> 1)), b, _mm512_shldi_epi64(b, a, 1))};
}
AI E kmul(E a, E b) {
  V x = vx(a.l, a.h), y = vx(b.l, b.h);
  return kred((Ac){CL(a.l, b.l, 0), CL(a.l, b.l, 0x11), CL(a.h, b.h, 0), CL(a.h, b.h, 0x11), CL(x, y, 0), CL(x, y, 0x11)});
}
AI E kbc(u128 a) { return (E){_mm512_set1_epi64((u64)a), _mm512_set1_epi64((u64)(a >> 64))}; }
AI E kmix(E a, E b, E x) { return ex(a, kmul(x, ex(a, b))); }
AI u128 kget(const E &a, int i) { return fu(eg(&a, i)); }
AI void kput(E &a, int i, u128 x) { ep(&a, i, uf(x)); }
AI u128 ksum(E a) { return fu(eh(a)); }
AI E kload(const u128 *p) {
  V a = VL(p), b = VL(p + 4);
  return (E){_mm512_permutex2var_epi64(a, _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), b),
             _mm512_permutex2var_epi64(a, _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15), b)};
}
AI void kstore(u128 *p, E a) {
  VS(p, _mm512_permutex2var_epi64(a.l, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), a.h));
  VS(p + 4, _mm512_permutex2var_epi64(a.l, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), a.h));
}
// the lift of a to GF(2)[X], evaluated at the point whose powers are t
static u128 lift_at(u128 a, const u128 *t) {
  u128 r = 0;
  for (int i = 0; i < 128; i++) r ^= t[i] & -(a >> i & 1);
  return r;
}
} // namespace sig
