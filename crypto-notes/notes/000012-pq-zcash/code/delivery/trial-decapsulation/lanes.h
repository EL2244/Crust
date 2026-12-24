// lanes.h: 16-bit lanes, one lane an entry (c: 1, n and s: 8, a: 16). Lane l is BLAKE3 half l&1, lane l>>1, and Keccak slot (l&3)*L/4 + (l>>2). No table or branch reads a secret. The signed Montgomery reduction is Seiler's (ePrint 2018/039); Barrett reduction uses round(2^26 / q), as CRYSTALS-Kyber does.
#pragma once
#include "blake3_lanes.h"
namespace fs {
using namespace bv;
typedef int16_t i16;
typedef uint16_t u16;
typedef int32_t i32;
enum { Q = 3329 };
template <class T> AI T bar(T x) {
  __asm__("" : "+r"(x));
  return x;
} // the compiler may not turn a mask into a branch
#if ISA == 'c'
enum { L = 1, NH = 1 };
#ifdef BOUND // every value carries the largest magnitude any input can give it
static int bad;
struct V {
  int b;
  V(int x = 0) : b(x < 0 ? -x : x) {
    if (b > 32767) bad++;
  }
};
AI V operator+(V a, V b) { return a.b + b.b; }
AI V operator-(V a, V b) { return a.b + b.b; }
typedef V VM;
struct TW {};
AI TW ldt(const i16 *) { return {}; }
template <int i> AI V mulc(V x, TW) { return (Q * (32768L + x.b)) >> 16; }
AI V red2(V x) { return (Q * 16384L + x.b * 522L) >> 15; }
AI V red3(V x) { return 1664; }
struct AC {
  long b;
};
AI AC mul(V a, V b) { return {(long)a.b * b.b}; }
AI void mac(AC &c, V a, V b) { c.b += (long)a.b * b.b; }
AI AC operator+(AC a, AC b) { return {a.b + b.b}; }
AI V mont(AC a) {
  if (a.b + 32768L * Q >> 31) bad++;
  return (a.b + 32768L * Q) >> 16;
}
#else
typedef i32 V;
typedef i16 VM;
AI V dup(int x) { return x; }
AI V rmh(V a, int c) { return (a * c + 16384) >> 15; }
AI V dmh(V a, int c) { return a * c >> 15; }
AI V mls(V a, V b, int c) { return (i16)(a - b * c); }
template <int k> AI V shl(V a) { return (i16)((u32)a << k); }
template <int k> AI V shr(V a) { return (i16)((u16)a >> k); }
template <int k> AI V rsh(V a) { return (a + (1 << k - 1)) >> k; }
AI V gt(V a, V b) { return bar(b - a >> 31); }
AI V mx(V a, V b) { return a ^ (a ^ b) & gt(b, a); }
AI V mn(V a, V b) { return a ^ (a ^ b) & gt(a, b); }
template <int k> AI V sat(V a) { return a * (1 << k); }
AI V in1(V t, V a) { return (i16)(a * 2 | t & 1); }
typedef const i16 *TW;
AI TW ldt(const i16 *p) { return p; }
template <int i> AI V mulc(V x, TW t) { return x * t[i] - rmh(x, t[16 + i]) * Q; }
typedef i32 AC;
AI AC mul(V a, V b) { return a * b; }
AI void mac(AC &c, V a, V b) { c += a * b; }
AI V mont(AC a) { return (a + (i16)((u32)a * 3327) * Q) >> 16; }
AI U eqm(U a, U b) { return bar(-(u32)((u64)(a ^ b) - 1 >> 63)); }
AI U ltm(U a, U b) { return bar(-(u32)((u64)a - b >> 63)); }
AI void w2v(const U *a, int, VM *o) {
  o[0] = *a;
  o[1] = *a >> 16;
}
AI void v2w(V a, V b, U *o, int) { *o = (u16)a | (u32)b << 16; }
AI void k2v(const u64 *s, VM *o) { memcpy(o, s, 8); }
AI void v2k(const VM *v, u64 *s) { memcpy(s, v, 8); }
AI void k2w(const u64 *s, U *o, int) { memcpy(o, s, 8); }
AI void w2k(const U *a, int, u64 *s) { memcpy(s, a, 8); }
#endif
#else
enum { L = 2 * LB, NH = 2 };
typedef i16 V __attribute__((vector_size(2 * L)));
typedef V VM;
typedef u16 VU __attribute__((vector_size(2 * L)));
AI V dup(int x) { return V{} + (i16)x; }
template <int k> AI V shl(V a) { return (V)((VU)a << k); }
template <int k> AI V shr(V a) { return (V)((VU)a >> k); }
AI V gt(V a, V b) { return a > b; }
AI U eqm(U a, U b) { return (U)(a == b); }
AI U ltm(U a, U b) { return (U)(a < b); }
AI U vb(U x) {
#if ISA == 'n'
  __asm__("" : "+w"(x));
#else
  __asm__("" : "+x"(x));
#endif
  return x;
}
#if ISA == 'n'
AI V rmh(V a, int c) { return vqrdmulhq_s16(a, dup(c)); }
AI V dmh(V a, int c) { return vqdmulhq_s16(a, dup(c)); }
AI V mls(V a, V b, int c) { return vmlaq_s16(a, b, dup(-c)); }
template <int k> AI V rsh(V a) { return vrshrq_n_s16(a, k); }
AI V mx(V a, V b) { return vmaxq_s16(a, b); }
AI V mn(V a, V b) { return vminq_s16(a, b); }
template <int k> AI V sat(V a) { return vqshlq_n_s16(a, k); }
AI V in1(V t, V a) { return vsliq_n_s16(t, a, 1); }
struct TW {
  V z[4];
};
AI TW ldt(const i16 *p) {
  TW t;
  memcpy(&t, p, 64);
  return t;
}
template <int i> AI V mulc(V x, const TW &t) {
  return vmlaq_laneq_s16(vmulq_laneq_s16(x, t.z[i / 8], i % 8), vqrdmulhq_laneq_s16(x, t.z[2 + i / 8], i % 8), t.z[0],
                         0);
}
struct AC {
  int32x4_t a, b;
};
AI AC mul(V x, V y) { return {vmull_s16(vget_low_s16(x), vget_low_s16(y)), vmull_high_s16(x, y)}; }
AI void mac(AC &c, V x, V y) {
  c.a = vmlal_s16(c.a, vget_low_s16(x), vget_low_s16(y));
  c.b = vmlal_high_s16(c.b, x, y);
}
template <int i> AI AC mul(V x, V y) { return {vmull_laneq_s16(vget_low_s16(x), y, i), vmull_high_laneq_s16(x, y, i)}; }
template <int i> AI void mac(AC &c, V x, V y) {
  c.a = vmlal_laneq_s16(c.a, vget_low_s16(x), y, i);
  c.b = vmlal_high_laneq_s16(c.b, x, y, i);
}
AI V mont(AC c) {
  mac(c, vmulq_s16(vuzp1q_s16((V)c.a, (V)c.b), dup(3327)), dup(Q));
  return vuzp2q_s16((V)c.a, (V)c.b);
}
AI V t1(V a, V b) { return vtrn1q_s16(a, b); }
AI V t2(V a, V b) { return vtrn2q_s16(a, b); }
AI U t1(U a, U b) { return vtrn1q_u32(a, b); }
AI U t2(U a, U b) { return vtrn2q_u32(a, b); }
#else
#if ISA == 'a'
typedef __m256i M;
#define X_(f) _mm256_##f
AI U t1(U a, U b) { return (U)X_(blend_epi32)((M)a, X_(slli_epi64)((M)b, 32), 170); }
AI U t2(U a, U b) { return (U)X_(blend_epi32)(X_(srli_epi64)((M)a, 32), (M)b, 170); }
#else
typedef __m128i M;
#define X_(f) _mm_##f
AI U t1(U a, U b) { return (U)X_(blend_epi16)((M)a, X_(slli_epi64)((M)b, 32), 204); }
AI U t2(U a, U b) { return (U)X_(blend_epi16)(X_(srli_epi64)((M)a, 32), (M)b, 204); }
#endif
AI V t1(V a, V b) { return (V)X_(blend_epi16)((M)a, X_(slli_epi32)((M)b, 16), 170); }
AI V t2(V a, V b) { return (V)X_(blend_epi16)(X_(srli_epi32)((M)a, 16), (M)b, 170); }
AI V rmh(V a, V c) { return (V)X_(mulhrs_epi16)((M)a, (M)c); }
AI V rmh(V a, int c) { return rmh(a, dup(c)); }
AI V mh(V a, int c) { return (V)X_(mulhi_epi16)((M)a, (M)dup(c)); }
AI V mls(V a, V b, int c) { return a - b * dup(c); }
AI V mx(V a, V b) { return (V)X_(max_epi16)((M)a, (M)b); }
AI V mn(V a, V b) { return (V)X_(min_epi16)((M)a, (M)b); }
template <int k> AI V sat(V a) { return shl<k>(mx(mn(a, dup(16384 >> k)), dup(-16384 >> k))); }
AI V in1(V t, V a) { return a + a | t & dup(1); }
typedef const u32 *TW;
AI TW ldt(const i16 *p) { return (TW)p; }
template <int i> AI V mulc(V x, TW t) { return x * (V)sp(t[i]) - rmh(x, (V)sp(t[16 + i])) * dup(Q); }
struct AC {
  U a, b;
};
AI U md(V x, V y) { return (U)X_(madd_epi16)((M)x, (M)y); }
AI V mont(AC c) { return t2((V)c.a, (V)c.b) - mh(t1((V)c.a, (V)c.b) * dup(-3327), Q); }
#undef X_
#endif
AI AC operator+(AC a, AC b) { return {a.a + b.a, a.b + b.b}; }
// s: distance of the two halves in U's
AI void w2v(const U *a, int s, V *o) {
  o[0] = t1((V)a[0], (V)a[s]);
  o[1] = t2((V)a[0], (V)a[s]);
}
AI void v2w(V a, V b, U *o, int s) {
  o[0] = (U)t1(a, b);
  o[s] = (U)t2(a, b);
}
AI void k2w(const u64 *s, U *o, int d) {
  const U *g = (const U *)s;
  UR for (int h = 0; h < 2; h++) o[h * d] = t1(g[h], g[h + 2]), o[h * d + 1] = t2(g[h], g[h + 2]);
}
AI void w2k(const U *a, int d, u64 *s) {
  U *g = (U *)s;
  UR for (int h = 0; h < 2; h++) g[h] = t1(a[h * d], a[h * d + 1]), g[h + 2] = t2(a[h * d], a[h * d + 1]);
}
AI void k2v(const u64 *s, V *o) {
  U t[4];
  k2w(s, t, 2);
  w2v(t, 2, o);
  w2v(t + 1, 2, o + 2);
}
AI void v2k(const V *v, u64 *s) {
  U t[4];
  v2w(v[0], v[1], t, 2);
  v2w(v[2], v[3], t + 1, 2);
  w2k(t, 2, s);
}
#endif
#ifndef BOUND
#if ISA == 'a' || ISA == 's'
template <int k> AI V rq(V a) { return rmh(mh(a, 20159), 32 << k); }
enum { TS = 64 };
#else
template <int k> AI V rq(V a) { return rsh<11 - k>(dmh(a, 20159)); }
enum { TS = 32 }; // rq: round(2^k a / q), on 16 bits (bounds.cpp tests the low bit for k = 1 and the reductions)
#endif
AI V red2(V a) { return mls(a, rmh(a, 10), Q); }
AI V red3(V a) { return mls(a, rq<0>(a), Q); }
#else
enum { TS = 32 };
#endif
// 128-point transforms on one parity. Twiddle rows: 0-8 forward, 9-17 inverse, 18-33 the pairs' gamma
alignas(64) static i16 ZT[34][TS];
template <int h, int n> AI void ct(V *x, const TW &t) {
  if constexpr (n > 1) {
    UR for (int i = 0; i < n / 2; i++) {
      if (h > 7) x[i] = red2(x[i]);
      V y = mulc<h>(x[i + n / 2], t);
      x[i + n / 2] = x[i] - y;
      x[i] = x[i] + y;
    }
    ct<2 * h, n / 2>(x, t);
    ct<2 * h + 1, n / 2>(x + n / 2, t);
  }
}
template <int h, int n, int r = 0> AI void gs(V *x, const TW &t) {
  if constexpr (n > 1) {
    gs<2 * h, n / 2>(x, t);
    gs<2 * h + 1, n / 2>(x + n / 2, t);
    UR for (int i = 0; i < n / 2; i++) {
      if (i < r) x[i] = red3(x[i]), x[i + n / 2] = red3(x[i + n / 2]);
      V y = x[i + n / 2] - x[i];
      x[i] = x[i] + x[i + n / 2];
      x[i + n / 2] = mulc<h>(y, t);
    }
  }
}
NI void fwd(VM *w) {
  {
    TW t = ldt(ZT[0]);
    for (int c = 0; c < 16; c++) {
      V x[8];
      UR for (int k = 0; k < 8; k++) x[k] = w[c + 16 * k];
      ct<1, 8>(x, t);
      UR for (int k = 0; k < 8; k++) w[c + 16 * k] = x[k];
    }
  }
  for (int b = 0; b < 8; b++) {
    TW t = ldt(ZT[1 + b]);
    V x[16];
    UR for (int k = 0; k < 16; k++) x[k] = w[16 * b + k];
    ct<1, 16>(x, t);
    UR for (int k = 0; k < 16; k++) w[16 * b + k] = x[k];
  }
}
enum { RM = 62 }; // first pass of the inverse; bit k of RM: output k is reduced
template <int n> AI void inb(V *x, int b) {
  TW t = ldt(ZT[10 + b]);
  gs<1, n, n / 16>(x, t);
  UR for (int k = 0; k < n; k++) if (RM >> k & 1) x[k] = red2(x[k]);
}
template <int n> NI void inv1(VM *w) {
  for (int b = 0; b < 8; b++) {
    V x[n];
    UR for (int k = 0; k < n; k++) x[k] = w[n * b + k];
    inb<n>(x, b);
    UR for (int k = 0; k < n; k++) w[n * b + k] = x[k];
  }
}
template <int n> AI void inv2(const VM *w, int c, V *x, const TW &t) {
  UR for (int k = 0; k < 8; k++) x[k] = w[c + n * k];
  gs<1, 8>(x, t);
  x[0] = red2(x[0]);
}
} // namespace fs
