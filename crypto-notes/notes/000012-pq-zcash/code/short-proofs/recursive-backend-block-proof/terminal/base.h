// BLAKE3, BLAKE2b (oracle G), Keccak (inner hash h), bit IO, transcript with grinding
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <vector>
#include <string>
#include <map>
#include <array>
#include <algorithm>
#include <functional>
#include <chrono>
#include <immintrin.h>
#include <omp.h>
#include <mutex>
using namespace std;
typedef unsigned __int128 u128;
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m512i Z;
#define LD(p) _mm512_loadu_si512((const void *)(p))
#define STO(p, x) _mm512_storeu_si512((void *)(p), x)
#define X3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
static inline double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }
struct Reject {
  const char *why;
};
#include <sys/mman.h>
template <class T> T *amalloc(size_t n) {
  size_t b = n * sizeof(T) + 4096, a = b > (1 << 20) ? 1 << 21 : 4096;
  b = (b + a - 1) / a * a;
  void *p = aligned_alloc(a, b);
  if (!p) {
    puts("oom");
    exit(2);
  }
  if (a > 4096) madvise(p, b, MADV_HUGEPAGE);
  return (T *)p;
}
template <class T> struct NA {
  typedef T value_type;
  NA() {}
  template <class U> NA(const NA<U> &) {}
  T *allocate(size_t n) { return amalloc<T>(n); }
  void deallocate(T *p, size_t) { free(p); }
  template <class U> void construct(U *) {}
  template <class U, class... A> void construct(U *p, A &&...a) { new (p) U(a...); }
  bool operator==(const NA &) const { return 1; }
  bool operator!=(const NA &) const { return 0; }
};
template <class T> using UV = vector<T, NA<T>>;
static inline void pzr(void *p, size_t n) {
  _Pragma("omp parallel for if(n>200000)")
  for (size_t i = 0; i < n; i += 65536) memset((u8 *)p + i, 0, min<size_t>(65536, n - i));
}
typedef array<u8, 32> Dig;
static u64 cntG = 0,
           cntKec =
               0; // work counters (compressions, permutations), approximate under threads: updated in serial code only
// ---------------- BLAKE3
static u32 K0[16];
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                          0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static constexpr u8 SCH[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
static constexpr u8 GI[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                                {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
static inline u32 rotr(u32 x, int r) { return x >> r | x << (-r & 31); }
static inline void b3c(const u32 *cv, const u32 *m, u64 ctr, u32 len, u32 fl, u32 *o) {
  u32 v[16];
  memcpy(v, cv, 32);
  memcpy(v + 8, IV, 16);
  v[12] = ctr;
  v[13] = ctr >> 32;
  v[14] = len;
  v[15] = fl;
  for (int r = 0; r < 7; r++)
    for (int g = 0; g < 8; g++) {
      u32 &a = v[GI[g][0]], &b = v[GI[g][1]], &c = v[GI[g][2]], &d = v[GI[g][3]];
      a += b + m[SCH[r][2 * g]];
      d = rotr(d ^ a, 16);
      c += d;
      b = rotr(b ^ c, 12);
      a += b + m[SCH[r][2 * g + 1]];
      d = rotr(d ^ a, 8);
      c += d;
      b = rotr(b ^ c, 7);
    }
  u32 k[8];
  memcpy(k, cv, 32);
  for (int i = 0; i < 8; i++) {
    o[i] = v[i] ^ v[i + 8];
    o[i + 8] = v[i + 8] ^ k[i];
  }
}
// 16 lanes; v in: full state, out: permuted state
static inline __attribute__((always_inline)) void b3x16(Z *v, const Z *m) {
#define AD _mm512_add_epi32
#define RR _mm512_ror_epi32
  _Pragma("GCC unroll 7")
  for (int r = 0; r < 7; r++) {
    _Pragma("GCC unroll 8")
    for (int g = 0; g < 8; g++) {
      Z &a = v[GI[g][0]], &b = v[GI[g][1]], &c = v[GI[g][2]], &d = v[GI[g][3]];
      a = AD(AD(a, m[SCH[r][2 * g]]), b);
      d = RR(d ^ a, 16);
      c = AD(c, d);
      b = RR(b ^ c, 12);
      a = AD(AD(a, m[SCH[r][2 * g + 1]]), b);
      d = RR(d ^ a, 8);
      c = AD(c, d);
      b = RR(b ^ c, 7);
    }
  }
}
#define B1 _mm512_set1_epi32
static inline __attribute__((always_inline)) void b3init(Z *v, Z c0, Z c1, u32 len, u32 fl) {
  for (int i = 0; i < 4; i++) v[8 + i] = B1(IV[i]);
  v[12] = c0;
  v[13] = c1;
  v[14] = B1(len);
  v[15] = B1(fl);
}
static u64 GL; // part of G: 0 last layer, 1 + l hidden layer l (bits 6-7 of the byte g)
// G = BLAKE2b-512, unkeyed, personal string PS, exactly 128 B: tag 8 (kind|tree<<4, height, j, g, index u32) | cv 32 |
// data 88. In kinds 2, 11 the height byte and the tree nibble hold bits 8-19 of j.
static const char PS[17] = "pq/terminal/G";
static const u64 IV2[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                           0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
static constexpr u8 SG2[10][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3},
    {11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4}, {7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8},
    {9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13}, {2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9},
    {12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11}, {13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10},
    {6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5}, {10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0}};
static struct H2I {
  u64 v[16];
  H2I() {
    memcpy(v, IV2, 64);
    memcpy(v + 8, IV2, 64);
    v[0] ^= 0x01010040;
    v[6] ^= *(u64 *)PS;
    v[7] ^= *(u64 *)(PS + 8);
    v[12] ^= 128;
    v[14] = ~v[14];
  }
} h2_;
typedef u64 V8 __attribute__((vector_size(64)));
static inline u64 r64(u64 x, int r) { return x >> r | x << (64 - r); }
static inline V8 r64(V8 x, int r) { return (V8)_mm512_ror_epi64((Z)x, r); }
template <class T> static inline __attribute__((always_inline)) void g2(const T *m, T *o, int a, int n) {
  T v[16];
  for (int i = 0; i < 16; i++) v[i] = T{} + h2_.v[i];
  _Pragma("GCC unroll 12")
  for (int r = 0; r < 12; r++) {
    _Pragma("GCC unroll 8")
    for (int g = 0; g < 8; g++) {
      T &a = v[GI[g][0]], &b = v[GI[g][1]], &c = v[GI[g][2]], &d = v[GI[g][3]];
      a += m[SG2[r % 10][2 * g]];
      a += b;
      d = r64(d ^ a, 32);
      c += d;
      b = r64(b ^ c, 24);
      a += m[SG2[r % 10][2 * g + 1]];
      a += b;
      d = r64(d ^ a, 16);
      c += d;
      b = r64(b ^ c, 63);
    }
  }
  for (int i = 0; i < n; i++) o[i] = v[a + i] ^ v[a + i + 8] ^ h2_.v[a + i];
}
#include "blake2b_wide.h"
#ifdef AVX2_BUILD
// the kernels of G: words by lane (mask l), shared words (mask c), n outputs from word a on
template <int l, int c, int a, int n>
static __attribute__((noipa)) void gw_(const void *x, const void *y, const void *k, void *o, void *p) {
  for (int h = 0; h < 2; h++) {
    V8 w[16], t[8];
    for (int i = 0; i < 16; i++)
      w[i] = l >> i & 1 ? (V8)LD((const V8 *)(h ? y : x) + i) : V8{} + (c >> i & 1 ? ((const u64 *)k)[16 + i] : 0);
    g2(w, t, a, n);
    memcpy(h ? p : o, t, 64 * n);
  }
}
#define gx_l gw_<65535, 0, 0, 4>
#define gx_n gw_<8161, 0, 0, 4>
#define gx_s gw_<512, 3103, 4, 1>
#define gx_t gw_<512, 65023, 4, 1>
#define gx_g gw_<1, 8160, 3, 1>
#define gx_x gw_<1, 3614, 0, 8>
#endif
static __attribute__((noinline)) void g2d(const V8 *m, V8 *o) { g2(m, o, 0, 4); }
static inline u64 TG2(u64 k, u64 h, u64 j, u64 g, u64 i) { return k | h << 8 | j << 16 | g << 24 | GL << 30 | i << 32; }
static __attribute__((noinline)) void g1(u64 tag, const void *cv, const void *p, int n, void *o) {
  u64 m[16] = {tag}, t[8];
  if (cv) memcpy(m + 1, cv, 32);
  memcpy(m + 5, p, n);
  g2(m, t, 0, 8);
  memcpy(o, t, 64);
}
const char *RHO = "BLAKE2b";
const int BL = 88;
static inline int lblk(int len) { return (len + 87) / 88; }
static inline void mkkey(const u32 *pk, u32 b, u32 *o) {
  memcpy(o, pk, 32);
  o[8] = b;
}
static inline void hleaf(const u32 *key, const u8 *p, int len, u64 x, u32 *out) {
  u32 o[16];
  memcpy(o, key, 32);
  for (int i = 0, n = lblk(len); i < n; i++) g1(TG2(4, n - 1 - i, !i, 0, x), o, p + 88 * i, 88, o);
  memcpy(out, o, 32);
}
static inline void tr8(Z *r);
static const V8 I8 = {0, 1, 2, 3, 4, 5, 6, 7};
static inline void node1(const u32 *k, const void *m, u32 ix, void *out) {
  u32 o[16];
  g1(TG2(5, k[8], 0, 0, ix), 0, m, 64, o);
  memcpy(out, o, 32);
}
// digest tree: height 0 holds 96 B, arity 2 above, zero filled
static int gtree(int kind, const u8 *p, size_t n, u32 *out) {
  size_t m = max<size_t>(1, (n + 95) / 96);
  vector<u32> t(8 * m + 24, 0);
  auto x8 = [&](const u8 *s, int sd, int a, int h, size_t i) {
    V8 w[16] = {}, o[4];
    for (int j = 0; j < sd / 8; j++) w[a + j] = (V8)_mm512_i64gather_epi64((Z)(I8 * sd), s + 8 * j, 1);
    w[0] = (I8 << 32) + TG2(kind, h, 0, 0, i);
    g2d(w, o);
    for (int j = 0; j < 4; j++) _mm512_i64scatter_epi64(&t[8 * i + 2 * j], (Z)(I8 * 32), (Z)o[j], 1);
  };
  size_t i = 0;
  for (; 96 * i + 768 <= n; i += 8) x8(p + 96 * i, 96, 1, 0, i);
  for (; i < m; i++) {
    u8 b[96] = {};
    memcpy(b, p + 96 * i, min<size_t>(96, n - 96 * i));
    g1(TG2(kind, 0, 0, 0, i), b, b + 32, 64, &t[8 * i]);
  }
  int h = 0;
  for (u32 o[16]; m > 1; m = (m + 1) / 2) {
    h++;
    memset(&t[8 * m], 0, 32);
    for (i = 0; 2 * i + 16 <= m; i += 8) x8((u8 *)&t[16 * i], 64, 5, h, i);
    for (; 2 * i < m; i++) g1(TG2(kind, h, 0, 0, i), 0, &t[16 * i], 64, o), memcpy(&t[8 * i], o, 32);
  }
  memcpy(out, &t[0], 32);
  return h;
}
struct Xof {
  u32 key[8], m[24], len = 2, ix = 0, gb = 0;
  u64 g = 0;
  alignas(64) u8 buf[1024];
  int pos = 1024; // one point (kind len, cv key, block m, index ix, ground bits gb); outputs j = 0 (state | test, first
                  // coin), 1, 2, ..
  void blk0(u32 *o) {
    u32 t[16];
    g1(TG2(len, 0, 0, gb, ix), key, m, 88, t);
    memcpy(o, t + 8, 32);
    memcpy(o + 8, t, 32);
    memcpy(buf + 1008, o + 4, 16);
    pos = 1008;
    cntG++;
  }
  bool zr() const {
    return !_mm512_test_epi64_mask(_mm512_maskz_loadu_epi64(143, m) | _mm512_maskz_loadu_epi64(7, m + 16), B1(-1));
  }
  array<u64, 16> wd() const {
    array<u64, 16> w = {TG2(len, 0, 0, gb, ix)};
    memcpy(&w[1], key, 32);
    memcpy(&w[5], m, 88);
    return w;
  }
  void ld(V8 *w) const {
    for (int i = 0; i < 4; i++) w[1 + i] = V8{} + ((u64 *)key)[i];
    for (int i = 0; i < 11; i++) w[5 + i] = V8{} + ((u64 *)m)[i];
    w[0] = V8{} + TG2(len, 0, 0, gb, ix);
  }
  __attribute__((noinline)) void group(u64 gi, void *out, int n = 2) const {
    V8 w[16], o[8];
    if (gi > 65534) exit(2);
    if (n > 1 && zr()) {
      for (int h = 0; h < 2; h++) {
        V8 j = I8 + (16 * gi + 8 * h + 1);
        w[h] = (j & 255) << 16 | (j & 0xff00) | j >> 16 << 4 | TG2(len, 0, 0, gb, ix);
      }
      GX<6> x(&wd()[0]);
      return gx_x(w, w + 1, &x, out, (Z *)out + 8);
    }
    ld(w);
    for (int h = 0; h < n; h++) {
      V8 j = I8 + (16 * gi + 8 * h + 1);
      w[0] = (j & 255) << 16 | (j & 0xff00) | j >> 16 << 4 | TG2(len, 0, 0, gb, ix);
      g2(w, o, 0, 8);
      memcpy((u8 *)out + 512 * h, o, 512);
    }
  }
  // first nonce in [lo,hi) (multiples of 16) passing, or ~0
  u64 scan(u64 lo, u64 hi, u64 thr, u64 off = 0) const {
    auto go = [&](auto x, GXF *f) {
      V8 w[13]; // the kernels read word 9 of each set
      for (u64 n = lo; n < hi; n += 16) {
        w[9] = I8 + n;
        w[10] = w[9] + 8;
        f(w, w + 1, &x, w + 11, w + 12);
        if (unsigned k = _mm512_cmplt_epu64_mask((Z)(w[11] - off), _mm512_set1_epi64(thr)) |
                         (n + 8 < hi) * _mm512_cmplt_epu64_mask((Z)(w[12] - off), _mm512_set1_epi64(thr)) << 8)
          return n + __builtin_ctz(k);
      }
      return ~(u64)0;
    };
    return zr() ? go(GX<2>(&wd()[0]), gx_s) : go(GX<3>(&wd()[0]), gx_t);
  }
  void step(u32 *st) {
    u32 o[16];
    blk0(o);
    memcpy(st, o + 8, 32);
  }
  vector<u128> pw;
  template <class T> T get() {
    if (pw.size()) {
      if (pw.size() < 2 || sizeof(T) < 16) throw Reject{"view"};
      T x;
      memcpy(&x, &pw.back(), sizeof(T));
      pw.pop_back();
      return x;
    }
    if (pos + sizeof(T) > 1024) {
      group(g++, buf);
      pos = 0;
      cntG += 16;
    }
    T x;
    memcpy(&x, buf + pos, sizeof(T));
    pos += sizeof(T);
    return x;
  }
  u64 below(u64 n) {
    u64 mk = ~0ULL >> __builtin_clzll(n | 1);
    for (;;) {
      u64 x = get<u64>() & mk;
      if (x < n) return x;
    }
  }
  u64 skip(u64 n) {
    u64 r = g;
    g += n;
    pos = 1024;
    cntG += 16 * n;
    return r;
  } // reserve n groups for random access
  u64 pscan(u64 lo0, u64 hi, u64 thr, u64 off = 0) const {
    int nt = omp_get_max_threads();
    u64 E = ~0ULL / thr;
    if (E < (1 << 11) || nt == 1) return scan(lo0, hi, thr, off);
    u64 ch = min<u64>(1 << 16, max<u64>(128, E / (16 * nt))) & ~15ULL, next = lo0, best = ~0ULL;
    _Pragma("omp parallel")
    for (;;) {
      u64 lo = __atomic_fetch_add(&next, ch, __ATOMIC_RELAXED);
      if (lo >= hi || lo > __atomic_load_n(&best, __ATOMIC_RELAXED)) break;
      u64 r = scan(lo, lo + ch, thr, off);
      if (~r) {
        _Pragma("omp critical")
        best = min(best, r);
      }
    }
    return best;
  }
};
// ---------------- bits
struct Bits {
  vector<u8> b;
  size_t n = 0, rd = 0;
  void put(u128 v, int k) {
    for (int i = 0; i < k;) {
      if (!(n & 7)) b.push_back(0);
      int m = min(k - i, 8 - (int)(n & 7));
      if (i < 128) b[n >> 3] |= ((u8)(v >> i) & ((1 << m) - 1)) << (n & 7);
      i += m;
      n += m;
    }
  }
  u128 get(int k) {
    if (rd + k > n) throw Reject{"short proof"};
    u128 v = 0;
    for (int i = 0; i < k;) {
      int m = min(k - i, 8 - (int)(rd & 7));
      v |= (u128)(b[rd >> 3] >> (rd & 7) & ((1 << m) - 1)) << i;
      i += m;
      rd += m;
    }
    return v;
  }
  void putb(const u8 *p, size_t k) {
    for (size_t i = 0; i < k; i += 8) put(p[i / 8], min<size_t>(8, k - i));
  }
  void getb(u8 *p, size_t k) {
    for (size_t i = 0; i < k; i += 8) p[i / 8] = get(min<size_t>(8, k - i));
  }
  void golomb(u64 x, u64 m) {
    u64 q = x / m, r = x % m;
    while (q--) put(1, 1);
    put(0, 1);
    if (m > 1) {
      int k = 64 - __builtin_clzll(m - 1);
      u64 c = (1ULL << k) - m;
      if (r < c)
        put(r, k - 1);
      else {
        r += c;
        put(r >> 1, k - 1);
        put(r & 1, 1);
      }
    }
  }
  u64 golomb(u64 m) {
    u64 q = 0;
    while (get(1))
      if (++q > 400) throw Reject{"golomb"};
    u64 r = 0;
    if (m > 1) {
      int k = 64 - __builtin_clzll(m - 1);
      u64 c = (1ULL << k) - m;
      r = get(k - 1);
      if (r >= c) r = (r << 1 | (u64)get(1)) - c;
    }
    return q * m + r;
  }
};
struct Seg {
  string lab;
  Bits d;
  size_t off = 0, len = 0;
};
struct Round {
  string kind;
  double lgerr;
  u64 thr;
}; // lgerr: log2 of the round error before grinding (small rounds), thr=0: no grinding
// Test switches. Outside the toy binary (-DTOY) they are the constant 0, and the code under them is dead.
// FIXC: fix the challenges and return the opened view, for the rank tests of the masks.
// MOFF: switch off one part of the mask, as a control for those tests.
// JDEL: drop the query claims or the probe claims of the first level.
#ifdef TOY
static int FIXC, MOFF, JDEL;
#else
const int FIXC = 0, MOFF = 0, JDEL = 0;
#endif
static int JW0;
// TDEL deletes one numbered check, to show that a cheating test passes without it. It is the constant 0 unless built
// with -DHOOKS.
#ifdef HOOKS
static int TDEL;
#else
const int TDEL = 0;
#endif
// Cheating provers, set by the tests; TGX and KER are off at -1, FRX at 0. TGX hashes a message under a wrong tag.
// KER flips a bit before Keccak round KER in two dummy calls of one group.
// FRX flips the frame byte, or a bit of the capacity, in the inner blocks of the message with that tag.
static int TGX = -1, KER = -1;
static u64 FRX = 0;
struct Chan {
  function<void(int)> begin;
  long skip = -1;
  int hit = 0;
  bool P;
  u64 civ[5][25], liv[5][25];
  u32 st[16] = {};
  u32 rnd = 0, alen = 0;
  int V = 14, lam = 0;
  vector<Seg> seg;
  Bits in;
  vector<Round> log;
  double tgrind = 0;
  u64 cgrind = 0;
  void absorb(const void *p, size_t n) {
    for (size_t i = 0; i < n; i += BL) one(1, (const u8 *)p + i, min<size_t>(BL, n - i));
    alen += n;
  }
  u32 nc = 0;
  void one(int k, const void *p, int n) {
    if (FIXC) n = 0;
    Xof x;
    memcpy(x.key, st, 32);
    memset(x.m, 0, 96);
    memcpy(x.m, p, n);
    x.len = k;
    x.ix = nc++;
    x.step(st);
  }
  void name(const void *dg, u32 kind, u32 h, u32 i) {
    u32 t[12] = {};
    memcpy(t, dg, 32);
    t[8] = kind;
    t[9] = h;
    t[10] = i;
    one(9, t, 48);
  }
  void start(const u32 *fd, const u8 *x, size_t n, u32 fm, const u8 *ep) {
    u32 t[18] = {};
    gtree(6, x, n, t);
    t[8] = n / 32;
    t[9] = fm;
    memcpy(t + 10, ep, 32);
    memcpy(st, fd, 32);
    one(0, t, 72);
    nc = 0;
    memcpy(K0, st, 32);
  } // sid
  int slot(const string &l) {
    seg.push_back({l});
    seg.back().off = in.rd;
    return seg.size() - 1;
  }
  Bits &io(int s) { return P ? seg[s].d : in; }
  void raw(int s, u8 *p, size_t bits) {
    if (P)
      seg[s].d.putb(p, bits);
    else
      in.getb(p, bits);
  }
  void dig(const string &l, u8 *p, u64 tg, int z = 0) {
    raw(slot(l), p, 256 - z);
    name(p, tg >> 32, tg, 1);
  } // a digest of the Keccak slice, named by the tag of its call
  void send(const string &l, u8 *p, size_t bits) {
    raw(slot(l), p, bits);
    absorb(p, (bits + 7) / 8);
  }
  Xof chal(const string &l, const string &kind, double lgerr, u64 thr, function<bool(Xof)> ok = 0, int gx = 1) {
    Xof x;
    memcpy(x.key, st, 32);
    memset(x.m, 0, 96);
    x.ix = x.m[12] = nc++;
    x.gb = thr ? __builtin_clzll(thr) : 0;
    x.m[10] = rnd++;
    x.m[11] = alen;
    alen = 0;
    log.push_back({kind, lgerr, thr});
    if (!(lgerr + (thr ? log2(thr) - 64 : 0) < -lam)) throw Reject{"a round is below lam"};
    u64 nonce = 0;
    if (thr) {
      double t0 = now();
      u128 E = ((u128)1 << 64) / thr;
      bool sendn = E > ((u128)1 << (V - 1));
      u64 gm = max<u64>(1, (u64)(((E * gx * 693 / 1000) + (1 << (V - 1))) >> V));
      if ((long)rnd - 1 == skip) {
        for (;; nonce++) {
          x.m[8] = nonce;
          u32 o[16];
          x.blk0(o);
          if ((o[0] | (u64)o[1] << 32) >= thr) break;
        }
        if (P && ok) ok(x);
        if (sendn) {
          if (P)
            seg[slot(l)].d.golomb(0, gm);
          else
            slot(l), in.golomb(gm);
        }
        hit = 1;
      } else if (P)
        for (u64 st0 = 0;;) {
          nonce = x.pscan(st0, 1ULL << 62, thr);
          x.m[8] = nonce;
          x.m[9] = nonce >> 32;
          u32 o[16];
          x.blk0(o);
          if (ok && !ok(x) && sendn) {
            st0 = ((nonce >> V) + 1) << V;
            continue;
          }
          cgrind += nonce;
          if (sendn) seg[slot(l)].d.golomb(nonce >> V, gm);
          break;
        }
      else {
        u64 lo = 0, hi = (64 * (u64)E + 64) & ~15ULL;
        if (sendn) {
          slot(l);
          lo = in.golomb(gm) << V;
          hi = lo + (1 << V);
        }
        nonce = x.scan(lo, hi, thr);
        if (!~nonce) throw Reject{"no nonce"};
        cgrind += nonce - lo;
      }
      tgrind += now() - t0;
    } else if (ok)
      exit(2);
    x.m[8] = nonce;
    x.m[9] = nonce >> 32;
    u32 o[16];
    x.blk0(o);
    if (!P && thr && (o[0] | (u64)o[1] << 32) >= thr) throw Reject{"no nonce"}; // the scan's result, by the plain hash
    memcpy(st, o + 8, 32);
    return x;
  }
  vector<u8> finish() {
    if (P) {
      Bits o;
      for (auto &s : seg) {
        s.off = o.n;
        s.len = s.d.n;
        o.putb(s.d.b.data(), s.d.n);
      }
      return o.b;
    }
    if (in.n - in.rd >= 8 || in.get(in.n - in.rd)) throw Reject{"trailing bits"};
    return {};
  }
};
// ---------------- Keccak-p[1600]
static u64 RC[24];
static int ROT[25], PI[25]; // lane l -> lane PI[l], rotated left by ROT[l]
static struct KI {
  KI() {
    int x = 1, y = 0;
    ROT[0] = 0;
    for (int t = 0; t < 24; t++) {
      ROT[y * 5 + x] = ((t + 1) * (t + 2) / 2) % 64;
      int n = (2 * x + 3 * y) % 5;
      x = y;
      y = n;
    }
    for (x = 0; x < 5; x++)
      for (y = 0; y < 5; y++) PI[y * 5 + x] = ((2 * x + 3 * y) % 5) * 5 + y;
    u8 R = 1;
    for (int r = 0; r < 24; r++) {
      RC[r] = 0;
      for (int j = 0; j < 7; j++) {
        if (R & 1) RC[r] |= 1ULL << ((1 << j) - 1);
        R
          = (R & 0x80) ? (R << 1) ^ 0x71 : R << 1;
      }
    }
  }
} ki_;
static inline u64 rol(u64 x, int r) {
  r &= 63;
  return r ? x << r | x >> (64 - r) : x;
}
static void kgp(u64 *p, int e) {
  u64 q[5];
  for (int x = 0; x < 5; x++) q[x] = p[x] ^ p[(x + 5 - e % 5) % 5] ^ rol(p[(x + e) % 5], e);
  memcpy(p, q, 40);
}
static void ktheta(u64 *a, bool iv) {
  u64 p[5], q[5];
  for (int i = 0; i < 5; i++) q[i] = p[i] = a[i] ^ a[i + 5] ^ a[i + 10] ^ a[i + 15] ^ a[i + 20];
  if (!iv)
    kgp(q, 1);
  else {
    for (int e = 1; e < 64; e *= 2) kgp(q, e);
    kgp(q, 128);
  }
  for (int i = 0; i < 25; i++) a[i] ^= p[i % 5] ^ q[i % 5];
}
static void kpf(u64 *a) {
  u64 t[25];
  for (int i = 0; i < 25; i++) t[PI[i]] = rol(a[i], ROT[i]);
  memcpy(a, t, 200);
}
static void kpb(u64 *a) {
  u64 t[25];
  for (int i = 0; i < 25; i++) t[i] = rol(a[PI[i]], 64 - ROT[i]);
  memcpy(a, t, 200);
}
static void kchi(const u64 *b, const u64 *t, u64 *o) {
  for (int y = 0; y < 25; y += 5)
    for (int i = 0; i < 5; i++) o[y + i] = b[y + i] ^ (~b[y + (i + 1) % 5] & t[y + (i + 2) % 5]);
}
static void kround(u64 *a, int r) {
  u64 t[25];
  ktheta(a, 0);
  kpf(a);
  memcpy(t, a, 200);
  kchi(t, t, a);
  a[0] ^= RC[r];
}
const int ML = 16;
const u64 TOPB = 0x9FULL << 56;
const int TL = ML + 4, AR = TL / 4; // call: lanes 0..3 chain value (or data), ML data lanes, tag lane TL
#ifdef SPG
const int SPD = 1; // multi-block SHAKE128 of [sid] | data | zeros | 7 tag bytes, 168 nb - 1 bytes, the byte tag >> 36 &
                   // 15 after each 167
#else
const int SPD = 0;
#endif
static int SP_, RB, OW;
static int spm(int s) {
  swap(s, SP_);
  RB = SP_ ? 1336 : 64 * ML;
  OW = SP_ ? 1600 : 512;
  return s;
}
struct Spm {
  int o;
  Spm(int s) : o(spm(s)) {}
  ~Spm() { spm(o); }
};
static int spm_ = spm(SPD); // mode of the calls in hand
static inline int nblk(size_t len, bool st) {
  return SP_  ? (len + 173 + 32 * st) / 167
         : st ? max<int>(1, (len + 8 * ML - 1) / (8 * ML))
              : max<int>(1, ((int)len - 32 + 8 * ML - 1) / (8 * ML));
}
static u64 FID;
static inline u64 ktag(int ly, int kind, int j, u64 i) {
  if (j > 1023 || i >> 32 || ly > 3 || FID > 15) exit(2);
  return TOPB | FID << 52 | (u64)ly << 50 | (u64)j << 40 | (u64)(64 + 16 * ly + kind) << 32 | i;
} // kinds 1 step (seed mode), 2 column, 3 node, 4 message, 5 cap, 6 dummy
static void kcall(const u64 *x, u64 *y, int R) {
  memcpy(y, x, 200);
  for (int r = 24 - R; r < 24; r++) kround(y, r);
}
static void kin(u64 *x, const u8 *m, size_t len, int b, const u64 *st, int has, u64 tg) {
  memset(x, 0, 200);
  if (SP_) {
    if (b || has) memcpy(x, st, b || has > 1 ? 200 : 32);
    has &= 1;
    for (long i = 0, p = 167 * b - 32 * has; i < 167; i++, p++)
      if (p >= 0 && p < len) ((u8 *)x)[i] ^= m[p];
    if (b == nblk(len, has) - 1)
      x[TL] ^= tg + ((u64)b << 40);
    else
      x[TL] ^= tg >> 36 << 60 >> 4, x[TL + FRX % 2] ^= u64(tg >> 24 == FRX / 2) << 57;
    return;
  }
  size_t o = has ? 8 * ML * b : b ? 8 * ML * b + 32 : 0;
  int f = has || b ? 32 : 0;
  if (f) memcpy(x, st, 32);
  if (o < len) memcpy((u8 *)x + f, m + o, min<size_t>(8 * TL - f, len - o));
  x[TL] = tg + ((u64)b << 40);
}
static Dig khash(const u8 *m, size_t len, int R, u64 tg, const u64 *iv = 0) {
  u64 x[25], y[25];
  if (iv) memcpy(y, iv, 32);
  for (int b = 0; b < nblk(len, iv); b++) kin(x, m, len, b, y, !!iv, tg), kcall(x, y, R);
  Dig d;
  memcpy(d.data(), y, 32);
  return d;
}
// kabs: xor nl (<=24) lanes of 8 messages (stride sd) into a
static inline __attribute__((always_inline)) void tr8(Z *r) {
  Z t[8];
  for (int i = 0; i < 4; i++)
    t[2 * i] = _mm512_unpacklo_epi64(r[2 * i], r[2 * i + 1]),
          t[2 * i + 1] = _mm512_unpackhi_epi64(r[2 * i], r[2 * i + 1]);
  for (int j = 0; j < 2; j++) {
    Z p0 = _mm512_shuffle_i32x4(t[j], t[2 + j], 0x88), q = _mm512_shuffle_i32x4(t[j], t[2 + j], 0xdd),
      s = _mm512_shuffle_i32x4(t[4 + j], t[6 + j], 0x88), u = _mm512_shuffle_i32x4(t[4 + j], t[6 + j], 0xdd);
    r[j] = _mm512_shuffle_i32x4(p0, s, 0x88);
    r[2 + j] = _mm512_shuffle_i32x4(q, u, 0x88);
    r[4 + j] = _mm512_shuffle_i32x4(p0, s, 0xdd);
    r[6 + j] = _mm512_shuffle_i32x4(q, u, 0xdd);
  }
}
static inline void kabs(Z *a, const u8 *p, size_t sd, int nl) {
  for (int g = 0; g < 3; g++) {
    Z r[8];
    for (int i = 0; i < 8; i++) r[i] = LD(p + i * sd + 64 * g);
    tr8(r);
    for (int i = 0; i < 8; i++)
      if (8 * g + i < nl) a[8 * g + i] ^= r[i];
  }
}
#include "keccak_wide.h"
