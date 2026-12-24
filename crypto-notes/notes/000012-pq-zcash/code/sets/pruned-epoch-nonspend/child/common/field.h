// field.h: fields, oracle, transcript of the child. -DPORT = portable build
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
#include <functional>
using std::vector;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint8_t u8;
#define AI static inline __attribute__((always_inline))
// k = GF(2)[X]/(X^64+X^4+X^3+X+1), E = k[Y]/(Y^3+Y+1)
AI __m128i cl(u64 a, u64 b) { return _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0); }
AI u64 kr(__m128i p) {
  u64 l = p[0], h = p[1];
  h ^= h >> 63 ^ h >> 61 ^ h >> 60;
  return l ^ h ^ h << 1 ^ h << 3 ^ h << 4;
}
AI u64 km(u64 a, u64 b) { return kr(cl(a, b)); }
static u64 kinv(u64 a) {
  u64 r = 1;
  for (int i = 1; i < 64; i++) a = km(a, a), r = km(r, a);
  return r;
}
struct E {
  u64 a[3];
  E(u64 x = 0, u64 y = 0, u64 z = 0) : a{x, y, z} {}
  bool operator==(const E &o) const { return a[0] == o.a[0] && a[1] == o.a[1] && a[2] == o.a[2]; }
  bool z() const { return !(a[0] | a[1] | a[2]); }
};
AI E operator+(E x, E y) { return E(x.a[0] ^ y.a[0], x.a[1] ^ y.a[1], x.a[2] ^ y.a[2]); }
AI E &operator+=(E &x, E y) { return x = x + y; }
AI E operator*(E x, E y) {
  __m128i p0 = cl(x.a[0], y.a[0]), p1 = cl(x.a[1], y.a[1]), p2 = cl(x.a[2], y.a[2]), c1 = cl(x.a[0] ^ x.a[1], y.a[0] ^ y.a[1]) ^ p0 ^ p1,
          c2 = cl(x.a[0] ^ x.a[2], y.a[0] ^ y.a[2]) ^ p0 ^ p2 ^ p1, c3 = cl(x.a[1] ^ x.a[2], y.a[1] ^ y.a[2]) ^ p1 ^ p2;
  return E(kr(p0 ^ c3), kr(c1 ^ c3 ^ p2), kr(c2 ^ p2));
}
AI E ek(E x, u64 c) { return E(km(x.a[0], c), km(x.a[1], c), km(x.a[2], c)); }
static E fr64(E x) { return E(x.a[0], x.a[2], x.a[1] ^ x.a[2]); } // x^(2^64): Y -> Y^2
static E inv(E x) {
  E c = fr64(x);
  c = c * fr64(c);
  return ek(c, kinv((x * c).a[0]));
}
static void eql(const E *r, int n, E *o, E s = E(1)) {
  o[0] = s;
  for (int b = 0; b < n; b++)
    for (int i = 0; i < 1 << b; i++) o[i + (1 << b)] = o[i] * r[b], o[i] += o[i + (1 << b)];
} // low bit first
static u64 CB[64];
static u64 om(u64 x) {
  u64 r = 0;
  for (; x; x &= x - 1) r ^= CB[__builtin_ctzll(x)];
  return r;
} // Cantor basis, s_b(om(x)) = om(x>>b)
static void hc_init() {
  u64 c[64], v[64];
  for (int i = 0; i < 64; i++) c[i] = km(1ull << i, 1ull << i) ^ 1ull << i, v[i] = 1ull << i;
  int pv[64];
  memset(pv, -1, sizeof pv);
  for (int i = 1; i < 64; i++) {
    for (int b = 63; b >= 0; b--)
      if (c[i] >> b & 1) {
        if (pv[b] < 0) {
          pv[b] = i;
          break;
        }
        v[i] ^= v[pv[b]];
        c[i] ^= c[pv[b]];
      }
  }
  CB[0] = 1;
  for (int i = 1; i < 64; i++) {
    u64 t = CB[i - 1], s = 0;
    for (int b = 63; b >= 0; b--)
      if (t >> b & 1) {
        if (pv[b] < 0) abort();
        s ^= v[pv[b]];
        t ^= c[pv[b]];
      }
    CB[i] = s;
  }
}
static double now() {
  timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec * 1e-6;
}
// oracle G: one BLAKE3 compression, len 64, flags 27 (keyed_hash with seek), counter = tag; 8 words out
enum { K_STEP = 1, K_SQZ = 2, K_BASIS = 3, K_COL = 4, K_NODE = 5 }; // 1, 2 are transcript calls; 3 draws the fast prover's trial bases; 4, 5 are the kinds of the tower for column blocks and tree nodes
// ROWS4096: the 4,096-row format (140 bits a round); else the 16,384-row format (160 bits a round)
// SERVICE: the service proof (4,096 rows, 140 bits). LIBRARY: the caller sets the format's constant and checks the shape
#ifdef LIBRARY
static uint64_t FORMAT;
#define XT 0
#define STOP throw 0 // a failed search ends the attempt, and the caller tries again
#elif defined ROWS4096 || defined SERVICE
#define FORMAT 0x332
#define XT 140
#else
#define FORMAT 0x333
#define XT 160
#endif
#ifdef CAPPED // as in LIBRARY, with the format fixed; build without OpenMP
#define STOP throw 0
#endif
#ifndef STOP
#define STOP abort()
#endif
// EXTRACT: log the oracle calls and the read-outs of the verifier for the extractor. TAGS = 0: trees without place tags
#ifndef TAGS
#define TAGS 1
#endif
AI u64 TG(u64 kind, u64 a, u64 b = 0) {
  return TAGS ? (kind < 4 ? a : a << 36) | kind << 32 | b << 40 | (u64)FORMAT << 48 : kind | a << 4 | b << 20 | (u64)FORMAT << 32;
} // TAGS: index or step (32 bits) | kind | level | height or block | const
static const u32 IV4[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
#ifdef EXTRACT
struct LE_ {
  u64 T, in[12], o[4];
};
static vector<LE_> LG_;
static int lg_on;
static struct {
  u64 mk;
  E r0;
  vector<u64> top[4];
  vector<E> cr[4], f;
} EX_;
#endif
static void G(const u64 *cv, const u64 *m_, u64 T, u64 *out, u32 len = 64, u32 fl = 27) {
  u32 v[16], m[16], t[16], h[8];
  static const u8 pm[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
  memcpy(h, cv, 32);
  memcpy(v, h, 32);
  memcpy(v + 8, IV4, 16);
  memcpy(v + 12, &T, 8);
  v[14] = len;
  v[15] = fl;
  memcpy(m, m_, 64);
  auto ro = [](u32 x, int n) { return x >> n | x << 32 - n; };
  auto g = [&](int a, int b, int c, int d, u32 x, u32 y) {
    v[a] += v[b] + x;
    v[d] = ro(v[d] ^ v[a], 16);
    v[c] += v[d];
    v[b] = ro(v[b] ^ v[c], 12);
    v[a] += v[b] + y;
    v[d] = ro(v[d] ^ v[a], 8);
    v[c] += v[d];
    v[b] = ro(v[b] ^ v[c], 7);
  };
  for (int r = 0; r < 7; r++) {
    for (int i = 0; i < 4; i++) g(i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1]);
    for (int i = 0; i < 4; i++) g(i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i]);
    for (int i = 0; i < 16; i++) t[i] = m[pm[i]];
    memcpy(m, t, 64);
  }
  for (int i = 0; i < 8; i++) v[i] ^= v[i + 8], v[i + 8] ^= h[i];
#ifdef EXTRACT
  if (lg_on && fl == 27 && (T >> 32 & 15) > 3) {
    LE_ e;
    e.T = T;
    memcpy(e.in, h, 32);
    memcpy(e.in + 4, m_, 64);
    memcpy(e.o, v, 32);
    LG_.push_back(e);
  }
#endif
  memcpy(out, v, 64);
}
// prover transcript: a message is absorbed 8 words a call (zero filled, at least one call); st = out[0..3], coin = out[4..6], out[7] =
// ground word
struct Tr {
  u64 st[4] = {}, o[8], lc[4], lb[8];
  int n = 0;
  vector<u64> pf;
  E absorb(const u64 *w, int L) {
    for (int i = 0; i < L || !i; i += 8) {
      u64 b[8] = {};
      memcpy(b, w + i, 8 * std::min(8, L - i));
      memcpy(lc, st, 32);
      memcpy(lb, b, 64);
      G(st, b, TG(K_STEP, n++), o);
      memcpy(st, o, 32);
    }
    return E(o[4], o[5], o[6]);
  } // words V already has
  E send(const u64 *w, int L) {
    pf.insert(pf.end(), w, w + L);
    return absorb(w, L);
  }
  E send(const E *e, int n) { return send((const u64 *)e, 3 * n); }
  void raw(const u64 *w, int L) { pf.insert(pf.end(), w, w + L); } // openings
  void sqz(int j, u64 *out) { G(lc, lb, TG(K_SQZ, n - 1, j), out); }
}; // 8 more coin words on the input of the last step
// format and table: W[((s*16+l)*NS+sg)*u+i], s<J, l<16, sg<NS, i<u<=R=2^LR; rows i>=u are zero
struct Fmt {
  int J, LJ, NS, LR;
};
