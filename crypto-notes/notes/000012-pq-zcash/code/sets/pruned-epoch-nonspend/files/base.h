// base.h: one BLAKE3 compression, large buffers, sorting of 256-bit words
#pragma once
#include <vector>
#include <stdint.h>
#include <string.h>
#include <stdio.h>
#include <stdlib.h>
#include <algorithm>
#include <array>
#include <omp.h>
#include <sys/mman.h>
typedef uint64_t u64;
typedef uint32_t u32;
using std::vector;
static inline u32 ror(u32 a, int n) { return a >> n | a << (32 - n); }
static void b3c(const u64 *K, const u64 *M, u64 T, u64 LF, u64 *o) {
  static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
  static const char P[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
                    GX[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                                {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
  u32 v[16], m[16], t[16];
  memcpy(v, K, 32);
  memcpy(v + 8, IV, 16);
  memcpy(v + 12, &T, 8);
  v[14] = LF & 255;
  v[15] = LF >> 32 & 255;
  memcpy(m, M, 64);
  for (int r = 0; r < 7; r++) {
    for (int g = 0; g < 8; g++) {
      u32 &a = v[GX[g][0]], &b = v[GX[g][1]], &c = v[GX[g][2]], &d = v[GX[g][3]];
      a += b + m[2 * g];
      d = ror(d ^ a, 16);
      c += d;
      b = ror(b ^ c, 12);
      a += b + m[2 * g + 1];
      d = ror(d ^ a, 8);
      c += d;
      b = ror(b ^ c, 7);
    }
    for (int i = 0; i < 16; i++) t[i] = m[P[i]];
    memcpy(m, t, 64);
  }
  for (int i = 0; i < 8; i++) v[i] ^= v[i + 8], v[i + 8] ^= ((u32 *)K)[i];
  memcpy(o, v, 64);
}
#ifdef __AVX512F__
enum { NL = 16 };
#else
enum { NL = 8 };
#endif
static u64 *bigm(long n) {
  if (n < 1 << 16) return (u64 *)calloc(n + 256, 8);
  void *p = mmap(0, 8 * n + 8192, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) perror("mmap"), exit(2);
  madvise(p, 8 * n, MADV_HUGEPAGE);
  return (u64 *)p;
}
static void frm(u64 *p, long n) {
  if (n < 1 << 16) free(p);
  else munmap(p, 8 * n + 8192);
}
template <int W> struct Key {
  u64 a[W];
  bool operator<(const Key &b) const {
    for (int i = W; i--;)
      if (a[i] != b.a[i]) return a[i] < b.a[i];
    return 0;
  }
};
// a -> o sorted: two partition passes on the top bits, then a comparison sort (n log n for any input)
template <int W> static void srt(Key<W> *a, Key<W> *o, long n, int sk = 0) {
  int T = omp_get_max_threads(), B = 10, b2 = 0;
  while (n >> B + b2 > 6 && b2 < 16) b2++;
  vector<long> c((T << B) + 1), s((1 << B) + 1);
  _Pragma("omp parallel for") for (int t = 0; t < T; t++) for (long i = n * t / T; i < n * (t + 1) / T; i++)
      c[(t << B) + (a[i].a[W - 1] << sk >> 64 - B)]++;
  long x = 0;
  for (int b = 0; b < 1 << B; b++) {
    s[b] = x;
    for (int t = 0; t < T; t++) {
      long y = c[(t << B) + b];
      c[(t << B) + b] = x;
      x += y;
    }
  }
  s[1 << B] = n;
  _Pragma("omp parallel for") for (int t = 0; t < T; t++) for (long i = n * t / T; i < n * (t + 1) / T; i++)
      o[c[(t << B) + (a[i].a[W - 1] << sk >> 64 - B)]++] = a[i];
  _Pragma("omp parallel") {
    vector<Key<W>> q;
    vector<u32> h((1 << b2) + 2);
    _Pragma("omp for schedule(dynamic)") for (int b = 0; b < 1 << B; b++) {
      Key<W> *p = o + s[b];
      long m = s[b + 1] - s[b];
      q.assign(p, p + m);
      std::fill(h.begin(), h.end(), 0);
      auto d = [&](Key<W> &k) { return k.a[W - 1] << B + sk >> 1 >> 63 - b2; };
      for (auto &k : q) h[d(k) + 2]++;
      for (int i = 2; i < h.size(); i++) h[i] += h[i - 1];
      for (auto &k : q) p[h[d(k) + 1]++] = k;
      for (int i = 0; i < 1 << b2; i++) std::sort(p + h[i], p + h[i + 1]);
    }
  }
}
