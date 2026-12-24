// tree.h: files of closed epochs (sorted 4-ary tree, 32-byte nodes, records)
#pragma once
#include "base.h"
typedef u64 KV __attribute__((vector_size(4 * NL)));
typedef unsigned __int128 u128;
template <class W, int NR = 12> static inline __attribute__((always_inline)) void kp12(W *A) {
  static constexpr u64 RC[24] = {1,
                                 0x8082,
                                 0x800000000000808a,
                                 0x8000000080008000,
                                 0x808b,
                                 0x80000001,
                                 0x8000000080008081,
                                 0x8000000000008009,
                                 0x8a,
                                 0x88,
                                 0x80008009,
                                 0x8000000a,
                                 0x8000808b,
                                 0x800000000000008b,
                                 0x8000000000008089,
                                 0x8000000000008003,
                                 0x8000000000008002,
                                 0x8000000000000080,
                                 0x800a,
                                 0x800000008000000a,
                                 0x8000000080008081,
                                 0x8000000000008080,
                                 0x80000001,
                                 0x8000000080008008};
  static constexpr int RH[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  W B[25];
#define RL_(a, n) (n ? (a) << (n) | (a) >> (64 - (n) & 63) : (a))
#define U5 _Pragma("GCC unroll 5")
#define KR_(A, E, r)                                                                                                                       \
  {                                                                                                                                        \
    W C[5], D[5];                                                                                                                          \
    U5 for (int x = 0; x < 5; x++) C[x] = A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20];                                             \
    U5 for (int x = 0; x < 5; x++) D[x] = C[(x + 4) % 5] ^ RL_(C[(x + 1) % 5], 1);                                                         \
    U5 for (int y = 0; y < 5; y++) {                                                                                                       \
      W b[5];                                                                                                                              \
      U5 for (int x = 0; x < 5; x++) {                                                                                                     \
        int u = (x + 3 * y) % 5;                                                                                                           \
        W t = A[u + 5 * x] ^ D[u];                                                                                                         \
        b[x] = RL_(t, RH[u + 5 * x]);                                                                                                      \
      }                                                                                                                                    \
      U5 for (int x = 0; x < 5; x++) E[x + 5 * y] = b[x] ^ (~b[(x + 1) % 5] & b[(x + 2) % 5]);                                             \
    }                                                                                                                                      \
    E[0] ^= RC[r];                                                                                                                         \
  }
  for (int r = 24 - NR; r < 24; r += 2) { KR_(A, B, r) KR_(B, A, r + 1) }
}
enum { KW = NL / 2 };
typedef u64 Buf[2][4096 + 128];
static u64 position(int kind) { return (u64)kind << 48; }
static u64 posn(int h) { return position(h ? 5 : 4); } // leaf or node
template <class W> static inline __attribute__((always_inline)) void fin(W *A, W p) {
  A[20] = p;
  A[20] ^= 0xabull << 56;
  kp12(A);
}
template <int nw, int ow> static void hw(const u64 *k, u64 p, const u64 *m, long ms, u64 *o) {
  KV A[25] = {};
  for (int j = 0; j < 4; j++) A[j] += k[j];
  for (int i = 0; i < KW; i++)
    for (int j = 0; j < nw; j++) A[4 + j][i] = m[i * ms + j];
  fin(A, KV{} + p);
  for (int j = 0; j < ow; j++)
    for (int i = 0; i < KW; i++) o[i * ow + j] = A[j][i];
}
static void hs(const u64 *k, u64 p, const u64 *m, int nw, u64 *o, int ow) {
  u64 A[25] = {};
  memcpy(A, k, 32);
  memcpy(A + 4, m, 8 * nw);
  fin(A, p);
  memcpy(o, A, 8 * ow);
}
// the argument is ka; last block of BLAKE3(tag block | mk | 0 | LE256 w)
static void nullifier(const u64 *ka, u64 w, u64 *g) {
  u64 m[8] = {w}, o[8];
  b3c(ka, m, 0, 32 | 10ull << 32, o);
  memcpy(g, o, 32);
}
struct TC {
  enum { ND = 4, AB = 2, NW = ND << AB, KS = 5, RUN = 1 << AB * KS }; // words a node, log2 of the arity
  const u64 *k;
  int L, keep, st;
  const u64 *src;
  long cnt[32];
  u64 *lv[32]; // leaf a = 16 words at src + st a; heights < keep are recomputed
  void hash(int h, long n, const u64 *m, u64 *o) const {
    for (long i = 0; i < n; i += KW)
      if (h) hw<NW, ND>(k, posn(h), m + i * NW, NW, o + ND * i);
      else hw<16, ND>(k, posn(0), m + i * st, st, o + ND * i);
  }
  long sub(long a, long n, int e, const u64 *m, Buf &t, u64 p = 0, u64 (*nd)[16] = 0) const {
    for (int h = 0;; h++, a >>= AB, n = n + (1 << AB) - 1 >> AB) {
      hash(h, n, h ? t[~h & 1] : m, t[h & 1]);
      memset(t[h & 1] + ND * n, 0, 128);
      if (h == e) return n;
      if (nd) memcpy(nd[h], t[h & 1] + NW * ((p >> AB * (h + 1)) - (a >> AB)), 8 * NW);
    }
  } // n <= 1,024 leaves from a (aligned) up to height e, in t[e&1]
  void build(long n) {
    for (int h = 0; h <= L; h++) cnt[h] = h ? cnt[h - 1] + (1 << AB) - 1 >> AB : n;
    for (int h = keep; h <= L; h++) {
      lv[h] = bigm(ND * cnt[h] + 256);
      if (h == keep) {
        _Pragma("omp parallel for schedule(dynamic,16)") for (long i = 0; i < n; i += RUN) {
          Buf t;
          memcpy(lv[h] + ND * (i >> AB * h), t[h & 1], 8 * ND * sub(i, std::min<long>(RUN, n - i), h, src + st * i, t));
        }
      } else
        _Pragma("omp parallel for schedule(dynamic)") for (long i = 0; i < cnt[h]; i += 1024)
            hash(h, std::min(1024L, cnt[h] - i), lv[h - 1] + NW * i, lv[h] + ND * i);
      memset(lv[h] + ND * cnt[h], 0, 1024);
    }
  }
  void path(u64 a, u64 (*nd)[16]) const {
    if (keep) {
      static thread_local Buf t;
      long b = a >> AB * keep << AB * keep;
      sub(b, std::min(1L << AB * keep, cnt[0] - b), keep, src + st * b, t, a, nd);
    }
    for (int h = keep; h < L; h++) memcpy(nd[h], lv[h] + NW * (a >> AB * (h + 1)), 8 * NW);
  }
  void drop() {
    for (int h = keep; h <= L; h++) frm(lv[h], ND * cnt[h] + 256);
  }
  // server record: the aligned run of 2^(AB e) leaves round a (e <= KS, e >= keep), then the siblings above; unrec rebuilds the row of leaf
  // a and returns its cap node in o
  void rec(u64 a, int e, vector<u64> &o) const {
    long b = a >> AB * e << AB * e, n = std::min(1L << AB * e, cnt[0] - b);
    o.assign(src + st * b, src + st * (b + n - 1) + 16);
    for (int h = e; h < L; h++)
      for (int j = 1; j < 1 << AB; j++) o.insert(o.end(), lv[h] + ND * (a >> AB * h ^ j), lv[h] + ND * ((a >> AB * h ^ j) + 1));
  }
  void unrec(u64 a, int e, vector<u64> o, u64 *leaf, u64 (*nd)[16]) const {
    long s = o.size() - (L - e) * (NW - ND), b = a >> AB * e << AB * e;
    o.resize(o.size() + 16 * KW);
    static thread_local Buf t;
    memcpy(leaf, &o[st * (a - b)], 128);
    sub(b, (s - 16) / st + 1, e, &o[0], t, a, nd);
    u64 *c = t[e & 1];
    for (int h = e; h < L; h++) {
      int d = a >> AB * h & (1 << AB) - 1;
      for (int j = 0; j < 1 << AB; j++) memcpy(nd[h] + ND * (d ^ j), j ? &o[s + ND * (j - 1)] : c, 8 * ND);
      s += NW - ND;
      hs(k, posn(h + 1), nd[h], NW, c, ND);
    }
  }
};
struct Row {
  int i;
  u64 a, leaf[16], nd[20][16];
};
static int lt4(const u64 *a, const u64 *b) { return *(Key<4> *)a < *(Key<4> *)b; }
static int climb(const u64 *k, int L, const Row &r, u64 *o) {
  hs(k, posn(0), r.leaf, 16, o, 4);
  for (int h = 0; h < L; h++) {
    if (memcmp(o, r.nd[h] + 4 * (r.a >> 2 * h & 3), 32)) return 0;
    hs(k, posn(h + 1), r.nd[h], 16, o, 4);
  }
  return 1;
}
static int test(const u64 *g, const Row &r) { return (u32)r.i < 3 && lt4(r.leaf + 4 * r.i, g) && lt4(g, r.leaf + 4 * r.i + 4); }
static void recd(const u64 *prev, const u64 *R, u64 w, u64 lo, u64 *o) { hs(prev, w | lo << 24 | 7ull << 56, R, 16, o, 4); } // record, D = 0x2C
static int dep(long nl) {
  int D = 1;
  while (nl > 1L << 2 * D) D++;
  return D;
}
struct EpochFile {
  u64 P[4], w, R[16], *key;
  int D, keep = 2;
  long n, n0;
  TC C;
  double tm[2];
  template <class G> void build(long n_, G fill) {
    n = n0 = n_;
    double t = omp_get_wtime();
    auto la = [&](int i) {
      tm[i] = omp_get_wtime() - t;
      t += tm[i];
    };
    u64 *a = bigm(4 * n + 64);
    _Pragma("omp parallel for schedule(dynamic)") for (long i = 0; i < n; i += 4096) fill(i, std::min(4096L, n - i), a + 4 * i);
    key = bigm(4 * n + 256);
    srt((Key<4> *)a, (Key<4> *)key + 1, n);
    frm(a, 4 * n + 64);
    n = std::unique((Key<4> *)key + 1, (Key<4> *)key + 1 + n, [](auto &x, auto &y) { return !(x < y); }) - (Key<4> *)key - 1;
    memset(key + 4 * n + 4, 255, 128);
    la(0);
    D = dep(n / 3 + 1);
    C = {P, D - 1, std::min(keep, D - 1), 12, key};
    C.build(n / 3 + 1);
    memcpy(R, C.lv[D - 1], 128);
    la(1);
  }
  void drop() {
    C.drop();
    frm(key, 4 * n0 + 256);
  }
  void at(u64 a, Row &r) const {
    r.a = a;
    memcpy(r.leaf, C.src + C.st * a, 128);
    C.path(a, r.nd);
  }
  long find(const u64 *g) const {
    long m = (u128)g[3] * (n + 1) >> 64, a = m, e = m + 1;
    for (long d = 64; a > 0 && !lt4(key + 4 * a, g); d *= 4) a = std::max(0L, a - d);
    for (long d = 64; e <= n && lt4(key + 4 * e, g); d *= 4) e = std::min(n + 1, e + d);
    while (e - a > 1) {
      m = a + e >> 1;
      if (lt4(key + 4 * m, g)) a = m;
      else e = m;
    }
    return a;
  }
  int exact(const u64 *g, Row &r) const {
    long a = find(g);
    r.i = a % 3;
    at(a / 3, r);
    return lt4(g, key + 4 * a + 4);
  }
};
// streamed exact tree (a validator keeps the record only): sorted words arrive in order; memory = one run of leaves + a frontier
struct Front {
  enum { ND = TC::ND, AB = TC::AB, NW = TC::NW, KS = TC::KS, RUN = TC::RUN };
  const u64 *k;
  int L;
  vector<u64> cap;
  u64 z[12 * 1024 + 256] = {}, f[24][16] = {};
  long m = 4, c[24] = {};
  void fl(int h) {
    u64 o[4];
    hs(k, posn(h + 1), f[h], NW, o, ND);
    memset(f[h], 0, 128);
    up(h + 1, o);
  }
  void up(int h, const u64 *d) {
    if (h == L) {
      c[h]++;
      cap.insert(cap.end(), d, d + ND);
      return;
    }
    memcpy(f[h] + ND * (c[h]++ & (1 << AB) - 1), d, 8 * ND);
    if (c[h] % (1 << AB) == 0) fl(h);
  }
  void run(long nl) {
    Buf t;
    TC T = {k, L, 0, 12};
    T.sub(c[KS] * RUN, nl, KS, z, t);
    up(KS, t[KS & 1]);
  }
  void put(const u64 *g) {
    memcpy(z + m, g, 32);
    if ((m += 4) == 12 * RUN + 4) run(RUN), memcpy(z, g, 32), m = 4;
  }
  void end() {
    memset(z + m, 255, 128);
    long nl = (m / 4 - 1) / 3 + 1;
    if (L < KS) {
      Buf t;
      TC T = {k, L, 0, 12};
      cap.assign(t[L & 1], t[L & 1] + ND * T.sub(0, nl, L, z, t));
    } else run(nl);
    for (int h = KS; h < L; h++)
      if (c[h] % (1 << AB)) fl(h);
    cap.resize(NW);
  } // L < KS: at most one run; words must be distinct
};
