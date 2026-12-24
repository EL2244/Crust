// base.h: field, additive FFT, calls on the cube, trees, grinder, pool; -DPORTABLE turns the AVX-512 paths off
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <vector>
#include <thread>
#include <atomic>
#include <mutex>
#include <condition_variable>
#include <functional>
#include <algorithm>
#include <sys/mman.h>
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef uint8_t u8;
typedef unsigned __int128 K;
using std::vector;
#define AI static inline __attribute__((always_inline))
#define UN _Pragma("GCC unroll 32")
#define DIE(...)                                                                                                       \
  do {                                                                                                                 \
    fprintf(stderr, __VA_ARGS__);                                                                                      \
    fputc(10, stderr);                                                                                                 \
    exit(1);                                                                                                           \
  } while (0)
#if defined(__VPCLMULQDQ__) && defined(__AVX512F__) && !defined(PORTABLE)
#define FASTK 1
#endif
#if defined(__AVX512F__) && !defined(PORTABLE)
#define FASTH 1
#endif
#if defined(__GFNI__) && defined(__AVX512VBMI__) && !defined(PORTABLE)
#define FASTP 1
#endif
static double cpu_ms() {
  timespec t;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
  return t.tv_sec * 1e3 + 1e-6 * t.tv_nsec;
}
static void *big(size_t n) {
  size_t a = 2 << 20;
  n = (n + a - 1) & ~(a - 1);
  u8 *p = (u8 *)mmap(0, n + a, 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == (u8 *)-1) DIE("mmap");
  p = (u8 *)(((u64)p + a - 1) & ~(u64)(a - 1));
  madvise(p, n, MADV_HUGEPAGE);
  return p;
}
template <class T> static T *balloc(size_t n) { return (T *)big(n * sizeof(T)); }
// ---------- pool
struct Pool {
  int n = 1;
  vector<std::thread> th;
  std::mutex m;
  std::condition_variable cv, cd;
  std::atomic<u64> gen{0};
  std::atomic<int> busy{0};
  bool stop = 0;
  std::atomic<int> nx;
  int tot = 0;
  const std::function<void(int, int)> *f = 0;
  void work(int t) {
    for (int i; (i = nx++) < tot;) (*f)(i, t);
  }
  void init(int k) {
    n = k;
    for (int t = 1; t < n; t++)
      th.emplace_back([this, t] {
        u64 g = 0;
        for (;;) {
          for (int i = 0; i < 3000 && gen == g; i++) _mm_pause();
          {
            std::unique_lock<std::mutex> l(m);
            cv.wait(l, [&] { return stop || gen != g; });
            if (stop) return;
            g = gen;
          }
          work(t);
          {
            std::lock_guard<std::mutex> l(m);
            if (!--busy) cd.notify_one();
          }
        }
      });
  }
  void run(int k, const std::function<void(int, int)> &g) {
    if (n == 1 || k == 1) {
      for (int i = 0; i < k; i++) g(i, 0);
      return;
    }
    {
      std::lock_guard<std::mutex> l(m);
      f = &g;
      tot = k;
      nx = 0;
      busy = n - 1;
      gen++;
    }
    cv.notify_all();
    work(0);
    for (int i = 0; i < 3000 && busy; i++) _mm_pause();
    std::unique_lock<std::mutex> l(m);
    cd.wait(l, [&] { return !busy; });
  }
  ~Pool() {
    {
      std::lock_guard<std::mutex> l(m);
      stop = 1;
    }
    cv.notify_all();
    for (auto &t : th) t.join();
  }
};
static Pool pool;
// ---------- K
AI K mul(K a, K b) {
  __m128i x = (__m128i)a, y = (__m128i)b, r = _mm_set_epi64x(0, 0x87);
  __m128i l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 0x11),
          m = _mm_xor_si128(_mm_clmulepi64_si128(x, y, 1), _mm_clmulepi64_si128(x, y, 0x10));
  m = _mm_xor_si128(m, _mm_clmulepi64_si128(h, r, 1));
  l = _mm_xor_si128(l, _mm_clmulepi64_si128(h, r, 0));
  l = _mm_xor_si128(l, _mm_slli_si128(m, 8));
  return (K)_mm_xor_si128(l, _mm_clmulepi64_si128(m, r, 1));
}
AI K sqr(K a) { return mul(a, a); }
static K kpow(K a, K e) {
  K r = 1;
  for (; e; e >>= 1, a = sqr(a))
    if (e & 1) r = mul(r, a);
  return r;
}
static K inv(K a) { return kpow(a, ~(K)1); }
static K frob(K a, int k) {
  while (k--) a = sqr(a);
  return a;
}
struct Acc {
  __m128i l, m, h;
  Acc() { l = m = h = _mm_setzero_si128(); }
  inline void mac(K a, K b) {
    __m128i x = (__m128i)a, y = (__m128i)b;
    l ^= _mm_clmulepi64_si128(x, y, 0);
    h ^= _mm_clmulepi64_si128(x, y, 0x11);
    m ^= _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 0x10);
  }
  inline void add(K a) { l ^= (__m128i)a; }
  inline K get() const {
    __m128i r = _mm_set_epi64x(0, 0x87), mm = m ^ _mm_clmulepi64_si128(h, r, 1),
            ll = l ^ _mm_clmulepi64_si128(h, r, 0) ^ _mm_slli_si128(mm, 8);
    return (K)(ll ^ _mm_clmulepi64_si128(mm, r, 1));
  }
};
// four elements side by side
#ifdef FASTK
typedef __m512i V4;
AI V4 vld(const K *p) { return _mm512_loadu_si512(p); }
AI void vst(K *p, V4 a) { _mm512_storeu_si512(p, a); }
AI V4 vbc(K a) { return _mm512_broadcast_i32x4((__m128i)a); }
AI V4 vz() { return _mm512_setzero_si512(); }
AI V4 x3(V4 a, V4 b, V4 c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
#define CL _mm512_clmulepi64_epi128
#define SL8(a) _mm512_bslli_epi128(a, 8)
#define R87 _mm512_set1_epi64(0x87)
#else
struct V4 {
  __m128i v[4];
  V4 operator^(const V4 &b) const {
    V4 r;
    for (int i = 0; i < 4; i++) r.v[i] = v[i] ^ b.v[i];
    return r;
  }
  V4 &operator^=(const V4 &b) {
    for (int i = 0; i < 4; i++) v[i] ^= b.v[i];
    return *this;
  }
};
AI V4 vld(const K *p) {
  V4 r;
  memcpy(&r, p, 64);
  return r;
}
AI void vst(K *p, V4 a) { memcpy(p, &a, 64); }
AI V4 vbc(K a) {
  V4 r;
  for (int i = 0; i < 4; i++) r.v[i] = (__m128i)a;
  return r;
}
AI V4 vz() { return vbc(0); }
AI V4 x3(V4 a, V4 b, V4 c) { return a ^ b ^ c; }
template <int s> AI V4 cl_(V4 a, V4 b) {
  V4 r;
  UN for (int i = 0; i < 4; i++)
    r.v[i] = _mm_clmulepi64_si128(a.v[i], b.v[i], s);
  return r;
}
AI V4 SL8(V4 a) {
  V4 r;
  UN for (int i = 0; i < 4; i++)
    r.v[i] = _mm_slli_si128(a.v[i], 8);
  return r;
}
#define CL(a, b, s) cl_<s>(a, b)
#define R87 vbc(0x87)
#endif
AI V4 vred(V4 l, V4 m, V4 h) {
  V4 r = R87;
  m = m ^ CL(h, r, 1);
  return x3(l, CL(h, r, 0), SL8(m)) ^ CL(m, r, 1);
}
#ifdef FASTK
AI V4 vred2(V4 l, V4 m, V4 h) {
  V4 r = R87;
  m = m ^ CL(h, r, 1);
  return x3(l, SL8(m), CL(h ^ _mm512_bsrli_epi128(m, 8), r, 0));
}
#define vred vred2
#endif
AI V4 vmul(V4 a, V4 b) { return vred(CL(a, b, 0), CL(a, b, 1) ^ CL(a, b, 0x10), CL(a, b, 0x11)); }
struct VAcc {
  V4 l, m, h;
  VAcc() { l = m = h = vz(); }
  inline void mac(V4 a, V4 b) {
    l = l ^ CL(a, b, 0);
    h = h ^ CL(a, b, 0x11);
    m = x3(m, CL(a, b, 1), CL(a, b, 0x10));
  }
  inline V4 get() const { return vred(l, m, h); }
};
AI K vsum(V4 a) {
  K t[4];
  vst(t, a);
  return t[0] ^ t[1] ^ t[2] ^ t[3];
}
// fixed multiplier t: P=(t.lo,t'.lo), Q=(t.hi,t'.hi), t'=X^64 t; additive in t
struct Tw {
  K p, q;
};
AI Tw mktw(K t) {
  K s = mul(t, (K)1 << 64);
  return {(K)(u64)t | s << 64, t >> 64 | (s >> 64) << 64};
}
AI V4 vfma(V4 lo, V4 a, V4 P, V4 Q) {
  V4 m = CL(a, Q, 0) ^ CL(a, Q, 0x11);
  return x3(x3(lo, CL(a, P, 0), CL(a, P, 0x11)), SL8(m), CL(m, R87, 1));
}
static K dot(const K *a, const K *b, size_t n) {
  VAcc s;
  size_t i = 0;
  for (; i + 4 <= n; i += 4) s.mac(vld(a + i), vld(b + i));
  K r = vsum(s.get());
  for (; i < n; i++) r ^= mul(a[i], b[i]);
  return r;
}
static void axpy(K *y, K t, const K *x, size_t n) {
  Tw w = mktw(t);
  V4 P = vbc(w.p), Q = vbc(w.q);
  size_t i = 0;
  for (; i + 4 <= n; i += 4) vst(y + i, vfma(vld(y + i), vld(x + i), P, Q));
  for (; i < n; i++) y[i] ^= mul(t, x[i]);
}
static void scale(K *y, K t, const K *x, size_t n) {
  Tw w = mktw(t);
  V4 P = vbc(w.p), Q = vbc(w.q);
  size_t i = 0;
  for (; i + 4 <= n; i += 4) vst(y + i, vfma(vz(), vld(x + i), P, Q));
  for (; i < n; i++) y[i] = mul(t, x[i]);
}
// y = a + t x
static void lin2(K *y, const K *a, K t, const K *x, size_t n) {
  Tw w = mktw(t);
  V4 P = vbc(w.p), Q = vbc(w.q);
  size_t i = 0;
  for (; i + 4 <= n; i += 4) vst(y + i, vfma(vld(a + i), vld(x + i), P, Q));
  for (; i < n; i++) y[i] = a[i] ^ mul(t, x[i]);
}
// tensor of (f0[b],f1[b]); null = ones; first n entries
static void tensor(K *o, int nb, const K *f0, const K *f1, K c, size_t n = 0) {
  if (!n) n = (size_t)1 << nb;
  o[0] = c;
  for (int b = 0; b < nb; b++) {
    size_t h = (size_t)1 << b;
    if (h < n) {
      size_t m = std::min(h, n - h);
      if (f1)
        scale(o + h, f1[b], o, m);
      else
        memcpy(o + h, o, 16 * m);
    }
    if (f0) scale(o, f0[b], o, std::min(h, n));
  }
}
static K CAN[128], ASI[128];
static Tw TWT[3][256];
static K OMT[3][256];
static void minv128(const K *col, K *iv) {
  K a[128], b[128];
  for (int i = 0; i < 128; i++) a[i] = col[i], b[i] = (K)1 << i;
  for (int r = 0; r < 128; r++) {
    int p = r;
    while (p < 128 && !((a[p] >> r) & 1)) p++;
    if (p == 128) DIE("singular");
    std::swap(a[p], a[r]);
    std::swap(b[p], b[r]);
    for (int i = 0; i < 128; i++)
      if (i != r && ((a[i] >> r) & 1)) a[i] ^= a[r], b[i] ^= b[r];
  }
  memcpy(iv, b, sizeof b);
}
static K linmap(const K *m, K a) {
  K r = 0;
  for (u64 x = a; x; x &= x - 1) r ^= m[__builtin_ctzll(x)];
  for (u64 x = a >> 64; x; x &= x - 1) r ^= m[64 + __builtin_ctzll(x)];
  return r;
}
static K asroot(K c) { return linmap(ASI, c) & ~(K)1; } // x^2+x=c when the trace of c is 0
AI K om(u32 j) { return OMT[0][j & 255] ^ OMT[1][(j >> 8) & 255] ^ OMT[2][(j >> 16) & 255]; }
AI Tw omtw(u32 j) {
  const Tw &a = TWT[0][j & 255], &b = TWT[1][(j >> 8) & 255], &c = TWT[2][(j >> 16) & 255];
  return {a.p ^ b.p ^ c.p, a.q ^ b.q ^ c.q};
}
static int trace(K a) {
  K s = 0;
  for (int i = 0; i < 128; i++) s ^= a, a = sqr(a);
  return (int)s;
}
static void svals(K r, int n, K *s) {
  for (int i = 0; i < n; i++) s[i] = r, r ^= sqr(r);
}
// c X_i(r)
static void xvec(K r, int nb, K *o, K c, size_t n = 0) {
  K s[32];
  svals(r, nb, s);
  tensor(o, nb, 0, s, c, n);
}
// coefficients -> values on w_(base+i), i<2^hi; a[i][R]; layers hi-1..lo only
static void fftl(K *a, int R, int hi, int lo, u32 base) {
  for (int b = hi - 1; b >= lo;) {
    size_t n = (size_t)1 << hi;
    if (b > lo && R % 4 == 0) {
      size_t h = ((size_t)R) << (b - 1);
      for (size_t s = 0; s < n; s += (size_t)2 << b) {
        u32 ix = (base + s) >> b;
        Tw t = omtw(ix), u = omtw(ix * 2), v = omtw(ix * 2 + 2);
        V4 P = vbc(t.p), Q = vbc(t.q), P0 = vbc(u.p), Q0 = vbc(u.q), P1 = vbc(v.p), Q1 = vbc(v.q);
        K *p = a + s * R;
        for (size_t i = 0; i < h; i += 4) {
          V4 x0 = vld(p + i), x1 = vld(p + h + i), x2 = vld(p + 2 * h + i), y3 = vld(p + 3 * h + i);
          x0 = vfma(x0, x2, P, Q);
          x1 = vfma(x1, y3, P, Q);
          x2 = x2 ^ x0;
          y3 = y3 ^ x1;
          x0 = vfma(x0, x1, P0, Q0);
          x2 = vfma(x2, y3, P1, Q1);
          vst(p + i, x0);
          vst(p + h + i, x1 ^ x0);
          vst(p + 2 * h + i, x2);
          vst(p + 3 * h + i, y3 ^ x2);
        }
      }
      b -= 2;
    } else {
      size_t h = ((size_t)R) << b;
      for (size_t s = 0; s < n; s += (size_t)2 << b) {
        K *p = a + s * R;
        u32 ix = (base + s) >> b;
        if (h % 4 == 0) {
          Tw t = omtw(ix);
          V4 P = vbc(t.p), Q = vbc(t.q);
          for (size_t i = 0; i < h; i += 4) {
            V4 y = vld(p + h + i), x = vfma(vld(p + i), y, P, Q);
            vst(p + i, x);
            vst(p + h + i, x ^ y);
          }
        } else {
          K t = om(ix);
          for (size_t i = 0; i < h; i++) p[i] ^= mul(t, p[h + i]), p[h + i] ^= p[i];
        }
      }
      b--;
    }
  }
}
static void fft(K *a, int R, int lg, u32 base) { fftl(a, R, lg, 0, base); }
static void ifft(K *a, int R, int lg, u32 base) {
  size_t n = (size_t)1 << lg;
  for (int b = 0; b < lg; b++) {
    size_t h = ((size_t)R) << b;
    for (size_t s = 0; s < n; s += (size_t)2 << b) {
      K *p = a + s * R;
      for (size_t i = 0; i < h; i++) p[h + i] ^= p[i];
      axpy(p, om((base + s) >> b), p + h, h);
    }
  }
}
static K peval(const K *p, size_t n, K r) {
  int nb = 0;
  while (((size_t)1 << nb) < n) nb++;
  vector<K> x(n);
  xvec(r, nb, x.data(), 1, n);
  return dot(p, x.data(), n);
}
// ---------- calls. state = x_0..x_9 (lanes 0..19), lane 20 = tag (32 bits) | dom<<32 | 0x80<<56
static const u64 RC24[24] = {0x1ULL,
                             0x8082ULL,
                             0x800000000000808aULL,
                             0x8000000080008000ULL,
                             0x808bULL,
                             0x80000001ULL,
                             0x8000000080008081ULL,
                             0x8000000000008009ULL,
                             0x8aULL,
                             0x88ULL,
                             0x80008009ULL,
                             0x8000000aULL,
                             0x8000808bULL,
                             0x800000000000008bULL,
                             0x8000000000008089ULL,
                             0x8000000000008003ULL,
                             0x8000000000008002ULL,
                             0x8000000000000080ULL,
                             0x800aULL,
                             0x800000008000000aULL,
                             0x8000000080008081ULL,
                             0x8000000000008080ULL,
                             0x80000001ULL,
                             0x8000000080008008ULL};
static constexpr int RHO[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                                25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
#define SRC(X, Y) ((((X) + 3 * (Y)) % 5) + 5 * (X))
static int NL = 11;
static const u64 DOM = 0x1f;
static const u64 PADL = DOM << 32 | 0x80ULL << 56;
typedef u64 v8 __attribute__((vector_size(64), aligned(64)));
#ifdef FASTH
AI v8 X3(v8 a, v8 b, v8 c) { return (v8)_mm512_ternarylogic_epi64((__m512i)a, (__m512i)b, (__m512i)c, 0x96); }
AI v8 CH(v8 a, v8 b, v8 c) { return (v8)_mm512_ternarylogic_epi64((__m512i)a, (__m512i)b, (__m512i)c, 0xd2); }
#else
AI v8 X3(v8 a, v8 b, v8 c) { return a ^ b ^ c; }
AI v8 CH(v8 a, v8 b, v8 c) { return a ^ (~b & c); }
#endif
AI u64 X3(u64 a, u64 b, u64 c) { return a ^ b ^ c; }
AI u64 CH(u64 a, u64 b, u64 c) { return a ^ (~b & c); }
template <int r, class T> AI T ROL(T a) {
  if constexpr (r == 0)
    return a;
  else
    return a << r | a >> (64 - r);
}
template <int i, class T> AI T LN(const T *A, const T *C, const T *E) {
  constexpr int s = SRC(i % 5, i / 5), x = s % 5;
  return ROL<RHO[s]>(X3(A[s], C[(x + 4) % 5], E[(x + 1) % 5]));
}
#define THETA                                                                                                          \
  T C[5], E[5];                                                                                                        \
  UN for (int x = 0; x < 5; x++)                                                                                       \
    C[x] = X3(X3(A[x], A[x + 5], A[x + 10]), A[x + 15], A[x + 20]);                                                    \
  UN for (int x = 0; x < 5; x++)                                                                                       \
    E[x] = ROL<1>(C[x]);
template <int y, class T> AI void PL(const T *A, T *O) {
  T b0 = ROL<RHO[SRC(0, y)]>(A[SRC(0, y)]), b1 = ROL<RHO[SRC(1, y)]>(A[SRC(1, y)]),
    b2 = ROL<RHO[SRC(2, y)]>(A[SRC(2, y)]), b3 = ROL<RHO[SRC(3, y)]>(A[SRC(3, y)]),
    b4 = ROL<RHO[SRC(4, y)]>(A[SRC(4, y)]);
  O[5 * y] = CH(b0, b1, b2);
  O[5 * y + 1] = CH(b1, b2, b3);
  O[5 * y + 2] = CH(b2, b3, b4);
  O[5 * y + 3] = CH(b3, b4, b0);
  O[5 * y + 4] = CH(b4, b0, b1);
}
template <class T> AI void RND(T *A, u64 rc) {
  THETA UN for (int i = 0; i < 25; i++) A[i] = X3(A[i], C[(i + 4) % 5], E[(i + 1) % 5]);
  T O[25];
  PL<0>(A, O);
  PL<1>(A, O);
  PL<2>(A, O);
  PL<3>(A, O);
  PL<4>(A, O);
  O[0] ^= rc;
  UN for (int i = 0; i < 25; i++)
    A[i] = O[i];
}
template <int a, int n, class T> AI void OUTL(const T *A, const T *C, const T *E, T *o) {
  if constexpr (n > 0) {
    o[0] = LN<a>(A, C, E);
    OUTL<a + 1, n - 1>(A, C, E, o + 1);
  }
}
template <int a, int n, class T> static __attribute__((noinline)) void kf(const T *in, T *o) {
  T A[25];
  UN for (int i = 0; i < 21; i++)
    A[i] = in[i];
  UN for (int i = 21; i < 25; i++)
    A[i] = A[0] ^ A[0];
  for (int r = 0; r < NL; r++) RND(A, RC24[12 + r]);
  THETA OUTL<a, n>(A, C, E, o);
}
// bits of a word = coordinates in BAS: g^(u&7) prod y_i^(bits of u>>3), g^8+g^4+g^3+g+1=0, y_i = v_8, v_16, v_32, v_64
static K BAS[128], B2W[16][256], W2B[16][256];
AI K tb16(const K (*t)[256], K a) {
  u64 l = a, h = a >> 64;
  __m128i r = (__m128i)t[0][l & 255] ^ (__m128i)t[8][h & 255];
  UN for (int i = 1; i < 8; i++)
    r ^= (__m128i)t[i][l >> 8 * i & 255] ^ (__m128i)t[8 + i][h >> 8 * i & 255];
  return (K)r;
}
AI K w2b(K a) { return tb16(W2B, a); }
AI K b2w(K a) { return tb16(B2W, a); }
static K EPS[128], EPB[16][256], EPT[16][256], GRC[32]; // eps(l,u) at 32l+u; GRC = constants of the grinding chain
AI K pack1(const u64 *B, int j, const K (*EPB)[256] = ::EPB) {
  const u64 *p = B + 4 * (j / 2);
  int s = 32 * (j & 1);
  K r = 0;
  UN for (int l = 0; l < 4; l++) {
    u32 w = p[l] >> s;
    r ^= EPB[4 * l][w & 255] ^ EPB[4 * l + 1][(w >> 8) & 255] ^ EPB[4 * l + 2][(w >> 16) & 255] ^
         EPB[4 * l + 3][w >> 24];
  }
  return r;
}
AI void rawin(const K *x, u32 tag, u64 *in) {
  for (int j = 0; j < 10; j++) {
    K t = x[j] ? w2b(x[j]) : 0;
    in[2 * j] = t;
    in[2 * j + 1] = t >> 64;
  }
  in[20] = tag | PADL;
}
static void (*logf_)(const K *, u32, const K *, int, int) = 0;
static void hash1(const K *x, u32 tag, int J, K *y) {
  u64 in[21], o[16];
  rawin(x, tag, in);
  if (J <= 2)
    kf<0, 4>(in, o);
  else
    kf<0, 16>(in, o);
  K t[8];
  for (int j = 0; j < J; j++) t[j] = pack1(o, j);
  if (logf_) logf_(x, tag, t, J, 0);
  memcpy(y, t, 16 * J);
}
#ifdef FASTP
static __m512i PM[16][2], PI_[8], PT_;
AI void pack8(const v8 *B, v8 *o) {
  UN for (int h = 0; h < 2; h++) {
    __m512i a = _mm512_setzero_si512(), b = a;
    UN for (int l = 0; l < 4; l++) UN
      for (int i = 0; i < 4; i += 2) {
        __m512i s = _mm512_permutexvar_epi8(PI_[4 * h + i], (__m512i)B[l]),
                t = _mm512_permutexvar_epi8(PI_[4 * h + i + 1], (__m512i)B[l]);
        a = _mm512_ternarylogic_epi64(a, _mm512_gf2p8affine_epi64_epi8(s, PM[4 * l + i][0], 0),
                                      _mm512_gf2p8affine_epi64_epi8(t, PM[4 * l + i + 1][0], 0), 0x96);
        b = _mm512_ternarylogic_epi64(b, _mm512_gf2p8affine_epi64_epi8(s, PM[4 * l + i][1], 0),
                                      _mm512_gf2p8affine_epi64_epi8(t, PM[4 * l + i + 1][1], 0), 0x96);
      }
    o[2 * h] = (v8)_mm512_permutexvar_epi8(PT_, a);
    o[2 * h + 1] = (v8)_mm512_permutexvar_epi8(PT_, b);
  }
}
#else
AI void pack8(const v8 *B, v8 *o) {
  for (int s = 0; s < 8; s++) {
    u64 t[4] = {B[0][s], B[1][s], B[2][s], B[3][s]};
    K a = pack1(t, 0, EPT), b = pack1(t, 1, EPT);
    o[0][s] = a;
    o[1][s] = a >> 64;
    o[2][s] = b;
    o[3][s] = b >> 64;
  }
}
#endif
AI void hash8(const v8 *in, v8 *o, int live = 255) {
  v8 B[4];
  kf<0, 4>(in, B);
  pack8(B, o);
  if (__builtin_expect(logf_ != 0, 0))
    for (int s = 0; s < 8; s++)
      if (live >> s & 1) {
        u64 x[20], y[4];
        for (int i = 0; i < 20; i++) x[i] = in[i][s];
        for (int i = 0; i < 4; i++) y[i] = o[i][s];
        K X[10], Yv[2];
        memcpy(X, x, 160);
        memcpy(Yv, y, 32);
        for (auto &e : X) e = b2w(e);
        for (auto &e : Yv) e = b2w(e);
        logf_(X, (u32)in[20][s], Yv, 2, 1);
      }
}
AI void tr8(const K *p, size_t st, v8 *o) { // 4 words at p+s*st, s<8 -> 8 lanes
#ifdef FASTH
  __m512i r[8], t[8];
  UN for (int s = 0; s < 8; s++)
    r[s] = _mm512_loadu_si512(p + s * st);
  UN for (int s = 0; s < 8; s += 2)
    t[s] = _mm512_unpacklo_epi64(r[s], r[s + 1]), t[s + 1] = _mm512_unpackhi_epi64(r[s], r[s + 1]);
  UN for (int h = 0; h < 2; h++) {
    __m512i u0 = _mm512_shuffle_i64x2(t[h], t[2 + h], 0x88), u1 = _mm512_shuffle_i64x2(t[h], t[2 + h], 0xdd),
            u2 = _mm512_shuffle_i64x2(t[4 + h], t[6 + h], 0x88), u3 = _mm512_shuffle_i64x2(t[4 + h], t[6 + h], 0xdd);
    o[h] = (v8)_mm512_shuffle_i64x2(u0, u2, 0x88);
    o[4 + h] = (v8)_mm512_shuffle_i64x2(u0, u2, 0xdd);
    o[2 + h] = (v8)_mm512_shuffle_i64x2(u1, u3, 0x88);
    o[6 + h] = (v8)_mm512_shuffle_i64x2(u1, u3, 0xdd);
  }
#else
  for (int s = 0; s < 8; s++) {
    const u64 *q = (const u64 *)(p + s * st);
    for (int i = 0; i < 8; i++) o[i][s] = q[i];
  }
#endif
}
// t in GF(2^32) acting on bit form: byte p of the product = sum_d C_d[p&3] x[p^d], C_d = 32-bit word d of mk4(t);
// additive in t
static K T4[3][256];
static K mk4(K t) {
  u8 c[16];
  for (int q = 0; q < 4; q++) {
    K m = w2b(mul(t, BAS[8 * q]));
    for (int p = 0; p < 4; p++) c[4 * (p ^ q) + p] = m >> 8 * p;
  }
  K r;
  memcpy(&r, c, 16);
  return r;
}
AI K om4(u32 j) { return T4[0][j & 255] ^ T4[1][(j >> 8) & 255] ^ T4[2][(j >> 16) & 255]; }
#ifdef FASTP
typedef __m512i Z4;
struct C4 {
  Z4 a, b, c, d;
};
#define GM _mm512_gf2p8mul_epi8
#define SHB(x, m) _mm512_shuffle_epi8(x, m)
template <int w> AI C4 ld4(const K *t) {
  const int *p = (const int *)t;
  C4 r;
  r.a = _mm512_set1_epi32(p[0]);
  if (w > 1) r.b = _mm512_set1_epi32(p[1]);
  if (w > 2) r.c = _mm512_set1_epi32(p[2]), r.d = _mm512_set1_epi32(p[3]);
  return r;
}
template <int w> AI Z4 tfma(Z4 lo, Z4 x, const C4 &c) {
  const Z4 s1 = _mm512_set4_epi32(0x0e0f0c0d, 0x0a0b0809, 0x06070405, 0x02030001),
           s2 = _mm512_set4_epi32(0x0d0c0f0e, 0x09080b0a, 0x05040706, 0x01000302),
           s3 = _mm512_set4_epi32(0x0c0d0e0f, 0x08090a0b, 0x04050607, 0x00010203);
  if (w == 1) return lo ^ GM(x, c.a);
  lo = x3(lo, GM(x, c.a), GM(SHB(x, s1), c.b));
  if (w > 2) lo = x3(lo, GM(SHB(x, s2), c.c), GM(SHB(x, s3), c.d));
  return lo;
}
template <int w> AI void tr4(K *a, int R, int hi, int b, u32 base) {
  size_t n = (size_t)1 << hi, h = ((size_t)R) << (b - 1);
  K tw[3 * 32];
  for (size_t s0 = 0; s0 < n; s0 += (size_t)64 << b) {
    int m = std::min((size_t)32, (n - s0) >> (b + 1));
    for (int i = 0; i < m; i++) {
      u32 ix = ((base + s0) >> b) + 2 * i;
      tw[3 * i] = om4(ix);
      tw[3 * i + 1] = om4(2 * ix);
      tw[3 * i + 2] = tw[3 * i + 1] ^ T4[0][2];
    }
    for (int k = 0; k < m; k++) {
      C4 t = ld4<w>(tw + 3 * k), u = ld4<w>(tw + 3 * k + 1), v = ld4<w>(tw + 3 * k + 2);
      K *p = a + (s0 + ((size_t)k << (b + 1))) * R;
      for (size_t i = 0; i < h; i += 4) {
        Z4 x0 = vld(p + i), x1 = vld(p + h + i), x2 = vld(p + 2 * h + i), y3 = vld(p + 3 * h + i);
        x0 = tfma<w>(x0, x2, t);
        x1 = tfma<w>(x1, y3, t);
        x2 ^= x0;
        y3 ^= x1;
        x0 = tfma<w>(x0, x1, u);
        x2 = tfma<w>(x2, y3, v);
        vst(p + i, x0);
        vst(p + h + i, x1 ^ x0);
        vst(p + 2 * h + i, x2);
        vst(p + 3 * h + i, y3 ^ x2);
      }
    }
  }
}
template <int w> AI void tr2(K *a, int R, int hi, int b, u32 base) {
  size_t n = (size_t)1 << hi, h = ((size_t)R) << b;
  for (size_t s = 0; s < n; s += (size_t)2 << b) {
    K q = om4((base + s) >> b);
    C4 t = ld4<w>(&q);
    K *p = a + s * R;
    for (size_t i = 0; i < h; i += 4) {
      Z4 y = vld(p + h + i), x = tfma<w>(vld(p + i), y, t);
      vst(p + i, x);
      vst(p + h + i, x ^ y);
    }
  }
}
static void tfft(K *a, int R, int hi, int lo, u32 base) {
  int b = hi - 1;
  if ((hi - lo) & 1) {
    if (base >> b >> 16)
      tr2<4>(a, R, hi, b, base);
    else
      tr2<2>(a, R, hi, b, base);
    b--;
  }
  for (; b > lo; b -= 2)
    if (base >> (b - 1) >> 16)
      tr4<4>(a, R, hi, b, base);
    else
      tr4<2>(a, R, hi, b, base);
}
#else
static void tfft(K *a, int R, int hi, int lo, u32 base) {
  fftl(a, R, hi, lo, base);
  if (!lo)
    for (size_t i = 0; i < (size_t)R << hi; i++) a[i] = w2b(a[i]);
}
#endif
static void kinit(const K *epsc) {
  {
    K c[128];
    for (int i = 1; i < 128; i++) {
      K x = (K)1 << i;
      c[i] = sqr(x) ^ x;
    }
    c[0] = (K)1 << 121;
    minv128(c, ASI);
  }
  CAN[0] = 1;
  for (int i = 1; i < 128; i++) CAN[i] = asroot(CAN[i - 1]);
  for (int t = 0; t < 3; t++)
    for (int a = 0; a < 256; a++) OMT[t][a] = linmap(CAN + 8 * t, a), TWT[t][a] = mktw(OMT[t][a]);
  for (int l = 0; l < 4; l++)
    for (int u = 0; u < 32; u++) {
      K e = 1;
      for (int b = 0; b < 2; b++)
        if (l >> b & 1) e = mul(e, epsc[b]);
      for (int b = 0; b < 5; b++)
        if (u >> b & 1) e = mul(e, epsc[2 + b]);
      EPS[32 * l + u] = e;
    }
  {
    K g = 0, iv[128];
    for (int j = 2; j < 256 && !g; j++) {
      K a = om(j), a2 = sqr(a), a4 = sqr(a2);
      if (!(sqr(a4) ^ a4 ^ mul(a2, a) ^ a ^ 1)) g = a;
    }
    K f[7] = {g, sqr(g), sqr(sqr(g)), CAN[8], CAN[16], CAN[32], CAN[64]};
    tensor(BAS, 7, 0, f, 1);
    minv128(BAS, iv);
    for (int i = 0; i < 16; i++)
      for (int a = 0; a < 256; a++) B2W[i][a] = linmap(BAS + 8 * i, a), W2B[i][a] = linmap(iv + 8 * i, a);
    for (int t = 0; t < 3; t++)
      for (int a = 0; a < 256; a++) T4[t][a] = mk4(OMT[t][a]);
  }
  for (int i = 0; i < 16; i++)
    for (int a = 0; a < 256; a++) EPB[i][a] = linmap(EPS + 8 * i, a), EPT[i][a] = w2b(EPB[i][a]);
#ifdef FASTP
  for (int i = 0; i < 16; i++)
    for (int h = 0; h < 2; h++) {
      u64 m[8];
      for (int o = 0; o < 8; o++) {
        u64 x = 0;
        for (int r = 0; r < 8; r++) {
          u8 row = 0;
          for (int k = 0; k < 8; k++) row |= (u8)((EPT[i][1 << k] >> (64 * h + 8 * o + r)) & 1) << k;
          x |= (u64)row << (8 * (7 - r));
        }
        m[o] = x;
      }
      PM[i][h] = _mm512_loadu_si512(m);
    }
  u8 t[64];
  for (int c = 0; c < 8; c++) {
    for (int i = 0; i < 64; i++) t[i] = 8 * (i & 7) + c;
    PI_[c] = _mm512_loadu_si512(t);
  }
  for (int i = 0; i < 64; i++) t[i] = 8 * (i & 7) + (i >> 3);
  PT_ = _mm512_loadu_si512(t);
#endif
  // be_i = trace dual of eps(0,i); chain y=a^2+c a, c=1/sqrt(be_0), be'_i=sqrt(be_i)+be_i c
  K col[128], iv[128], be[32];
  int tr[255];
  {
    K x = 1;
    for (int i = 0; i < 255; i++) tr[i] = trace(x), x = mul(x, 2);
  }
  K trow[128];
  for (int j = 0; j < 128; j++) {
    K r = 0;
    for (int i = 0; i < 128; i++) r |= (K)tr[i + j] << i;
    trow[j] = r;
  }
  for (int j = 0; j < 128; j++) {
    K c = 0;
    for (int k = 0; k < 128; k++) {
      K t = trow[j] & EPS[k];
      c |= (K)(__builtin_parityll((u64)t ^ (u64)(t >> 64))) << k;
    }
    col[j] = c;
  }
  minv128(col, iv);
  for (int i = 0; i < 32; i++) be[i] = iv[i];
  for (int i = 0; i < 32; i++) {
    K c = inv(frob(be[i], 127));
    GRC[i] = c;
    for (int j = i + 1; j < 32; j++) be[j] = frob(be[j], 127) ^ mul(be[j], c);
  }
}
// least nonce >= from in the low half of word 7 with bits 32..32+g-1 of output lane 12 zero
static u64 grind(const K *x, u32 tag, int g, u64 from) {
  if (!g) return from;
  u64 in1[21];
  rawin(x, tag, in1);
  u64 mk = ((1ULL << g) - 1) << 32;
  std::atomic<u64> nx(from), best(~0ULL);
  u64 ch = g > 12 ? 2048 : 64;
  pool.run(g > 11 ? pool.n : 1, [&](int, int) {
    v8 in[21], o[1];
    for (int i = 0; i < 21; i++) in[i] = in1[i] - (v8){};
    for (;;) {
      u64 s = nx.fetch_add(ch);
      if (s > best) return;
      for (u64 e = s + ch; s < e; s += 8) {
        in[14] = s + (v8){0, 1, 2, 3, 4, 5, 6, 7};
        kf<12, 1>(in, o);
        v8 z = (v8)((o[0] & mk) == 0);
        if (z[0] | z[1] | z[2] | z[3] | z[4] | z[5] | z[6] | z[7]) {
          int l = 0;
          while (!z[l]) l++;
          u64 c = s + l, b = best;
          while (c < b && !best.compare_exchange_weak(b, c));
          return;
        }
      }
    }
  });
  return best;
}
static u64 grindr(const K *x, u32 tag, int g, u64 s, u64 e) {
  if (!g) return s;
  v8 in[21], o[1];
  u64 q[21];
  rawin(x, tag, q);
  for (int i = 0; i < 21; i++) in[i] = q[i] - (v8){};
  u64 mk = ((1ULL << g) - 1) << 32;
  for (; s < e; s += 8) {
    in[14] = s + (v8){0, 1, 2, 3, 4, 5, 6, 7};
    kf<12, 1>(in, o);
    for (int l = 0; l < 8; l++)
      if (!(o[0][l] & mk)) return s + l;
  }
  return e;
}
// ---------- trees. array src[k][rs], nrow rows hashed; blocks of 128 points, 125 used; block
// B=((stratum+off)<<tb|top)<<vb|v1
static const int P5[4] = {1, 5, 25, 125}, VB[4] = {0, 3, 5, 7};
struct Shape {
  int nrow, rs, k, t, tb, d1, off, code, bin = 0;
  int nblk() const { return nrow <= 10 ? 1 : (nrow - 2 + 7) / 8; }
  int nlev() const { return (bin ? 7 : 3) + d1; }
  int ntop() const { return t << tb; }
  int vb() const { return bin ? d1 : VB[d1]; }
  int nv() const { return bin ? 1 << d1 : P5[d1]; }
  int ar() const { return bin ? 2 : 5; }
  int ib() const { return 7 + vb() + tb; }
  // binary trees (terminal form; d1 = upper levels, code = tree): column call c at point i, node of height l over point
  // i
  u32 btc(int c, u32 i) const { return 0xa4000000u | code << 27 | c << 24 | i; }
  u32 btn(int l, u32 i) const { return 0xa0000000u | code << 27 | (1u << 23 | i) >> l; }
  // word j of call c of a column is row rowof(c,j), -1 zero, -2 digest
  int rowof(int c, int j) const {
    int r;
    if (j < 8)
      r = 8 * c + j;
    else if (c)
      return -2;
    else
      r = 8 * nblk() + j - 8;
    return r < nrow ? r : -1;
  }
  // lv = block, or nblk+level-1; bit 18 top, bits 3l..3l+2 digit l of the index (0 below the level)
  u32 tag(int lv, int st) const { return 0xc0000000u | (code + lv) << 25 | st << 19; }
};
static inline u32 dg5(int v, int l) {
  u32 r = 0;
  for (; v; v /= 5, l++) r |= v % 5 << 3 * l;
  return r;
}
static int SWAPT = 0, SPOIL = 0;
AI int swp(int v) { return SWAPT && v < 124 ? v ^ 1 : v; } // tests only: leaves swapped in pairs
static K *TBUF[64];
struct Tree {
  Shape s;
  vector<K> up;
  int nup; // per top: block roots, then higher levels
  K *U(int tp, int lev, int i) {
    int o = 0, n = s.nv();
    for (int l = 0; l < lev; l++) o += n, n /= s.ar();
    return &up[2 * ((size_t)tp * nup + o + i)];
  }
  K *ck = 0;
  const K *chunk(int c) const { return ck + (size_t)c * 8 * s.k; } // rows 8c.. as [k][R], in bit form on the fast path
  void fold(u32 idx, int lg, int c0, int R, K *o) const {
    const K *src = chunk(c0);
    size_t n = (size_t)1 << lg, tot = (size_t)s.k * R, m = n * R;
    int H = (s.k + n - 1) >> lg, hb = 0;
    while ((1 << hb) < H) hb++;
    K f[16], cf[256];
    for (int i = 0; i < hb; i++) f[i] = om(idx >> i);
    tensor(cf, hb, 0, f, 1, H);
#ifdef FASTP
    if (idx >> 16) DIE("fold");
    if (H == 2 && idx < 256) {
      K q = om4(idx);
      C4 t = ld4<1>(&q);
      size_t i = 0;
      for (; i < tot - m; i += 4) vst(o + i, tfma<1>(vld(src + i), vld(src + m + i), t));
      memcpy(o + i, src + i, 16 * (m - i));
      return;
    }
    if (H == 4) {
      K q[3] = {mk4(cf[1]), mk4(cf[2]), mk4(cf[3])};
      C4 t = ld4<2>(q), u = ld4<2>(q + 1), v = ld4<2>(q + 2);
      size_t i = 0;
      for (; i < tot - 3 * m; i += 4)
        vst(o + i, tfma<2>(tfma<2>(tfma<2>(vld(src + i), vld(src + m + i), t), vld(src + 2 * m + i), u),
                           vld(src + 3 * m + i), v));
      for (; i < m; i += 4) vst(o + i, tfma<2>(tfma<2>(vld(src + i), vld(src + m + i), t), vld(src + 2 * m + i), u));
      return;
    }
    memcpy(o, src, 16 * m);
    for (int h = 1; h < H; h++) {
      K q = mk4(cf[h]);
      C4 t = ld4<2>(&q);
      const K *p = src + h * m;
      for (size_t i = 0, e = std::min(m, tot - h * m); i < e; i += 4) vst(o + i, tfma<2>(vld(o + i), vld(p + i), t));
    }
#else
    memcpy(o, src, 16 * m);
    for (int h = 1; h < H; h++) axpy(o, cf[h], src + h * m, std::min(m, tot - h * m));
#endif
  }
  // lanes: 8 blocks at buf+l*128*R; call c of their columns; D[125][4] states
  void cols(const K *buf, int R, int c, v8 tg, v8 *D, int live) const {
    v8 in[24];
    for (int v = 0; v < (s.bin ? 128 : 125); v++) {
      const K *b = buf + swp(v) * R;
      tr8(b, 128 * R, in);
      tr8(b + 4, 128 * R, in + 8);
      if (c)
        for (int i = 0; i < 4; i++) in[16 + i] = D[4 * v + i];
      else if (R > 8)
        tr8(b + 8, 128 * R, in + 16);
      else
        for (int i = 0; i < 4; i++) in[16 + i] = (v8){};
      if (__builtin_expect(SPOIL, 0) && v % SPOIL == s.code % SPOIL) in[0] ^= (v8)((tg >> 19 & 63) == 0) & 1;
      in[20] = tg | (u64)((s.bin ? s.btc(c, v) : s.tag(c, 0) | dg5(v, 0)) | PADL);
      hash8(in, D + 4 * v, live);
    }
  }
  void nodes(v8 *D, v8 st, int live, v8 *keep = 0) const {
    v8 in[21];
    int nb = s.nblk();
    if (s.bin) {
      for (int i = 8; i < 20; i++) in[i] = (v8){};
      for (int l = 1, n = 64; l < 8; l++, n /= 2) {
        if (keep) {
          memcpy(keep, D, n * 512);
          keep += n * 8;
        }
        for (int i = 0; i < n; i++) {
          memcpy(in, D + 8 * i, 512);
          in[20] = st >> l | (u64)(s.btn(l, 0) | i | PADL);
          hash8(in, D + 4 * i, live);
        }
      }
      return;
    }
    for (int l = 0, n = 25; l < 3; l++, n /= 5) {
      if (keep) {
        memcpy(keep, D, n * 5 * 256);
        keep += n * 20;
      }
      for (int i = 0; i < n; i++) {
        memcpy(in, D + 20 * i, 20 * 64);
        in[20] = st | (u64)(s.tag(nb + l, 0) | dg5(i, l + 1) | PADL);
        hash8(in, D + 4 * i, live);
      }
    }
  }
  int chunkR(int c) const { return c == 0 && s.nrow > 8 * s.nblk() ? 12 : 8; }
  void eval8(const u32 *B, int c, K *buf) const {
    int R = chunkR(c);
#ifdef FASTP
    const K *src = chunk(c);
    size_t m = 128 * R, tot = (size_t)s.k * R;
    int H = (s.k + 127) >> 7;
    K q[8][128];
    for (int l = 0; l < 8; l++) {
      K f[7];
      for (int i = 0; i < 7; i++) f[i] = om(B[l] >> i);
      tensor(q[l], 7, 0, f, 1, H);
      for (int h = 1; h < H; h++) q[l][h] = mk4(q[l][h]);
    }
    for (size_t i = 0; i < m; i += 8)
      for (int l0 = 0; l0 < 8; l0 += 4) {
        Z4 a[4][2];
        UN for (int l = 0; l < 4; l++)
          a[l][0] = vld(src + i), a[l][1] = vld(src + i + 4);
        const Z4 s1 = _mm512_set4_epi32(0x0e0f0c0d, 0x0a0b0809, 0x06070405, 0x02030001);
        for (int h = 1; h < H && h * m + i < tot; h++) {
          Z4 x = vld(src + h * m + i), y = vld(src + h * m + i + 4), xs = SHB(x, s1), ys = SHB(y, s1);
          UN for (int l = 0; l < 4; l++) {
            C4 t = ld4<2>(&q[l0 + l][h]);
            a[l][0] = x3(a[l][0], GM(x, t.a), GM(xs, t.b));
            a[l][1] = x3(a[l][1], GM(y, t.a), GM(ys, t.b));
          }
        }
        UN for (int l = 0; l < 4; l++)
          vst(buf + (l0 + l) * m + i, a[l][0]), vst(buf + (l0 + l) * m + i + 4, a[l][1]);
      }
#else
    for (int l = 0; l < 8; l++) fold(B[l], 7, c, R, buf + l * 128 * R);
#endif
    for (int l = 0; l < 8; l++) tfft(buf + l * 128 * R, R, 7, 0, B[l] << 7);
  }
  void lanes(const u32 *B, v8 &st) const {
    int vb = s.vb();
    for (int l = 0; l < 8; l++)
      if (s.bin)
        st[l] = B[l] << 7;
      else {
        u32 v1 = B[l] & ((1 << vb) - 1), tp = B[l] >> vb;
        st[l] = (((tp >> s.tb) - s.off) & 63) << 19 | (tp & ((1 << s.tb) - 1)) << 18 | (dg5(v1, 3) & 0x3ffff);
      }
  }
  void put(u32 B, const v8 *D, int l) {
    int vb = s.vb();
    u32 v1 = B & ((1 << vb) - 1), tp = (B >> vb) - (s.off << s.tb);
    K *u = U(tp, 0, v1);
    u[0] = b2w(D[0][l] | (K)D[1][l] << 64);
    u[1] = b2w(D[2][l] | (K)D[3][l] << 64);
  }
  void commit(const Shape &sh, const K *a, K *tops) {
    s = sh;
    if ((s.nblk() > 1 && s.nrow % 8) || s.k < 128) DIE("rows");
    if (!ck) ck = balloc<K>(8192 * 32);
    pool.run(16, [&](int id, int) {
      for (int c = 0; c < s.nblk(); c++) {
        int R = chunkR(c);
        K *d = (K *)chunk(c);
        for (int i = id * s.k / 16; i < (id + 1) * s.k / 16; i++)
          for (int r = 0; r < R; r++)
#ifdef FASTP
            d[i * R + r] = w2b(a[i * s.rs + 8 * c + r]);
#else
   d[i*R+r]=a[i*s.rs+8*c+r];
#endif
      }
    });
    nup = 0;
    for (int n = s.nv(); n; n /= s.ar()) nup += n;
    up.assign(2 * (size_t)nup * s.ntop(), 0);
    int vb = s.vb(), nb = s.nblk();
    K **tb_ = TBUF;
    static v8 *ts_[64];
    for (int t = 0; t < pool.n; t++)
      if (!tb_[t]) tb_[t] = balloc<K>(4096 * 12), ts_[t] = balloc<v8>(4 * 512);
    if (s.k > 1024 && vb >= 5) {
      int per = 1 << (vb - 5);
      pool.run(s.ntop() * per, [&](int id, int th) {
        K *buf = tb_[th];
        v8 *S = ts_[th];
        u32 C = ((s.off << s.tb) * per) + id, B0 = C << 5;
        int v0 = B0 & ((1 << vb) - 1);
        for (int c = 0; c < nb; c++) {
          int R = chunkR(c);
          fold(C, 12, c, R, buf);
          tfft(buf, R, 12, 10, C << 12);
          for (int g = 0; g < 4; g++) {
            int lv = s.nv() - v0 - 8 * g;
            if (lv <= 0) break;
            int live = lv >= 8 ? 255 : (1 << lv) - 1;
            K *b = buf + g * 1024 * R;
            u32 B[8];
            for (int l = 0; l < 8; l++) B[l] = B0 + 8 * g + l;
            tfft(b, R, 10, 8, B[0] << 7);
            for (int l = 0; l < 8 && l < lv; l += 2) {
              tfft(b + l * 128 * R, R, 8, 6, B[l] << 7);
              for (int e = 0; e < 4; e++) tfft(b + (l * 128 + e * 64) * R, R, 6, 0, B[l] << 7 | e << 6);
            }
            v8 st;
            lanes(B, st);
            cols(b, R, c, st, S + g * 512, live);
            if (c == nb - 1) {
              nodes(S + g * 512, st, live);
              for (int l = 0; l < 8 && l < lv; l++) put(B[l], S + g * 512, l);
            }
          }
        }
      });
    } else {
      int tot = s.ntop() * s.nv();
      pool.run((tot + 7) / 8, [&](int id, int th) {
        u32 B[8];
        int lv = std::min(8, tot - 8 * id);
        for (int l = 0; l < 8; l++) {
          int i = 8 * id + std::min(l, lv - 1);
          B[l] = ((s.off << s.tb) + i / s.nv()) << vb | i % s.nv();
        }
        v8 st;
        lanes(B, st);
        v8 *S = ts_[th];
        for (int c = 0; c < nb; c++) {
          eval8(B, c, tb_[th]);
          cols(tb_[th], chunkR(c), c, st, S, (1 << lv) - 1);
        }
        nodes(S, st, (1 << lv) - 1);
        for (int l = 0; l < lv; l++) put(B[l], S, l);
      });
    }
    pool.run(s.ntop(), [&](int tp, int) {
      if (s.bin)
        for (int l = 0, n = s.nv() / 2; l < s.d1; l++, n /= 2)
          for (int i = 0; i < n; i++) {
            K x[10] = {};
            memcpy(x, U(tp, l, 2 * i), 64);
            hash1(x, s.btn(8 + l, (tp + s.off) << s.ib()) | i, 2, U(tp, l + 1, i));
          }
      else
        for (int l = 0, n = s.nv() / 5; l < s.d1; l++, n /= 5)
          for (int i = 0; i < n; i++)
            hash1(U(tp, l, 5 * i), s.tag(nb + 3 + l, tp >> s.tb) | (tp & ((1 << s.tb) - 1)) << 18 | dg5(i, 4 + l), 2,
                  U(tp, l + 1, i));
      memcpy(tops + 2 * tp, U(tp, s.d1, 0), 32);
    });
  }
  // openings: for query q (stratum q) with index bits ix = top<<(7+vb) | v1<<7 | v0: column, then 4 siblings a level
  void open(const u32 *ix, vector<vector<K>> &out) {
    auto lg = logf_;
    logf_ = 0;
    int vb = s.vb(), nb = s.nblk();
    out.assign(s.t, {});
    pool.run((s.t + 7) / 8, [&](int id, int) {
      vector<K> bv(8 * 128 * 12);
      K *buf = bv.data();
      v8 S[512], kp[1024], st;
      int A = s.ar();
      u32 B[8];
      int lv = std::min(8, s.t - 8 * id);
      for (int l = 0; l < 8; l++) {
        int q = 8 * id + std::min(l, lv - 1);
        B[l] = ((q + s.off) << (s.tb + vb)) | ix[q] >> 7;
      }
      lanes(B, st);
      for (int l = 0; l < lv; l++) out[8 * id + l].assign(s.nrow, 0);
      for (int c = 0; c < nb; c++) {
        int R = chunkR(c);
        eval8(B, c, buf);
        for (int l = 0; l < lv; l++)
          for (int j = 0; j < 10; j++) {
            int r = s.rowof(c, j);
            if (r >= 0) out[8 * id + l][r] = b2w(buf[(l * 128 + (ix[8 * id + l] & 127)) * R + j]);
          }
        cols(buf, R, c, st, S, 0);
      }
      nodes(S, st, 0, kp);
      for (int l = 0; l < lv; l++) {
        int q = 8 * id + l, v = swp(ix[q] & 127);
        auto &o = out[q];
        const v8 *p = kp;
        for (int n = s.bin ? 128 : 125; n > 1; p += 4 * n, n /= A, v /= A)
          for (int d = 0; d < A; d++)
            if (d != v % A) {
              const v8 *e = p + 4 * (v - v % A + d);
              o.push_back(b2w(e[0][l] | (K)e[1][l] << 64));
              o.push_back(b2w(e[2][l] | (K)e[3][l] << 64));
            }
        v = ix[q] >> 7 & ((1 << vb) - 1);
        int tp = q << s.tb | ix[q] >> (7 + vb);
        for (int L = 0; L < s.d1; L++, v /= A)
          for (int d = 0; d < A; d++)
            if (d != v % A) {
              K *e = U(tp, L, v - v % A + d);
              o.push_back(e[0]);
              o.push_back(e[1]);
            }
      }
      explicit_bzero(buf, 16 * bv.size());
    });
    logf_ = lg;
  }
};
