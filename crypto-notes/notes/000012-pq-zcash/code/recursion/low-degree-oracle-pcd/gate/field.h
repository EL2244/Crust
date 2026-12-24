// field.h: scalar fields (polynomial basis and byte tower), Cantor basis, Keccak constants
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef uint8_t u8;
typedef unsigned __int128 u128;
#define AI static inline __attribute__((always_inline))
#define NI static __attribute__((noinline))
#define UN _Pragma("GCC unroll 32")
#define RS __restrict
static void *big(size_t n) {
  n = (n + (2 << 20) - 1) & ~(size_t)((2 << 20) - 1);
  u8 *p = (u8 *)mmap(0, n + (2 << 20), 3, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == (u8 *)-1) {
    puts("mmap");
    exit(1);
  }
  p = (u8 *)(((u64)p + (2 << 20) - 1) & ~(u64)((2 << 20) - 1));
  madvise(p, n, MADV_HUGEPAGE);
  return p;
}
// K = F2[x]/(x^128+x^7+x^2+x+1)
AI u128 kmul(u128 a, u128 b) {
  __m128i x = (__m128i)a, y = (__m128i)b, r = _mm_set_epi64x(0, 0x87);
  __m128i l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 0x11),
          m = _mm_xor_si128(_mm_clmulepi64_si128(x, y, 1), _mm_clmulepi64_si128(x, y, 0x10));
  m = _mm_xor_si128(m, _mm_clmulepi64_si128(h, r, 1));
  l = _mm_xor_si128(l, _mm_clmulepi64_si128(h, r, 0));
  l = _mm_xor_si128(l, _mm_slli_si128(m, 8));
  return (u128)_mm_xor_si128(l, _mm_clmulepi64_si128(m, r, 1));
}
static u128 kpow(u128 a, u128 e) {
  u128 r = 1;
  for (; e; e >>= 1, a = kmul(a, a))
    if (e & 1) r = kmul(r, a);
  return r;
}
static u128 kinv(u128 a) { return kpow(a, ~(u128)1); }
static void minv128(const u128 *col, u128 *inv) {
  u128 a[128], b[128];
  for (int i = 0; i < 128; i++) a[i] = col[i], b[i] = (u128)1 << i; // col[i]=image of e_i
  for (int r = 0; r < 128; r++) {
    int p = r;
    while (p < 128 && !((a[p] >> r) & 1)) p++;
    if (p == 128) {
      puts("singular");
      exit(1);
    }
    u128 t = a[p];
    a[p] = a[r];
    a[r] = t;
    t = b[p];
    b[p] = b[r];
    b[r] = t;
    for (int i = 0; i < 128; i++)
      if (i != r && ((a[i] >> r) & 1)) a[i] ^= a[r], b[i] ^= b[r];
  }
  for (int i = 0; i < 128; i++) inv[i] = b[i];
}
static u128 ASI[128];
static u128 lin(const u128 *m, u128 a) {
  u128 r = 0;
  for (int i = 0; a; i++, a >>= 1)
    if (a & 1) r ^= m[i];
  return r;
}
// x^2+x=c, bit 0 clear
static u128 as_root(u128 c) {
  u128 x = lin(ASI, c) & ~(u128)1;
  if ((kmul(x, x) ^ x) != c) {
    puts("no root");
    exit(1);
  }
  return x;
}
// tower: GF(256) (0x11b); y1^2=y1+KA; y2^2=y2+c2; y3^2=y3+c3; y4^2=y4+c4; byte p = coefficient of prod y_(i+1)^(bit i
// of p) SG=1/KA, c2=SG y1, c3=SG(y1+1)y2, c4=SG(y1+1)(y2+1)y3
static u8 GM[256][256], KA, SG;
static u64 MM[256];
static u128 T2P[128], P2T[128], CAN[128], CANT[128];
static u128 T2Pb[16][256], P2Tb[16][256];
AI u128 tb(const u128 (*t)[256], u128 a) {
  u128 r = 0;
  UN for (int i = 0; i < 16; i++)
    r ^= t[i][(u8)(a >> (8 * i))];
  return r;
}
AI u128 t2p(u128 a) { return tb(T2Pb, a); }
AI u128 p2t(u128 a) { return tb(P2Tb, a); }
static u128 tmul(u128 a, u128 b) { return p2t(kmul(t2p(a), t2p(b))); }
AI u16 emul(u16 a, u16 b) {
  u8 a0 = a, a1 = a >> 8, b0 = b, b1 = b >> 8, p0 = GM[a0][b0];
  return (p0 ^ GM[KA][GM[a1][b1]]) | (u16)(p0 ^ GM[a0 ^ a1][b0 ^ b1]) << 8;
}
static u64 mcols(const u8 *c) {
  u64 m = 0;
  for (int i = 0; i < 8; i++) {
    u8 row = 0;
    for (int k = 0; k < 8; k++) row |= ((c[k] >> i) & 1) << k;
    m |= (u64)row << (8 * (7 - i));
  }
  return m;
}
static u128 omega(u64 j) {
  u128 r = 0;
  for (int i = 0; j; i++, j >>= 1)
    if (j & 1) r ^= CAN[i];
  return r;
}
static u128 omegat(u64 j) {
  u128 r = 0;
  for (int i = 0; j; i++, j >>= 1)
    if (j & 1) r ^= CANT[i];
  return r;
}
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
// B[X+5Y] comes from lane SRC(X,Y)=x+5y with y=X, x=(X+3Y)%5
#define SRC(X, Y) ((((X) + 3 * (Y)) % 5) + 5 * (X))
static void fld_init() {
  static int done;
  if (done) return;
  done = 1;
  for (int a = 0; a < 256; a++)
    for (int b = 0; b < 256; b++) {
      u8 r = 0, x = a, y = b;
      while (y) {
        if (y & 1) r ^= x;
        x = (x << 1) ^ ((x & 0x80) ? 0x1b : 0);
        y >>= 1;
      }
      GM[a][b] = r;
    }
  for (int a = 0; a < 256; a++) {
    u8 c[8];
    for (int k = 0; k < 8; k++) c[k] = GM[a][1 << k];
    MM[a] = mcols(c);
  }
  auto tr = [](u8 t) {
    u8 s = 0;
    for (int i = 0; i < 8; i++) {
      s ^= t;
      t = GM[t][t];
    }
    return s;
  };
  for (int a = 2; a < 256 && !KA; a++) {
    int b = 1;
    while (GM[a][b] != 1) b++;
    if (tr(a) == 1 && tr(b) == 1) KA = a, SG = b;
  }
  {
    u128 c[128];
    for (int i = 1; i < 128; i++) {
      u128 x = (u128)1 << i;
      c[i] = kmul(x, x) ^ x;
    }
    c[0] = (u128)1 << 121;
    minv128(c, ASI);
  } // x^121 has trace 1
  CAN[0] = 1;
  for (int i = 1; i < 128; i++) CAN[i] = as_root(CAN[i - 1]);
  u128 g = 0;
  for (int j = 2; j < 256 && !g; j++) {
    u128 a = omega(j), a2 = kmul(a, a), a4 = kmul(a2, a2);
    if ((kmul(a4, a4) ^ a4 ^ kmul(a2, a) ^ a ^ 1) == 0) g = a;
  }
  T2P[0] = 1;
  for (int i = 1; i < 8; i++) T2P[i] = kmul(T2P[i - 1], g);
  u128 s = lin(T2P, SG), y[4];
  y[0] = as_root(lin(T2P, KA));
  y[1] = as_root(kmul(s, y[0]));
  y[2] = as_root(kmul(kmul(s, y[0] ^ 1), y[1]));
  y[3] = as_root(kmul(kmul(kmul(s, y[0] ^ 1), y[1] ^ 1), y[2]));
  for (int l = 0; l < 4; l++)
    for (int i = 0; i < (8 << l); i++) T2P[(8 << l) + i] = kmul(T2P[i], y[l]);
  minv128(T2P, P2T);
  for (int i = 0; i < 16; i++)
    for (int a = 0; a < 256; a++) T2Pb[i][a] = lin(T2P + 8 * i, a), P2Tb[i][a] = lin(P2T + 8 * i, a);
  for (int i = 0; i < 128; i++) CANT[i] = p2t(CAN[i]);
}
// reference: nl quadratic layers then the linear step, over K in the polynomial basis; wire 64*lane+z
static void ref_lin(const u128 *A, u128 *B) {
  static thread_local u128 C[320];
  for (int i = 0; i < 320; i++) C[i] = A[i] ^ A[i + 320] ^ A[i + 640] ^ A[i + 960] ^ A[i + 1280];
  for (int Y = 0; Y < 5; Y++)
    for (int X = 0; X < 5; X++) {
      int s = SRC(X, Y), x = s % 5;
      for (int z = 0; z < 64; z++)
        B[64 * (X + 5 * Y) + ((z + RHO[s]) & 63)] =
            A[64 * s + z] ^ C[64 * ((x + 4) % 5) + z] ^ C[64 * ((x + 1) % 5) + ((z - 1) & 63)];
    }
}
static void ref_round(u128 *A, u64 rc) {
  static thread_local u128 B[1600];
  ref_lin(A, B);
  for (int i = 0; i < 25; i++) {
    const u128 *b = B + 64 * (i / 5 * 5 + (i + 1) % 5), *c = B + 64 * (i / 5 * 5 + (i + 2) % 5);
    for (int z = 0; z < 64; z++) A[64 * i + z] = B[64 * i + z] ^ kmul(b[z] ^ 1, c[z]);
  }
  for (int z = 0; z < 64; z++) A[z] ^= (rc >> z) & 1;
}
static const u8 SRCT[25] = {SRC(0, 0), SRC(1, 0), SRC(2, 0), SRC(3, 0), SRC(4, 0), SRC(0, 1), SRC(1, 1),
                            SRC(2, 1), SRC(3, 1), SRC(4, 1), SRC(0, 2), SRC(1, 2), SRC(2, 2), SRC(3, 2),
                            SRC(4, 2), SRC(0, 3), SRC(1, 3), SRC(2, 3), SRC(3, 3), SRC(4, 3), SRC(0, 4),
                            SRC(1, 4), SRC(2, 4), SRC(3, 4), SRC(4, 4)};
static u128 EPC[7];
AI u64 rol(u64 a, int r) { return r ? (a << r) | (a >> (64 - r)) : a; }
static void blin(const u64 *A, u64 *B) {
  u64 C[5];
  UN for (int x = 0; x < 5; x++)
    C[x] = A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20];
  UN for (int i = 0; i < 25; i++) {
    const int q = SRC(i % 5, i / 5), x = q % 5;
    B[i] = rol(A[q] ^ C[(x + 4) % 5] ^ rol(C[(x + 1) % 5], 1), RHO[q]);
  }
}
static void bstep(u64 *B, u64 rc) {
  u64 A[25];
  UN for (int i = 0; i < 25; i++)
    A[i] = B[i] ^ (~B[i / 5 * 5 + (i + 1) % 5] & B[i / 5 * 5 + (i + 2) % 5]);
  A[0] ^= rc;
  blin(A, B);
}
static void bload(const u8 *x, int mb, int dom, u64 *B) {
  u64 A[25] = {};
  memcpy(A, x, mb);
  ((u8 *)A)[mb] = dom;
  ((u8 *)A)[167] ^= 0x80;
  blin(A, B);
}
static u128 EPS[256];
static void eps_init() {
  EPC[0] = CAN[1];
  EPC[1] = CAN[2];
  EPC[2] = CAN[4];
  for (int i = 0; i < 4; i++) EPC[3 + i] = T2P[8 << i];
  for (int k = 0; k < 256; k++) {
    int l = k >> 6, u = k & 31;
    u128 e = 1;
    for (int i = 0; i < 2; i++)
      if (l >> i & 1) e = kmul(e, EPC[i]);
    for (int i = 0; i < 5; i++)
      if (u >> i & 1) e = kmul(e, EPC[2 + i]);
    EPS[k] = e;
  }
}
static void bpack(const u64 *y, int nq, u128 *v) {
  for (int j = 0; j < 2 * nq; j++) {
    u128 s = 0;
    for (int l = 0; l < 4; l++)
      for (u32 b = y[4 * (j >> 1) + l] >> (32 * (j & 1)); b; b &= b - 1) s ^= EPS[64 * l + __builtin_ctz(b)];
    v[j] = s;
  }
}
// scalar transforms over K (polynomial basis)
static u128 *OM;
static void om_init() {
  if (OM) return;
  OM = (u128 *)big(16 << 16);
  OM[0] = 0;
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < (1 << i); j++) OM[(1 << i) + j] = OM[j] ^ CAN[i];
}
AI u128 om(u64 a) { return a >> 16 ? OM[a & 65535] ^ omega(a & ~65535ULL) : OM[a]; }
static void kfft(u128 *a, long s, int k, u64 q, int inv) {
  for (int j = 0; j < k; j++) {
    int l = inv ? j : k - 1 - j;
    for (long b = 0; b < (1L << k); b += 2L << l) {
      u128 t = om((q + b) >> l);
      for (long i = b; i < b + (1L << l); i++) {
        u128 &x = a[i * s], &y = a[(i + (1L << l)) * s];
        if (inv) y ^= x;
        if (t) x ^= kmul(t, y);
        if (!inv) y ^= x;
      }
    }
  }
}
static void kitft(u128 *a, long s, int k, u64 q, long n) {
  if (!n) return;
  if (n == 1L << k) {
    kfft(a, s, k, q, 1);
    return;
  }
  long h = 1L << (k - 1);
  u128 t = om(q >> (k - 1)), *b = a + h * s;
  if (n >= h) {
    kfft(a, s, k - 1, q, 1);
    for (long i = n - h; i < h; i++) b[i * s] ^= a[i * s];
    kitft(b, s, k - 1, q + h, n - h);
    for (long i = 0; i < h; i++) b[i * s] ^= a[i * s], a[i * s] ^= kmul(t, b[i * s]);
  } else {
    for (long i = n; i < h; i++) a[i * s] ^= kmul(t, b[i * s]);
    kitft(a, s, k - 1, q, n);
    for (long i = 0; i < h; i++) a[i * s] ^= kmul(t, b[i * s]);
  }
}
static void refF(const u128 *Z, int mb, int dom, int nl, int nq, u128 *F) {
  static thread_local u128 A[1600], B[1600];
  memset(A, 0, sizeof A);
  memcpy(A, Z, 128 * mb);
  for (int i = 0; i < 8; i++) A[8 * mb + i] = (dom >> i) & 1;
  A[1343] ^= 1;
  for (int r = 0; r < nl; r++) ref_round(A, RC24[12 + r]);
  ref_lin(A, B);
  for (int j = 0; j < 2 * nq; j++) F[j] = 0;
  for (int k = 0; k < 256 * nq; k++) F[2 * (k >> 8) + ((k >> 5) & 1)] ^= kmul(EPS[k & 255], B[k]);
}
static void lagr(int R, u128 t, u128 *L) {
  static thread_local int cR;
  static thread_local u128 c[256];
  if (cR != R) {
    cR = R;
    for (int r = 0; r < R; r++) {
      u128 d = 1;
      for (int s = 0; s < R; s++)
        if (s != r) d = kmul(d, OM[s] ^ OM[r]);
      c[r] = kinv(d);
    }
  }
  u128 a = 1;
  for (int r = 0; r < R; r++) L[r] = a, a = kmul(a, t ^ OM[r]);
  a = 1;
  for (int r = R - 1; r >= 0; r--) L[r] = kmul(kmul(L[r], a), c[r]), a = kmul(a, t ^ OM[r]);
}
static u128 peval(const u128 *p, long n, u128 t) {
  long N = 2;
  while (N < n) N *= 2;
  u128 *a = (u128 *)aligned_alloc(64, 16 * N + 64);
  memset(a, 0, 16 * N);
  memcpy(a, p, 16 * n);
  for (; N > 1; N /= 2, t = kmul(t, t) ^ t)
    for (long i = 0; i < N / 2; i++) a[i] = a[2 * i] ^ kmul(t, a[2 * i + 1]);
  u128 r = a[0];
  free(a);
  return r;
}
