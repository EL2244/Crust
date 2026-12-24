// a call takes 32 lanes = 64 symbols of GF(2^32); leaf = 2^FB0 calls; NW weights; G = BLAKE3, or SHA-256 on foreign ranks
#include "interface.h"
#include "blake3.h"
// -DORACLE names a header that replaces the hashes of columns and nodes, the choice of positions and the Merkle paths.
#ifdef ORACLE
#include ORACLE
#else
#define COLUMN_END(cv, l, i, bytes)
#define COUNT(l, q) \
  while (q % (nco[l] >> tz[l])) q++;
#define TAIL(on)
#endif
#define PCH CH
#define PLC LCP
#define QM 1280
#ifndef FB0
#define FB0 2 // leaf = 2^FB0 calls
#endif
#define NA0 (1 << FB0)
#define SL (4 * NA0)
#define RPT (64 / NA0)
#define LF0 (64 * SL)
#define UN _Pragma("GCC unroll 16")
#define AF(x, m) _mm512_gf2p8affine_epi64_epi8(x, m, 0)
#define BQ _mm512_set1_epi64
#define BF _mm512_broadcast_i32x4
#define ZV _mm512_setzero_si512()
static int RH_[8];
static int LN, LB, P2, NLV, fb[8], lr[8], tq[8], gq[8], gf[8], lk[8],
    nco[8]; // level l: leaf 2^fb, nco cosets of 2^lk points
static __thread V *TB
, *WK;
static V *E0, *N0, PM, TV[7][4];
static u8 *NH[8];
static F *EL[8], *DT, *AT, *D2, *A2, *SB, TF[128];
static u64 TW[4][256][4], M1[256], MC[256][4], MD[256][4], HT[16384][8];
double pc_tm[12];
long pc_by[8];
static __thread V *EB, *NB;
static int tz[8], NP[8];
extern int tr_gx;
F pc_xi[6], pc_s32[32];
const F *pc_s;
#define PM_ 14
static F ETA[8][PM_][40], AL[8][PM_], PD[PM_], PCF[8][PM_], PT[PM_][256], GV[48];
static int G0[8];
AI F om(u32 x) {
  return fx(WF[x & 65535], fx(x >> 16 & 1 ? CB[16] : F0, x >> 17 ? ({
                                F r = F0;
                                for (int i = 17; i < 32 && x >> i; i++)
                                  if (x >> i & 1) r = fx(r, CB[i]);
                                r;
                              })
                                                                 : F0));
}
AI void tw(u32 x, V *t) {
  UN for (int j = 0; j < 4; j++) t[j] =
      BQ(TW[0][x & 255][j] ^ TW[1][x >> 8 & 255][j] ^ TW[2][x >> 16 & 255][j] ^ TW[3][x >> 24][j]);
}
#define B1(u, v, t) \
  u = vx(u, AF(v, t)); \
  v = vx(v, u);
#define B2(u, v, t) \
  (u)[0] = vx3((u)[0], AF((v)[0], (t)[0]), AF((v)[1], (t)[1])); \
  (u)[1] = vx3((u)[1], AF((v)[0], (t)[2]), AF((v)[1], (t)[3])); \
  (v)[0] = vx((v)[0], (u)[0]); \
  (v)[1] = vx((v)[1], (u)[1]);
// u+=t v; v+=u in GF(2^32): t=t0+t1 theta, t0 matrices t[4], t1=omega(h)
AI void b4(V *u, V *v, const V *t, u32 h) {
  V a[4], b[4];
  UN for (int i = 0; i < 4; i++) a[i] = u[i], b[i] = v[i];
  if (h > 255) {
    const u64 *q = HT[h];
    V y = vx(b[0], b[2]), z = vx(b[1], b[3]);
    a[0] = vx3(a[0], AF(b[2], BQ(q[0])), AF(b[3], BQ(q[1])));
    a[1] = vx3(a[1], AF(b[2], BQ(q[2])), AF(b[3], BQ(q[3])));
    a[2] = vx3(a[2], AF(y, BQ(q[4])), AF(z, BQ(q[5])));
    a[3] = vx3(a[3], AF(y, BQ(q[6])), AF(z, BQ(q[7])));
  } else if (h) {
    V m = BQ(M1[h]);
    a[0] = vx3(a[0], AF(b[2], BQ(MC[h][0])), AF(b[3], BQ(MC[h][1])));
    a[1] = vx3(a[1], AF(b[2], BQ(MC[h][2])), AF(b[3], BQ(MC[h][3])));
    a[2] = vx(a[2], AF(vx(b[0], b[2]), m));
    a[3] = vx(a[3], AF(vx(b[1], b[3]), m));
  }
  B2(a, b, t)
  B2(a + 2, b + 2, t)
  UN for (int i = 0; i < 4; i++) u[i] = a[i], v[i] = b[i];
}
// one layer on 2c rows of 8 V (w used), twiddle index x
static void r2(V *p, long c, u32 x, int w) {
  V t[4];
  tw(x, t);
  long s = 8 * c;
  if (x < 256) {
    for (long j = 0; j < s; j += 8)
      for (int k = 0; k < w; k++) {
        V a = p[j + k], b = p[j + k + s];
        B1(a, b, t[0])
        p[j + k] = a;
        p[j + k + s] = b;
      }
  } else
    for (long j = 0; j < s; j += 8)
      for (int k = 0; k < w; k += 4) b4(p + j + k, p + j + k + s, t, x >> 16);
}
// two layers on 4c rows; x = twiddle index of the upper layer
static void r4(V *p, long c, u32 x, int w) {
  long s = 8 * c;
  V t[3][4];
  tw(x, t[0]);
  tw(2 * x, t[1]);
  tw(2 * x + 2, t[2]);
  if (2 * x + 2 > 65535) {
    for (long j = 0; j < s; j += 4) {
      V y[16];
      UN for (int i = 0; i < 16; i++) y[i] = p[j + i / 4 * s + i % 4];
      b4(y, y + 8, t[0], x >> 16);
      b4(y + 4, y + 12, t[0], x >> 16);
      b4(y, y + 4, t[1], x >> 15);
      b4(y + 8, y + 12, t[2], x >> 15);
      UN for (int i = 0; i < 16; i++) p[j + i / 4 * s + i % 4] = y[i];
    }
    return;
  }
  if (2 * x + 2 < 256)
    for (long j = 0; j < s; j += 8)
      for (int k = 0; k < w; k++) {
        V *q = p + j + k, a = q[0], b = q[s], e = q[2 * s], d = q[3 * s];
        B1(a, e, t[0][0])
        B1(b, d, t[0][0])
        B1(a, b, t[1][0])
        B1(e, d, t[2][0])
        q[0] = a;
        q[s] = b;
        q[2 * s] = e;
        q[3 * s] = d;
      }
  else
    for (long j = 0; j < s; j += 8)
      for (int k = 0; k < w; k += 2) {
        V *q = p + j + k, a[2] = {q[0], q[1]}, b[2] = {q[s], q[s + 1]}, e[2] = {q[2 * s], q[2 * s + 1]},
          d[2] = {q[3 * s], q[3 * s + 1]};
        B2(a, e, t[0])
        B2(b, d, t[0])
        B2(a, b, t[1])
        B2(e, d, t[2])
        UN for (int i = 0; i < 2; i++) q[i] = a[i], q[s + i] = b[i], q[2 * s + i] = e[i], q[3 * s + i] = d[i];
      }
}
// 2^k rows, first row index a (in units where row bit 0 is layer 0), down to blocks of 2^lo rows
static void rec(V *p, int k, u32 a, int w, int lo) {
  if (k <= lo) return;
  if ((k - lo) & 1) {
    r2(p, 1L << (k - 1), a >> (k - 1), w);
    for (int i = 0; i < 2; i++) rec(p + ((8L * i) << (k - 1)), k - 1, a + (i << (k - 1)), w, lo);
  } else {
    r4(p, 1L << (k - 2), a >> (k - 1), w);
    for (int i = 0; i < 4; i++) rec(p + ((8L * i) << (k - 2)), k - 2, a + (i << (k - 2)), w, lo);
  }
}
AI void t8(V *a) {
  V b[8], c[8];
  UN for (int i = 0; i < 8; i += 2) {
    b[i] = _mm512_unpacklo_epi64(a[i], a[i + 1]);
    b[i + 1] = _mm512_unpackhi_epi64(a[i], a[i + 1]);
  }
  UN for (int h = 0; h < 8; h += 4) UN for (int i = 0; i < 2; i++) {
    c[h + i] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0x88);
    c[h + i + 2] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0xdd);
  }
  UN for (int i = 0; i < 4; i++) {
    a[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88);
    a[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
  }
}
#define BS (((8L * SL) << P2) + 72)
#define EP(row, s) (EB + ((row) >> P2) * BS + (((long)(s)) << P2) * 8 + ((row) & ((1 << P2) - 1)) * 8)
static V PK;
static F inv[128];
double pc_bits;
F *pc_sl, pc_key[40]; // salts (5 words a column), Hankel key
AI V cs1(long x, int i) {
  V l = ZV, h = l, e = l;
  UN for (int k = 0; k < 5; k++) {
    V a = VL(pc_key + i + k), b = BF(pc_sl[5 * x + k]);
    l = vx(l, _mm512_clmulepi64_epi128(a, b, 0));
    h = vx(h, _mm512_clmulepi64_epi128(a, b, 17));
    e = vx3(e, _mm512_clmulepi64_epi128(a, b, 1), _mm512_clmulepi64_epi128(a, b, 16));
  }
  return vred(vx(l, _mm512_bslli_epi128(e, 8)), vx(h, _mm512_bsrli_epi128(e, 8)));
}
// block s of 16 columns x, x+8, ..: words 4s.. of (Ts | s | 0) xored into m
static void cs16(V *m, long x, int s) {
  V r[16], t[16];
  for (int l = 0; l < 16; l++, x += 8)
    r[l] = s < 8   ? cs1(x, 4 * s)
           : s < 9 ? _mm512_mask_loadu_epi64(cs1(x, 32), 0xfc, pc_sl + 5 * x - 1)
                   : _mm512_maskz_loadu_epi64(15, pc_sl + 5 * x + 3);
  b3t16((u8 *)r, 64, t);
  UN for (int i = 0; i < 16; i++) m[i] = vx(m[i], t[i]);
}
#if FORM == 4
static F *EP_;
#else
static V *EP_;
#endif
F *pc_P;
static F PP_[PM_];
void (*pc_kap)(F *);
static void encp(void);
#ifndef HP
#define HP(w, o, l, ht, i) \
  { \
    V k_[8]; \
    gk16(k_, (l) | (ht) << 8, i); \
    G16(k_, w, KN_K, 0, o, 0); \
  }
#endif
#define IX(i) _mm512_add_epi32(IOTA16, _mm512_set1_epi32(i))
static void top(const u8 *p, int n, u8 *o, int l) {
  if (n != 1) abort();
  memcpy(o, p, 32);
}
// -DSEAL with FORM 4: the block proof's hash on a table without mask, salts or column key
#if FORM == 4 && !defined SEAL
#define IF_MASK(...) __VA_ARGS__
#define NOT_MASK(...)
#else
#define IF_MASK(...)
#define NOT_MASK(...) __VA_ARGS__
#endif
#if FORM == 4
#include "block_hash.h"
#else
static void up(u8 *nh, long n, int lev, int lv) {
  int ht = lv ? 0 : 3;
  V w[16], o[16], t[16];
  for (; lev > 0; lev--, nh += 32 * n, n /= 2) {
    u8 *d = nh + 32 * n;
    ht++;
    _Pragma("omp parallel for private(w,o,t) if(n>4096)")
    for (long i = 0; i < n / 2; i += 16) {
      b3t16(nh + 64 * i, 64, w);
      HP(w, o, lv, ht, IX(i))
      b3t16((u8 *)o, 64, t);
      for (int l = 0; l < 16 && i + l < n / 2; l++) memcpy(d + 32 * (i + l), t + l, 32);
    }
  }
}
#endif
static u8 *toplev(int l) {
  u8 *p = NH[l];
  int k = l ? lk[l] : LB;
  long n = (long)nco[l] << k;
  for (k += tz[l]; k > 0; k--, n /= 2) p += 32 * n;
  return p;
}
static long QK[QM];
static int nqk;
static int keep; // hold the whole first codeword in memory instead of recomputing the opened parts (KEEP=1)
static void sel(long bk) {
  if (keep) return;
  int i = 0;
  while (QK[i] != bk)
    if (++i >= nqk) abort();
  EB = E0 + (i - bk) * BS;
  NB = N0 + (i - bk) * (7L << P2);
}
static void node(int l, int lev, long i, u8 *o) {
  if (!l) {
    if (lev < 3) {
      long row = i >> (3 - lev);
      sel(row >> P2);
      int j = (lev ? lev == 1 ? 8 : 12 : 0) + (i & ((8 >> lev) - 1));
      NOT_BLOCK(for (int w = 0; w < 8; w++)((u32 *)o)[w] = ((u32 *)(NB + ((row >> 4) * 14 + j) * 8 + w))[row & 15];)
      IF_BLOCK(for (int w = 0; w < 4; w++)((u64 *)o)[w] = ((u64 *)(NB + ((row >> 3) * 14 + j) * 4 + w))[row & 7];)
      return;
    }
    lev -= 3;
  }
  u8 *p = NH[l];
  long n = (long)nco[l] << (l ? lk[l] : LB);
  for (; lev > 0; lev--, n /= 2) p += 32 * n;
  memcpy(o, p + 32 * i, 32);
}
#define CP (1 << PLC)
#define NI static __attribute__((noinline))
#define U64 _Pragma("GCC unroll 64")
static __thread u64 T4[2 * CP][4];
AI void topr(const V *q, long qs, V *o, long st) {
  V a[CP];
  U64 for (int i = 0; i < CP; i++) a[i] = i < PCH ? q[i * qs] : ZV;
  U64 for (int k = PLC - 1; k >= 0; k--) U64 for (int s = 0; s < CP; s += 2 << k)
      U64 for (int i = s; i < s + (1 << k); i++) {
    int j = i + (1 << k);
    {
      a[i] = vx(a[i], AF(a[j], BQ(T4[(CP + s) >> (k + 1)][0])));
      a[j] = vx(a[j], a[i]);
    }
  }
  U64 for (int i = 0; i < CP; i++) o[i * st] = a[i];
}
static __thread u64 TL[2048][4];
#define C2(i, j, t) \
  { \
    a[i] = vx3(a[i], AF(a[j], BQ((t)[0])), AF(b[j], BQ((t)[1]))); \
    b[i] = vx3(b[i], AF(a[j], BQ((t)[2])), AF(b[j], BQ((t)[3]))); \
    a[j] = vx(a[j], a[i]); \
    b[j] = vx(b[j], b[i]); \
  }
#define R8(n) \
  UN for (int i = 0; i < 4; i++) C2(i, i + 4, TL[n]) \
  UN for (int h = 0; h < 2; h++) UN for (int i = 0; i < 2; i++) C2(4 * h + i, 4 * h + i + 2, TL[2 * (n) + h]) \
  UN for (int h = 0; h < 4; h++) C2(2 * h, 2 * h + 1, TL[4 * (n) + h])
static void tl(u32 R, int k) {
  for (int j = 0; j < k; j++)
    for (int b = 0; b < 1 << j; b++) {
      u32 x = (R >> (k - 1 - j)) + 2 * b;
      *(__m256i_u *)TL[(1 << j) + b] = *(__m256i_u *)TW[0][x & 255] ^ *(__m256i_u *)TW[1][x >> 8 & 255];
    }
}
NI void last3(V *q, u32 x, const int w) {
  V m[3][4], bt[4];
  tw(2 * x, bt);
  UN for (int j = 0; j < 4; j++) m[0][j] = vx(bt[j], TV[0][j]);
  UN for (int i = 0; i < 4; i++) UN for (int v = 0; v < w; v += 4) b4(q + 8 * i + v, q + 8 * i + 32 + v, m[0], x >> 15);
  V b1[4], b2[4];
  tw(4 * x, b1);
  tw(8 * x, b2);
  UN for (int k = 0; k < 2; k++) {
    UN for (int j = 0; j < 4; j++) m[0][j] = vx(b1[j], TV[1 + k][j]), m[1][j] = vx(b2[j], TV[3 + 2 * k][j]),
                                   m[2][j] = vx(b2[j], TV[4 + 2 * k][j]);
    UN for (int v = 0; v < w; v += 4) {
      V a[16];
      UN for (int i = 0; i < 16; i++) a[i] = q[32 * k + i / 4 * 8 + v + i % 4];
      b4(a, a + 8, m[0], x >> 14);
      b4(a + 4, a + 12, m[0], x >> 14);
      b4(a, a + 4, m[1], x >> 13);
      b4(a + 8, a + 12, m[2], x >> 13);
      UN for (int i = 0; i < 16; i++) q[32 * k + i / 4 * 8 + v + i % 4] = a[i];
    }
  }
}
NI void mid8(V *p, int n, int w) {
  for (int l = 0; l < 8; l++)
    for (int v = 0; v < w; v += 2) {
      V a[8], b[8], *y = p + 8 * l + v;
      UN for (int i = 0; i < 8; i++) a[i] = y[64 * i], b[i] = y[64 * i + 1];
      R8(n)
      UN for (int i = 0; i < 8; i++) y[64 * i] = a[i], y[64 * i + 1] = b[i];
    }
}
NI void top8(V *p, int w) {
  for (int l = 0; l < 32; l++)
    for (int v = 0; v < w; v += 2) {
      V a[8], b[8], *y = p + 8 * l + v;
      UN for (int i = 0; i < 8; i++) a[i] = y[256 * i], b[i] = y[256 * i + 1],
                                     _mm_prefetch((char *)(y + 256 * i + 8), _MM_HINT_T0),
                                     _mm_prefetch((char *)(y + 256 * i + 9), _MM_HINT_T0);
      R8(1)
      UN for (int i = 0; i < 8; i++) y[256 * i] = a[i], y[256 * i + 1] = b[i];
    }
}
NI void top9(V *p, int w) {
  for (int l = 0; l < 64; l++)
    for (int v = 0; v < w; v += 2) {
      V a[8], b[8], *y = p + 8 * l + v;
      UN for (int i = 0; i < 8; i++) a[i] = y[512 * i], b[i] = y[512 * i + 1],
                                     _mm_prefetch((char *)(y + 512 * i + 8), _MM_HINT_T0),
                                     _mm_prefetch((char *)(y + 512 * i + 9), _MM_HINT_T0);
      R8(1)
      UN for (int i = 0; i < 8; i++) y[512 * i] = a[i], y[512 * i + 1] = b[i];
    }
}
NI void mid4(V *p, int n, int w) {
  for (int l = 0; l < 8; l++)
    for (int v = 0; v < w; v += 2) {
      V a[4], b[4], *y = p + 8 * l + v;
      UN for (int i = 0; i < 4; i++) a[i] = y[64 * i], b[i] = y[64 * i + 1];
      C2(0, 2, TL[n])
      C2(1, 3, TL[n])
      C2(0, 1, TL[2 * n])
      C2(2, 3, TL[2 * n + 1])
      UN for (int i = 0; i < 4; i++) y[64 * i] = a[i], y[64 * i + 1] = b[i];
    }
}
NI void low4(V *q, u32 x, const int w) {
  V m[3][4];
  tw(x >> 2, m[0]);
  UN for (int i = 0; i < 4; i++) UN for (int v = 0; v < w; v += 4) b4(q + 8 * i + v, q + 8 * i + 32 + v, m[0], x >> 18);
  UN for (int k = 0; k < 2; k++) {
    tw(x / 2 + 2 * k, m[0]);
    tw(x + 4 * k, m[1]);
    tw(x + 4 * k + 2, m[2]);
    UN for (int v = 0; v < w; v += 4) {
      V a[16];
      UN for (int i = 0; i < 16; i++) a[i] = q[32 * k + i / 4 * 8 + v + i % 4];
      b4(a, a + 8, m[0], x >> 17);
      b4(a + 4, a + 12, m[0], x >> 17);
      b4(a, a + 4, m[1], x >> 16);
      b4(a + 8, a + 12, m[2], x >> 16);
      UN for (int i = 0; i < 16; i++) q[32 * k + i / 4 * 8 + v + i % 4] = a[i];
    }
  }
}
NI void low8(V *q, int n, int w, int fast) {
  for (int v = 0; v < w; v += 2) {
    V a[8], b[8];
    UN for (int i = 0; i < 8; i++) a[i] = q[8 * i + v], b[i] = q[8 * i + v + 1];
    if (fast) {
      R8(n)
    }
    t8(a);
    t8(b);
    UN for (int i = 0; i < 8; i++) q[8 * i + v] = a[i], q[8 * i + v + 1] = b[i];
  }
}
NI void blk(long bk, int s, const int w) {
  V I0 = _mm512_slli_epi32(IOTA16, 1), I1 = _mm512_add_epi32(I0, _mm512_set1_epi32(1));
  long nb = 1L << P2;
  V *p0 = EP(bk << P2, s);
  int fast = (bk << P2) < 65536;
  int p8 = P2 == 8 && !(bk >> 11);
  if (p8)
    top8(p0, w);
  else if (P2 == 9 && !(bk >> 13))
    top9(p0, w);
  else
    rec(p0, P2, bk << P2, w, 6);
  for (long r = 0; r < nb; r += 16) {
    V *p = p0 + 8 * r, *cv = NB + (((bk << P2) + r) >> 4) * 112;
    u32 R = (bk << P2) + r;
    if (p8) {
      if (!(r & 31)) mid4(p, 8 + r / 32, w);
    } else if (!(r & 63) && R >> 19)
      rec(p, 6, R, w, 3);
    else if (!(r & 63)) {
      int n = (nb + r) >> 6;
      mid8(p, n, w);
    }
    for (int g = 0; g < 2; g++) {
      V *q = p + 64 * g;
      int n = ((nb + r) >> 3) + g;
      if (!fast) low4(q, R + 8 * g, w);
      low8(q, n, w, fast);
      last3(q, R + 8 * g, w);
    }
#if FORM == 4
    if (s == SL - 1)
      for (int g = 0; g < 2; g++) hash_rows(EP(R + 8 * g, 0), 8L << P2, R + 8 * g, cv + 56 * g);
#else
    const char *pf = (char *)(p + 8 * nb);
    for (int sl = 0; sl < 8; sl++) {
      V m[16];
      UN for (int v = 0; v < 8; v++) {
        V a = v < w ? p[8 * sl + v] : ZV, c = v < w ? p[64 + 8 * sl + v] : ZV;
        m[2 * v] = _mm512_permutex2var_epi32(a, I0, c);
        m[2 * v + 1] = _mm512_permutex2var_epi32(a, I1, c);
        _mm_prefetch(pf + 128 * (8 * sl + v), _MM_HINT_T1);
        _mm_prefetch(pf + 128 * (8 * sl + v) + 64, _MM_HINT_T1);
      }
      if (!s) gk16(cv + 8 * sl, 0, _mm512_slli_epi32(IX(R), 3) | _mm512_set1_epi32(sl));
      if (pc_sl) cs16(m, 8L * R + sl, s);
      G16(cv + 8 * sl, m, KL_K, s, cv + 8 * sl, 0);
      if (s == SL - 1) {
        COLUMN_END(cv + 8 * sl, 0, _mm512_slli_epi32(IX(R), 3) | _mm512_set1_epi32(sl), LF0)
      }
      if (Gmo && s == SL - 1) {
        memset(m, 0, 1024);
        for (int i = 0; i < 64; i++) ((u32 *)m)[i] = ((u32 *)(EP_ + 8 * (R + i % 16) + sl))[i / 16];
        if (pc_sl) cs16(m, 8L * R + sl, 8);
        G16(cv + 8 * sl, m, KL_K, SL, cv + 8 * sl, 0);
        if (pc_sl) {
          memset(m, 0, 1024);
          cs16(m, 8L * R + sl, 9);
          G16(cv + 8 * sl, m, KL_K, SL + 1, cv + 8 * sl, 0);
        }
      }
    }
    if (s == SL - 1) {
      V o[16], u[16];
      for (int j = 0; j < 6; j++)
        HP(cv + 16 * j, cv + 64 + 8 * j, 0, 1 + j / 4,
           _mm512_slli_epi32(IX(R), 2 - j / 4) | _mm512_set1_epi32(j & 3))
      HP(cv + 96, o, 0, 3, IX(R))
      b3t16((u8 *)o, 64, u);
      for (int l = 0; l < 16; l++) memcpy(NH[0] + 32 * (R + l), u + l, 32);
    }
#endif
  }
}
#ifndef PFD
#define PFD 16
#endif
NI void topr2(const V *q, long qs, V *o, long st) {
  V a[CP], b[CP];
  U64 for (int i = 0; i < CP; i++) a[i] = i < PCH ? q[i * qs] : ZV, b[i] = i < PCH ? q[i * qs + 1] : ZV;
  U64 for (int k = PLC - 1; k >= 0; k--) U64 for (int s = 0; s < CP; s += 2 << k)
      U64 for (int i = s; i < s + (1 << k); i++) {
    int j = i + (1 << k);
    C2(i, j, T4[(CP + s) >> (k + 1)])
  }
  U64 for (int i = 0; i < CP; i++) o[i * st] = a[i], o[i * st + 1] = b[i];
}
static int pfh;
static void st4(int cb) {
  tl(cb, PLC);
  memcpy(T4, TL, 32 * CP);
}
NI void ph0(const V *IN, long lo, int s, int cb, int pf) {
  int T1 = LB - P2;
  long st = (8L << T1) + 8;
  for (long h = 0; h < 1L << T1; h++) {
    long r = (h << P2) + lo;
    const V *q = IN + r / RPT * PCH * TS + r % RPT * 32 * NA0 + 8 * s,
            *pq = r % RPT == RPT - 1 && 8 * s + PFD >= 8 * SL ? q + PFD + PCH * TS - 2048 : q + PFD;
    V *o = TB
    +8 * h;
    if (pfh) {
      long g = h + pfh, y = s, z = lo;
      if (g >> T1) {
        g &= (1 << T1) - 1;
        if (++y == SL) y = 0, z++;
      }
      z += g << P2;
      pq = IN + z / RPT * PCH * TS + z % RPT * 32 * NA0 + 8 * y;
    }
    for (int i = 0; i < 8; i++) {
      if (pf) {
        UN for (int c = 0; c < PCH; c++) _mm_prefetch((char *)(pq + TS * c + i), _MM_HINT_T1);
      }
      if (cb < 256)
        topr(q + i, TS, o + i, st);
      else if (!(i & 1))
        topr2(q + i, TS, o + i, st);
    }
  }
}
void pc_hdr(int *h) {
  int q[8] = {tr_gx, PCH, FB0, LN, NLV, KQ, Gg, Ga[0] + (Ga[1] << 16)};
  memset(h, 0, 320);
  memcpy(h, q, 32);
  for (int l = 0; l < NLV; l++) {
    int *p = h + 8 + 8 * l;
    p[0] = fb[l];
    p[1] = nco[l];
    p[2] = lk[l];
    p[3] = tq[l];
    p[4] = gq[l];
    p[5] = gf[l];
    p[6] = NP[l];
    p[7] = RH_[l];
  }
}
static void pin0(Tr *t, const V *IN);
enum { NCP = 16, NCK = 64 }; // cosets a pass; when all are kept
void pc_commit(Tr *t, const V *IN) {
  if (Gmo) encp();
  IF_MASK(tr_send(t, pc_key, 37); key_init();)
  if (pc_sl) {
    tr_send(t, pc_key, 37);
    tr_pub(t, (u64[]){1, 0, 2, 0, 3, 0}, 48);
  }
  int T1 = LB - P2;
  long st = (8L << T1) + 8, nb = 1L << P2, os = BS;
  pc_tm[0] = pc_tm[1] = 0;
  for (int c0 = 0, ns = IF_RANKED(keep ? NCK :) NCP; c0 < nco[0]; c0 += ns) {
    double t0 = now();
    int cb = c0 & -CP, ce = c0 + ns < nco[0] ? c0 + ns : nco[0];
    long b0 = (long)c0 << T1;
    EB = E0 - !keep * b0 * BS;
    NB = N0 - !keep * b0 * (7L << P2);
    st4(cb);

    _Pragma("omp parallel for schedule(dynamic)")
    for (long lo = 0; lo < nb; lo++)
      for (int s = 0; s < SL; s++) {
        const int w = 8;
        int f8, cb = c0 & -CP;
        if (!s || ce - c0 > CP) st4(cb), EB = E0 - !keep * b0 * BS;
        ph0(IN, lo, s, cb, 1);
        for (int c = c0; c < ce; c++) {
          if (c - cb == CP) st4(cb = c), ph0(IN, lo, s, cb, 0);
          V *p = TB
          +(c - cb) * st, *o = EP(((long)c << LB) + lo, s);
          int r3 = T1 >= 3 && (c + 1 << T1) <= 65536;
          f8 = r3 && (c + 1 << T1) <= 256;
          rec(p, T1, c << T1, w, r3 ? 3 : 0);
          if (f8)
            for (long h = 0; h < 1L << T1; h += 8) {
              int x = (c << T1) + h;
              for (int v = 0; v < w; v++) {
                V a[8];
                UN for (int i = 0; i < 8; i++) a[i] = p[8 * (h + i) + v];
                UN for (int k = 2; k >= 0; k--) UN for (int i = 0; i < 8; i++) if (!(i >> k & 1)) {
                  B1(a[i], a[i + (1 << k)], BQ(M1[(x >> k) + (i >> k)]))
                }
                UN for (int i = 0; i < 8; i++) _mm512_stream_si512(o + (h + i) * os + v, a[i]);
              }
            }
          else if (r3)
            for (long h = 0; h < 1L << T1; h += 8) {
              tl((c << T1) + h, 3);
              for (int v = 0; v < w; v += 2) {
                V a[8], b[8];
                UN for (int i = 0; i < 8; i++) a[i] = p[8 * (h + i) + v], b[i] = p[8 * (h + i) + v + 1];
                R8(1)
                UN for (int i = 0; i < 8; i++) _mm512_stream_si512(o + (h + i) * os + v, a[i]),
                    _mm512_stream_si512(o + (h + i) * os + v + 1, b[i]);
              }
            }
          else
            for (long h = 0; h < 1L << T1; h++)
              for (int i = 0; i < w; i++) _mm512_stream_si512(o + h * os + i, p[8 * h + i]);
        }
        _mm_sfence();
      }
    _mm_sfence();
    double t1 = now();
    pc_tm[0] += t1 - t0;

    _Pragma("omp parallel for schedule(dynamic)")
    for (long b = b0; b < (long)ce << T1; b++) {
      EB = E0 - !keep * b0 * BS;
      NB = N0 - !keep * b0 * (7L << P2);
      tl(b << P2, P2);
      for (int s = 0; s < SL; s++) blk(b, s, 8);
    }
    pc_tm[1] += now() - t1;
  }
  double t1 = now();
  up(NH[0], (long)nco[0] << LB, LB + tz[0], 0);
  NOT_BLOCK(tr_sendb(t, toplev(0), 32 * (nco[0] >> tz[0]));)
  IF_BLOCK(tr_root(t, toplev(0), 0, lk[0] + tz[0]);)
  pc_tm[1] += now() - t1;
  t1 = now();
  pin0(t, IN);
  pc_tm[9] = now() - t1;
}
// opened blocks of level 0 recomputed from IN
static void reop(const V *IN, const u32 *q, int n) {
  int T1 = LB - P2;
  long st = (8L << T1) + 8;
  nqk = 0;
  for (int i = 0; i < n; i++) {
    long b = q[i] >> (3 + P2);
    if (!nqk || QK[nqk - 1] != b) QK[nqk++] = b;
  }

  _Pragma("omp parallel for schedule(dynamic)")
  for (long lo = 0; lo < 1L << P2; lo++)
    for (int s = 0; s < SL; s++)
      for (int i = 0, cb = -1; i < nqk; i++) {
        V *x = TB
        +CP *st;
        u32 b = QK[i];
        int c = b >> T1;
        if ((c & -CP) != cb) {
          int f = cb < 0;
          st4(cb = c & -CP);
          ph0(IN, lo, s, cb, f);
        }
        const V *p = TB
        +(c - cb) * st;
        for (int k = T1 - 1; k >= 0; k--, p = x) {
          V m[4];
          tw(b >> k, m);
          for (long j = 0; j < 8L << k; j += 4) {
            V u[4], v[4];
            UN for (int y = 0; y < 4; y++) u[y] = p[j + y], v[y] = p[j + y + (8L << k)];
            b4(u, v, m, b >> k >> 16);
            UN for (int y = 0; y < 4; y++) x[j + y] = u[y];
          }
        }
        memcpy(E0 + i * BS + ((long)s << P2) * 8 + lo * 8, p, 512);
      }

  _Pragma("omp parallel for schedule(dynamic)")
  for (int i = 0; i < nqk; i++) {
    sel(QK[i]);
    tl(QK[i] << P2, P2);
    for (int s = 0; s < SL; s++) blk(QK[i], s, 8);
  }
}
static void leaf0(long pos, u64 *o) {
  long row = pos >> 3;
  sel(row >> P2);
  for (int s = 0; s < SL; s++)
    for (int v = 0; v < 8; v++) o[8 * s + v] = ((u64 *)(EP(row & ~7L, s) + 8 * (pos & 7) + v))[row & 7];
}
#include <math.h>
long pc_k0;
int pc_queries[8]; // block proof: the numbers of queries that the format fixes
void pc_pool(void) {
  long ni = (long)PCH << (LN + 6);
  u8 *p = pool_;
  if (!keep) E0 = (V *)p, p += tq[0] * BS * 64 + (1 << 20);
#define TK(x, n) x = (void *)p, p += (n) + 4095 & -4096L;
  TK(D2, 8 * ni + (1 << 18))
  TK(A2, 8 * ni + (1 << 18))
  u8 *q = p;
  TK(DT, 16 * ni)
  TK(AT, 16 * ni)
  NEED(p - pool_)
  p = q;
  for (int l = 1; l < NLV; l++) {
    TK(NH[l], (64L * nco[l] << lk[l]) + 4096)
    TK(EL[l], (33L << (PLC + lk[l] + fb[l])) + (1 << 20))
  }
  NEED(p - pool_)
}
void pc_init(int ln, int gx, const char *sh, int pr) {
  f_init();
  pc_bits = 999;
  LN = ln;
  LB = LN + 3 - FB0;
  P2 = LB < 8 ? LB : 8;
  if (LB > 13) P2 = LB > 15 ? 10 : 9;
  pfh = LB - P2 > 4 ? 2 : 0;
  if (P2 < 6) abort();
  int k = LB + 3;
  tr_gx = gx;
  NLV = 0;
  for (int u; sscanf(sh, " (%d,%d,%d,%d)%n", fb + NLV, lr + NLV, gq + NLV, gf + NLV, &u) == 4; sh += u) {
    if (NLV) k -= fb[NLV];
    lk[NLV++] = k;
  }
  if (fb[0] != FB0 || k < 2 || k > 9 || NLV > 7) {
    puts("bad shape");
    exit(1);
  }
  long places = NOT_MASK((long)GnU << Gg + 8) IF_MASK(((GnU - 1L << Gg) + 1) << 8); // the last segment is shared
  KQ = places + (1L << lk[0] - k) - 1 >> lk[0] - k;
  pc_k0 = (long)KQ << lk[0] - k;
  for (int l = 0; l < NLV; l++) {
    nco[l] = l ? CP << lr[l] : lr[0];
    tz[l] = __builtin_ctz(nco[l]);
    long n = (long)nco[l] << lk[l], kk = (long)KQ << lk[l] - k, ba = n, bd, bD, bL;
    int R = fb[l] + (l ? 0 : 6 + !!Gmo), nv = R - 1 + lk[l] + PLC;
    if (n > 1L << 30 || nco[l] >> tz[l] > 512) abort();
    long double be, B;
    // Adding 100 to a level's last shape number selects unique decoding, and adding 200 selects a seeded pin.
    int ud = gf[l] > 99, sp = gf[l] > 199;
    RH_[l] = 0;
    gf[l] %= 100;
    B = ldexpl(1, gf[l]);
    NP[l] = R + 3;
    G0[l] = l ? G0[l - 1] + fb[l - 1] + (l > 1 ? 0 : 6) : 0;
    // Search for a low agreement threshold by Lemma B3 of notes/recursion/sampling-folding-encoding-lemmas.md.
    // With q = 2^128, s pins and p = (qL/D)^3 (nv/q)^s, a fold has error (n/d+D+2)/q + sum_i p^(1/i), held to 2^gf/q.
    for (int f = 2; f < 9; f++)
      for (int lL = 2; lL <= 40; lL++) {
        long D = (long)B >> f, Lm = (long)powl(2, lL / 2.L);
        if (D < 1) continue;
        long double lp = 3 * (128 + log2l(Lm) - log2l(D)) - NP[l] * (128 - log2l(nv)), th = 0;
        for (int i = 1; i <= R; i++) th += powl(2, 128 + lp / i);
        long double r = B - D - 2 - th;
        if (r < 1) continue;
        long d = ceill(n / r), lo = sqrtl((long double)n * (kk - 1)), hi = n;
        while (hi - lo > 1) {
          long a = (lo + hi) / 2;
          __int128 de = (__int128)a * a - (__int128)n * (kk - 1);
          if (de > 0 && (__int128)n * (a - kk + 1) / de <= Lm)
            hi = a;
          else
            lo = a;
        }
        long a = hi + R * d;
        if (a < ba && a - 2 * R * d >= kk) ba = a, bd = d, bD = D, bL = Lm, be = (long double)n / d + D + 2 + th;
      }
    if (ud) {
      bd = ceill(n / (B - 2));
      ba = (n + kk) / 2 + 1 + R * bd;
      be = (long double)n / bd + 2;
      NP[l] = l ? 0 : -3;
      bL = 1;
      bD = 0;
    }
    if (sp) {
      if (!l || l < NLV - 1 || gf[l] < 2) abort();
      double bb = 1e9;
#define LC(a, b) ((lgammal((a) + 1.L) - lgammal((b) + 1.L) - lgammal((a) - (b) + 1.L)) / logl(2))
      for (int rh = 2; rh <= 64; rh++)
        for (long a = kk + 3 * rh - 2; a < 9 * kk; a++) {
          long double e = rh * (fb[l] - 128) + LC(n, kk + 2 * rh - 1) - LC(a - rh, kk + rh - 1) + 128;
          if (e > gf[l] - .01) continue;
          int q = 1;
          while (powl((a - 1) * (1.L / n + ldexpl(1, -64)), q) + ldexpl(1, -128) > ldexpl(1, gq[l] - 128 - tr_gx)) q++;
          double c = 16 * rh + q * ((16 << fb[l]) + 32 * log2(1. * n / q));
          if (c < bb) bb = c, ba = a, RH_[l] = rh, be = fmaxl(3, powl(2, e));
          break;
        }
      if (getenv("BITS")) printf("seeded pin rho %d A* %ld\n", RH_[l], ba);
    }
    if (ba >= n) {
      puts("no parameters");
      exit(1);
    }
    long double pq = (ba - 1) * (1.L / n + ldexpl(1, -64));
    int q = 1;
    while (powl(pq, q) + ldexpl(1, -128) > ldexpl(1, gq[l] - 128 - tr_gx)) q++;
    COUNT(l, q)
    IF_BLOCK(if (pc_queries[l]) q = pc_queries[l];)
    tq[l] = q;
    if (!l) NP[0] += 3;
    if (q > QM || NP[l] > PM_ || gq[l] <= tr_gx) abort();
    double bq = gq[l] - log2l(powl(pq, q) + ldexpl(1, -128)), bf = 128 + tr_gx + gf[l] - log2l(be);
    pc_bits = fmin(pc_bits, fmin(bq, bf));
    if (getenv("BITS"))
      printf(
          "level %d R %d k %ld n 2^%.2f rate 2^%.2f L<=%ld d %ld D %ld pins %d a/n 2^%.3f q %d gq %d query bits %.2f | gf %d fold bits %.2f\n",
          l, R, kk, log2(n), log2(1. * kk / n), bL, bd, bD, NP[l], (double)log2l(pq), q, gq[l], bq, gf[l] + tr_gx, bf);
    if (pr && !l) NH[l] = big(8 * n + 4096);
  }
  if (pr) {
    long nk = NCP << (LB - P2);
    if (nk < tq[0]) nk = tq[0];
    keep = NOT_TOP(getenv("KEEP") && atoi(getenv("KEEP"))) IF_TOP((long)nco[0] << lk[0] <= 1 << 22);
    if (keep)
      nk = (long)nco[0] << (LB - P2), E0 = big(nk * BS * 64 + (1 << 20));
    else
      NEED(nk * BS * 64 + (1 << 20))
    N0 = big((nk * 7 * 64 << P2) + 65536);
    pc_pool();
    _Pragma("omp parallel")
    WK = big((lk[0] < 18 ? 16L << PLC + lk[0] : 64 << 20) + 65536), TB
    = big(((512L << (LB - P2)) + 512) * (CP + 2));
    SB = big((16L * (tq[0] + 200) << (PLC + LB - 5)) + (16L * QM << 9));
  }
  static LM co;
  for (int i = 0; i < 128; i++) {
    F x = CB[i & 7];
    if (i & 8) x = fm(x, CB[8]);
    if (i & 16) x = fm(x, CB[16]);
    TF[i] = fm(x, uf((u128)1 << (i >> 5)));
  }
  if (!lm_inv(TF, inv)) abort();
  lm_make(&co, inv);
  for (int h = 0; h < 4; h++)
    for (int a = 0; a < 256; a++)
      for (int j = 0; j < 4; j++) {
        u8 c[8], d[8];
        for (int b = 0; b < 8; b++) {
          c[b] = fu(lm_ap(&co, fm(om((u32)a << 8 * h), TF[8 * (j & 1) + b]))) >> 8 * (j / 2);
          d[b] = fu(lm_ap(&co, fm(fm(WF[a << 8 * (h & 1)], CB[15]), TF[8 * (j & 1) + b]))) >> 8 * (j / 2);
        }
        TW[h][a][j] = mat_cols(c);
        (h & 1 ? MD : MC)[a][j] = mat_cols(d);
        M1[a] = TW[0][a][0];
      }
  for (int h = 0; h < 16384; h++)
    for (int j = 0; j < 4; j++)
      HT[h][j] = MC[h & 255][j] ^ MD[h >> 8][j], HT[h][4 + j] = TW[0][h & 255][j] ^ TW[1][h >> 8][j];
  for (int L = 0; L < 3; L++)
    for (int q = 0; q < 1 << L; q++)
      for (int j = 0; j < 4; j++)
        for (int r = 0; r < 8; r++) ((u64 *)&TV[(1 << L) - 1 + q][j])[r] = TW[0][(r << (L + 1)) + 2 * q][j];
  for (int i = 0; i < 64; i++) ((u8 *)&PM)[i] = i % 8 * 8 + i / 8, ((u8 *)&PK)[i] = i % 16 * 4 + i / 16;
}
static void eqt(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (long i = (1L << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = fx(o[i], x);
      o[2 * i + 1] = x;
    }
}
static void eql(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (long i = 0; i < 1L << t; i++) {
      F x = fm(o[i], r[t]);
      o[i] = fx(o[i], x);
      o[i + (1L << t)] = x;
    }
} // first variable = low bit
// F2-linear map 64 nl bits -> K on 8 slots
static void mkm(V *M, const F *w, int nl) {
  for (int L = 0; L < nl; L++)
    for (int o = 0; o < 16; o++) {
      u8 c[64];
      for (int j = 0; j < 64; j++) c[j ^ 7] = ((u8 *)(w + 64 * L + j))[o];
      M[16 * L + o] = AF(BQ(0x0102040810204080ULL), VL(c));
    }
}
// product with a fixed element: r0=r, r1=r X^64
AI V vf(V a, V r0, V r1) {
  V l = vx(_mm512_clmulepi64_epi128(a, r0, 0), _mm512_clmulepi64_epi128(a, r1, 1)),
    h = vx(_mm512_clmulepi64_epi128(a, r0, 0x10), _mm512_clmulepi64_epi128(a, r1, 0x11));
  return vx3(l, _mm512_bslli_epi128(h, 8), _mm512_clmulepi64_epi128(h, BQ(0x87), 1));
}
AI V x64(V r) { return vx(_mm512_bslli_epi128(r, 8), _mm512_clmulepi64_epi128(r, BQ(0x87), 1)); }
AI V h8(const V *a) {
  V b[4], c[2];
  UN for (int i = 0; i < 4; i++) b[i] =
      vx(_mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]), _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]));
  UN for (int i = 0; i < 2; i++) c[i] =
      vx(_mm512_shuffle_i64x2(b[2 * i], b[2 * i + 1], 0x88), _mm512_shuffle_i64x2(b[2 * i], b[2 * i + 1], 0xdd));
  return _mm512_permutexvar_epi8(PM,
                                 vx(_mm512_shuffle_i64x2(c[0], c[1], 0x88), _mm512_shuffle_i64x2(c[0], c[1], 0xdd)));
}
AI void lin(const V *x, const int nl, const V *M, V *o) {
  V a[16];
  int L = nl & 1 ? 1 : 2;
  {
    V p = _mm512_permutexvar_epi8(PM, x[0]);
    if (nl & 1) {
      UN for (int i = 0; i < 16; i++) a[i] = AF(p, M[i]);
    } else {
      V q = _mm512_permutexvar_epi8(PM, x[1]);
      UN for (int i = 0; i < 16; i++) a[i] = vx(AF(p, M[i]), AF(q, M[16 + i]));
    }
  }
  for (; L < nl; L += 2) {
    V p = _mm512_permutexvar_epi8(PM, x[L]), q = _mm512_permutexvar_epi8(PM, x[L + 1]);
    UN for (int i = 0; i < 16; i++) a[i] = vx3(a[i], AF(p, M[16 * L + i]), AF(q, M[16 * L + 16 + i]));
  }
  V l = h8(a), h = h8(a + 8);
  o[0] = _mm512_permutex2var_epi64(l, _mm512_setr_epi64(0, 8, 1, 9, 2, 10, 3, 11), h);
  o[1] = _mm512_permutex2var_epi64(l, _mm512_setr_epi64(4, 12, 5, 13, 6, 14, 7, 15), h);
}
#define CL _mm512_clmulepi64_epi128
#define MAC(c, x, y) \
  { \
    V x_ = x, y_ = y; \
    (c)[0] = vx((c)[0], CL(x_, y_, 0)); \
    (c)[1] = vx((c)[1], CL(x_, y_, 0x11)); \
    (c)[2] = vx3((c)[2], CL(x_, y_, 1), CL(x_, y_, 0x10)); \
  }
AI V rd3(const V *c) { return vred(vx(c[0], _mm512_bslli_epi128(c[2], 8)), vx(c[1], _mm512_bsrli_epi128(c[2], 8))); }
static F ALP[96], RH[128];
#define RS (GV + 6)
static int NR_;
// sig_0..31 | u_0..63.  Phi(a)=sum_(j<32) sig_j a^(2^j)
#define SIG ALP
#define UU (ALP + 32)
static F rnd(Tr *t, F *c, int g, int l);
// pins: P holds PT[p][row], low bit = next fold variable; d = difference of the two halves under the remaining row weights
static int PH_;
static void pind(int l, int g) {
  for (int p = 0; p < NP[l]; p++) {
    F e[128], x = F0;
    eql(ETA[l][p] + g + 1, PH_ - 1, e);
    for (int i = 0; i < 1 << PH_ - 1; i++) x = fx(x, fm(e[i], fx(PT[p][2 * i], PT[p][2 * i + 1])));
    PD[p] = x;
  }
}
static int NVT;
static void pdraw(Tr *t, int l) {
  static F o[PM_ * 40];
  NVT = LN + 12 + PLC;
  int n = NVT - G0[l] + (!l && Gmo);
  if (NP[l]) tr_xof(t, gf[l], o, NP[l] * n);
  for (int p = 0; p < NP[l]; p++) memcpy(ETA[l][p] + G0[l], o + p * n, 16 * n);
  if (!l)
    for (int p = 0; p < NP[0]; p++) ETA[0][p][15] = WF[p], ETA[0][p][16] = WF[p >> 1];
  PH_ = fb[l] + (l ? 0 : 6);
}
static F PD0[8][PM_];
static void pans(Tr *t, int l) {
  {
    for (int p = 0; p < NP[l]; p++) {
      F e[256];
      eql(ETA[l][p] + G0[l], PH_, e);
      AL[l][p] = fdot(e, PT[p], 1 << PH_);
    }
    pind(l, G0[l]);
    memcpy(PD0[l], PD, sizeof PD);
  }
  tr_send(t, AL[l], NP[l]);
  tr_send(t, PD0[l], NP[l]);
}
AI V gab(V x, const u64 *m) {
  V r;
  asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0" : "=v"(r) : "v"(x), "m"(*m));
  return r;
}
static void pinp(void), rk4(void);
static int QN[8];
static void pin0(Tr *t, const V *IN) {
  pdraw(t, 0);
  IF_MASK(QN[0] = 0; rk4();)
  if (NP[0]) {
    int np = NP[0], lg = LN - 5 < 6 ? LN - 5 : 6, ng = 1 << lg;
    u64 m3[PM_];
    for (int p = 0; p < np; p++) {
      int i = 0;
      while (!fe(WF[i], fm(WF[p], WF[p >> 1]))) i++;
      m3[p] = M1[i];
    }
    static u64 M[PM_][2048];
    static __thread V ac[PM_][NA0 * 64][3], xb[2][256], WT[PM_][8];
    static F eb_[PM_][64], ec[PM_][CP], eh[PM_][64], e[1024];
    memset(PT, 0, sizeof PT);
    for (int p = 0; p < np; p++) {
      const F *y = ETA[0][p] + 6;
      F q[10];
      memcpy(q, y + FB0, 48);
      memcpy(q + 3, y + 11, 16 * lg);
      eql(q, 3 + lg, e);
      for (int h = 0; h < ng; h++)
        for (int o = 0; o < 16; o++) {
          u8 c[8];
          for (int k = 0; k < 8; k++) c[k] = ((u8 *)(e + 8 * h + k))[o];
          M[p][16 * h + o] = mat_cols(c);
        }
      eql(y + 11 + lg, LN - 5 - lg, eb_[p]);
      eql(y + LN + 6, PLC, ec[p]);
      eql(y + FB0 + 3, 6 - FB0, eh[p]);
    }
    u8 b[64];
    for (int q = 0; q < 8; q++)
      for (int n = 0; n < 8; n++) b[8 * q + 7 - n] = 8 * n + q;
    V PI = VL(b), SE = BQ(0x8040201008040201ULL);
    for (int o = 0; o < 16; o++)
      for (int k = 0; k < 4; k++) b[16 * k + o] = 4 * o + k;
    V IB
    = VL(b);
    long st = (long)PCH * TS;

    _Pragma("omp parallel")
    {
      memset(ac, 0, sizeof ac);
      _Pragma("omp for collapse(3) schedule(dynamic)")
      for (int gb = 0; gb < 1 << LN - 5 - lg; gb++)
        for (int c = 0; c < PCH; c++)
          for (int h8 = 0; h8 < 64; h8 += 8)
            for (int h = h8; h < h8 + 8; h++) {
              if (!(h & NA0 - 1))
                for (int p = 0; p < np; p++) {
                  V x = BF(fm(fm(eb_[p][gb], ec[p][c]), eh[p][h >> FB0]));
                  for (int i = 0; i < 8; i++) WT[p][i] = vm(x, VL(TF + 4 * i));
                }
              const V *pi = INP(IN, gb << lg + 2, c, h);
              for (int L = 0; L < 32; L += 2) {
                for (int g = 0; g < 4 * ng; g += 4) UN for (int u = 0; u < 2; u++) {
                    const V *q = pi + g * st + L + u;
                    V a = q[0], b = vx(a, q[st]), e = q[2 * st], *o = xb[u] + g;
                    o[0] = _mm512_permutexvar_epi8(PI, a);
                    o[1] = _mm512_permutexvar_epi8(PI, b);
                    o[2] = _mm512_permutexvar_epi8(PI, vx(a, e));
                    o[3] = _mm512_permutexvar_epi8(PI, vx3(b, e, q[3 * st]));
                  }
                for (int p = 0; p < np; p++)
                  for (int u = 0; u < 2; u++) {
                    V a[16], z[16], k1 = BQ(M1[p]), k2 = BQ(M1[p >> 1]), k3 = BQ(m3[p]);
                    UN for (int o = 0; o < 16; o++) a[o] = ZV;
                    for (int g = 0; g < ng; g += 2) {
                      const V *z = xb[u] + 4 * g;
                      V x = AF(SE, vx3(vx(z[0], AF(z[1], k1)), AF(z[2], k2), AF(z[3], k3))),
                        y = AF(SE, vx3(vx(z[4], AF(z[5], k1)), AF(z[6], k2), AF(z[7], k3)));
                      if (p < 8) _mm_prefetch((char *)(pi + (4 * g + p) * st + L + 4 + u), _MM_HINT_T1);
                      const u64 *q = M[p] + 16 * g;
                      UN for (int o = 0; o < 16; o++) a[o] = vx3(a[o], gab(x, q + o), gab(y, q + 16 + o));
                    }
                    b3t16((u8 *)a, 64, z);
                    V w0 = WT[p][2 * ((L + u) & 3)], w1 = WT[p][2 * ((L + u) & 3) + 1];
                    V(*o)[3] = ac[p] + 64 * (h & NA0 - 1) + L / 4 * 8;
                    UN for (int j = 0; j < 8; j++) {
                      MAC(o[j], _mm512_permutexvar_epi8(IB, z[2 * j]), w0)
                      MAC(o[j], _mm512_permutexvar_epi8(IB, z[2 * j + 1]), w1)
                    }
                  }
              }
            }

      _Pragma("omp critical")
      for (int p = 0; p < np; p++)
        for (int i = 0; i < 64 * NA0; i++) PT[p][i] = fx(PT[p][i], vh(rd3(ac[p][i])));
    }
  }
  if (Gmo) pinp();
  pans(t, 0);
}
static void pinl(Tr *t, int l, const F *D) {
  pdraw(t, l);
  {
    int wv = 1 << fb[l] - 2, k = lk[l], lo = k < 8 ? k : 8;
    _Pragma("omp parallel for schedule(dynamic)")
    for (int p = 0; p < NP[l]; p++) {
      F *eh = SB + ((long)p << k - lo + PLC), e[256];
      const F *y = ETA[l][p] + G0[l] + fb[l];
      eql(y, lo, e);
      eql(y + lo, k - lo + PLC, eh);
      for (int v = 0; v < wv; v++) {
        V T[3] = {ZV, ZV, ZV};
        for (long h = 0; h < (long)PCH << k - lo; h++) {
          V c[3] = {ZV, ZV, ZV};
          const V *d = (V *)D + (h << lo) * wv + v;
          for (int i = 0; i < 1 << lo; i++) MAC(c, d[i * wv], BF(e[i]))
          MAC(T, rd3(c), BF(eh[h]))
        }
        VS(PT[p] + 4 * v, rd3(T));
      }
    }
  }
  pans(t, l);
}
// ring switch: 32 values, then six fold rounds on the symbol index
static void coins(Tr *t) {
  tr_xof(t, 0, ALP, 32);
  static F T[32][64], E[32][64], a[2048];
  F c[2], xi[6];
  PH_ = 6 + FB0;
  NR_ = -6;
  {
    F e[64];
    eql(pc_xi, 6, e);
    for (int i = 0; i < 2048; i++) a[32 * (i / 256 * 8 + i / 8 % 8) + i / 64 % 4 * 8 + i % 8] = pc_s[i];
    for (int j = 0; j < 32; j++) {
      for (int g = 0; g < 64; g++) T[j][g] = fdot(a + 32 * g, TF, 32), E[j][g] = fm(SIG[j], e[g]), e[g] = fs(e[g]);
      for (int i = 0; i < 2048; i += 4) VS(a + i, vs(VL(a + i)));
    }
  }
  for (int n = 64; n > 1; n /= 2) {
    {
      c[0] = c[1] = F0;
      for (int j = 0; j < 32; j++)
        for (int i = 0; i < n; i += 2)
          T[j][i + 1] = fx(T[j][i + 1], T[j][i]), E[j][i + 1] = fx(E[j][i + 1], E[j][i]),
                   c[0] = fx(c[0], fm(T[j][i], E[j][i])), c[1] = fx(c[1], fm(T[j][i + 1], E[j][i + 1]));
    }
    F r = rnd(t, c, gf[0], 0);
    for (int j = 0; j < 32; j++)
      for (int i = 0; i < n; i += 2)
        T[j][i / 2] = fx(T[j][i], fm(r, T[j][i + 1])), E[j][i / 2] = fx(E[j][i], fm(r, E[j][i + 1]));
  }
  eql(GV, 6, UU);
  memcpy(xi, pc_xi, 96);
  for (int j = 0; j < 32; j++)
    for (int k = 0; k < 6; k++) SIG[j] = fm(SIG[j], fx(F1, fx(xi[k], GV[k]))), xi[k] = fs(xi[k]);
  for (int c = 0; c < 128; c++) {
    F x = uf((u128)1 << c), a = F0;
    for (int j = 0; j < 32; j++) {
      a = fx(a, fm(SIG[j], x));
      x = fs(x);
    }
    RH[c] = a;
  }
}
// D=sum u_sg sym_sg by two Karatsuba levels of the tower (9 byte products for 16)
static V MK[288], MT[32];
static LM CO;
static void mkk(void) {
  mkm(MT, TF, 2);
  for (int sg = 0; sg < 64; sg++) {
    u8 c[16], d[16];
    F x = lm_ap(&CO, UU[sg]);
    memcpy(c, &x, 16);
    for (int q = 0; q < 4; q++) {
      F y = F0;
      for (int b = 0; b < 16; b++)
        if (c[4 * q + 2 + b / 8] >> b % 8 & 1) y = fx(y, TF[b]);
      y = lm_ap(&CO, fm(y, CB[15]));
      memcpy(d, &y, 16);
      for (int j = 0; j < 3; j++) {
        u8 a = j == 0   ? c[4 * q]
               : j == 1 ? d[0]
                        : c[4 * q] ^ c[4 * q + 2],
           b = j == 0   ? c[4 * q + 1]
               : j == 1 ? d[1]
                        : c[4 * q + 1] ^ c[4 * q + 3],
           e = fu(lm_ap(&CO, fm(WF[b], CB[7])));
        u64 *m = (u64 *)(MK + 96 * j + 12 * (sg / 8) + 3 * q) + sg % 8;
        m[0] = M1[a];
        m[8] = M1[e];
        m[16] = M1[a ^ b];
      }
    }
  }
}
AI void kp_(const V *x, const int j, V *a) {
  const V *M = MK + 96 * j;
  for (int g = 0; g < 8; g++, x += 4, M += 12) {
    V p = _mm512_permutexvar_epi8(PM, j == 0   ? x[0]
                                      : j == 1 ? x[2]
                                               : vx(x[0], x[2])),
      q = _mm512_permutexvar_epi8(PM, j == 0   ? x[1]
                                      : j == 1 ? x[3]
                                               : vx(x[1], x[3])),
      r = vx(p, q);
    UN for (int i = 0; i < 4; i++) {
      V t = AF(p, M[3 * i]);
      a[2 * i] = vx3(a[2 * i], t, AF(q, M[3 * i + 1]));
      a[2 * i + 1] = vx3(a[2 * i + 1], t, AF(r, M[3 * i + 2]));
    }
  }
}
NI void link(const V *x, V *o) {
  V a[8], b[8], c[16], z[2];
  UN for (int i = 0; i < 8; i++) a[i] = ZV;
  kp_(x, 0, a);
  UN for (int i = 0; i < 8; i++) b[i] = a[i];
  kp_(x, 1, a);
  kp_(x, 2, b);
  UN for (int i = 0; i < 4; i++) c[4 * i] = a[2 * i], c[4 * i + 1] = a[2 * i + 1], c[4 * i + 2] = b[2 * i],
                                       c[4 * i + 3] = b[2 * i + 1];
  z[0] = h8(c);
  z[1] = h8(c + 8);
  lin(z, 2, MT, o);
}
static F rnd(Tr *t, F *c, int g, int l) {
  int x = NR_ + 6;
  tr_send(t, c, 2);
  if (l >= 0) {
    if (x == G0[l])
      memcpy(PD, PD0[l], sizeof PD);
    else {
      pind(l, x);
      // The pin differences are sent without one-time pads. They are hashed and counted like any other message.
      int q = tr_pl;
      tr_pl = 0;
      tr_send(t, PD, NP[l]);
      tr_pl = q;
    }
  }
  F r = RS[NR_++] = tr_ch(t, g);
  if (l >= 0) {
    PH_--;
    for (int p = 0; p < NP[l]; p++) {
      AL[l][p] = fx(AL[l][p], fm(fx(r, ETA[l][p][x]), PD[p]));
      for (int i = 0; i < 1 << PH_; i++) PT[p][i] = fx(PT[p][2 * i], fm(r, fx(PT[p][2 * i], PT[p][2 * i + 1])));
    }
  }
  return r;
}
static u32 QP[8][QM];
static F QB[8][QM];
static u32 QD[QM], QI[QM];
static u8 LB_[QM * 640];
static int cmp8(const void *a, const void *b) { return *(u64 *)a < *(u64 *)b ? -1 : *(u64 *)a > *(u64 *)b; }
#ifdef ORACLE
#include ORACLE_PATHS
#else
// strata: the binary digits of the count, largest first; query j of a group of 2^g lies under node j of depth g
static void query(Tr *t, int l) {
  static F o[2 * QM];
  int n = tq[l], dp = lk[l] + tz[l], nw = (n + 3) / 4;
  u64 s[QM];
  tr_xof(t, gq[l] - tr_gx, o, n + nw + NP[l]);
  memcpy(PCF[l], o + n + nw, 16 * NP[l]);
  for (int g = 10, i = 0, mo = nco[l] >> tz[l]; g >= 0; g--)
    if (n / mo >> g & 1)
      for (int j = 0; j < mo << g; j++, i++)
        QD[i] = ((u32 *)(o + n))[i] & (1u << dp - g) - 1 | j << dp - g, s[i] = (u64)QD[i] << 32 | i;
  qsort(s, n, 8, cmp8);
  for (int i = 0; i < n; i++) QP[l][i] = s[i] >> 32, QB[l][i] = o[QI[i] = (u32)s[i]];
  QN[l] = n;
}
static void paths(Tr *t, int l, int by) {
  int n = tq[l], dp = lk[l] + tz[l];
  u8 m[32];
#if FORM == 4 // distinct columns in rising order, then the missing siblings height by height
  u32 at[QM], c = 0;
  for (int i = 0; i < n; i++)
    if (!c || at[c - 1] != QP[l][i]) at[c++] = QP[l][i], tr_raw(t, LB_ + 640 * QI[i], by);
  for (int v = 0; v < dp; v++) {
    int k = 0;
    for (int i = 0; i < c; i++) {
      if (!(at[i] & 1) && i + 1 < c && at[i + 1] == at[i] + 1)
        i++;
      else
        node(l, v, at[i] ^ 1, m), tr_raw(t, m, 32);
      at[k++] = at[i] / 2;
    }
    c = k;
  }
  return;
#endif
  for (int g = 10, i = 0, mo = nco[l] >> tz[l]; g >= 0; g--)
    if (n / mo >> g & 1)
      for (int j = 0; j < mo << g; j++, i++) {
        tr_raw(t, LB_ + 640 * i, by);
        for (int v = 0; v < dp - g; v++) node(l, v, QD[i] >> v ^ 1, m), tr_raw(t, m, 32);
      }
}
#endif
// o[I]=sum_q b_q X_I(omega_(q>>sh)), I<2^k, queries inside the block at base
static void tq_(F *o, int k, u32 base, const u32 *q, const F *b, int n, int sh) {
  if (n == 1 || !k) {
    o[0] = b[0];
    for (int i = 1; i < n; i++) o[0] = fx(o[0], b[i]);
    for (int j = 0; j < k; j++) {
      F s = om(q[0] >> sh >> j);
      long h = 1L << j;
      if (h < 4)
        for (int i = 0; i < h; i++) o[h + i] = fm(o[i], s);
      else {
        V S = BF(s), S1 = x64(S);
        for (long i = 0; i < h; i += 4) VS(o + h + i, vf(VL(o + i), S, S1));
      }
    }
    return;
  }
  long h = 1L << (k - 1);
  int m = 0;
  while (m < n && (q[m] >> sh) < base + h) m++;
  if (m)
    tq_(o, k - 1, base, q, b, m, sh);
  else
    memset(o, 0, 16 * h);
  if (m < n)
    tq_(o + h, k - 1, base + h, q + m, b + m, n - m, sh);
  else
    memset(o + h, 0, 16 * h);
  F s = om(base >> (k - 1));
  if (h < 4)
    for (int i = 0; i < h; i++) {
      o[i] = fx(o[i], o[h + i]);
      o[h + i] = fx(o[h + i], fm(s, o[i]));
    }
  else {
    V S = BF(s), S1 = x64(S);
    if (base)
      for (long i = 0; i < h; i += 4) {
        V x = vx(VL(o + i), VL(o + h + i));
        VS(o + i, x);
        VS(o + h + i, vx(VL(o + h + i), vf(x, S, S1)));
      }
    else
      for (long i = 0; i < h; i += 4) VS(o + i, vx(VL(o + i), VL(o + h + i)));
  }
}
static void addq(F *A, int l, int k, const F *b, int sh0) {
  int sh = sh0 < 0 ? 0 : sh0, kb = PLC + k, n = QN[l];
  const u32 *q = QP[l];
  for (int i = 0; i < n;) {
    int j = i;
    u32 bl = q[i] >> sh >> kb;
    while (j < n && (q[j] >> sh >> kb) == bl) j++;
    tq_(SB, kb, bl << kb, q + i, b + i, j - i, sh);
    for (long x = 0; x < (long)(sh0 < 0 ? PCH : CP) << k; x++) A[x] = fx(A[x], SB[x]);
    i = j;
  }
}
// A += query and pin tensors of level l
#include "query_tensor.h"
static void addt0(F *A, int l) {
  int k = lk[l], lo = k < 8 ? k : 8, hi = k - lo + PLC, n = QN[l] + NP[l];
  F *L = SB, *H = SB + ((long)n << lo);
  for (int i = 0; i < n; i++) {
    F *a = L + ((long)i << lo), *b = H + ((long)i << hi);
    int p = i - QN[l];
    a[0] = p < 0 ? QB[l][i] : PCF[l][p];
    b[0] = F1;
    for (int j = 0; j < lo + hi; j++) {
      F *o = j < lo ? a : b, x = p < 0 ? om(QP[l][i] >> j) : ETA[l][p][NR_ + 6 + j];
      long h = 1L << (j < lo ? j : j - lo);
      if (h < 4)
        for (int u = 0; u < h; u++) {
          o[h + u] = fm(o[u], x);
          if (p >= 0) o[u] = fx(o[u], o[h + u]);
        }
      else {
        V S = BF(x), S1 = x64(S);
        for (long u = 0; u < h; u += 4) {
          V y = vf(VL(o + u), S, S1);
          VS(o + h + u, y);
          if (p >= 0) VS(o + u, vx(y, VL(o + u)));
        }
      }
    }
  }

  _Pragma("omp parallel for schedule(dynamic)")
  for (long h = 0; h < (long)PCH << k - lo; h++) {
    F y[QM + PM_];
    for (int i = 0; i < n; i++) y[i] = H[((long)i << hi) + h];
    for (int u = 0; u < 1 << lo; u += 16) {
      V c[4][3];
      UN for (int j = 0; j < 12; j++) c[j / 3][j % 3] = ZV;
      for (int i = 0; i < n; i++) {
        V x = BF(y[i]);
        const F *a = L + ((long)i << lo) + u;
        UN for (int j = 0; j < 4; j++) MAC(c[j], x, VL(a + 4 * j))
      }
      F *o = A + (h << lo) + u;
      UN for (int j = 0; j < 4; j++) VS(o + 4 * j, vx(VL(o + 4 * j), rd3(c[j])));
    }
  }
}
static __thread F *EH;
static void kf(V *p, int wv, int k, u32 base, long nz, long no) {
  if (!k || no <= 0) return;
  long h = 1L << (k - 1), s = h * wv, a = nz > h ? (nz - h) * wv : 0, z = nz < h ? nz : h;
  V t = BF(om(base >> (k - 1))), t1 = x64(t);
  if (no > h) {
    if (base)
      for (long i = 0; i < a; i++) {
        V x = vx(p[i], vf(p[i + s], t, t1));
        p[i] = x;
        p[i + s] = vx(p[i + s], x);
      }
    else
      for (long i = 0; i < a; i++) p[i + s] = vx(p[i + s], p[i]);
    if (z * wv > a) memcpy(p + s + a, p + a, 64 * (z * wv - a));
  } else
    for (long i = 0; i < a; i++) p[i] = vx(p[i], vf(p[i + s], t, t1));
  kf(p, wv, k - 1, base, z, no < h ? no : h);
  kf(p + s, wv, k - 1, base + h, z, no - h);
}
static void hl(int l, int wv, long i, long n) {
  IF_BLOCK(return hash_upper(l, wv, (V *)EH, i, n);)
  V w[16], o[16], u[16];
  for (; i < n; i += 16) {
    for (int j = 0; j < wv; j++) {
      b3t16((u8 *)EH + 64 * (wv * i + j), 64 * wv, w);
      if (!j) gk16(o, l, IX(i));
      G16(o, w, KL_K, j, o, 0);
    }
    COLUMN_END(o, l, IX(i), 64 * wv)
    b3t16((u8 *)o, 64, u);
    for (int j = 0; j < 16 && i + j < n; j++) memcpy(NH[l] + 32 * (i + j), u + j, 32);
  }
}
static __thread int kl;
#ifndef KLIM
#define KLIM 11
#endif
// 16-element leaves are stored as 4 byte planes in the basis TF: byte 64k+4e+j = coordinate byte 4j+k of element e
static void kg(V *p, int k, u32 base, long nz, long no) {
  if (!k || no <= 0) return;
  if (kl && k < KLIM) {
    int l = kl;
    kl = 0;
    kg(p, k, base, nz, no);
    hl(kl = l, 4, base, base + (no < 1 << k ? no : 1 << k));
    return;
  }
  long h = 1L << (k - 1), s = 4 * h, a = nz > h ? (nz - h) * 4 : 0, z = nz < h ? nz : h;
  u32 x = base >> (k - 1);
  V t[3][4];
  tw(x, t[0]);
  if (k > 1 && nz == 2 * h && no >= nz) {
    tw(2 * x, t[1]);
    tw(2 * x + 2, t[2]);
    s /= 2;
    for (long i = 0; i < s; i += 4) {
      V y[16];
      UN for (int j = 0; j < 16; j++) y[j] = p[i + j / 4 * s + j % 4];
      b4(y, y + 8, t[0], x >> 16);
      b4(y + 4, y + 12, t[0], x >> 16);
      b4(y, y + 4, t[1], x >> 15);
      b4(y + 8, y + 12, t[2], x >> 15);
      UN for (int j = 0; j < 16; j++) p[i + j / 4 * s + j % 4] = y[j];
    }
    if (k > 2)
      for (int i = 0; i < 4; i++) kg(p + i * s, k - 2, base + i * h / 2, h / 2, h / 2);
    return;
  }
  for (long i = 0; i < a; i += 4) b4(p + i, p + i + s, t[0], x >> 16);
  if (no > h && 4 * z > a) memcpy(p + s + a, p + a, 64 * (4 * z - a));
  kg(p, k - 1, base, z, no < h ? no : h);
  kg(p + s, k - 1, base + h, z, no - h);
}
#define LO_ _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14)
#define HI_ _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15)
// top PLC layers of one coset block, message -> buffer, 16-element leaves
static void top16(const V *a, V *o, int k, u32 base, long r0, long r1) {
  static __thread V t[CP][4];
  u32 hh[CP];
  long st = 4L << k;
  for (int j = 0; j < PLC; j++)
    for (int b = 0; b < 1 << j; b++) {
      u32 x = (base >> k + PLC - 1 - j) + 2 * b;
      tw(x, t[(1 << j) + b]);
      hh[(1 << j) + b] = x >> 16;
    }
  int sm = (base >> k) + CP <= 256, nt = k > 9;
  for (long r = r0; r < r1; r += 4) {
    if (sm) {
      for (int v = 0; v < 4; v++) {
        V y[CP];
        U64 for (int i = 0; i < CP; i++) y[i] = i < PCH ? a[i * st + r + v] : ZV;
        U64 for (int q = PLC - 1; q >= 0; q--) U64 for (int i = 0; i < CP; i++) if (!(i >> q & 1)) {
          B1(y[i], y[i + (1 << q)], t[(CP + i) >> (q + 1)][0])
        }
        if (nt) {
          U64 for (int i = 0; i < CP; i++) _mm512_stream_si512(o + i * st + r + v, y[i]);
        } else {
          U64 for (int i = 0; i < CP; i++) o[i * st + r + v] = y[i];
        }
      }
      continue;
    }
    static __thread V y[CP][4];
    for (int i = 0; i < CP / 4; i++) {
      V z[16];
      UN for (int j = 0; j < 16; j++) z[j] =
          i + j / 4 * (CP / 4) < PCH ? a[(i + j / 4 * (CP / 4)) * st + r + j % 4] : ZV;
      b4(z, z + 8, t[1], hh[1]);
      b4(z + 4, z + 12, t[1], hh[1]);
      b4(z, z + 4, t[2], hh[2]);
      b4(z + 8, z + 12, t[3], hh[3]);
      UN for (int j = 0; j < 16; j++) y[i + j / 4 * (CP / 4)][j % 4] = z[j];
    }
    for (int i = 0; i < 4; i++) {
      V z[16];
      UN for (int j = 0; j < 16; j++) z[j] = y[4 * i][j];
      b4(z, z + 8, t[4 + i], hh[4 + i]);
      b4(z + 4, z + 12, t[4 + i], hh[4 + i]);
      b4(z, z + 4, t[8 + 2 * i], hh[8 + 2 * i]);
      b4(z + 8, z + 12, t[9 + 2 * i], hh[9 + 2 * i]);
      if (nt) {
        UN for (int j = 0; j < 16; j++) _mm512_stream_si512(o + (4 * i + j / 4) * st + r + j % 4, z[j]);
      } else {
        UN for (int j = 0; j < 16; j++) o[(4 * i + j / 4) * st + r + j % 4] = z[j];
      }
    }
  }
  _mm_sfence();
}
static void commitl(Tr *t, int l, const F *D) {
  int wv = 1 << (fb[l] - 2);
  long m = (long)PCH << lk[l], n = (long)nco[l] << lk[l], z = (long)CP << lk[l];
  if (wv == 4) {
    static V M[32];
    mkm(M, inv, 2);
    _Pragma("omp parallel for")
    for (long i = 0; i < 4 * m; i += 4) {
      V y[4], *d = (V *)D + i, *o = (V *)EL[l] + i;
      UN for (int j = 0; j < 4; j += 2) {
        V z[2] = {_mm512_permutex2var_epi64(d[j], LO_, d[j + 1]), _mm512_permutex2var_epi64(d[j], HI_, d[j + 1])};
        lin(z, 2, M, y + j);
      }
      UN for (int j = 0; j < 4; j++) y[j] = _mm512_permutexvar_epi8(PK, y[j]);
      V a = _mm512_shuffle_i64x2(y[0], y[1], 0x88), b = _mm512_shuffle_i64x2(y[0], y[1], 0xdd),
        c = _mm512_shuffle_i64x2(y[2], y[3], 0x88), e = _mm512_shuffle_i64x2(y[2], y[3], 0xdd);
      o[0] = _mm512_shuffle_i64x2(a, c, 0x88);
      o[1] = _mm512_shuffle_i64x2(b, e, 0x88);
      o[2] = _mm512_shuffle_i64x2(a, c, 0xdd);
      o[3] = _mm512_shuffle_i64x2(b, e, 0xdd);
    }
  } else
    memcpy(EL[l], D, 64 * wv * m);
  V *w = (V *)EL[l] + z * wv + 64;
  if (z * wv > 1 << 20) {
    if (wv != 4) abort();
    long y = 1L << lk[l];
    for (long b = 0; b < n; b += z) {
      _Pragma("omp parallel for schedule(dynamic)")
      for (int i = 0; i < 64; i++) top16((V *)EL[l], w, lk[l], b, i * y / 16, (i + 1) * y / 16);
      _Pragma("omp parallel for schedule(dynamic)")
      for (int i = 0; i < CP; i++) {
        EH = (F *)(w - b * wv);
        kl = l;
        kg(w + 4 * y * i, lk[l], b + y * i, y, y);
      }
    }
  } else
    _Pragma("omp parallel for schedule(dynamic)")
  for (long b = 0; b < n; b += z) {
    V *w = WK;
    EH = (F *)(w - b * wv);
    if (wv == 4 && PLC == 4 && lk[l] >= 4) {
      long y = 1L << lk[l];
      top16((V *)EL[l], w, lk[l], b, 0, 4 * y);
      kl = l;
      for (int i = 0; i < CP; i++) kg(w + 4 * y * i, lk[l], b + y * i, y, y);
      continue;
    }
    memcpy(w, EL[l], 64 * wv * m);
    if (wv == 4)
      kl = l, kg(w, PLC + lk[l], b, m, z);
    else
      kf(w, wv, PLC + lk[l], b, m, z), hl(l, wv, b, b + z);
  }
  up(NH[l], n, lk[l] + tz[l], l);
  u8 rt[32];
  top(toplev(l), 1, rt, l);
  NOT_BLOCK(tr_sendb(t, rt, 32);)
  IF_BLOCK(tr_root(t, rt, l, lk[l] + tz[l]);)
  if (RH_[l]) {
    int rh = RH_[l], b = 0, w = 4 * wv;
    while (1 << b < KQ + rh - 1) b++;
    static F o[128], g[1024], u[1024], v[1024];
    tr_xof(t, gf[l], o, 2 * rh);
    memset(g, 0, sizeof g);
    for (int j = 0; j < rh; j++) {
      memset(u, 0, sizeof u);
      for (int c = 0; c < KQ; c++) {
        F y = F0;
        for (int i = w; i--;) y = fm(y, o[rh + j]) ^ D[c * w + i];
        u[c] = fm(y, o[j]);
      }
      for (int s = b; s--;) {
        for (int x = 0; x < 1 << b - s; x++) {
          F e = om(x);
          for (int c = 0; c < 1 << s; c++)
            v[x << s | c] = u[x >> 1 << s + 1 | c] ^ fm(e, u[x >> 1 << s + 1 | 1 << s | c]);
        }
        memcpy(u, v, 16 << b);
      }
      for (int x = 0; x < 1 << b; x++) {
        F y = u[x];
        for (int s = 0; j >> s; s++)
          if (j >> s & 1) y = fm(y, om(x >> s));
        g[x] ^= y;
      }
    }
    for (int s = 0; s < b; s++) {
      for (int x = 0; x < 1 << b - s; x += 2) {
        F e = om(x);
        for (int c = 0; c < 1 << s; c++) {
          F y = g[x << s | c] ^ g[x + 1 << s | c];
          v[x << s | 1 << s | c] = y;
          v[x << s | c] = g[x << s | c] ^ fm(e, y);
        }
      }
      memcpy(g, v, 16 << b);
    }
    for (int i = KQ + rh - 1; i < 1 << b; i++)
      if (!fz(g[i])) abort();
    tr_send(t, g, KQ + rh - 1);
  }
}
// opened leaves of level l recomputed from the message: low 8 index bits first (in cache), all queries a block
AI void fl_(V *x, const V *p, long h, long a, int wv, u32 q) {
  if (a < h) memcpy(x + a, p + a, 64 * (h - a));
  if (wv == 4) {
    V t[4];
    tw(q, t);
    for (long j = 0; j < a; j += 4) {
      V u[4], v[4];
      UN for (int y = 0; y < 4; y++) u[y] = p[j + y], v[y] = p[j + y + h];
      b4(u, v, t, q >> 16);
      UN for (int y = 0; y < 4; y++) x[j + y] = u[y];
    }
  } else {
    V t = BF(om(q)), t1 = x64(t);
    for (long j = 0; j < a; j++) x[j] = vx(p[j], vf(p[j + h], t, t1));
  }
}
static void leafl(Tr *t, int l) {
  int wv = 1 << (fb[l] - 2), lo = lk[l] < 8 ? 0 : 8, hi = lk[l] - lo;
  long m = (long)PCH * wv << hi, z = (long)CP * wv << hi;
  V *e = (V *)EL[l], *x = e + ((long)CP * wv << lk[l]) + 64;
  static __thread V y[128 * 16];
  if (QN[l] > 255) abort();
  if (lo) _Pragma("omp parallel for schedule(dynamic)")
  for (long b = 0; b < (long)PCH << hi; b++)
    for (int i = 0; i < QN[l]; i++) {
      const V *p = e + (b * wv << 8);
      for (int k = 7; k >= 0; k--, p = y) fl_(y, p, wv << k, wv << k, wv, QP[l][i] >> k);
      memcpy(x + (i + 1) * z + b * wv, y, 64 * wv);
    }
  for (int i = 0; i < QN[l]; i++) {
    const V *p = lo ? x + (i + 1) * z : e;
    for (int k = PLC + hi - 1; k >= 0; k--, p = x) {
      long h = (long)wv << k, a = m - h;
      if (a < 0) {
        memmove(x, p, 64 * m);
        continue;
      }
      fl_(x, p, h, a > h ? h : a, wv, QP[l][i] >> k + lo);
    }
    memcpy(LB_ + 640 * QI[i], x, 64 * wv);
  }
}
#define EV(p) _mm512_shuffle_i64x2(VL(p), VL((p) + 4), 0x88)
#define OD(p) _mm512_shuffle_i64x2(VL(p), VL((p) + 4), 0xdd)
// last rounds: P builds the weight table on the final indices and runs the sumcheck to one point
static void tail(Tr *t, const Wt *ws, const int *r0, F *D) {
  static F Af[8192];
  F e[QM], c[2];
  int kfin = lk[NLV - 1], n = CP << kfin;
  memset(D + (PCH << kfin), 0, 16 * (CP - PCH << kfin));
  memset(Af, 0, sizeof Af);
  for (int l = 0; l < NLV; l++) {
    int sh = NR_ - r0[l];
    if (l == NLV - 1) memcpy(Af, A2, 16 * PCH << kfin);
    for (int i = 0; i < QN[l]; i++) {
      F x = QB[l][i];
      for (int j = 0; j < sh; j++) x = fm(x, fx(F1, fm(RS[r0[l] + j], fx(F1, om(QP[l][i] >> j)))));
      e[i] = x;
    }
    addq(Af, l, kfin, e, sh);
    for (int p = 0; p < NP[l]; p++) {
      F x = PCF[l][p];
      for (int j = r0[l]; j < NR_; j++) x = fm(x, fx(F1, fx(RS[j], ETA[l][p][6 + j])));
      eql(ETA[l][p] + 6 + NR_, kfin + PLC, SB);
      for (int i = 0; i < n; i++) Af[i] = fx(Af[i], fm(x, SB[i]));
    }
  }
  TAIL(1)
  for (; n > 1; n /= 2) {
    c[0] = c[1] = F0;
    for (int i = 0; i < n; i += 2)
      Af[i + 1] = fx(Af[i + 1], Af[i]), D[i + 1] = fx(D[i + 1], D[i]), c[0] = fx(c[0], fm(Af[i], D[i])),
             c[1] = fx(c[1], fm(Af[i + 1], D[i + 1]));
    F r = rnd(t, c, 1, -1);
    for (int i = 0; i < n; i += 2) Af[i / 2] = fx(Af[i], fm(r, Af[i + 1])), D[i / 2] = fx(D[i], fm(r, D[i + 1]));
  }
  TAIL(0)
}
#include "mask.h"
void pc_open(Tr *t, const V *IN, const Wt *w) {
  double t0 = now(), t1;
  long b0 = t->n;
  coins(t);
  t1 = now();
  pc_tm[2] = t1 - t0;
  static V MP[32];
  lm_make(&CO, inv);
  mkk();
  mkm(MP, RH, 2);
  F *e1 = malloc(16L * NW << Gg), c[2];
  for (int k = 0; k < NW; k++) eqt(w[k].rl, Gg, e1 + ((long)k << Gg));
  V c0[3] = {ZV, ZV, ZV}, c2[3] = {ZV, ZV, ZV};
  long nt = (long)PCH << (LN - 3);

  _Pragma("omp parallel")
  {
    V c1[3] = {ZV, ZV, ZV}, c3[3] = {ZV, ZV, ZV};
    _Pragma("omp for schedule(dynamic,4)")
    for (long ti = 0; ti < nt; ti++) {
      long h = ti / PCH, ch = ti % PCH, B = (ch << LN - 3) + h, o = B * 128;
      V x[NW], *d = (V *)DT + o, *a = (V *)AT + o;
      int nz = 0;
      const F *wi[NW];
      if (B >> Gg >= GnU) {
        memset(d, 0, 8192);
        memset(a, 0, 8192);
        continue;
      }
      for (int k = 0; k < NW; k++) {
        F q = B >> Gg < Gmo ? F0 : fm(w[k].top[(B >> Gg) - Gmo], e1[(k << Gg) + (B & (1 << Gg) - 1)]);
        if (fz(q)) continue;
        x[nz] = BF(q), wi[nz++] = w[k].in;
      }
      for (int g = 0; g < 64; g++) {
        const V *q = IN + ti * TS + g * 32;
        UN for (int i = 0; i < 16; i++) _mm_prefetch((char *)(q + 128 + i), _MM_HINT_T0),
            _mm_prefetch((char *)(q + 144 + i), _MM_HINT_T0);
        link(q, d + 2 * g);
      }
      for (int g = 0; g < 64; g++) {
        V y[2], z[2];
        UN for (int i = 0; i < 2; i++) {
          V s[3] = {ZV, ZV, ZV};
          for (int k = 0; k < nz; k++) MAC(s, x[k], VL(wi[k] + 8 * g + 4 * i))
          y[i] = rd3(s);
        }
        z[0] = _mm512_permutex2var_epi64(y[0], LO_, y[1]);
        z[1] = _mm512_permutex2var_epi64(y[0], HI_, y[1]);
        lin(z, 2, MP, a + 2 * g);
      }
      for (int g = 0; g < 128; g += 4) UN for (int i = 0; i < 2; i++) {
          MAC(c1, a[g + i], d[g + i])
          MAC(c3, vx(a[g + i], a[g + i + 2]), vx(d[g + i], d[g + i + 2]))
        }
    }
    _Pragma("omp critical")
    for (int i = 0; i < 3; i++) c0[i] ^= c1[i], c2[i] ^= c3[i];
  }
  free(e1);
  c[0] = vh(rd3(c0));
  c[1] = vh(rd3(c2));
  pc_tm[3] = now() - t1;
  t1 = now();
  V r1, r = BF(rnd(t, c, gf[0], 0));
  r1 = x64(r);
  for (int f = 1; f < FB0; f++) {
    for (int i = 0; i < 3; i++) c0[i] = c2[i] = ZV;
    for (long i = 0; i < nt * (32 >> f); i++) {
      V *d = (V *)DT + 8 * i, *a = (V *)AT + 8 * i, x[4], y[4];
      UN for (int j = 0; j < 4; j++) {
        int k = j / 2 * 4 + j % 2;
        x[j] = vx(d[k], vf(vx(d[k], d[k + 2]), r, r1));
        y[j] = vx(a[k], vf(vx(a[k], a[k + 2]), r, r1));
      }
      UN for (int j = 0; j < 4; j++)((V *)DT)[4 * i + j] = x[j], ((V *)AT)[4 * i + j] = y[j];
      UN for (int j = 0; j < 2; j++) {
        MAC(c0, x[j], y[j])
        MAC(c2, vx(x[j], x[j + 2]), vx(y[j], y[j + 2]))
      }
    }
    c[0] = vh(rd3(c0));
    c[1] = vh(rd3(c2));
    r = BF(rnd(t, c, gf[0], 0));
    r1 = x64(r);
  }

  _Pragma("omp parallel for")
  for (long i = 0; i < nt * RPT; i++) {
    V *d = (V *)DT + 4 * i, *a = (V *)AT + 4 * i;
    UN for (int j = 0; j < 2; j++) {
      ((V *)D2)[2 * i + j] = vx(d[j], vf(vx(d[j], d[j + 2]), r, r1));
      ((V *)A2)[2 * i + j] = vx(a[j], vf(vx(a[j], a[j + 2]), r, r1));
    }
  }
  pc_tm[4] = now() - t1;
  pc_tm[5] = pc_tm[6] = pc_tm[7] = 0;
  long m = nt * 8 * RPT;
  if (Gmo) fold8(t, w, m);
  int r0[8];
  for (int l = 0; l < NLV; l++) {
    r0[l] = NR_;
    t1 = now();
    if (l + 1 < NLV)
      commitl(t, l + 1, D2), pinl(t, l + 1, D2);
    else
      tr_send(t, D2, KQ);
    pc_tm[5] += now() - t1;
    t1 = now();
    query(t, l);
    if (!l && !keep) reop(IN, QP[0], QN[0]);
    if (l)
      leafl(t, l);
    else
      for (int i = 0; i < QN[l]; i++) {
        leaf0(QD[i], (u64 *)(LB_ + 640 * i));
        IF_MASK(seal_column((F *)(LB_ + 640 * i), QD[i]); continue;)
        if (Gmo) memcpy(LB_ + 640 * i + 512, EP_ + QD[i], 16);
        if (pc_sl) {
          V *c = (V *)(LB_ + 640 * i);
          for (int s = 0; s < 9; s++) VS(c + s, vx(VL(c + s), cs1(QD[i], 4 * s)));
          memcpy(LB_ + 640 * i + 528, pc_sl + 5L * QD[i], 80);
        }
      }
    if (Gmo && !l) rk4();
    paths(t, l, l ? 16 << fb[l] : NOT_MASK(LF0 + 4 * Gmo + 80 * !!pc_sl) IF_MASK(16 * COLUMN_WORDS));
    pc_by[l] = t->n - b0;
    b0 = t->n;
    pc_tm[6] += now() - t1;
    t1 = now();
    if (l + 1 == NLV) {
      tail(t, w, r0, D2);
      pc_tm[8] = now() - t1;
      break;
    }
    addt(A2, l);
    for (int k = 0; k < fb[l + 1]; k++, m /= 2) {
      for (int i = 0; i < 3; i++) c0[i] = c2[i] = ZV;
      for (long i = 0; i < m; i += 8) {
        V a = EV(A2 + i), d = EV(D2 + i);
        MAC(c0, a, d)
        MAC(c2, vx(a, OD(A2 + i)), vx(d, OD(D2 + i)))
      }
      c[0] = vh(rd3(c0));
      c[1] = vh(rd3(c2));
      r = BF(rnd(t, c, gf[l + 1], l + 1));
      r1 = x64(r);
      for (long i = 0; i < m; i += 8) {
        V a = EV(A2 + i), d = EV(D2 + i), a1 = OD(A2 + i), d1 = OD(D2 + i);
        VS(A2 + i / 2, vx(a, vf(vx(a, a1), r, r1)));
        VS(D2 + i / 2, vx(d, vf(vx(d, d1), r, r1)));
      }
    }
    pc_tm[7] += now() - t1;
  }
}
