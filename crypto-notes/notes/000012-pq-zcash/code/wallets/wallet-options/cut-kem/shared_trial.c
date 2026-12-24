// Shared trial at rank 4: 16 records in vector lanes, M keys, one re-encryption. CUT=0: stock shape (11,5); CUT=1: cut
// shape (9,4). Signed Montgomery reduction as in Seiler (ePrint 2018/039); Barrett by round(2^26/q). The dither of u is t
// = t0 + q t1 < Pq; the lift floor(qb/P) reads no key. Test code: own hash layout, Keccak for every hash, 16-bit tag.
#include <immintrin.h>
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef __m256i V;
typedef int16_t i16;
typedef uint16_t u16;
typedef uint64_t U;
typedef U W4 __attribute__((vector_size(32)));
#define Q 3329
#define S1 _mm256_set1_epi16
#define AD _mm256_add_epi16
#define SB _mm256_sub_epi16
#define AN _mm256_and_si256
#define XO _mm256_xor_si256
#define OR _mm256_or_si256
#define ML _mm256_mullo_epi16
#define SA _mm256_srai_epi16
#define BU (CUT ? 9 : 11)
#define BV (CUT ? 4 : 5)
#define CW (64 * BU + 16 * BV)
static const U RC[24] = {1,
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
static const int RO[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                           25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
#define ROL(x, n) ((n) ? ((x) << (n)) | ((x) >> (64 - (n))) : (x))
static void kf(W4 *a) {
  for (int r = 0; r < 24; r++) {
    W4 c[5], b[25];
#pragma GCC unroll 5
    for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) {
      int x = i % 5, y = i / 5;
      W4 d = c[(x + 4) % 5] ^ ROL(c[(x + 1) % 5], 1), t = a[i] ^ d;
      b[y + 5 * ((2 * x + 3 * y) % 5)] = ROL(t, RO[i]);
    }
#pragma GCC unroll 25
    for (int i = 0; i < 25; i++) {
      int x = i % 5, y = i - x;
      a[i] = b[i] ^ (~b[y + (x + 1) % 5] & b[y + (x + 2) % 5]);
    }
    a[0] ^= RC[r];
  }
}
static inline void t4(const V *i, V *o) {
  V a = _mm256_unpacklo_epi16(i[0], i[1]), b = _mm256_unpackhi_epi16(i[0], i[1]), c = _mm256_unpacklo_epi16(i[2], i[3]),
    d = _mm256_unpackhi_epi16(i[2], i[3]);
  o[0] = _mm256_unpacklo_epi32(a, c);
  o[1] = _mm256_unpackhi_epi32(a, c);
  o[2] = _mm256_unpacklo_epi32(b, d);
  o[3] = _mm256_unpackhi_epi32(b, d);
}
static inline void u4(const V *o, V *i) {
  const V p = _mm256_setr_epi8(0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12, 13, 6, 7, 14, 15, 0, 1, 8, 9, 2, 3, 10, 11, 4, 5, 12,
                               13, 6, 7, 14, 15);
  V x[4];
  for (int k = 0; k < 4; k++) x[k] = _mm256_shuffle_epi8(o[k], p);
  V a = _mm256_unpacklo_epi32(x[0], x[1]), b = _mm256_unpackhi_epi32(x[0], x[1]), c = _mm256_unpacklo_epi32(x[2], x[3]),
    d = _mm256_unpackhi_epi32(x[2], x[3]);
  i[0] = _mm256_unpacklo_epi64(a, c);
  i[1] = _mm256_unpackhi_epi64(a, c);
  i[2] = _mm256_unpacklo_epi64(b, d);
  i[3] = _mm256_unpackhi_epi64(b, d);
}
// one permutation a record: ni, no lane words (multiples of 4) in and out
static void H(const V *in, int ni, int dom, V *out, int no) {
  W4 s[4][25];
  memset(s, 0, sizeof s);
  for (int w = 0; w < ni / 4; w++) {
    V o[4];
    t4(in + 4 * w, o);
    for (int g = 0; g < 4; g++) s[g][w] = (W4)o[g];
  }
  for (int g = 0; g < 4; g++) {
    s[g][24] += dom;
    kf(s[g]);
  }
  for (int w = 0; w < no / 4; w++) {
    V o[4];
    for (int g = 0; g < 4; g++) o[g] = (V)s[g][w];
    u4(o, out + 4 * w);
  }
}
static i16 Z[128], ZQ[128];
static inline V mm(V a, V b, V bq) { return SB(_mm256_mulhi_epi16(a, b), _mm256_mulhi_epi16(ML(a, bq), S1(Q))); }
static inline V mv(V a, V b) { return mm(a, b, ML(b, S1(-3327))); }
static inline V br(V a) { return SB(a, ML(_mm256_mulhrs_epi16(_mm256_mulhi_epi16(a, S1(20159)), S1(32)), S1(Q))); }
static inline V cn(V a) {
  a = br(a);
  return AD(a, AN(SA(a, 15), S1(Q)));
}
static void ntt(V *r) {
  int k = 1;
  for (int l = 128; l >= 2; l >>= 1)
    for (int s = 0; s < 256; s += 2 * l) {
      V z = S1(Z[k]), zq = S1(ZQ[k]);
      k++;
      for (int j = s; j < s + l; j++) {
        V t = mm(r[j + l], z, zq);
        r[j + l] = SB(r[j], t);
        r[j] = AD(r[j], t);
      }
    }
  for (int j = 0; j < 256; j++) r[j] = br(r[j]);
}
static void inv(V *r) {
  int k = 127;
  for (int l = 2; l <= 128; l <<= 1)
    for (int s = 0; s < 256; s += 2 * l) {
      V z = S1(Z[k]), zq = S1(ZQ[k]);
      k--;
      for (int j = s; j < s + l; j++) {
        V t = r[j], a = AD(t, r[j + l]);
        r[j] = (l == 8 || l == 64) ? br(a) : a;
        r[j + l] = mm(SB(r[j + l], t), z, zq);
      }
    }
  for (int j = 0; j < 256; j++) r[j] = mv(r[j], S1(1441));
}
#define BM(o, x, xz, GET)                                                                                              \
  for (int i = 0; i < 256; i += 2) {                                                                                   \
    V c0 = S1(0), c1 = c0;                                                                                             \
    for (int k = 0; k < 4; k++) {                                                                                      \
      V b0 = GET(k, i), b1 = GET(k, i + 1), q0 = ML(b0, S1(-3327)), q1 = ML(b1, S1(-3327));                            \
      c0 = AD(c0, AD(mm(x[k][i], b0, q0), mm(xz[k][i / 2], b1, q1)));                                                  \
      c1 = AD(c1, AD(mm(x[k][i], b1, q1), mm(x[k][i + 1], b0, q0)));                                                   \
    }                                                                                                                  \
    o[i] = br(c0);                                                                                                     \
    o[i + 1] = br(c1);                                                                                                 \
  }
static void tw(V x[4][256], V xz[4][128]) {
  for (int k = 0; k < 4; k++)
    for (int i = 0; i < 128; i++) {
      int z = Z[64 + i / 2];
      xz[k][i] = mv(x[k][2 * i + 1], S1(i & 1 ? -z : z));
    }
}
static inline V gb(const V *w, int p, int n) {
  int o = p & 15;
  V x = _mm256_srl_epi16(w[p >> 4], _mm_cvtsi32_si128(o));
  x = OR(x, _mm256_sll_epi16(w[(p >> 4) + 1], _mm_cvtsi32_si128(16 - o)));
  return AN(x, S1((1 << n) - 1));
}
static void cbd(const V *w, V *o) {
  for (int i = 0; i < 64; i++) {
    V d = AD(AN(w[i], S1(0x5555)), AN(_mm256_srli_epi16(w[i], 1), S1(0x5555)));
    for (int j = 0; j < 4; j++) {
      o[4 * i + j] = SB(AN(d, S1(3)), AN(_mm256_srli_epi16(d, 2), S1(3)));
      d = _mm256_srli_epi16(d, 4);
    }
  }
}
static inline V rd(V y, V add, int b) {
  V a = _mm256_mulhi_epu16(_mm256_slli_epi16(y, 4), S1((i16)((1 << (12 + b)) / Q))),
    r = SB(AD(_mm256_slli_epi16(y, b), add), ML(a, S1(Q)));
  for (int t = 1; t < 4; t++) a = SB(a, _mm256_cmpgt_epi16(r, S1(t * Q - 1)));
  return AN(a, S1((1 << b) - 1));
}
static i16 sh[M][4][256], Cc[M][256], he[M][16], om[1024];
static i16 AT[M / 8][5][4][256][8] __attribute__((aligned(32))), TT[M / 8][1280][8] __attribute__((aligned(32))),
    T1[M / 8][1024][8] __attribute__((aligned(32)));
static inline V sel(const i16 *p, long st, const V *ix) {
  V x = S1(0);
  for (int g = 0; g < M / 8; g++)
    x = OR(x, _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(_mm_load_si128((void *)(p + g * st))), ix[g]));
  return x;
}
static void rmd(const V *l, int n, V *w) {
  if (n == 4) {
    w[0] = w[1] = w[2] = w[3] = SA(AD(AD(l[0], l[1]), AD(l[2], l[3])), 15);
    return;
  }
  int h = n / 2;
  V d[128];
  for (int i = 0; i < h; i++) {
    V g = SA(XO(l[i], l[h + i]), 15);
    d[i] = SB(XO(_mm256_min_epi16(_mm256_abs_epi16(l[i]), _mm256_abs_epi16(l[h + i])), g), g);
  }
  rmd(d, h, w);
  V b = S1(32767), p = S1(0);
  for (int i = 0; i < h; i++) {
    V y = AD(l[h + i], SB(XO(l[i], w[i]), w[i]));
    w[h + i] = SA(y, 15);
    p = XO(p, w[h + i]);
    d[i] = _mm256_abs_epi16(y);
    b = _mm256_min_epi16(b, d[i]);
  }
  for (int i = 0; i < h; i++) {
    V f = AN(p, _mm256_cmpeq_epi16(d[i], b));
    p = XO(p, f);
    w[h + i] = XO(w[h + i], f);
    w[i] = XO(w[i], w[h + i]);
  }
}
static V o[1280];
static void enc(const V *pt, const V *ix) {
  static V r[4][256], rz[4][128], e[256], w[68], jw[688], y[256], sd[32];
  const V *s = pt;
  int ns = 32; // pt = word (16) | H(ek) (16); the word is the codeword if CUT
  if (!CUT) {
    H(pt, 32, 1, sd, 32);
    s = sd + 16;
    ns = 16;
  }
  for (int k = 0; k < 4; k++) {
    H(s, ns, 16 + k, w, 64);
    cbd(w, r[k]);
    ntt(r[k]);
  }
  tw(r, rz);
  if (CUT)
    for (int k = 0; k < 10; k++) H(s, ns, 32 + k, jw + 68 * k, 68);
  for (int c = 0; c < 5; c++) {
#define GA(k, i) sel(AT[0][c][k][i], 5 * 4 * 256 * 8, ix)
    BM(y, r, rz, GA) inv(y);
    H(s, ns, 20 + c, w, 64);
    cbd(w, e);
    int b = c < 4 ? BU : BV;
    for (int i = 0; i < 256; i++) {
      V m = c < 4 ? S1(0) : SA(_mm256_sll_epi16(pt[i >> 4], _mm_cvtsi32_si128(15 - (i & 15))), 15), x = AD(y[i], e[i]);
      if (CUT) {
        V z = rd(cn(x), AD(gb(jw, 256 * BU * c + b * i, b), sel(TT[0][256 * c + i], 1280 * 8, ix)), b);
        o[256 * c + i] =
            c < 4 ? AN(AD(z, sel(T1[0][256 * c + i], 1024 * 8, ix)), S1(511)) : XO(z, AN(m, S1(1 << (BV - 1))));
      } else
        o[256 * c + i] = rd(cn(AD(x, AN(m, S1(1665)))), S1(1664), b);
    }
  }
}
static void mkix(V id, V *ix) {
  for (int g = 0; g < M / 8; g++) {
    V t = SB(id, S1(8 * g)), in = _mm256_cmpeq_epi16(AN(t, S1(~7)), S1(0));
    ix[g] = OR(AD(ML(AN(t, S1(7)), S1(0x202)), S1(0x100)), _mm256_andnot_si256(in, S1(0x8080)));
  }
}
static u16 rec[16][CW + 16] __attribute__((aligned(32)));
static u16 tag[16];
static V trial(void) {
  static V w[CW + 84], c[1280], u[4][256], uz[4][128], v[256], y[256], m[256], pt[32], bp[32], k[32], hc[16], ix[M / 8];
  for (int i = 0; i < CW; i += 4) {
    V t[4];
    for (int g = 0; g < 4; g++) {
      int a = 2 * g;
      t[g] = _mm256_setr_epi64x(*(U *)&rec[a][i], *(U *)&rec[a + 1][i], *(U *)&rec[a + 8][i], *(U *)&rec[a + 9][i]);
    }
    u4(t, w + i);
  }
  for (int i = 0; i < CW; i += 68) H(w + i, 68, 2, hc, 16);
  for (int i = 0; i < 1024; i++) {
    V b = c[i] = gb(w, BU * i, BU);
    u[i >> 8][i & 255] = CUT ? AD(ML(b, S1(6)), _mm256_srli_epi16(AD(_mm256_srli_epi16(b, 8), b), 1))
                             : _mm256_mulhrs_epi16(_mm256_slli_epi16(b, 4), S1(Q));
  }
  for (int i = 0; i < 256; i++) {
    c[1024 + i] = gb(w, 1024 * BU + BV * i, BV);
    v[i] = _mm256_mulhrs_epi16(_mm256_slli_epi16(c[1024 + i], 15 - BV), S1(Q));
  }
  for (int j = 0; j < 4; j++) ntt(u[j]);
  tw(u, uz);
  V id = S1(0), tg = _mm256_loadu_si256((void *)tag);
  for (int i = 0; i < 32; i++) bp[i] = id;
  for (int a = 0; a < M; a++) {
#define GS(k, i) S1(sh[a][k][i])
    BM(y, u, uz, GS) inv(y);
    for (int i = 0; i < 256; i++) {
      V z = _mm256_abs_epi16(br(SB(CUT ? AD(v[i], S1(Cc[a][i])) : v[i], y[i])));
      y[i] = SB(S1(Q), _mm256_slli_epi16(z, 2));
    }
    if (CUT)
      rmd(y, 256, m);
    else
      for (int i = 0; i < 256; i++) m[i] = SA(y[i], 15);
    for (int i = 0; i < 16; i++) {
      V x = S1(0);
      for (int j = 0; j < 16; j++) x = OR(x, AN(m[16 * i + j], S1(1 << j)));
      pt[i] = x;
      pt[16 + i] = S1(he[a][i]);
    }
    H(pt, 32, 1, k, 16);
    H(k, 16, 3, k, 4);
    V hit = _mm256_cmpeq_epi16(k[0], tg);
    id = _mm256_blendv_epi8(id, S1(a), hit);
    for (int i = 0; i < 32; i++) bp[i] = _mm256_blendv_epi8(bp[i], pt[i], hit);
  }
  mkix(id, ix);
  enc(bp, ix);
  V d = S1(0);
  for (int i = 0; i < 1280; i++) d = OR(d, XO(o[i], c[i]));
  return _mm256_cmpeq_epi16(d, S1(0));
}
static int cb() {
  int x = rand();
  return (x & 1) + (x >> 1 & 1) - (x >> 2 & 1) - (x >> 3 & 1);
}
static void rme(int *w, int n) {
  if (n == 4) {
    w[0] = w[1] = w[2] = w[3] = rand() & 1;
    return;
  }
  int h = n / 2, p = 0;
  rme(w, h);
  for (int i = 0; i < h; i++) {
    int b = i < h - 1 ? rand() & 1 : p;
    p ^= b;
    w[h + i] = b;
    w[i] ^= b;
  }
}
int main() {
  for (int i = 0; i < 128; i++) {
    int b = 0;
    for (int j = 0; j < 7; j++) b |= (i >> j & 1) << (6 - j);
    long z = 2285;
    for (int j = 0; j < b; j++) z = z * 17 % Q;
    Z[i] = z > Q / 2 ? z - Q : z;
    ZQ[i] = (i16)(Z[i] * -3327);
  }
  for (int a = 0; a < M; a++) {
    static V s[4][256], sz[4][128], e[256], y[256];
    int sc[4][256], t[1280];
    for (int i = 0; i < 16; i++) he[a][i] = rand();
    for (int i = 0; i < 1280; i++) TT[a / 8][i][a & 7] = t[i] = rand() % Q;
    for (int i = 0; i < 1024; i++) T1[a / 8][i][a & 7] = om[i] = rand() & 511;
    for (int k = 0; k < 4; k++) {
      for (int i = 0; i < 256; i++) s[k][i] = S1(sc[k][i] = cb());
      ntt(s[k]);
      for (int i = 0; i < 256; i++) sh[a][k][i] = _mm256_extract_epi16(s[k][i], 0);
    }
    tw(s, sz);
    for (int c = 0; c < 4; c++)
      for (int k = 0; k < 4; k++)
        for (int i = 0; i < 256; i++) AT[a / 8][c][k][i][a & 7] = rand() % Q - 1664;
    for (int c = 0; c < 4; c++) {
#define GK(k, i) S1(AT[a / 8][k][c][i][a & 7])
      BM(y, s, sz, GK) for (int i = 0; i < 256; i++) e[i] = S1(cb());
      ntt(e);
      for (int i = 0; i < 256; i++)
        AT[a / 8][4][c][i][a & 7] = _mm256_extract_epi16(br(AD(mv(y[i], S1(1353)), e[i])), 0);
    }
    for (int i = 0; i < 256; i++) {
      long x = 0;
      for (int k = 0; k < 4; k++)
        for (int j = 0; j < 256; j++) {
          int p = (i - j) & 255;
          x += (long)(j <= i ? 1 : -1) * sc[k][j] * (2 * t[256 * k + p] + 2L * Q * om[256 * k + p] - Q + 1);
        }
      x += 32 * (Q - 16 - 2 * t[1024 + i]);
      Cc[a][i] = ((x + 512 + 1024L * Q * 4096 * 1024) >> 10) % Q;
    }
  }
  int ok = 0, bad = 0, N = 200;
  for (int it = 0; it < N; it++) {
    static V pt[32], k[16], ix[M / 8];
    i16 p[32][16], id[16];
    for (int l = 0; l < 16; l++) {
      int w[256];
      rme(w, 256);
      id[l] = rand() % M;
      for (int i = 0; i < 16; i++) {
        int x = 0;
        for (int j = 0; j < 16; j++) x |= w[16 * i + j] << j;
        p[i][l] = x;
        p[16 + i][l] = he[id[l]][i];
      }
    }
    memcpy(pt, p, sizeof p);
    mkix(_mm256_loadu_si256((void *)id), ix);
    enc(pt, ix);
    H(pt, 32, 1, k, 16);
    H(k, 16, 3, k, 4);
    memcpy(tag, k, 32);
    memset(rec, 0, sizeof rec);
    for (int l = 0; l < 16; l++)
      for (int i = 0; i < 1280; i++) {
        int b = i < 1024 ? BU * i : 1024 * BU + BV * (i - 1024);
        unsigned x = ((u16 *)&o[i])[l];
        rec[l][b >> 4] |= x << (b & 15);
        rec[l][(b >> 4) + 1] |= x >> (16 - (b & 15));
      }
    ok += __builtin_popcount(_mm256_movemask_epi8(trial())) / 2;
    for (int l = 0; l < 16; l++) rec[l][rand() % CW] ^= 1 << (rand() & 15);
    bad += __builtin_popcount(_mm256_movemask_epi8(trial())) / 2;
  }
  double best = 1e9;
  for (int r = 0; r < 300; r++) {
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC, &a);
    for (int i = 0; i < 4; i++) trial();
    clock_gettime(CLOCK_MONOTONIC, &b);
    double t = ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec) / 64e3;
    if (t < best) best = t;
  }
  printf("CUT %d keys %d bytes %d accepted %d/%d flipped accepted %d\n", CUT, M, 2 * CW, ok, 16 * N, bad);
  fprintf(stderr, "CUT %d keys %d least us a record %.1f\n", CUT, M, best);
}
