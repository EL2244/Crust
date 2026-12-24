// cells of the three nodes Kec(1), Kec(0), SigAlg for the stock signer
#pragma once
#include "stock_signer.h"
namespace sk {
// ---- Keccak leaf. Row i<1600 = state bit 64(5y+x)+z, rows 1600+64x+z = theta, 1920..1926 round constants, 1927,1928
// pad positions. Lane u = round u (P0|P2|Nm0-16 state, P1|P3|Nm17-33 x0, z0|z1|Nm34-50 carries)
enum {
  nW = 51,
  nI = 55,
  nB = 56,
  rC = 1920,
  qT = 1024,
  qI = 1664,
  qR = 1672,
  bD = 0,
  bR = 1024,
  bO = 1152,
  bJ = 1280,
  bY = 1760,
  bX = 1880
};
static u64 RCK[24];
static int ROT[25], SRC_[1600];
static void kinit() {
  if (RCK[0]) return;
  u8 s = 1;
  for (int r = 0; r < 24; r++)
    for (int j = 0; j < 7; j++) {
      if (s & 1) RCK[r] |= 1ULL << ((1 << j) - 1);
      s = s << 1 ^ (s >> 7) * 0x71;
    }
  int x = 1, y = 0;
  for (int t = 0; t < 24; t++) {
    ROT[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
    int z = y;
    y = (2 * x + 3 * y) % 5;
    x = z;
  }
  for (x = 0; x < 5; x++)
    for (y = 0; y < 5; y++)
      for (int z = 0; z < 64; z++)
        SRC_[64 * (y + 5 * ((2 * x + 3 * y) % 5)) + ((z + ROT[x + 5 * y]) & 63)] = 64 * (x + 5 * y) + z;
}  // row read by B[.]
static inline u64 rol(u64 x, int r) { return x << r | x >> (-r & 63); }
static void tr64(u64* rows) {
  static const u64 clear[6] = {~0ULL / 3, ~0ULL / 5, ~0ULL / 17, ~0ULL / 257, ~0ULL / 65537, ~0ULL >> 32};
  for (unsigned pass = 6; pass-- > 0;)
    for (unsigned p = 0, h = 1u << pass; p < 32; p++) {
      u64 *lo = rows + p + (p & -h), d = (lo[0] >> h ^ lo[h]) & clear[pass];
      lo[0] ^= d << h;
      lo[h] ^= d;
    }
}
static void kconst(int ph, int j, u64* o) {
  o[0] = o[1] = o[2] = 0;
  for (int u = ph ? 24 : 0; u < 144; u++)
    if (j < 7 ? RCK[u % 24] >> ((1 << j) - 1) & 1 : !ph && u == (j == 7 ? 95 : 119)) o[u >> 6] |= 1ULL << (u & 63);
}
struct Kc {
  u64 pf[6][NR];
  int16_t z[2][NC];
  u64 fin[25];
  int ph, ok;
};
static inline void sb(Kc& c, int r, u64 v, int n = 1) {
  for (int i = 0; i < n; i++) c.pf[4][r + i] |= (v >> i & 1) << nB;
}
static void kec(Kc& c, int ph, const u64* in, const u64 W[4][17]) {
  kinit();
  static u64 T[5][30][192];
  memset(T, 0, sizeof T);
  memset(&c, 0, sizeof c);
  c.ph = ph;
  u64 X[25] = {};
  for (int u = ph ? 24 : 0; u <= 144; u++) {
    u64 B[25], s[3][25] = {}, D[5] = {}, C[5];
    for (int x = 0; x < 5; x++)
      for (int y = 0; y < 5; y++) B[y + 5 * ((2 * x + 3 * y) % 5)] = rol(X[x + 5 * y], ROT[x + 5 * y]);
    auto ad = [&](int w, u64 p) {
      u64 a = s[0][w] & p;
      s[0][w] ^= p;
      u64 b = s[1][w] & a;
      s[1][w] ^= a;
      s[2][w] ^= b;
    };
    int j = (u - 48 * ph) / 24;
    bool bd = u % 24 == 0;
    for (int w = 0; w < (u == (ph ? 48 : 120) ? 8 : 25); w++) {
      u64 b = B[w / 5 * 5 + (w + 1) % 5], d = B[w / 5 * 5 + (w + 2) % 5];
      T[1][w][u] = b ^ d;
      ad(w, B[w]);
      ad(w, ~b & d);
    }
    if (u > 24 * ph) ad(0, RCK[(u - 1) % 24]);
    else
      for (int w = 0; w < 25; w++) ad(w, in[w]);
    if (bd && u >= 48 * ph && j < 4)
      for (int w = 0; w < 17; w++) ad(w, W[j][w]);
    if (!ph && (u == 96 || u == 120)) ad(u == 96 ? 0 : 8, 31), ad(16, 1ULL << 63);
    if (u < 144) {
      for (int x = 0; x < 5; x++) C[x] = s[0][x] ^ s[0][x + 5] ^ s[0][x + 10] ^ s[0][x + 15] ^ s[0][x + 20];
      for (int x = 0; x < 5; x++) D[x] = C[(x + 4) % 5] ^ rol(C[(x + 1) % 5], 1);
    }
    for (int w = 0; w < 25; w++) {
      ad(w, D[w % 5]);
      T[0][w][u] = X[w] = s[0][w];
      T[2][w][u] = s[1][w];
      T[3][w][u] = s[2][w];
    }
    if (u < 144)
      for (int x = 0; x < 5; x++) {
        u64 t[4] = {};
        for (int i = 0; i < 12; i++) {
          int a = (x + (i < 6 ? 4 : 1)) % 5;
          u64 p = rol(i % 6 < 5 ? X[a + 5 * (i % 6)] : D[a], i / 6);
          for (int b = 0; b < 4; b++) {
            u64 q = t[b] & p;
            t[b] ^= p;
            p = q;
          }
        }
        T[0][25 + x][u] = D[x];
        for (int b = 1; b < 4; b++) T[1 + b][25 + x][u] = t[b];
      }
  }
  memcpy(c.fin, X, 200);
  for (int w = 0; w < 30; w++) {
    for (int p = 0; p < 5; p++)
      for (int b = 0; b < 3; b++) tr64(T[p][w] + 64 * b);
    for (int z = 0; z < 64; z++) {
      int i = 64 * w + z;
      auto t = [&](int p, int b) { return T[p][w][64 * b + z]; };
      for (int b = 0; b < 2; b++) {
        c.pf[2 * b][i] = t(0, b);
        c.pf[2 * b + 1][i] = t(1, b);
        for (int h = 0; h < 2; h++)
          _mm512_storeu_si512(c.z[b] + 64 * i + 32 * h, _mm512_maskz_set1_epi16(t(2, b) >> 32 * h, 1) |
                                                            _mm512_maskz_set1_epi16(t(3, b) >> 32 * h, 2) |
                                                            _mm512_maskz_set1_epi16(t(4, b) >> 32 * h, 4));
      }
      u64 n = t(0, 2) | t(1, 2) << 17 | t(2, 2) << 34;
      if (w < 25) n |= (in[w] >> z & 1) << nI;
      if (w < 17)
        for (int j = 0; j < 4; j++) n |= (W[j][w] >> z & 1) << (nW + j);
      c.pf[4][i] = n;
      if (w > 24) c.pf[5][qT + i - 1600] = t(3, 2), c.pf[5][qT + i - 1280] = t(4, 2);
      else if (!w && !(z & (z + 1))) c.pf[5][qI + __builtin_popcount(z)] = t(3, 2);
    }
  }
  for (int j = 0; j < 9; j++) {
    u64 o[3];
    kconst(ph, j, o);
    c.pf[0][rC + j] = o[0];
    c.pf[2][rC + j] = o[1];
    c.pf[4][rC + j] = o[2];
  }
  // SampleInBall on the first 136 output bytes
  const u8* b = (const u8*)c.fin;
  int i = 196, S[256] = {};
  for (int k = 0; k < 128; k++) {
    int v = b[8 + k], o = i == 256, r = !o && v > i;
    sb(c, bD + 8 * k, i - v + 256 * r - o, 8);
    sb(c, bR + k, r);
    sb(c, bO + k, o);
    if (o || r) continue;
    int t = i - 196;
    int y = S[v];
    sb(c, bJ + 8 * t, v, 8);
    sb(c, bY + 2 * t, y, 2);
    u128 lo = 0, hi = 0;
    for (int a = 0; a < 64; a++) {
      int d = a - (v & 63);
      u128 g = S[(v & 192) + a];
      if (d < 0) lo |= g << 2 * (63 + d);
      else if (d > 0) hi |= g << 2 * (d - 1);
    }
    u64 *q = c.pf[5] + qR + 4 * t, M = ~0ULL >> 1;
    q[0] = lo & M;
    q[1] = lo >> 63;
    q[2] = hi & M;
    q[3] = hi >> 63;
    S[v] += 1 + (c.fin[0] >> t & 1) - y;
    S[i++] += y;
  }
  c.ok = i == 256;
}
struct Sc {
  Kc a, b;
  Sig s;
  i32 t1[8][256], w1[8][256];
  i64 v[8][256];
  u8 b0[200];
};
// stock Verify and the two leaves: 0, "invalid", or "squeeze" (valid; ask for another signature)
static const char* leaves(Sc& c, const u8* pk, const u8* msg, const u8* sg) {
  Sig& s = c.s;
  if (memcmp(pk, RHO, 32) || !sdec(s, sg)) return "invalid";
  upb(c.t1[0], pk + 32, 2048, 10);
  sib(s.c, s.ct);
  if (!vfy(c.t1, s, c.w1, c.v)) return "invalid";
  alignas(8) u8 b[200] = {}, x[1088] = {}, mu[64], ct[64];
  blk0(b, pk, msg);
  xof(256, b, 114, mu, 64);
  chal(ct, mu, c.w1);
  if (memcmp(ct, s.ct, 64)) return "invalid";
  b[114] = 31;
  b[135] = 128;
  memcpy(c.b0, b, 200);
  pkb(x + 64, c.w1[0], 2048, 4);
  kec(c.a, 1, (u64*)b, (u64(*)[17])x);
  kec(c.b, 0, c.a.fin, (u64(*)[17])(x + 544));
  return c.a.ok && c.b.ok ? 0 : "squeeze";
}
}
