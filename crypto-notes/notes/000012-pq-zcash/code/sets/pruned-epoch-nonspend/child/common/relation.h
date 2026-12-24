// relation.h: files (32-byte nodes), rows, the relation as a term list and an adder list
#pragma once
#include "field.h"
#include "layer_kernels.h"
#ifndef DEP
#define DEP 14
#endif
typedef std::array<u64, 4> Wd;
// SERVICE: a row takes any word g and chains it into a keyed hash, so all message words enter BLAKE3 (112 more adders, a ninth place bit)
// LIST (with SERVICE): a row hashes g and the digest of the older words under a fixed key, so that the digest runs forward
#ifdef SERVICE
enum { SV = 1 };
#else
enum { SV = 0 };
#endif
#ifdef LIST
enum { LS = 1 };
#else
enum { LS = 0 };
#endif
enum {
  NC = 16,
  MR = 8,
  XA = DEP + 1,
  NSL = DEP + 12 + 4 * SV,
  AX = 16 * XA,
  NAX = 176 + 64 * SV,
  PLB = 8 + SV,          // bits of a place
  NBR = 128 + 64 * SV,   // bit rows; row k sits at place bpl(k)
  NAD = 240 + 128 * SV,  // half words that may hold a sum; adder(i) says which do
  wG = AX,
  wLO = AX + 4,
  wHI = AX + 8,
  wTT = AX + 12,
  wPV = AX + 16,
  wO = AX + 20,
  wP = AX + 24,
  wPN = AX + 28,
  wPL,
  wPC,
  wWW,
  wSEL,
  wS2,
  wRID,
  wST,
  wEN,
  wD0 = AX + 40,
  wB0 = AX + 42,
  wA0 = AX + 44,
  wC0 = AX + 46,
  wS = AX + 48,
  wBW = wS + 120, // wS + pi: word of bit row pi
  wOUT_ = wS + 116, // service: the keyed hash, and that of the row before
  wNK = wS + 184,
  wIN = wS + 188,
  bU = 16,
  bE = 20,
  bLIVE = 24,
  bCT,
  bSA
};
static u64 PK[4] = {1, 2, 3, 4}, KA0[4] = {0xdd7b310ecfa0d906, 0x40ac9aceb22094ea, 0xbae0d2c11854518a, 0xe20cc9f03ffa39c7};
static const u64 KL0[4] = {0xc834d39062495468, 0xc7a47cdfc22b91cb, 0x3010611f3df79ad6, 0x773101c8e55a380e};
static inline int bpl(int k) { return k < 128 ? 128 + k : 256 + k; }
static inline bool adder(int i) { return !SV || i < 232 || i >= 256; }
static const u64 cN = 5ull << 48 | 0xabull << 56, cL = 4ull << 48 | 0xabull << 56, cC = 0xacull << 56,
                 cD[2] = {0, LS ? 64 | 10ull << 32 : SV ? 40 | 27ull << 32 : 32 | 10ull << 32},
                 cI[2] = {0xA54FF53A3C6EF372, 0xBB67AE856A09E667};
// H = TurboSHAKE128(key[32] | data[128] | pos[7], D), lane 20 = pos | (D + 0x80) << 56; nf_w = BLAKE3's last call on (cv = ka, w, 32 B)
static Wd Hh(const u64 *key, const u64 *d, u64 pos) {
  u64 s[25] = {};
  memcpy(s, key, 32);
  memcpy(s + 4, d, 128);
  s[20] = pos;
  kp(s);
  return {s[0], s[1], s[2], s[3]};
}
static Wd nf(const Wd &ka, u64 w) {
  u64 m[8] = {w}, o[8];
  G(ka.data(), m, 0, o, 32, 10);
  return {o[0], o[1], o[2], o[3]};
}
static bool lt(const Wd &a, const Wd &b) {
  for (int i = 3; i >= 0; i--)
    if (a[i] != b[i]) return a[i] < b[i];
  return 0;
}
struct File {
  u64 w, lo, D;
  vector<Wd> z;
  vector<vector<Wd>> N;
  Wd prev, c;
  u64 pos() { return w | lo << 24 | cC; }
  void four(int h, long a, u64 *o) {
    for (int j = 0; j < 4; j++) {
      Wd x = {};
      if (h < 0) x = z[std::min<long>(3 * a + j, z.size() - 1)];
      else if (4 * a + j < N[h].size()) x = N[h][4 * a + j];
      memcpy(o + 4 * j, x.data(), 32);
    }
  }
  void build(u64 w_, u64 lo_, vector<Wd> s, Wd pv) {
    w = w_;
    lo = lo_;
    prev = pv;
    std::sort(s.begin(), s.end(), lt);
    z = {Wd{}};
    z.insert(z.end(), s.begin(), s.end());
    z.push_back({~0ull, ~0ull, ~0ull, ~0ull});
    N.assign(DEP, {});
    u64 d[16];
    long n = (s.size() + 3) / 3;
    D = 1;
    while (n > 1L << 2 * D) D++;
    for (int h = 0; h < D; h++, n = (n + 3) / 4)
      for (long a = 0; a < n; a++) four(h - 1, a, d), N[h].push_back(Hh(PK, d, h ? cN : cL));
    four(D - 1, 0, d);
    c = Hh(prev.data(), d, pos());
  }
};
struct Rw {
  u64 w[NSL * 16];
}; // slots 0 leaf, 1..DEP-1 children, DEP record, then the aux words above
static int in_src(int lam, int ln) {
  if (lam > DEP || ln > 20) return -1;
  return ln == 20 ? lam == 0 ? wPL : lam < DEP ? wPN : wPC : ln < 4 ? (lam == DEP ? wPV : wP) + ln : lam * 16 + ln - 4;
}
// adders on half words h = 2 (word - AX) + half; nodes from 2 NAX on are rotr(x ^ y, r). Row 2 pi + half: s = half word of wS + pi, s = p +
// q mod 2^32. pi = 4 tau + 2 k + g/2
struct Nd_ {
  int x, y, r;
};
struct Ad {
  int p, q;
};
struct Blake {
  vector<Nd_> n;
  Ad a[NAD];
  int mt[7], mg[7];
  Blake() {
    auto h = [](int w, int g) { return 2 * (w - AX) + (g & 3); };
    u8 s[16], t[16], pm[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    for (int i = 0; i < 16; i++) s[i] = i;
    int b[4], d[4], ms[7][16];
    for (int i = 0; i < 4; i++) b[i] = h(wB0, i), d[i] = h(wD0, i);
    for (auto &x : a) x = {-1, -1};
    for (int r = 0; r < 7; r++) {
      for (int j = 0; j < 16; j++)
        if (!(ms[r][j] = s[j])) mt[r] = 4 * r + j / 8 * 2 + j % 2, mg[r] = j / 2 % 4;
      for (int i = 0; i < 16; i++) t[i] = s[pm[i]];
      memcpy(s, t, 16);
    }
    auto nn = [&](int x, int y, int r) {
      n.push_back({x, y, r});
      return 2 * NAX + (int)n.size() - 1;
    };
    for (int u = 0; u < 29; u++)
      for (int g = 0, e = u / 2 & 1; g < 4; g++) {
        int &B = b[g + e & 3], &D = d[g + 3 * e & 3];
        a[8 * u + g] = {u < 28 ? h(wS + 4 * u - 4, g) : -1, B};
        if (SV && u < 28) {
          int m = ms[u / 4][8 * e + 2 * g + u % 2], k = 256 + 4 * u + g;
          a[k % NAD] = {a[8 * u + g].p, m < 8 ? m : LS ? 2 * (wIN - AX) + m - 8 : m == 8 ? h(wWW, 0) : -1};
          a[8 * u + g].p = 2 * (wS - AX) + k;
        }
        D = nn(D, h(wS + 4 * u, g), u & 1 ? 8 : 16);
        a[8 * u + 4 + g] = {u < 28 ? h(wS + 4 * u - 2, g + 2 * !(u & 1)) : -1, D};
        if (u < 28) B = nn(B, h(wS + 4 * u + 2, g), u & 1 ? 7 : 12);
      }
    for (int r = 0; r < 7 * !SV; r++) {
      Ad &x = a[8 * mt[r] + mg[r]];
      a[232 + r] = {x.p, h(wWW, r & 1)};
      x.p = 2 * (wS - AX) + 232 + r;
    }
  }
};
static const Blake blake;
enum { H0 = 2 * (wS - AX), NN = 2 * NAX + 228 };
static void borrow(const u64 *a, const u64 *b, u64 *D) {
  u64 c = 0;
  for (int h = 0; h < 4; h++) {
    unsigned __int128 d = (unsigned __int128)a[h] - b[h] - c;
    u64 ci = (u64)d ^ a[h] ^ b[h];
    c = d >> 64 & 1;
    D[h] = ci >> 1 | c << 63;
  }
}
static void row_tag(Rw &r, const Wd &ka, u64 w) {
  u64 *x = r.w;
  x[wA0] = ka[0];
  x[wA0 + 1] = ka[1];
  x[wB0] = ka[2];
  x[wB0 + 1] = ka[3];
  for (int i = 0; i < 2; i++) x[wD0 + i] = cD[i], x[wC0 + i] = cI[i];
  x[wWW] = w | w << 32;
  u32 v[NN];
  memcpy(v, x + AX, 8 * NAX);
  int k = 0;
  auto nd = [&] {
    auto &q = blake.n[k];
    u32 y = v[q.x] ^ v[q.y];
    v[2 * NAX + k++] = y >> q.r | y << 32 - q.r;
  };
  auto ad = [&](int i) {
    int p = blake.a[i].p;
    if (p >= H0 + 232) v[p] = v[blake.a[p - H0].p] + w;
    v[H0 + i] = (p < 0 ? 0 : v[p]) + v[blake.a[i].q];
  };
  for (int u = 0; u < 29; u++)
    for (int g = 0; g < 4; g++) {
      ad(8 * u + g);
      nd();
      ad(8 * u + 4 + g);
      if (u < 28) nd();
    }
  memcpy(x + wS, v + H0, 960);
  Wd g = nf(ka, w);
  memcpy(x + wG, g.data(), 32);
}
static void row_fin(Rw &r, int D, u64 a, int u, u64 pos, const u64 *prev) {
  u64 *x = r.w;
  memcpy(x + wLO, x + 4 * u, 64);
  borrow(x + wLO, x + wG, x + wBW);
  borrow(x + wG, x + wHI, x + wBW + 4);
  for (int h = 0; h + 1 < D; h++, a /= 4) x[wSEL] |= 1ull << 4 * h + a % 4;
  memcpy(x + wTT, x + 16 * DEP + 4 * a, 32);
  x[wS2] = 1ull << D - 1 | 1ull << bU + u | 1ull << bE + a | 3ull << bLIVE;
  memcpy(x + wPV, prev, 32);
  memcpy(x + wP, PK, 32);
  x[wPN] = cN;
  x[wPL] = cL;
  x[wPC] = pos;
}
static void row_read(Rw &r, const Wd &ka, File &f) {
  row_tag(r, ka, f.w);
  Wd g = nf(ka, f.w);
  long p = std::lower_bound(f.z.begin(), f.z.end(), g, lt) - f.z.begin() - 1, a = p / 3;
  f.four(-1, a, r.w);
  for (int h = 0; h < f.D; h++) f.four(h, a >> 2 * h + 2, r.w + 16 * (h + 1 < f.D ? h + 1 : DEP));
  row_fin(r, f.D, a, p % 3, f.pos(), f.prev.data());
}
struct St {
  u64 hr[4], z[2];
  struct {
    u64 ka[4], lo, be;
  } r[MR];
};
enum { NST = 6 + 6 * MR }; // the port
// terms: table (0 A, 1 B, 2 C), place (lam, q < 8), weight co Y^(ka%3) th^(ka/3), word (w >= 0; -1 the constant 1; -2-i port word i), view
// (0 bytes in mask j, 1 bit j), row factor (0 this row, 1 next row, 2 sum over rows), family
struct Te {
  int t, lam, q, ka, w, vw, j, rf, fam;
  u64 co;
};
AI u64 bm(int j) { return _pdep_u64(j, 0x0101010101010101) * 255; }
static vector<Te> terms() {
  vector<Te> o;
  int f = 0;
  auto bit = [&](int t, int lam, int q, int ka, int w, int j) { o.push_back({t, lam, q, ka, w, 1, j, 0, f, 1}); };
  auto wr = [&](int t, int lam, int q, int ka, int w, int n = 1, int rf = 0, int m = 255, u64 co = 1) {
    for (int h = 0; h < n; h++) o.push_back({t, lam, q, ka + h, w < 0 ? w - h : w + h, 0, m, rf, f, co});
  };
  auto cs = [&](int lam, int q, int ka, u64 c) { o.push_back({1, lam, q, ka, -1, 0, 255, 0, f, c}); };
#define FAM(n, x)                                                                                                                          \
  f++;                                                                                                                                     \
  for (int a = 0; a < n; a++) { x; }
  FAM(4 * DEP - 4, bit(0, a / 4, a % 4, 0, wSEL, a))
  FAM(4 * DEP - 4, wr(1, a / 4, a % 4, 0, 16 + 4 * a, 4)) FAM(DEP, bit(0, a, 4, 0, wS2, a))
      FAM(DEP, wr(1, a, 4, 0, wTT, 4)) // links up, top link
      FAM(4 * DEP - 4, bit(2, a / 4, 6, 0, wSEL, a); bit(2, a / 4 + 1, 6, 0, wSEL, a)) FAM(DEP, bit(2, a, 6, 0, wS2, a))
          FAM(1, bit(2, 0, 6, 0, wS2, bLIVE); bit(0, DEP, 0, 0, wS2, bCT); bit(0, DEP, 1, 0, wS2, bSA); wr(1, DEP, 1, 0, -2, 4);
              for (int h = 0; h < 4 * (SV - LS); h++) cs(DEP, 1, 4 + h, KA0[h]))
#ifdef LIST
  FAM(1, wr(1, DEP, 0, 4, wOUT_, 4)) FAM(1, wr(1, DEP, 0, 4, wNK, 4)) FAM(1, wr(2, 15, 4, 0, wIN, 4)) FAM(1, wr(2, 15, 4, 0, wNK, 4, 1))
  FAM(1, wr(1, DEP, 0, 0, wO, 4)) FAM(MR, bit(0, a, 5, 0, wRID, a); cs(a, 5, 4, 1)) FAM(MR, wr(1, 8 + a, 5, 0, wIN, 4))
  FAM(MR, bit(1, a, 5, 4, wS2, bLIVE)) FAM(MR, bit(1, a, 5, 5, wS2, bSA)) FAM(MR, bit(1, a, 5, 5, wST, a))
  FAM(MR / 2, wr(1, a, 7, 2, wOUT_, 4); wr(1, a, 7, 2, -8 - 6 * (a + MR / 2), 4))
  FAM(1, wr(2, 15, 6, 4, wA0, 2); wr(2, 15, 6, 6, wB0, 2); for (int h = 0; h < 4; h++) cs(15, 6, 4 + h, KL0[h]))
  FAM(MR, bit(0, 8 + a, 5, 0, wEN, a); wr(1, 8 + a, 5, 0, -8 - 6 * a, 4); wr(1, 8 + a, 5, 4, -12 - 6 * a, 1, 0, 255, 1 << 24))
#elif defined SERVICE
  FAM(2, wr(1, DEP, a, 4, wA0, 2); wr(1, DEP, a, 6, wB0, 2))
  FAM(1, wr(1, DEP, 0, 4, wNK, 4)) FAM(1, wr(2, 15, 4, 0, wOUT_, 4)) FAM(1, wr(2, 15, 4, 0, wNK, 4, 1)) // keys: the first, the next
  FAM(1, wr(1, DEP, 0, 0, wO, 4)) FAM(MR, bit(0, a, 5, 0, wRID, a); cs(a, 5, 4, 1)) FAM(MR, wr(1, 8 + a, 5, 0, wOUT_, 4))
  FAM(MR, bit(1, a, 5, 4, wS2, bLIVE))
  FAM(MR, bit(0, 8 + a, 5, 0, wEN, a); wr(1, 8 + a, 5, 0, -8 - 6 * a, 4); wr(1, 8 + a, 5, 4, -12 - 6 * a, 1, 0, 255, 1 << 24))
#else
  FAM(1, wr(1, DEP, 0, 0, wO, 4)) FAM(MR, bit(0, a, 5, 0, wRID, a); wr(1, a, 5, 0, -8 - 6 * a, 4); cs(a, 5, 4, 1))
  FAM(MR, wr(1, a, 5, 0, wA0, 2); wr(1, a, 5, 2, wB0, 2)) FAM(MR, bit(1, a, 5, 4, wS2, bLIVE))
  FAM(MR, bit(0, 8 + a, 5, 0, wEN, a); wr(1, 8 + a, 5, 0, -12 - 6 * a, 1, 0, 255, 1 << 24))
#endif
                  FAM(MR, wr(1, 8 + a, 5, 4 * SV, wPC, 1, 0, 0x38)) FAM(MR, bit(0, a, 7, 0, wST, a); cs(a, 7, 0, 1); cs(a, 7, 1, 1))
                      FAM(MR, bit(1, a, 7, 0, wRID, a)) FAM(MR, bit(1, a, 7, 1, wS2, bSA)) FAM(3, bit(0, 8 + a, 7, 0, wS2, bU + a))
                          FAM(3, wr(1, 8 + a, 7, 0, wLO, 8)) FAM(3, wr(1, 8 + a, 7, 0, 4 * a, 4)) FAM(3, wr(1, 8 + a, 7, 4, 4 * a + 4, 4))
                              FAM(4, bit(0, 12 + a, 7, 0, wS2, bE + a)) FAM(4, wr(1, 12 + a, 7, 0, wTT, 4))
                                  FAM(4, wr(1, 12 + a, 7, 0, 16 * DEP + 4 * a, 4))
                                      FAM(1, bit(0, 11, 7, 0, wS2, bLIVE); bit(0, 15, 6, 0, wS2, bLIVE);
                                          for (int h = 0; h < 4; h++) cs(11, 7, h, PK[h]); cs(11, 7, 4, cN); cs(11, 7, 5, cL);
                                          cs(11, 7, 6, cC); cs(15, 6, 1, cD[1]); cs(15, 6, 2, cI[0]);
                                          cs(15, 6, 3, cI[1])) FAM(1, wr(2, 11, 7, 0, wP, 6); wr(2, 11, 7, 7, wWW))
                                          FAM(1, wr(2, 11, 7, 6, wPC, 1, 0, 0x80); wr(2, 11, 7, 7, wPC, 1, 0, 7, 1 | 1ull << 32))
                                              FAM(1, wr(2, 15, 6, 0, wD0, 2); wr(2, 15, 6, 2, wC0, 2))
                                                  FAM(5, bit(2, 15, 0, a, wS2, bLIVE); if (a < 3) bit(2, 15, 0, 0, wS2, bU + a);
                                                      if (a < 4) bit(2, 15, 0, 1, wS2, bE + a); if (a < 2)
                                                          bit(2, 15, 0, 2, wS2, bCT + a)) FAM(2, bit(2, 15, 0, 3 + a, wBW + 3 + 4 * a, 63))
                                                      FAM(1, wr(2, 15, 1, 0, wPV, 4)) FAM(1, wr(2, 15, 1, 0, wO, 4, 1))
                                                          FAM(1, wr(2, 15, 1, 4, wRID); wr(2, 15, 1, 4, wEN); wr(2, 15, 1, 4, wRID, 1, 1);
                                                              wr(2, 15, 1, 4, wST, 1, 1);
                                                              wr(2, 15, 2, 0, wST, 1, 2)) FAM(1, wr(2, 15, 3, 0, SV ? wOUT_ : wG, 4))
                                                              FAM(2, wr(2, 15, 3, a, wS + 108 + a); wr(2, 15, 3, a, wS + 111 - a)) FAM(
                                                                  2, wr(2, 15, 3, 2 + a, wS + 114 + a, 1, 0, 0x33, 1 << 16);
                                                                  wr(2, 15, 3, 2 + a, wS + 114 + a, 1, 0, 0xcc, kinv(1 << 16))) return o;
}
// also: B(lam, q <= 4) += sum_(h<4) ka_h Out(lam)[h]; place (15,2) sums to BE = sum X^j be_j; bit rows pi = place - 128
static E rzc(int b) {
  u64 x = 1ull << (1 << b);
  return E(km(x, kinv(x ^ 1)));
} // eq(rzc, z) = const X^z
// bit rows of one row: pi < 120 adders, A = shl(s+q), B = shl(s+p), C = k + shl k, k = s+p+q; pi >= 120 borrows of lo - g, g - hi: A = x +
// c, B = y + c, C = y + D, c = shl D
static void bitrows(const Rw &r, u64 *A, u64 *B, u64 *C) {
  u32 v[NN + 1], *a = (u32 *)A, *b = (u32 *)B, *c = (u32 *)C;
  memcpy(v + 1, r.w + AX, 8 * NAX);
  v[0] = 0;
  for (int k = 0; k < 228; k++) {
    auto &q = blake.n[k];
    u32 y = v[1 + q.x] ^ v[1 + q.y];
    v[1 + 2 * NAX + k] = y >> q.r | y << 32 - q.r;
  }
  for (int i = 2 * 116; i < 2 * NBR; i++) a[i] = b[i] = c[i] = 0;
  for (int i = 0; i < NAD; i++) {
    if (!adder(i)) continue;
    u32 s = v[1 + H0 + i], p = v[1 + blake.a[i].p], q = v[1 + blake.a[i].q], k = s ^ p ^ q;
    a[i] = (s ^ q) << 1;
    b[i] = (s ^ p) << 1;
    c[i] = k ^ k << 1;
  }
  for (int i = 0; i < 8; i++) {
    u64 D = r.w[wBW + i], k = D << 1 | (i & 3 ? r.w[wBW + i - 1] >> 63 : 0), y = r.w[i < 4 ? wG + i : wHI + i - 4];
    A[120 + i] = r.w[i < 4 ? wLO + i : wG + i - 4] ^ k;
    B[120 + i] = y ^ k;
    C[120 + i] = y ^ D;
  }
}
