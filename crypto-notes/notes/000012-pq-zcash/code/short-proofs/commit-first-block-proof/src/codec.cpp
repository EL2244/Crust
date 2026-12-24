// codec.cpp: encoder and decoder between records (full transcripts) and wires (the bytes sent)
// It shares public_rounds.h with the prover, whose test builds select a dishonest strategy by the variable "cheat";
// here that is the constant 0
extern "C" {
#include "field.h"
}
#include "field8.h"
#include "layout.h"
#include "program.h"
#include "codec.h"
#include <algorithm>
#include "oracle_calls.h"
#include "kernels.h"
// Decoder state: DC holds the shape string, record offsets d[], nonce table NN and EX read by dc_init.
// st: the transcript's 256-bit hash state; CO: the 25-word output of the last step's compression.
// stp: number of the next transcript step (its tag); wp: write pointer into the record.
Dec DC;
static u64 st[4], CO[25];
static int stp;
static u8 *wp;
enum { cheat };
// PT, QT: scratch tables passed to helpE. sg_: (offset, length) pairs of record bytes that the wire carries.
// HI[u]: inverse map that solves the fold's left-out symbols of table u. kp_: 1 for each record byte that is sent.
static F PT[512], QT[512];
static vector<u32> sg_;
static LM HI[2];
static vector<u8> kp_;
#define CI(i) (*(F *)(CO + 4 + 2 * (i)))
// One oracle compression: input block x[0..24], output written to x[25..49].
static void k1(u64 *x) {
  memcpy(x + 25, x, 200);
  ob1(x + 25);
}
static int srch(u64 *x, int g, int n);
// One transcript step: copies message m (nb bytes) into the record and absorbs it in blocks of ML words, tagged
// kind 1 with the step number. The last block is ground by g bits; its nonce goes into the record after the message.
// Returns 0 if no nonce is found.
static int step(const void *m, int nb, int g, int) {
  u64 x[50] = {};
  memcpy(wp, m, nb);
  for (int k = nblk(nb / 8); k--; nb -= 8 * ML) {
    memcpy(x, st, 32);
    memset(x + 4, 0, 8 * ML);
    memcpy(x + 4, wp, std::min(8 * ML, nb));
    wp += std::min(8 * ML, nb);
    x[TL] = TAG(1, stp++);
    if (k)
      k1(x);
    else if (!srch(x, g, 32 << g))
      return 0;
    memcpy(st, x + 25, 32);
  }
  memcpy(CO, x + 25, 200);
  memcpy(wp, x + TL, 4);
  wp += 4;
  return 1;
}
#define ST(m, n, g)                                                                                                    \
  if (!step(m, n, g, 1)) return 0
// sv: the element of K for a 32-bit slot value, through the cell basis CW.
// psy: reads symbol o from the record's byte-interleaved layout (four bytes spaced 8 apart in 32-byte groups).
AI F sv(u32 a) { return CW.t[0][a & 255] ^ CW.t[1][a >> 8 & 255] ^ CW.t[2][a >> 16 & 255] ^ CW.t[3][a >> 24]; }
AI u32 psy(const u64 *p, int o) {
  const u8 *q = (u8 *)p + o / 8 * 32 + o % 8;
  return q[0] | q[8] << 8 | q[16] << 16 | q[24] << 24;
}
#include "public_rounds.h"
// TC: constants of the tower basis (TC[h+i] = fr^i(t)); TWM: map to the tower basis.
// FR8[n]: matrices of the Frobenius power fr^(8n).
static F TC[128];
static V FR8[16][32], TWM[32];
// Builds a 32-vector matrix of an F2-linear map from the images c of the 128 basis bits.
static void m32(V *M, const F *c) {
  for (int y = 0; y < 16; y++) m8(c + 8 * y, M + 2 * y, M + 2 * y + 1);
}
// Applies the F2-linear map M to eight field elements given as 16 words of byte planes.
AI E a32(const u64 *x, const V *M) {
  V l = ZE, h = ZE;
  U_ for (int y = 0; y < 16; y += 2) {
    V a = _mm512_set1_epi64(x[y]), b = _mm512_set1_epi64(x[y + 1]);
    l = vx3(l, AF(a, M[2 * y]), AF(b, M[2 * y + 2]));
    h = vx3(h, AF(a, M[2 * y + 1]), AF(b, M[2 * y + 3]));
  }
  return {l, h};
}
AI E epb(E a) { return {PB(a.l), PB(a.h)}; } // F2-linear map on byte planes
// Builds the tower basis (TC, TWM), in which fr^h(t) = t + 1 at each level h, and the Frobenius tables FR8.
static void tw_init() {
  F q[128] = {F1}, iv[128];
  for (int l = 0; l < 7; l++) {
    int h = 1 << l;
    F t = F0, u;
    for (int j = 1; fz(t); j++) {
      u = uf((K)1 << j);
      for (int k = 64; k > h; k /= 2) u ^= fsn(u, k);
      t = u ^ fsn(u, h);
    }
    t = fm(u, finv(t));
    for (int i = 0; i < h; i++) q[h + i] = fm(q[i], t);
    for (int i = 0; i < h; i++, t = fs(t)) TC[h + i] = t;
  }
  if (!lm_inv(q, iv)) abort();
  m32(TWM, iv); // tower basis: fr^h(t) = t + 1, TC[h+i] = fr^i(t)
  for (int i = 0; i < 128; i++) q[i] = uf((K)1 << i);
  for (int n = 0; n < 128; n++) {
    if (n % 8 == 0) m32(FR8[n / 8], q);
    for (int i = 0; i < 128; i += 4) VS(q + i, vs(VL(q + i)));
  }
}
// Current tree: 0 the first tree, 1 tree E (answers y), 2 tree L (test polynomial), the last two under sw2.
static int tr_;
// Pointer to the opened column of query s in record r, for the current tree.
static u8 *qof(u8 *r, int s) {
  return tr_ ? r + DC.d[3] + s * (4 * (rE + rL) + 64 * dd) + 64 * std::min(s, tx) + (tr_ - 1) * (4 * rE + 32 * sdep(s))
             : r + DC.d[1] + s * qlen(tq) + 32 * std::min(s, tx);
}
static int nsy() { return tr_ ? tr_ > 1 ? rL : rE : NS; } // tree 0, 1 = E, 2 = L (under sw2)
// Pointer to digest slot i of the current tree: path node i%dd of query i/dd, then the tops.
static u8 *slot(u8 *r, int i) {
  int P = dd, s = i / P;
  return s < tq ? qof(r, s) + 4 * nsy() + 32 * (i % P)
                : qof(r, tq) + 32 * (i - tq * P) + (tr_ > 1) * (32 * (mt - dd) - 4 * rE);
}
// Runs f once for each of the three trees, with the second table's shape for trees 1 and 2, if digests are capped.
template <class A> static void trs(A f) {
  for (tr_ = 0; tr_ < 3; tr_++) {
    if (tr_ == 1) sw2();
    if (UP_) f();
  }
  sw2();
  tr_ = 0;
}
// Rebuilds the Merkle paths of the current tree at positions x: hashes each opened column (kinds 2 and 13), then
// hashes up level by level (kind 3), taking siblings from the digests parked in the first slots.
// Returns 1 if the parked digests left unused are zero.
static int upd(u8 *r, const u32 *x) {
  static u64 w[900][4], c[32][4], col[32][520];
  int ns = nsy(), mw = (ns + 7) / 8 * 4;
  for (int s = 0; s < tq; s++)
    for (int i = 0; i < mw; i++) {
      int n = std::min(8, ns - i / 4 * 8);
      col[s][i] = 0;
      memcpy(col[s] + i, qof(r, s) + i / 4 * 32 + i % 4 * n, n);
    }
  for (int i = 0; i < UP_; i++) memcpy(w[i], slot(r, i), 32);
  auto H = [&](u64 t, int h, auto f) {
    for (int a = 0; a < tq; a += 8) {
      V y[25] = {};
      for (int i = 0; i < 8; i++) ((u64 *)y)[8 * TL + i] = t;
      for (int s = a; s < a + 8 && s < tq; s++) {
        u64 *p = (u64 *)y + s - a;
        p[8 * TL] = t | x[s] >> h | (u64)tr_ << 48;
        f(s, [&](int l, const void *q, int n) {
          for (int i = 0; i < n; i++) p[8 * (l + i)] ^= ((u64 *)q)[i];
        });
      }
      ob8(y);
      for (int i = 0; i < 32; i++) c[a + i % 8][i / 8] = ((u64 *)y)[i];
    }
  };
  // Column hashes: a chain of calls over the column's lanes, ML at a time.
  for (int j = 0, o = 4; o < mw || !j; j++, o += ML)
    H(TAG(ckd(j, mw), j), 0, [&](int s, auto g) {
      g(0, j ? c[s] : col[s], 4);
      g(4, col[s] + o, std::min(mw - o, +ML));
    });
  // Fill the path slots from the sent digests or computed children, and hash each level up to the tops.
  int n = upw(
      x, [&](int i, int k, int a) { memcpy(slot(r, i), k > 1 ? slot(r, a) : (u8 *)(k ? c : w)[a], 32); },
      [&](int h) {
        H(TAG(3, h + 1), h + 1, [&](int s, auto g) {
          for (int j = 0; j < 2; j++) g(4 * (x[s] >> h & 1 ^ j), j ? slot(r, s * dd + h) : (u8 *)c[s], 4);
        });
      });
  u64 z = 0;
  for (; n < UP_; n++) z |= w[n][0] | w[n][1] | w[n][2] | w[n][3];
  return !z;
} // unused digests are zero
// Reads the decoder file (shape, record offsets, nonce table), sets the shape and builds kp_, the mask of record
// bytes that the wire carries. Bytes set to 0 are solved by V, held by nonces or path digests, or are zero rows.
void dc_init(FILE *f) {
  char *s = DC.s;
  fread(s, 160, 1, f);
  fread(DC.d, 112, 1, f);
  Prog::io(f, DC.NN, 0);
  Prog::io(f, DC.EX, 0);
  fclose(f);
  f_init();
  consts();
  shp(s);
  RD = DC.d[5];
  NI = DC.d[6] % 16;
  S7 = DC.d[6] / 16;
  dims();
  gate();
  DC.wl = wirelen();
  hp_init();
  tw_init();
  kp_.assign(reclen(), 1);
  u8 *k = &kp_[0];
  memset(k + DC.d[0] + 4 * NH - 4, 0, 4), memset(k + DC.d[1] - 8, 0, 4 * OT);
  for (int i = 0; i < 4 * tq * OT; i++) qof(k, i / 4)[i % 4 * 8 + 4] = 0;
  // For each table: left-out fold symbols at J-1+aJ are not sent; HI[u] solves them.
  for (int u = 0; u < 2 - OT; u++) {
    F q[128], iv[128];
    int J = u ? J2 : J_;
    for (int i = 0; i < 128; i++)
      q[i] = uf(km(BS[i % 32], (u ? LA2 : LA0)[J - 1 + i / 32 * J])),
      k[DC.d[2 * u] + 4 * (J - 1 + i / 32 * J) + i % 4] = 0;
    if (!lm_inv(q, iv)) abort();
    lm_make(HI + u, iv);
  }
  memset(qof(k, tq) + 32 * mt * !!UP_, 0, hlen());
  for (int i = 0; i < DC.d[7]; i++) k[DC.NN[i / 4 * 4 + 2] + i % 4] = 0;
  // The first four rows of each opened column are not sent.
  for (int s = 0; s < tq; s++)
    for (int i = 0; i < 4 * NS; i++)
      if (int r = i / 4; r < 4) qof(k, s)[r / 8 * 32 + i % 4 * std::min(8, NS - r / 8 * 8) + r % 8] = 0;
  // Digest slots go through dc_cod's own path encoding.
  trs([&] {
    for (int i = 0; i < tq * dd + mt; i++) memset(slot(k, i), 0, 32);
  });
  // Tree E: two symbols per query are not sent; dc_P solves them.
  sw2();
  tr_ = 1;
  for (int i = 0; i < 8 * tq; i++) qof(k, i / 8)[i % 4 * 8 + i / 4 % 2] = 0;
  sw2();
  tr_ = 0;
}
// Encodes record r into wire w if e is given (e: challenge outputs, for the positions), else decodes w into r.
// Copies the sent segments, packs each nonce into nby(g) bytes, then the digests that the paths need.
void dc_cod(u8 *r, u8 *w, const u64 *e) {
  if (sg_.empty())
    for (int i = 0, n = kp_.size(); i < n;) {
      int j = i;
      while (j < n && kp_[j]) j++;
      if (j > i) sg_.insert(sg_.end(), {i, j - i});
      i = j + 1;
    }
  if (!e) memset(r, 0, reclen());
  for (u32 i = 0; i < sg_.size(); w += sg_[i + 1], i += 2) memcpy(e ? w : r + sg_[i], e ? r + sg_[i] : w, sg_[i + 1]);
  // Nonces: shifted right by nsh(g) and kept in nby(g) bytes.
  for (int i = 0; i < DC.d[7]; i += 4) {
    int g = DC.NN[i + 3], n = nby(g);
    u32 *p = (u32 *)(r + DC.NN[i + 2]), c = e ? std::min<u64>(*p >> nsh(g), (1ull << 8 * n) - 1) : 0;
    memcpy(e ? w : (u8 *)&c, e ? (u8 *)&c : w, n);
    w += n;
    if (!e) *p = c << nsh(g);
  }
  // Digests: the encoder sends those that upw marks as sent; the decoder parks them in the first slots.
  trs([&] {
    u32 x[32];
    for (int s = 0; s < tq && e; s++) x[s] = xpos(e + 25 * !!tr_, s);
    if (e)
      memset(w, 0, 32 * UP_), upw(
                                  x,
                                  [&](int i, int k, int a) {
                                    if (!k && a < UP_) memcpy(w + 32 * a, slot(r, i), 32);
                                  },
                                  [](int) {});
    else
      for (int i = 0; i < UP_; i++) memcpy(slot(r, i), w + 32 * i, 32);
    w += 32 * UP_;
  });
} // Dec parks the digests in the first slots
// Nonce search for g ground bits: finds the least nonce from x[TL] within n tries, then compresses x.
// Returns 1 if the output's masked bits are zero.
static int srch(u64 *x, int g, int n) {
  if (n > 1 && g) {
    u64 a = (u32)x[TL], b = ON(x).find(a, a + n, (1 << g % 64) - 1);
    if (b == a + n) return 0;
    x[TL] += b - a;
  }
  k1(x);
  return !(x[25 + TL] & (1 << g % 64) - 1);
}
int dc_N(u64 *x, int g) {
  return srch(x, g, g > 8 ? 1 << nsh(g) : 32 << g);
} // least passing nonce from x[TL] on; x[25..] = the answer
// Decoder for the first table's opening: from the challenges in e and the positions from o, computes per-query
// coefficients CC and values m and passes them with the opened columns to helpE. Returns 0 if refused.
static int dc_B(u8 *r, const void *e, const u64 *o) {
  F *x = (F *)e, ze = x[0], *an = x + 1 + mb, *tn = an + 128, *de = tn + 128, *dy = de + 2 * MU, *gm = dy + MU,
    *sw = gm + rho, *zs = sw + 2 * rho, *yj = zs + tq * OT, *Ap = yj + rho * OT, m[32], tb[128] = {F1};
  static E CC[32][128], xa[128], z[128], a[256], T[32][16], wn[16];
  static V M[8][32];
  static u64 col[32][520];
  u32 xs[32], bt[128][4];
  memset(Ap + RD, 0, 112);
  // Tensor product tb of the challenges x[1..mb], then its bit planes bt in the tower basis.
  for (int i = 1; i < MU; i++) tb[i] = fm(tb[i & i - 1], x[1 + __builtin_ctz(i)]);
  for (int i = 0; i < std::max(4, MU / 8); i++) a[0] = epb(f2e(tb + 8 * i)), z[i] = a32((u64 *)a, TWM);
  for (int y = 0; y < std::max(16, MU / 2); y++) {
    u64 *q = (u64 *)z + y % 16 + y / 16 * 64;
    __m256i t = _mm256_setr_epi64x(q[0], q[16], q[32], q[48]);
    for (int b = 0; b < 8; b++) bt[y % 16 * 8 + b][y / 16] = _mm256_test_epi8_mask(t, _mm256_set1_epi8(1 << b));
  }
  // Weights Ap in the tower basis.
  for (int i = 0; i < MW / 4; i++) a[0] = epb(f2e(Ap + 8 * i)), xa[i] = a32((u64 *)a, TWM);
  // wn[k], lane j: the weight of Frobenius power 8k+j, from an and tn.
  for (int k = 0; k < 16; k++) {
    a[0] = epb(f2e(an + 8 * k));
    E t = epb(a32((u64 *)a, FR8[k]));
    for (int i = 1; i < 8; i++) {
      V l0 = CL(t.l, t.l, 0), l1 = CL(t.l, t.l, 0x11), h0 = CL(t.h, t.h, 0), h1 = CL(t.h, t.h, 0x11);
      E u = red((Ac){l0, l1, h0, h1, l0 ^ h0, l1 ^ h1});
      t = {_mm512_mask_mov_epi64(t.l, 255 << i, u.l), _mm512_mask_mov_epi64(t.h, 255 << i, u.h)};
    }
    wn[k] = em(t, f2e(tn + 8 * k));
  }
  // Positions x_s and the opened columns of the first table.
  u8 *p = r + DC.d[1];
  for (int s = 0; s < tq; p += qlen(s++)) {
    xs[s] = xpos(o, s);
    memcpy(col[s], p, 8 * MW - 32);
    for (int i = 0, n = NS - 2 * MW + 8; i < 4; i++) memcpy(col[s] + MW - 4 + i, p + 8 * MW - 32 + n * i, n);
  }
  // Per batch of eight queries, one per lane: powers of the position, then the coefficients CC of each query.
  for (int s0 = 0; s0 < tq; s0 += 8) {
    E xb[8];
    for (int i = 0; i < 8 * mb + 8; i++) ep(xb + i / 8, i % 8, om(xs[std::min(s0 + i % 8, tq - 1)] >> i / 8));
    a[0] = ei8(ex(xb[mb], eb(ze)));
    for (int i = 1; i < MU; i++) a[i] = em(a[i & i - 1], xb[__builtin_ctz(i)]);
    auto dt = [&](F *w) {
      Ac t = A0;
      for (int i = 0; i < MU; i++) mac(&t, a[i], eb(w[i]));
      return red(t);
    };
    // m: dy combined with the position's weights, one value per query.
    E t = dt(dy);
    for (int i = 0; i < 8; i++) m[s0 + i] = eg(&t, i);
    for (int i = 0; i < MU; i++) a[MU + i] = em(a[i], eb(ze)); // lanes = queries
    for (int k = mb; k >= 0; k--)
      for (int i = 0, h = 1 << k; i < 2 * MU; i++)
        if (!(i & h)) {
          if (i >> k) a[i + h] = ex(a[i + h], em(a[i], eb(WF[i >> k])));
          a[i] = ex(a[i], a[i + h]);
        }
    for (int i = 0; i < 2 * MU; i++) a[i] = em(a[i], eb(de[i]));
    for (int k = 0; k <= mb; k++)
      for (int i = 0, h = 1 << k; i < 2 * MU; i++)
        if (!(i & h)) {
          a[i] = ex(a[i], a[i + h]);
          if (i >> k) a[i + h] = ex(a[i + h], em(a[i], eb(WF[i >> k])));
        }
    for (int b = 1; b < MU; b *= 2)
      for (int i = 0; i < MU; i++)
        if (!(i & b)) t = a[i], a[i] = ex(t, a[i + b]), a[i + b] = t; // transposed: u -> {de u^}(x_s)/(s+ze)
    for (int i = 0; i < 4 * MU; i++)
      if (i % 16) T[i / 16][i % 16] = ex(T[i / 16][i % 16 & i % 16 - 1], a[i / 16 * 4 + __builtin_ctz(i)]);
    for (int e = 0; e < 128; e++) {
      t = E0;
      for (int i = 0; i < MU; i += 8)
        t = ex3(t, T[i / 4][bt[e][i / 32] >> i % 32 & 15], T[i / 4 + 1][bt[e][i / 32] >> i % 32 + 4 & 15]);
      z[e] = t;
    } // the map y -> sum_n wn <fr^n tb, a> fr^n y on the tower basis, by two transforms of 448 products
    for (int h = 1; h < 128; h *= 2)
      for (int i = 0; i < 128; i++)
        if (!(i & h)) z[i] = ex(z[i], em(z[i + h], eb(TC[h + (i & h - 1)]))), z[i + h] = ex(z[i + h], z[i]);
    for (int n = 0; n < 128; n++) z[n] = em(z[n], eb(eg(wn + n / 8, n % 8)));
    for (int h = 64; h; h /= 2)
      for (int i = 0; i < 128; i++)
        if (!(i & h)) z[i] = ex(z[i], z[i + h]), z[i + h] = ex(z[i + h], em(z[i], eb(TC[h + (i & h - 1)])));
    for (int y = 0; y < 32; y++) {
      V u[8];
      U_ for (int i = 0; i < 8; i++)
        u[7 - i] = (&z[y / 2 * 8 + i].l)[y % 2];
      t8(u);
      U_ for (int i = 0; i < 8; i++)
        M[i][y] = AF(IDR, PB(u[i]));
    }
    for (int s = s0; s < tq && s < s0 + 8; s++)
      for (int i = 0; i < MW / 4; i++) CC[s][i] = epb(a32((u64 *)(xa + i), M[s - s0]));
  }
  // Resume the transcript after the columns, from hash state o at step DC.d[4].
  wp = p + 32 * mt * !!UP_;
  memcpy(st, o, 32);
  stp = DC.d[4];
  if (OT) {
    if (!helpE(col, xs, sw, gm, yj, CC, m, zs, PT, QT)) return 0;
    for (int s = 0; s < tq; s++) memcpy(qof(r, s), col[s], 32);
    return upd(r, xs);
  }
  return helpE(col, xs, sw, gm, 0, CC, m, 0, PT, QT) && (!mg || rinv(de, ze));
}
// Decoder step k: k = 0 or 3 solves the fold's left-out symbols of the first or second table; k = 2 runs dc_B;
// other k test the nonce's positions (upok) and rebuild Merkle paths, tree 0 for k = 1, trees E, L for k > 1.
int dc_P(int k, u8 *r, const void *e_, const u64 *o) {
  F *e = (F *)e_;
  if (k == 2) return dc_B(r, e, o);
  if (OT && k) return k > 1 || upok(o);
  // Fold: solve the four left-out symbols of h so that lambda_0(h) equals the claimed value *e.
  if (k % 3 == 0) {
    int u = k / 3, J = u ? J2 : J_;
    u32 *h = (u32 *)(r + DC.d[2 * u]);
    F t[520];
    for (int i = 0; i < 8 * J - u; i++) t[i] = sv(h[i]);
    F z = lm_ap(HI + u, *e ^ dot(t, (F *)(u ? LA2 : LA0), 8 * J - u));
    for (int a = 0; a < 4; a++) h[J - 1 + a * J] = ((u32 *)&z)[a];
    return 1;
  }
  u32 x[32];
  if (k > 1) sw2(), tr_ = 1;
  int ok = !UP_ || upok(o);
  F d[32];
  for (int s = 0; s < tq; s++) x[s] = xpos(o, s);
  // Tree E: solve two symbols per query from a 2x2 system in e, refusing a zero determinant.
  if (k > 1) {
    for (int i = 0; i < 8 * tq; i++) e[i] = sv(lm_ap(&CWI, e[i])[0]);
    for (int s = 0; s < tq; s++) ok &= !fz(d[s] = fm(e[8 * s + 2], e[8 * s + 7]) ^ fm(e[8 * s + 3], e[8 * s + 6]));
    if (ok) finvn(d, tq);
    for (int s = 0; s < 2 * tq; s++) {
      F *q = e + s / 2 * 8;
      u32 z = lm_ap(&CWI, fm(d[s / 2], fm(q[0] ^ q[1], q[7 - s % 2]) ^ fm(q[4] ^ q[5], q[3 - s % 2])))[0];
      for (int i = 0; i < 4; i++) qof(r, s / 2)[8 * i + s % 2] = z >> 8 * i;
    }
  } // (z', T0, C0, C1) for both rows
  // Rebuild the Merkle paths of the trees of this step.
  for (; ok && UP_ && tr_ < k - k / 4; tr_++) ok = upd(r, x);
  if (k > 1) sw2();
  tr_ = 0;
  return ok;
}
