// plain layers: eq weights, no packing. Order of variables: Gord = 1: h (6), sub (3), E, p (7), z (6); 0: sub, E, h, p, z. Six rounds from bits, three from one fold, the rest from a second
#define R(i, n) for (long i = 0; i < (long)(n); i++)
#include <omp.h>
// With Gdup, a tile equal to that of the first or the previous input is processed only once. Copies are then faster
// to prove than distinct inputs, and the time reveals how many are distinct.
// The provers that run this code turn this off by setting Gdup = 0.
int Gpl, Gord, Gdup = 1;
static int PNT, PN8, PNS, PNP[2], PO[2][27];
static F grd(Tr *t, F *v, F *m, F r) {
  tr_send(t, m, 2);
  F x = tr_ch(t, 1);
  *v ^= fm(r, m[0] ^ m[1]) ^ fm(x, m[0] ^ fm(x, m[1]));
  return x;
}
static F e3(F a, F b, F c, F x) { return a ^ fm(x, a ^ b ^ c ^ fm(x, c)); } // values at 0, 1 and leading coefficient
#define TRB(x) GT(PB(PERMI, x), SEL)
#define NI_ static __attribute__((noinline))
AI V gam(V x, const V *m) {
  V r;
  asm("vgf2p8affineqb $0,%2,%1,%0" : "=v"(r) : "v"(x), "m"(*m));
  return r;
}
AI void pt8(V *a) {
  V b[8], c[8];
  U() for (int i = 0; i < 8; i += 2) {
    b[i] = _mm512_unpacklo_epi64(a[i], a[i + 1]);
    b[i + 1] = _mm512_unpackhi_epi64(a[i], a[i + 1]);
  }
  U() for (int h = 0; h < 8; h += 4) U() for (int i = 0; i < 2; i++) {
    c[h + i] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0x88);
    c[h + i + 2] = _mm512_shuffle_i64x2(b[h + i], b[h + i + 2], 0xdd);
  }
  U() for (int i = 0; i < 4; i++) {
    a[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88);
    a[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
  }
}
AI V ph8(const V *a) {
  V b[4], c[2];
  U()
  for (int i = 0; i < 4; i++) b[i] =
      vx(_mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]), _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]));
  U()
  for (int i = 0; i < 2; i++) c[i] =
      vx(_mm512_shuffle_i64x2(b[2 * i], b[2 * i + 1], 0x88), _mm512_shuffle_i64x2(b[2 * i], b[2 * i + 1], 0xdd));
  return vx(_mm512_shuffle_i64x2(c[0], c[1], 0x88), _mm512_shuffle_i64x2(c[0], c[1], 0xdd));
} // qword o = sum of the qwords of a[o]
static V PMA, PMB, PIB, PQ0, PQ1;
AI void pm8(const F *w, V *l, V *h) {
  V a = VL(w), b = VL(w + 4);
  *l = GT(_mm512_permutex2var_epi8(a, PMA, b), SELR);
  *h = GT(_mm512_permutex2var_epi8(a, PMB, b), SELR);
} // matrices of bit n -> w[n]
AI void po16(V *a, V *d) {
  t16(a);
  U() for (int j = 0; j < 16; j++) d[j] = PB(PIB, a[j]);
}
// one register row, plane l, half-rounds h0..h1. md 0: operands and wires of the next plane, bytes transposed; 1: operands, bits transposed; 2: sums, bits transposed
#define PAD(s, q, n) \
  J4 { s = AD(s, q); }
#define POP(n, S, Q, P) \
  if (md == 2) \
    o[n] = TRB(S); \
  else { \
    V u_ = vx(S, Q), v_ = vx(S, P); \
    o[2 * n] = md ? TRB(u_) : PB(PERM, u_); \
    o[2 * n + 1] = md ? TRB(v_) : PB(PERM, v_); \
    if (!md && l < 3) y[n] = PB(PERM, _mm512_ternarylogic_epi64(u_, v_, vx(u_, P), 0x6a)); \
  }
#define PMX(i) \
  ({ \
    V w[4] = {m[sg[i]], m[sg[2 + i]], m[sg[4 + i]], m[sg[6 + i]]}; \
    mrg(w, 0); \
  })
#define PHW(dg, on) \
  { \
    V s1, s2; \
    PAD(a[j], b[j], 0) \
    if (on) { \
      s1 = mrg(a, 0); \
      POP(0, s1, B, A) \
    } \
    PAD(a[j], m[sg[2 * j]], 1) \
    if (on) { \
      A = mrg(a, 0); \
      POP(1, A, PMX(0), s1) \
      D = RO(vx(D, A), 16); \
    } \
    J4 d[j] = RO(vx(d[j], a[j]), 16); \
    PAD(c[j], d[j], 2) \
    if (on) { \
      s1 = mrg(c, 0); \
      POP(2, s1, D, C) \
      B = RO(vx(B, s1), 12); \
    } \
    J4 b[j] = RO(vx(b[j], c[j]), 12); \
    PAD(a[j], b[j], 3) \
    if (on) { \
      s2 = mrg(a, 0); \
      POP(3, s2, B, A) \
    } \
    PAD(a[j], m[sg[2 * j + 1]], 4) \
    if (on) { \
      A = mrg(a, 0); \
      POP(4, A, PMX(1), s2) \
      D = RO(vx(D, A), 8); \
    } \
    J4 d[j] = RO(vx(d[j], a[j]), 8); \
    PAD(c[j], d[j], 5) \
    if (on) { \
      C = mrg(c, 0); \
      POP(5, C, D, s1) \
      if (!md && l < 3) y[6] = PB(PERM, gab(RO(vx(B, C), 8), CRM + (dg ? 3 : 1))); \
    } \
    J4 { b[j] = RO(vx(b[j], c[j]), 7); } \
    V t[4]; \
    J4 t[j] = b[(j + (dg ? 3 : 1)) & 3]; \
    J4 b[j] = t[j]; \
    J4 t[j] = c[(j + 2) & 3]; \
    J4 c[j] = t[j]; \
    J4 t[j] = d[(j + (dg ? 1 : 3)) & 3]; \
    J4 d[j] = t[j]; \
    if (on) { \
      B = mrg(b, 0); \
      if (md == 2) \
        o[6] = TRB(B), o += 7; \
      else \
        C = gab(C, CRM + 2), D = gab(D, CRM + (dg ? 1 : 3)), o += 12, y += 7; \
    } \
  }
#define PHF(dg) \
  { \
    const int hr = 2 * rd + dg; \
    if (hr >= h1) return; \
    const u8 *sg = SG[rd] + 8 * dg; \
    if (hr == h0 && md < 2) A = mrg(a, 0), B = mrg(b, 0), C = mrg(c, 0), D = mrg(d, 0); \
    if (hr < h0) \
      PHW(dg, 0) \
    else \
      PHW(dg, 1) \
  }
AI void pgen_(const V *s, const int l, const int md, int h0, int h1, V *o, V *y) {
  V a[4], b[4], c[4], d[4], A = VZ, B = VZ, C = VZ, D = VZ;
  const V *m = s + 16;
  if (md == 2 && !h0) {
    U() for (int i = 0; i < 8; i++) o[i] = TRB(mrg(s + 4 * i, 0));
    o += 8;
  }
  J4 a[j] = s[j], b[j] = s[4 + j], c[j] = s[8 + j], d[j] = s[12 + j];
  for (int rd = 0; rd < 7; rd++) {
    PHF(0)
    PHF(1)
  }
}
#define PG(l, md) \
  NI_ void pg##l##md(const V *s, int h0, int h1, V *o, V *y) { pgen_(s, l, md, h0, h1, o, y); }
PG(0, 0)
PG(0, 1)
PG(0, 2)
PG(1, 0)
PG(1, 1)
PG(1, 2)
PG(2, 0)
PG(2, 1)
PG(2, 2)
PG(3, 0)
PG(3, 1)
PG(3, 2)
static void (*const PGN[12])(const V *, int, int, V *, V *) = {pg00, pg01, pg02, pg10, pg11, pg12,
                                                               pg20, pg21, pg22, pg30, pg31, pg32};
// four points, four output bytes: x[4k + j], m[4k + o]; the result holds two points a register; pf = rows to fetch
#define AN _mm512_and_si512
#define T3 _mm512_ternarylogic_epi64
#define PF0(p) _mm_prefetch((const char *)(p), _MM_HINT_T0)
AI void pk4(const V *p, const long sk, long sj, int nk, const V *m, V *g, const V *const *pf, long o) {
  V a[16];
  U() for (int i = 0; i < 16; i++) a[i] = VZ;
  for (int k = 0; k < nk; k += 2, m += 8, p += 2 * sk) {
    V y[8];
    U() for (int j = 0; j < 8; j++) y[j] = p[j / 2 * sj + j % 2 * sk];
    if (pf) {
      U() for (int j = 0; j < 8; j++) PF0(pf[k + j / 4] + o + j % 4);
    }
    U() for (int i = 0; i < 4; i++) {
      V r = m[i], s = m[4 + i];
      U() for (int j = 0; j < 4; j++) a[4 * j + i] = vx3(a[4 * j + i], GT(r, y[2 * j]), GT(s, y[2 * j + 1]));
    }
  }
  g[0] = vx(g[0], ph8(a));
  g[4] = vx(g[4], ph8(a + 8));
}
NI_ void pkx(const V *p, int nk, const V *m, V *g, const V *const *pf, long o) { pk4(p, 4, 1, nk, m, g, pf, o); }
NI_ void pky(const V *p, int nk, const V *m, V *g) {
  R(u, 4) pk4(p, 1, nk, nk, m + 396 * u, g + u, 0, 0);
}
static V *PMP, *PMY;
static u16 P3[64],
    PS[729]; // matrices of the 84 products and of the 98 wires, [quarter][k][4]; P3 = ternary index of a binary point; PS = place of a point
// products at the 27 points over 8 rows (sums of ns row sets); places 0..18 the points with an inf, 19..26 the others
#define XP(i) x[po[i]]
#define P9(o, e, a0, a1, a2, a3, b0, b1, b2, b3) \
  { \
    XP(e) = AN(a0, b0), XP(e + 1) = AN(a1, b1), XP(e + 2) = AN(a2, b2), XP(e + 3) = AN(a3, b3); \
    V r = vx(a0, a1), s = vx(b0, b1), t = vx(a2, a3), u = vx(b2, b3); \
    XP(o) = AN(r, s); \
    XP(o + 1) = AN(t, u); \
    XP(o + 2) = T3(vx(a0, a2), b0, b2, 0x60); \
    XP(o + 3) = T3(vx(a1, a3), b1, b3, 0x60); \
    XP(o + 4) = T3(vx(r, t), s, u, 0x60); \
  }
NI_ void p27(const V *const *q, int ns, long w, int k, int k1, V *x) {
  const int *po = PO[ns > 1];
  for (x += 4 * k; k < k1; k++, x += 4) {
    V a[8], b[8];
    const V *p = q[0] + 2 * k;
    U() for (int i = 0; i < 8; i++) a[i] = p[i * w], b[i] = p[i * w + 1];
    for (int s = 1; s < ns; s++) {
      p = q[8 * s] + 2 * k;
      U() for (int i = 0; i < 8; i++) a[i] = vx(a[i], p[i * w]), b[i] = vx(b[i], p[i * w + 1]);
    }
    P9(0, 19, a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
    P9(5, 23, a[4], a[5], a[6], a[7], b[4], b[5], b[6], b[7])
    U() for (int i = 0; i < 4; i++) a[i] = vx(a[i], a[i + 4]), b[i] = vx(b[i], b[i + 4]);
    P9(10, 15, a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3])
  }
}
static __thread V *PB_; // 2 MB a thread
#define NS_ 758
// the 64 register rows of unit E (0: absent); tr: rows 8g + i, lanes j become rows 8j + g, lanes i
static void prow(long E, const V **s, int tr, V *rt) {
  R(i, 64) {
    long J = Gord ? E << 6 | i : i << PNT | E;
    s[i] = J >> 6 < nE ? RAW + (J >> 6) * TS + 32 * (J & 63) : i / 8 < PN8 ? ZB : 0;
  }
  if (!tr) return;
  R(g, PN8)
    R(i, 32) {
      V a[8];
      U() for (int j = 0; j < 8; j++) a[j] = s[8 * g + j][i];
      pt8(a);
      U() for (int j = 0; j < 8; j++) rt[32 * (8 * j + g) + i] = a[j];
    }
  R(i, 64) s[i] = i % 8 < PN8 ? rt + 32 * i : 0;
}
static void pass1(long E, int L, int h0, int h1, V *g) {
  int w = 12 * (h1 - h0), nk = w / 2, ny = 7 * (h1 - h0) + 1 & -2;
  V *x = PB_, *ab = x + 14 * 338, *y = x;
  const V *s[64], *q[96], *M = PMP + 24 * h0;
  prow(E, s, !Gord, x + 512);
  for (int h = 0; h < 64; h += 4, g += 8) {
    R(j, 4) {
      y[j * ny + ny - 1] = VZ;
      if (s[h + j])
        PGN[3 * L](s[h + j], h0, h1, ab + (h + j) * w, y + j * ny);
      else
        memset(ab + (h + j) * w, 0, 64 * w), memset(y + j * ny, 0, 64 * ny);
    }
    if (L < 3) pky(y, ny, PMY + 28 * h0, g);
  }
  *q = ab;
  p27(q, 1, w, 0, nk, x);
  for (int b = 1, np = *PNP; b < 28; b++) {
    int ns = 0;
    R(i, 8)
      if ((b / 9 == 2 || b / 9 == i / 4) && (b / 3 % 3 == 2 || b / 3 % 3 == i / 2 % 2) &&
          (b % 3 == 2 || b % 3 == i % 2)) {
        R(j, 8) q[8 * ns + j] = ab + (8 * i + j) * w;
        ns++;
      }
    for (int i = 8 * ns; i < nk; i++) q[i] = x;
    V *x0 = x + (~b & 1) * 2366, *x1 = x + (b & 1) * 2366; // block b - 1 is weighed while block b is made
    R(j, np) {
      int k = nk * j / np;
      pkx(x0 + j / 4 * 338, nk, M + j % 4 * 336, g + j / 4 * 8 + j % 4, q, 2 * k);
      if (ns) p27(q, ns, w, k, nk * (j + 1) / np, x1);
    }
    g += 2 * np;
    np = PNP[ns > 1];
  }
}
static u64 *PMK, PMH[128], PMS[1024];
static V PZ_[16]; // matrices of O_p eq(h), eq(h), eq(h, sub); O_z
AI void pf8(const V *x, long st, const u64 *M, V *d) {
  V a[16];
  {
    V u = x[0], v = x[st];
    U() for (int i = 0; i < 16; i++) a[i] = vx(gab(u, M + i), gab(v, M + 16 + i));
  }
  for (int g = 2; g < PN8; g += 2) {
    V u = x[g * st], v = x[(g + 1) * st];
    M += 32;
    U() for (int i = 0; i < 16; i++) a[i] = vx3(a[i], gab(u, M + i), gab(v, M + 16 + i));
  }
  po16(a, d);
}
NI_ void pfold(const V *x, long w, const u64 *M, V *d) {
  R(s, 8) pf8(x + 8 * s * w, w, M, d + 16 * s);
}
#define MA2(c, x, y) \
  { \
    V x_ = x, y_ = y, *c_ = c; \
    MAC(c_, x_, y_) \
  }
AI void pg9(V *c, V a0, V a1, V a2, V a3, V b0, V b1, V b2, V b3, const int all) {
  if (all) {
    MA2(c + 15, a0, b0)
    MA2(c + 18, a1, b1)
    MA2(c + 21, a2, b2)
    MA2(c + 24, a3, b3)
  }
  V p = vx(a0, a1), q = vx(b0, b1);
  MA2(c, p, q)
  MA2(c + 6, vx(a0, a2), vx(b0, b2))
  MA2(c + 9, vx(a1, a3), vx(b1, b3))
  a2 = vx(a2, a3);
  b2 = vx(b2, b3);
  MA2(c + 3, a2, b2)
  MA2(c + 12, vx(p, a2), vx(q, b2))
}
NI_ void pgrid(const V *x, V *ac) {
  R(z, 16) {
    V *c = ac + 57 * z;
    R(k, 6) {
      const V *a = x + 256 * k + z, *b = a + 128;
      pg9(c, a[0], a[16], a[32], a[48], b[0], b[16], b[32], b[48], 0);
      BAR;
      pg9(c + 15, a[64], a[80], a[96], a[112], b[64], b[80], b[96], b[112], 0);
      BAR;
      pg9(c + 30, vx(a[0], a[64]), vx(a[16], a[80]), vx(a[32], a[96]), vx(a[48], a[112]), vx(b[0], b[64]),
          vx(b[16], b[80]), vx(b[32], b[96]), vx(b[48], b[112]), 1);
    }
  }
}
static void pass2(long E, int L, int h0, int h1, V *ac) {
  int w = 12 * (h1 - h0);
  V *x = PB_ + 3072, *ab = x + 1536;
  const V *s[64];
  prow(E, s, Gord, PB_ + 1024);
  R(h, 64) {
    V *o = ab + (Gord ? h : h % 8 * 8 + h / 8) * w;
    if (s[h])
      PGN[3 * L + 1](s[h], h0, h1, o, 0);
    else if (h / 8 == PN8)
      memset(o, 0, 64 * w);
  }
  R(j, h1 - h0) {
    R(k, 6)
      pfold(ab + 12 * j + 2 * k, w, PMK + 128 * (6 * (h0 + j) + k), x + 256 * k),
          pfold(ab + 12 * j + 2 * k + 1, w, PMH, x + 256 * k + 128);
    pgrid(x, ac);
  }
}
NI_ void pf64(const V *x, long st, const u64 *M, V *d) {
  V a[16];
  U() for (int i = 0; i < 16; i++) a[i] = VZ;
  for (int g = 0; g < 8 * PN8; g += 2, M += 32) {
    V u = x[g * st], v = x[(g + 1) * st];
    U() for (int i = 0; i < 16; i++) a[i] = vx3(a[i], gab(u, M + i), gab(v, M + 16 + i));
  }
  po16(a, d);
}
static void pass3(long E, int L, int h0, int h1, V *o) {
  int w = 7 * (h1 - h0) + 8 * !h0;
  V *ab = PB_;
  const V *s[64];
  prow(E, s, 0, 0);
  R(h, 8 * PN8) PGN[3 * L + 2](s[h], h0, h1, ab + h * w, 0);
  o += 16 * (7 * h0 + 8 * !!h0);
  R(i, w) pf64(ab + i, w, PMS, o + 16 * i);
}
// 8 + 98 folded lanes -> 170 operand lanes
#define NB_(v, k) ((v) & 8 | (v) + (k) & 7)
#define PMW(i) \
  _mm512_mask_broadcast_i32x4( \
      _mm512_mask_broadcast_i32x4(_mm512_mask_broadcast_i32x4(BC(mp[i][4 * v]), 0xf0, mp[2 + i][4 * v]), 0xf00, \
                                  mp[4 + i][4 * v]), \
      0xf000, mp[6 + i][4 * v])
NI_ void pder(const V *Y, V *o) {
  V C[16], D[16], t[16];
  const V *A = Y, *B = Y + 16, *w = Y + 128;
  memcpy(C, Y + 32, 1024);
  memcpy(D, Y + 48, 1024);
  memcpy(o + 168 * 16, Y + 32, 2048);
  for (int hr = 0; hr < 14; hr++, w += 112, o += 192) {
    const u8 *sg = SG[hr >> 1] + 8 * (hr & 1);
    const F *mp[8];
    R(i, 8) mp[i] = (F *)(Y + 64) + 64 * (sg[i] >> 2) + (sg[i] & 3);
    R(v, 16) {
      int y = NB_(v, 4), x = NB_(v, 3);
      o[v] = vx(w[v], B[v]);
      o[16 + v] = vx(w[v], A[v]);
      o[32 + v] = vx(w[16 + v], PMW(0));
      o[48 + v] = vx(w[16 + v], w[v]);
      t[v] = vx(D[y], w[16 + y]);
      o[64 + v] = vx(w[32 + v], t[v]);
      o[80 + v] = vx(w[32 + v], C[v]);
      o[96 + v] = vx3(w[48 + v], B[x], w[32 + x]);
      o[112 + v] = vx(w[48 + v], w[16 + v]);
      o[128 + v] = vx(w[64 + v], PMW(1));
      o[144 + v] = vx(w[64 + v], w[48 + v]);
      o[176 + v] = vx(w[80 + v], w[32 + v]);
    }
    R(v, 16) {
      int y = NB_(v, 2);
      V u = vx(t[y], w[64 + y]);
      o[160 + v] = vx(w[80 + v], u);
      C[v] = _mm512_shuffle_i64x2(w[80 + v], w[80 + v], 0x4e);
      D[v] = hr & 1 ? _mm512_shuffle_i64x2(u, u, 0x39) : _mm512_shuffle_i64x2(u, u, 0x93);
    }
    A = w + 64;
    B = w + 96;
  }
}
// committed lanes of one block under the matrices M, added to ac[32][16]
NI_ void pxf(const V *x, const u64 *M, V *ac) {
  for (int h = 0; h < 64; h += 8, x += 256, M += 128)
    R(i, 32) {
      V a[16];
      U() for (int j = 0; j < 16; j++) a[j] = ac[16 * i + j];
      U() for (int j = 0; j < 8; j++) PF1(x + 256 + 8 * i + j);
      for (int g = 0; g < 8; g += 2) {
        V u = TRB(x[32 * g + i]), v = TRB(x[32 * g + 32 + i]);
        U() for (int j = 0; j < 16; j++) a[j] = vx3(a[j], gab(u, M + 16 * g + j), gab(v, M + 16 * g + 16 + j));
      }
      U() for (int j = 0; j < 16; j++) ac[16 * i + j] = a[j];
    }
}
// nd rounds on a table of values at {0, 1, inf}^nd
static void prd(Tr *t, F *v, F *g, int nd, int d, const F *c, F *rho) {
  F q[32], m[2];
  for (int i = 0; i < nd; i++, d /= 3) {
    eqt(c + i + 1, nd - 1 - i, q);
    m[0] = m[1] = F0;
    R(s, 1 << nd - 1 - i) {
      int k = P3[s];
      m[0] ^= fm(q[s], g[k] ^ g[d + k] ^ g[2 * d + k]);
      m[1] ^= fm(q[s], g[2 * d + k]);
    }
    rho[i] = grd(t, v, m, c[i]);
    R(s, d) g[s] = e3(g[s], g[d + s], g[2 * d + s], rho[i]);
  }
}
static void peq(const F *r, int n, F *o) {
  if (n < 5) {
    eqt(r, n, o);
    return;
  }
  F a[16];
  eqt(r + n - 4, 4, a);
  peq(r, n - 4, o);
  for (long i = 1L << n - 4; i--;) {
    V x = BC(o[i]);
    U() for (int j = 0; j < 4; j++) VS(o + 16 * i + 4 * j, vm(x, VL(a + 4 * j)));
  }
}
#define LOQ _mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14)
#define HIQ _mm512_setr_epi64(1, 3, 5, 7, 9, 11, 13, 15)
#define PAR _Pragma("omp parallel")
#define FOR _Pragma("omp for schedule(dynamic) nowait")
#define CRI _Pragma("omp critical(pl)")
#define BUF \
  if (!PB_) PB_ = big(2 << 20);
static const u8 PL_[27] = {2,  5,  6,  7,  8,  11, 14, 15, 16, 17, 20, 23, 24, 25,
                           26, 18, 19, 21, 22, 0,  1,  3,  4,  9,  10, 12, 13};
static void plain(Tr *t, Wt *w, F *so) {
  int NT = Gg, th = omp_get_max_threads();
  while (nE > 1L << NT) NT++;
  long nV = Gord ? nE : 1L << NT;
  int NI = 9 + NT, NP = th < 2 || nV >= 6 * th ? 1 : nV >= 3 * th ? 2 : 4, NC = NP < 2 ? 2 : NP;
  long nt = nV * NP;
  static F *XF, *G2, *GE;
  static V *GI, *X, GA_[NS_ * 3], XA
  [128 * 16];
  if (!X) {
    X = big(1024L * 106 * (nV + 1));
    GI = big(128L * NS_ * nt);
    XF = big(1024 * 298);
    G2 = big(16 * 28 * nt + (32L << NT));
    GE = G2 + 28 * nt;
    PMP = big(64 * (1344 + 1600) + 8 * 128 * 84);
    PMY = PMP + 1344;
    PMK = (u64 *)(PMY + 1600);
    u8 b[64], d[64];
    R(o, 16)
      R(k, 4) b[16 * k + o] = 4 * o + k;
    PIB = VL(b);
    R(o, 8)
      R(k, 8) b[8 * o + 7 - k] = 16 * k + o, d[8 * o + 7 - k] = 16 * k + o + 8;
    PMA = VL(b);
    PMB = VL(d);
    R(o, 8)
      R(k, 8) d[8 * k + o] = 32 + (b[8 * k + o] = o / 4 * 64 + o % 4 * 8 + k);
    PQ0 = VL(b);
    PQ1 = VL(d);
    R(i, 64) P3[i] = 3 * P3[i / 2] + i % 2;
    PNT = NT;
    PN8 = Gord ? 8 : 8 * nE + nV - 1 >> NT;
    int pq[2][27]; // points that read the same rows share a place
    R(u, 2) {
      int n = 0, k[27];
      R(j, 27) {
        int p = PL_[j], i = 0;
        k[j] = 0;
        R(r, PN8)
          k[j] |= ((p / 9 == 2 || p / 9 == r / 4) && (p / 3 % 3 == 2 || p / 3 % 3 == r / 2 % 2) &&
                   (p % 3 == 2 || p % 3 == r % 2))
                  << r;
        while (k[i] != k[j]) i++;
        pq[u][j] = i = !k[j] || j > 18 && !u ? 27 : i < j ? pq[u][i] : n++;
        PO[u][j] = i / 4 * 338 + i % 4;
      }
      PNP[u] = n + 3 & -4;
    }
    PNS = 64;
    R(i, 27) {
      int u = i > 17 || i % 9 > 5 || i % 3 > 1;
      R(j, 27) PS[27 * i + PL_[j]] = pq[u][j] < 27 ? PNS + pq[u][j] : 756;
      PNS += PNP[u];
    }
    R(i, 64) PS[P3[i]] = i;
  }
  F c[48], rho[48], v = F0, m[3], *O = KO_, *e = KO_ + 8192, *A = KA_, *B = KB_, *C = KC_, g[732], gp[NS_], ro[32],
                    q[8], op[128], es[512];
  static int rp[1024];
  _Pragma("omp parallel for if(Gg)")
  R(i, nE) {
    long a = i >> Gg << Gg;
    rp[i] = !Gdup || i == a                                     ? i
            : !memcmp(RAW + i * TS, RAW + a * TS, 131072)       ? a
            : !memcmp(RAW + i * TS, RAW + (i - 1) * TS, 131072) ? i - 1
                                                                : i;
  }
  R(i, nE) rp[i] = rp[rp[i]];
  tr_xof(t, 5, c, NI + 13);
#define DUP(i) (Gord && rp[i] != (i))
#define MRG \
  R(i, nE) \
    if (rp[i] != i) e[rp[i]] ^= e[i];
#define H0_(j) (14 * (j) / NC)
#define CHK for (int j = i % NP * NC / NP; j < (i % NP + 1) * NC / NP; j++)
  for (int L = 3; L >= 0; L--) {
    int nx = NX(L);
    peq(c + NI, 13, O);
    eqt(c + NI, 7, op);
    eqt(c + NI + 7, 6, (F *)PZ_);
    if (L == 3) PZ_[7] = PZ_[15] = VZ;
    R(k, 84) {
      memcpy(C + 64 * k, O + 64 * (k / 6 * 8 + k % 6), 1024);
      if (L == 3) memset(C + 64 * k + 28, 0, 64), memset(C + 64 * k + 60, 0, 64);
    }
    R(k, L < 3 ? 182 : 84) {
      V l[8], h[8], *o = k < 84 ? PMP + 4 * k : PMY + 4 * (k - 84);
      const F *x = k < 84 ? C + 64 * k : O + 64 * ((k - 84) / 7 * 8 + k % 7);
      U() for (int b = 0; b < 8; b++) pm8(x + 8 * b, l + b, h + b);
      pt8(l);
      pt8(h);
      R(u, 4) memcpy(o + u * (k < 84 ? 336 : 396), (u & 2 ? h : l) + u % 2 * 4, 256);
    }
    peq(c + 9, NT, e);
    if (Gord) MRG
    eqt(c + 6, 3, q);
    memset(GA_, 0, sizeof GA_);
    PAR {
      BUF
      V *ac = PB_ + 24576;
      memset(ac, 0, sizeof GA_);
      FOR R(i, nt) if (!DUP(i / NP)) {
        V *z = GI + 2 * NS_ * i;
        memset(z, 0, 128 * NS_);
        CHK pass1(i / NP, L, H0_(j), H0_(j + 1), z);
        V x = vm(BC(e[i / NP]), VL(q)), y = vm(BC(e[i / NP]), VL(q + 4)), l = _mm512_permutex2var_epi64(x, LOQ, y),
          h = _mm512_permutex2var_epi64(x, HIQ, y), k = vx(l, h);
        R(s, PNS) {
          V *a = ac + 3 * s, *b = z + 2 * s;
          if (!(s & 1))
            x = b[0], y = b[1], b[0] = _mm512_permutex2var_epi8(x, PQ0, y),
            b[1] = _mm512_permutex2var_epi8(b[2], PQ0, b[3]), b[3] = _mm512_permutex2var_epi8(b[2], PQ1, b[3]),
            b[2] = _mm512_permutex2var_epi8(x, PQ1, y);
          x = b[0];
          y = b[1];
          a[0] = vx3(a[0], CL(x, l, 0), CL(x, l, 17));
          a[1] = vx3(a[1], CL(y, h, 0), CL(y, h, 17));
          x = vx(x, y);
          a[2] = vx3(a[2], CL(x, k, 0), CL(x, k, 17));
        }
      }
      CRI R(s, 3 * NS_) GA_[s] = vx(GA_[s], ac[s]);
    }
    R(s, NS_) {
      V *a = GA_ + 3 * s;
      a[2] = vx3(a[0], a[1], a[2]);
      gp[s] = vh(red3(a));
    }
    R(s, 729) g[s] = gp[PS[s]];
    prd(t, &v, g, 6, 243, c, rho);
    *g = F1;
    for (int i = 0, d = 1; i < 6; i++, d *= 3)
      for (int s = d; s--;) {
        F x = fm(g[s], rho[i]);
        g[3 * s] = g[s] ^ x;
        g[3 * s + 1] = x;
        g[3 * s + 2] = fm(x, rho[i]) ^ x;
      }
    memset(gp, 0, sizeof gp);
    R(s, 729) gp[PS[s]] ^= g[s];
    eqt(rho, 6, es + 64);
    R(s, 64) es[s] = es[64 + (Gord ? s : s % 8 * 8 + s / 8)];
    R(k, 85)
      R(j, 8) {
        V y[2] = {VL(es + 8 * j), VL(es + 8 * j + 4)}, *o = (V *)((k < 84 ? PMK + 128 * k : PMH) + 16 * j), l, h;
        if (k < 84)
          R(u, 2) y[u] = vm(y[u], BC(op[k / 6 * 8 + k % 6]));
        pm8((F *)y, &l, &h);
        VS(o, l);
        VS(o + 1, h);
      }
    PAR {
      BUF
      FOR R(i, nt) if (!DUP(i / NP)) {
        V *z = GI + 2 * NS_ * i, a[6] = {VZ, VZ, VZ, VZ, VZ, VZ}, *ac = PB_;
        F *o = G2 + 28 * i;
        R(s, PNS) {
          V x = z[2 * s], y = z[2 * s + 1], b = BC(gp[s]);
          a[0] = vx(a[0], CL(x, b, 0));
          a[3] = vx(a[3], CL(x, b, 1));
          a[1] = vx(a[1], CL(y, b, 16));
          a[4] = vx(a[4], CL(y, b, 17));
          a[2] = vx3(a[2], CL(x, b, 16), CL(y, b, 0));
          a[5] = vx3(a[5], CL(x, b, 17), CL(y, b, 1));
        }
        a[0] = red3(a);
        a[1] = red3(a + 3);
        R(s, 8) o[P3[s]] = ((F *)a)[s % 2 * 4 + s / 2];
        memset(ac, 0, 64 * 912);
        CHK pass2(i / NP, L, H0_(j), H0_(j + 1), ac);
        R(s, 19) {
          V y[3] = {VZ, VZ, VZ};
          R(u, 16) MA2(y, red3(ac + 57 * u + 3 * s), PZ_[u])
          o[PL_[s]] = vh(red3(y));
        }
      }
    }
    memset(g, 0, 16 * 28);
    R(i, nt)
      if (!DUP(i / NP)) {
        V x = BC(e[i / NP]);
        R(s, 7) VS(g + 4 * s, vx(VL(g + 4 * s), vm(x, VL(G2 + 28 * i + 4 * s))));
      }
    prd(t, &v, g, 3, 9, c + 6, rho + 6);
    *g = F1;
    for (int i = 0, d = 1; i < 3; i++, d *= 3)
      for (int s = d; s--;) {
        F x = fm(g[s], rho[6 + i]);
        g[3 * s] = g[s] ^ x;
        g[3 * s + 1] = x;
        g[3 * s + 2] = fm(x, rho[6 + i]) ^ x;
      }
    g[27] = F0;
    memset(GE, 0, 32L << NT);
    R(i, nt) GE[i / NP] = DUP(i / NP) ? fx(F0, GE[rp[i / NP]]) : fx(GE[i / NP], fdot(g, G2 + 28 * i, 28));
    R(j, 9) ro[j] = rho[Gord ? j : (j + 3) % 9];
    peq(ro, 9, es);
    R(j, 64) {
      V l, h;
      pm8(es + 8 * j, &l, &h);
      VS(PMS + 16 * j, l);
      VS(PMS + 16 * j + 8, h);
    }
    PAR {
      BUF
      _Pragma("omp for schedule(dynamic)")
      R(i, nt)
        if (!DUP(i / NP)) CHK pass3(i / NP, L, H0_(j), H0_(j + 1), X + 1696 * (i / NP));
      FOR R(i, nE) if (DUP(i)) memcpy(X + 1696 * i, X + 1696 * rp[i], 108544);
    }
    F *ld = GE + (1L << NT);
    V r0 = VZ, r1 = VZ;
    for (long i = 9, h = 1L << NT >> 1, n = nV, p = 0; i <= NI; i++, p = n, n = h,
              h /= 2) { // folds by the last coin (p rows to n), then the leading terms of the pairs (j, j + h)
      PAR {
        BUF
        FOR R(j, h ? h : 1) {
          V *a = X + 1696 * j, *b = a + 1696 * h, *d = PB_, *o = d + 1696, s[3] = {VZ, VZ, VZ};
          if (p)
            R(u, h ? 2 : 1) {
              V *x = u ? b : a, *y = j + u * h + n < p ? x + 1696 * n : X + 1696 * nV;
              R(k, 1696) x[k] = fma_(x[k], vx(x[k], y[k]), r0, r1);
            }
          if (!h) continue;
          if (j + h < n) {
            R(k, 1696) d[k] = vx(a[k], b[k]);
          } else
            d = a;
          pder(d, o);
          R(k, 84)
            R(z, 16) MA2(s, vm(VL(C + 64 * k + 4 * z), o[32 * k + z]), o[32 * k + 16 + z])
          ld[j] = vh(red3(s));
        }
      }
      if (!h) break;
      peq(c + i + 1, NI - 1 - i, e);
      m[0] = m[1] = F0;
      R(j, h) m[0] ^= fm(e[j], GE[j] ^ GE[j + h] ^ ld[j]), m[1] ^= fm(e[j], ld[j]);
      F x = rho[i] = grd(t, &v, m, c[i]);
      r0 = BC(x);
      r1 = BC(fm(x, _mm_set_epi64x(1, 0)));
      R(j, h) GE[j] = e3(GE[j], GE[j + h], ld[j], x);
    }
    R(j, NI) ro[j] = rho[Gord ? j : (j + NI - 6) % NI];
    peq(ro, 9, es);
    peq(ro + 9, NT, e);
    MRG
    memset(XA, 0, 1024 * nx);
    int ns = nx / 32, S = NP > 1 ? ns : 1;
    PAR {
      BUF
      V *ac = PB_ + 256;
      u64 *M = (u64 *)PB_;
      memset(ac, 0, 1024 * nx);
      FOR R(i, nE * S) if (rp[i / S] == i / S) {
        V x = BC(e[i / S]);
        R(j, 64) {
          V y[2] = {vm(x, VL(es + 8 * j)), vm(x, VL(es + 8 * j + 4))};
          pm8((F *)y, PB_ + 2 * j, PB_ + 2 * j + 1);
        }
        for (int s = i % S; s < ns; s += S) pxf(SLP(s, i / S), M, ac + 512 * s);
      }
      CRI R(s, 16 * nx) XA
      [s] = vx(XA[s], ac[s]);
    }
    R(s, nx) po16(XA + 16 * s, (V *)XF + 16 * s);
    pder(X, (V *)XF + 16 * nx);
    W *Y = (W *)XF;
    memset(A, 0, 16 << 13);
    memset(B, 0, 16 << 13);
    memset(C, 0, 16 << 13);
    derive(L, Y, Wd, (W *)C);
    R(k, 84) {
      F *a = A + 64 * (k / 6 * 8 + k % 6);
      memcpy(a, Y[nx + 2 * k], 1024);
      memcpy(B + (a - A), Y[nx + 2 * k + 1], 1024);
      if (L == 3) memset(a + 28, 0, 64), memset(a + 60, 0, 64);
    }
    R(i, 13) {
      long h = 4096 >> i;
      peq(c + NI + i + 1, 12 - i, e);
      m[0] = m[1] = F0;
      if (h > 3) {
        V s[6] = {VZ, VZ, VZ, VZ, VZ, VZ};
        for (long k = 0; k < h; k += 4) {
          V a = VL(A + k), a1 = VL(A + k + h), b = VL(B + k), b1 = VL(B + k + h),
            y[3] = {vx(VL(C + k), VL(C + k + h)), VZ, VZ};
          MAC(y, a, b1)
          MAC(y, a1, b)
          MA2(s, VL(e + k), red3(y))
          MA2(s + 3, VL(e + k), vm(vx(a, a1), vx(b, b1)))
        }
        m[0] = vh(red3(s));
        m[1] = vh(red3(s + 3));
      } else
        R(k, h) {
          F y = fm(A[k] ^ A[k + h], B[k] ^ B[k + h]);
          m[1] ^= fm(e[k], y);
          m[0] ^= fm(e[k], y ^ fm(A[k], B[k]) ^ fm(A[k + h], B[k + h]) ^ C[k] ^ C[k + h]);
        }
      F x = rho[NI + i] = grd(t, &v, m, c[NI + i]);
      vfold1(A, h, x);
      vfold1(B, h, x);
      vfold1(C, h, x);
    }
    m[0] = *A;
    m[1] = *B;
    m[2] = *C;
    if (getenv("DBG")) printf("layer %d ok %d\n", L, fe(v, fm(*A, *B) ^ *C));
    NOT_TOP(tr_send(t, m, 3);)
    IF_TOP(tr_pair(t, m); tr_send(t, m + 2, 1);) F al = tr_ch(t, 2),
                                                   vw = F0, rs[2] = {F0, F0}, L7[128] = {0}, wv = F0;
    v = m[2] ^ fm(al, m[0] ^ fm(al, m[1]));
    utr(L, rho + NI, al, UU, UW, UC);
    eqt(ro + 9, NT - Gg, EU);
    eqt(ro, 6, e);
    R(i, 64) L7[2 * i] = e[i];
    memset(CF, 0, sizeof CF);
    R(i, C0) cfold(L, i, L7, EU[i], CF);
    v ^= fdot(UC[0], CF[0], 128);
    if (L) {
      F *a = *UW, *b = *Wd, x = vw = fdot(a, b, 8192);
      tr_send(t, &vw, 1);
      R(i, 13) {
        long h = 4096 >> i;
        m[0] = m[1] = F0;
        if (h > 3) {
          V s[3] = {VZ, VZ, VZ};
          m[0] = fdot(a, b, h);
          for (long k = 0; k < h; k += 4) MA2(s, vx(VL(a + k), VL(a + k + h)), vx(VL(b + k), VL(b + k + h)))
          m[1] = vh(red3(s));
        } else
          R(k, h) m[0] ^= fm(a[k], b[k]), m[1] ^= fm(a[k] ^ a[k + h], b[k] ^ b[k + h]);
        tr_send(t, m, 2);
        x = qd(x, m, c[NI + i] = tr_ch(t, 1));
        vfold1(a, h, c[NI + i]);
        vfold1(b, h, c[NI + i]);
      }
      wv = *b;
      tr_send(t, &wv, 1);
    }
    ebk = 2 + L;
    ipr(t, UU[0], XF, L % 3 ? 0 : 2, 2048, v ^ vw, rs, so + 2048 * L);
    Wt *u = w + L;
    eqt(rs, 2, q);
    memcpy(u->rl, ro + NI - Gg, 16 * Gg);
    memset(u->top, 0, 16 * GnU);
    R(i, 4 * GnEu) u->top[i] = fm(EU[i >> 2], q[i & 3]);
    memcpy(u->in, es, 8192);
    memcpy(c, rho, 16 * NI);
    v = wv;
  }
}
