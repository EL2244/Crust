// BLAKE3 batch, four layers under skip rounds
#include "interface.h"
#include "blake3.h"
#include <x86intrin.h>
#define CLV GCL
#define GA(x, m) _mm512_gf2p8affine_epi64_epi8(x, _mm512_set1_epi64(m), 0)
#define GT(x, s) _mm512_gf2p8affine_epi64_epi8(s, x, 0)
static __mmask64 MKV;
#define GMUL(a, b) _mm512_maskz_gf2p8mul_epi8(MK, a, b)
#define CL _mm512_clmulepi64_epi128
#define U(n) _Pragma("GCC unroll 32")
#define BC(x) _mm512_broadcast_i32x4(x)
#define VZ _mm512_setzero_si512()
static u64 MW[256], M0[64], M1, PH0, PH1;
static V PERM, PERMI, SEL, SELR;
static void k_init() {
  for (int d = 0; d < 256; d++) MW[d] = MM[W8[d]];
  u8 c[8];
  for (int i = 0; i < 4; i++) c[i] = c[4 + i] = rv[i];
  M1 = mat_cols(c);
  for (int i = 0; i < 4; i++) {
    c[i] = rv[i];
    c[4 + i] = 0;
  }
  PH0 = mat_cols(c);
  for (int i = 0; i < 4; i++) {
    c[i] = 0;
    c[4 + i] = rv[i];
  }
  PH1 = mat_cols(c);
  for (int h = 0; h < 64; h++) {
    u8 t = W8[2 * h];
    for (int i = 0; i < 4; i++) {
      c[i] = GM[rv[i]][1 ^ t];
      c[4 + i] = GM[rv[i]][t];
    }
    M0[h] = mat_cols(c);
  }
  u8 b[64];
  for (int j = 0; j < 8; j++)
    for (int q = 0; q < 8; q++) b[8 * j + q] = 8 * q + j;
  PERM = VL(b);
  for (int q = 0; q < 8; q++)
    for (int n = 0; n < 8; n++) b[8 * q + 7 - n] = 8 * n + q;
  PERMI = VL(b);
  SEL = _mm512_set1_epi64(0x8040201008040201ULL);
  SELR = _mm512_set1_epi64(0x0102040810204080ULL);
}
AI V gab(V x, const u64 *m) {
  V r;
  asm("vgf2p8affineqb $0,%2%{1to8%},%1,%0" : "=v"(r) : "v"(x), "m"(*m));
  return r;
}
#define PB(i, x) _mm512_permutexvar_epi8(i, x)
#define TP(x) GT(PB(PERMI, x), SELR)
#define PF1(p) _mm_prefetch((const char *)(p), _MM_HINT_T1)
typedef struct {
  F a, b, m;
} KW;
#define BAR asm volatile("")
static __thread V DUM[8];
#define IB(u, v, t) \
  { \
    v = vx(v, u); \
    u = vx(u, GA(v, t)); \
  }
#define FB(u, v, t) \
  { \
    u = vx(u, GA(v, t)); \
    v = vx(v, u); \
  }
AI void fft16(V *a, int s) {
  U() for (int k = 3; k > 0; k--) U() for (int b = 0; b < 16; b += 2 << k) {
    u64 t = MW[(s + b) >> k];
    U() for (int i = b; i < b + (1 << k); i++) FB(a[i], a[i + (1 << k)], t)
  }
  U() for (int b = 0; b < 16; b += 2) {
    a[b] = vx(a[b], gab(a[b + 1], MW + s + b));
    a[b + 1] = vx(a[b + 1], a[b]);
  }
}
AI void fft16z(V *a) {
  U() for (int k = 3; k >= 0; k--) U() for (int b = 0; b < 16; b += 2 << k) {
    u64 t = MW[b >> k];
    U() for (int i = b; i < b + (1 << k); i++) if (b) FB(a[i], a[i + (1 << k)], t)
    else a[i + (1 << k)] = vx(a[i + (1 << k)], a[i]);
  }
}
#define OS 72
#define ES 145
static __thread V E1[128], E2[8 * ES], E3[9 * 33], CA[64 * 6];
static __thread V OP[24 * OS], WB[110 * OS];
static const u8 SG[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
#define AD _mm512_add_epi32
#define RO _mm512_ror_epi32
#define B4 _mm512_set1_epi32
static int NH, NE;
static const V *IN_, *RAW;
static u64 GX[4][4], CRM[4];
static V ZB[TS + 512];
static long nE;
#define EI(a, t) (((long)(t) << NH) + (a))
AI V *SLP(int s, long E) { return E < nE ? BLK(IN_, 4 * (E >> Gg) + s, E & (1 << Gg) - 1) : ZB; }
#define RW(a, t) (RAW + EI((a) + (t) / CLV, (t) % CLV) * TS)
#define XI(x) ((x) < 24 ? (x) / 12 * 32 + 20 + (x) % 12 : (x) + 40)
#define IOI(l) ((l) % 3 ? 10 * (l) - 10 : 32 + 10 * ((l) & 1))
AI V mrg(const V *w, const V *r) {
  V a = _mm512_ternarylogic_epi32(B4(0x55555555), _mm512_rolv_epi32(w[0], r[0]), _mm512_rolv_epi32(w[1], r[1]), 0xca),
    b = _mm512_ternarylogic_epi32(B4(0x55555555), _mm512_rolv_epi32(w[2], r[2]), _mm512_rolv_epi32(w[3], r[3]), 0xca);
  return _mm512_ternarylogic_epi32(B4(0x33333333), a, b, 0xca);
}
#define J4 U() for (int j = 0; j < 4; j++)
#define ADDR(s, p, q, n) \
  { \
    V k[4]; \
    J4 { \
      V t = AD(p, q); \
      k[j] = vx3(t, p, q); \
      s = t; \
    } \
    o[(7 * hr + n) * os] = mrg(k, r); \
  }
#define HALF(dg) \
  { \
    const int hr = 2 * rd + dg; \
    const u8 *sg = SG[rd] + 8 * dg; \
    ADDR(a[j], a[j], b[j], 0) \
    ADDR(a[j], a[j], m[sg[2 * j]], 1) \
    J4 d[j] = RO(vx(d[j], a[j]), 16); \
    ADDR(c[j], c[j], d[j], 2) \
    J4 b[j] = RO(vx(b[j], c[j]), 12); \
    ADDR(a[j], a[j], b[j], 3) \
    ADDR(a[j], a[j], m[sg[2 * j + 1]], 4) \
    J4 d[j] = RO(vx(d[j], a[j]), 8); \
    ADDR(c[j], c[j], d[j], 5) \
    J4 { b[j] = RO(vx(b[j], c[j]), 7); } \
    V t[4]; \
    J4 t[j] = b[(j + (dg ? 3 : 1)) & 3]; \
    J4 b[j] = t[j]; \
    J4 t[j] = c[(j + 2) & 3]; \
    J4 c[j] = t[j]; \
    J4 t[j] = d[(j + (dg ? 1 : 3)) & 3]; \
    J4 d[j] = t[j]; \
    o[(7 * hr + 6) * os] = mrg(b, r); \
  }
// plane l of one register row: 98 wires, 4 state, 4 message lanes; fin = final state
AI void pln(const V *s, int l, V *o, const int os, V *fin) {
  V a[4], b[4], c[4], d[4], r[4];
  const V *m = s + 16;
  J4 r[j] = B4((j - l) & 31);
  U() for (int i = 0; i < 8; i++) o[(98 + i) * os] = mrg(s + 4 * i, r);
  J4 a[j] = s[j], b[j] = s[4 + j], c[j] = s[8 + j], d[j] = s[12 + j];
  for (int rd = 0; rd < 7; rd++) {
    HALF(0)
    HALF(1)
  }
  if (fin) J4 fin[j] = a[j], fin[4 + j] = b[j], fin[8 + j] = c[j], fin[12 + j] = d[j];
}
void ly_trace(V *IN, const V *raw) {
  IN_ = IN;
  RAW = raw;
  static __thread V w[112], fin[16];
  _Pragma("omp parallel for schedule(dynamic)")
  for (int a = 0; a < 1 << NH; a++)
    for (int t = 0; t < CLV; t++)
      if (EI(a, t) < nE)
        for (int h = 0; h < 64; h++) {
          V *sp[4];
          for (int i = 0; i < 4; i++) sp[i] = SLP(i, EI(a, t));
          const V *s = RW(a, t) + 32 * h;
          U() for (int i = 0; i < 32; i++) PF1(s + 128 + i);
          pln(s, 0, w, 1, fin);
          for (int l = 0; l < 4; l++) {
            V *o = sp[IOI(l) >> 5] + 32 * h + (IOI(l) & 31), r[4];
            J4 r[j] = B4((j - l) & 31);
            U()
            for (int i = 0; i < 10; i++) _mm512_stream_si512(o + i, mrg(i < 2   ? s + 4 * i
                                                                        : i < 6 ? s + 8 + 4 * i
                                                                                : fin + 4 * (i - 6),
                                                                        r));
          }
          for (int x = 0; x < 88; x++)
            _mm512_stream_si512(sp[XI(x) >> 5] + 32 * h + (XI(x) & 31),
                                x < 84
                                    ? _mm512_ternarylogic_epi32(
                                          B4(15), x < 80 ? _mm512_srlv_epi32(w[7 * (x >> 3) + 6], B4(4 * (x & 7))) : VZ,
                                          w[x / 6 * 7 + x % 6], 0xca)
                                : x < 87 ? w[7 * (x - 74) + 6]
                                         : VZ);
        }
  _mm_sfence();
}
#define RL_(w, k) (((k) & 31) == 0 ? (w) : ((k) & 31) == 1 ? AD(w, w) : _mm512_rol_epi32(w, (k) & 31))
#define mrg(w, r) \
  _mm512_ternarylogic_epi32( \
      B4(0x33333333), _mm512_ternarylogic_epi32(B4(0x55555555), RL_((w)[0], -l), RL_((w)[1], 1 - l), 0xca), \
      _mm512_ternarylogic_epi32(B4(0x55555555), RL_((w)[2], 2 - l), RL_((w)[3], 3 - l), 0xca), 0xca)
// one round: BLAKE3 in words, plane l merged, 24 operand lanes; cw: also weight the linear parts
#undef ADDR
#undef HALF
#define ADDR(s, q, n, P, Q) \
  { \
    J4 { s = AD(s, q); } \
    const int j = 0; \
    V sm = mrg(&s, r), qm = Q; \
    o[(7 * dg_ + n) * OS + h] = TP(sm); \
    if (cw) kb[n] = vx3(sm, qm, P); \
    P = sm; \
  }
#define MX(i) \
  ({ \
    V w[4] = {m[sg[i]], m[sg[2 + i]], m[sg[4 + i]], m[sg[6 + i]]}; \
    mrg(w, r); \
  })
#define HALF(dg) \
  { \
    const int dg_ = dg; \
    const u8 *sg = SG[rd] + 8 * dg; \
    ADDR(a[j], b[j], 0, A, B) \
    ADDR(a[j], m[sg[2 * j]], 1, A, MX(0)) \
    J4 d[j] = RO(vx(d[j], a[j]), 16); \
    D = RO(vx(D, A), 16); \
    ADDR(c[j], d[j], 2, C, D) \
    J4 b[j] = RO(vx(b[j], c[j]), 12); \
    B = RO(vx(B, C), 12); \
    ADDR(a[j], b[j], 3, A, B) \
    ADDR(a[j], m[sg[2 * j + 1]], 4, A, MX(1)) \
    J4 d[j] = RO(vx(d[j], a[j]), 8); \
    D = RO(vx(D, A), 8); \
    ADDR(c[j], d[j], 5, C, D) \
    J4 { b[j] = RO(vx(b[j], c[j]), 7); } \
    if (cw) { \
      kb[6] = gab(RO(vx(B, C), 8), CRM + (dg ? 3 : 1)); \
      kb += 7; \
    } \
    V t[4]; \
    J4 t[j] = b[(j + (dg ? 3 : 1)) & 3]; \
    J4 b[j] = t[j]; \
    J4 t[j] = c[(j + 2) & 3]; \
    J4 c[j] = t[j]; \
    J4 t[j] = d[(j + (dg ? 1 : 3)) & 3]; \
    J4 d[j] = t[j]; \
    B = mrg(b, r); \
    o[(7 * dg + 6) * OS + h] = TP(B); \
    C = gab(C, CRM + 2); \
    D = gab(D, CRM + (dg ? 1 : 3)); \
  }
static __thread V KB[16];
static __thread const V *pq0, *pq1;
AI void opg_(const V *raw, const int l, int rd, V *o, const KW *k, const int cw) {
  V r[4];
  J4 r[j] = B4((j - l) & 31);
  for (int h = 0; h < 64; h++) {
    V *S = WB + 21 * h, a[4], b[4], c[4], d[4], A, B, C, D, *kb = KB;
    const V *s = rd ? S : raw + 32 * h, *m = raw + 32 * h + 16;
    J4 a[j] = s[j], b[j] = s[4 + j], c[j] = s[8 + j], d[j] = s[12 + j];
    if (rd) {
      if (cw)
        A = S[16], B = S[17], C = S[18], D = S[19];
      else
        A = B = C = D = VZ;
    } else
      A = mrg(a, r), B = mrg(b, r), C = mrg(c, r), D = mrg(d, r), o[14 * OS + h] = TP(A), o[15 * OS + h] = TP(B),
      o[16 * OS + h] = TP(C), o[17 * OS + h] = TP(D), o[18 * OS + h] = TP(mrg(m, r)),
      o[19 * OS + h] = TP(mrg(m + 4, r)), o[20 * OS + h] = TP(mrg(m + 8, r)), o[21 * OS + h] = TP(mrg(m + 12, r));
    U() for (int i = 0; i < 16; i++) _mm_prefetch((char *)(m + 64 + i), _MM_HINT_T0);
    U() for (int i = 0; i < 20; i++) _mm_prefetch((char *)(S + 42 + i), _MM_HINT_T0);
    HALF(0)
    if (!cw && pq0) {
      U() for (int i = 0; i < 8; i++) PF1(pq0 + 32 * h + i);
    }
    HALF(1)
    if (!cw && pq1) {
      U() for (int i = 0; i < 8; i++) PF1(pq1 + 32 * h + i);
    }
    J4 S[j] = a[j], S[4 + j] = b[j], S[8 + j] = c[j], S[12 + j] = d[j];
    if (cw) {
      S[16] = A;
      S[17] = B;
      S[18] = C;
      S[19] = D;
    }
    if (cw) {
      V *ac = CA + 6 * h, q[6];
      asm volatile("" ::: "memory");
      U() for (int i = 0; i < 6; i++) q[i] = ac[i];
      U() for (int i = 0; i < 2; i++) {
        const KW *z = k + 2 * i;
        V *p = KB + 7 * i, k1 = p[0], k2 = p[1], k3 = p[2], k4 = p[3], k5 = p[4], k6 = p[5], e = p[6], KA = BC(z->a),
          KB_ = BC(z->b), KM = BC(z->m), KC = BC(z[1].a), KD = BC(z[1].b), KN = BC(z[1].m), s = vx(k1, k2),
          u = vx(k3, k4), w = vx(k5, k6);
        q[0] = vx3(vx3(CL(k1, KA, 0), CL(k3, KB_, 0), q[0]), CL(k5, KC, 0), CL(e, KD, 0));
        q[1] = vx3(vx3(CL(k1, KA, 1), CL(k3, KB_, 1), q[1]), CL(k5, KC, 1), CL(e, KD, 1));
        q[2] = vx3(vx3(CL(s, KM, 0), CL(u, KM, 0x10), q[2]), CL(w, KN, 0), CL(e, KN, 0x10));
        q[3] = vx3(vx3(CL(s, KM, 1), CL(u, KM, 0x11), q[3]), CL(w, KN, 1), CL(e, KN, 0x11));
        q[4] = vx(vx3(CL(k2, KA, 0x10), CL(k4, KB_, 0x10), q[4]), CL(k6, KC, 0x10));
        q[5] = vx(vx3(CL(k2, KA, 0x11), CL(k4, KB_, 0x11), q[5]), CL(k6, KC, 0x11));
      }
      U() for (int i = 0; i < 6; i++) ac[i] = q[i];
    }
  }
}
#define OG(l) \
  static void og##l(const V *s, int rd, const KW *k) { \
    if (k) \
      opg_(s, l, rd, OP, k, 1); \
    else \
      opg_(s, l, rd, OP, 0, 0); \
  }
OG(0)
OG(1)
OG(2)
OG(3)
static void opg(int a, int t, int l, int rd, const KW *k) {
  (l == 0 ? og0 : l == 1 ? og1 : l == 2 ? og2 : og3)(RW(a, t), rd, k);
}
static void tpl(const V *p, V *o) {
  for (int h = 0; h < 64; h++) U() for (int l = 0; l < 8; l++) o[l * OS + h] = TP(p[32 * h + l]);
}
static V PV_[6];
static __thread V SD[64 * 8 + 32], SX[128 * 8 + 32], KV[6], RV[8], BM[2];
#define MG(S, i) \
  _mm512_ternarylogic_epi32(BM[1], \
                            _mm512_ternarylogic_epi32(BM[0], _mm512_rolv_epi32(S[m0##i], RV[i]), \
                                                      _mm512_rolv_epi32(S[m1##i], RV[2 + i]), 0xca), \
                            _mm512_ternarylogic_epi32(BM[0], _mm512_rolv_epi32(S[m2##i], RV[4 + i]), \
                                                      _mm512_rolv_epi32(S[m3##i], RV[6 + i]), 0xca), \
                            0xca)
// byte permutations: nibbles +4,+3,+2; columns +2,+1,+3
#define PROG(W, S, OUT) \
  { \
    V A = S[0], B = S[1], C = S[2], D = S[3], s1 = W(0), a1 = W(1), c1 = W(2), s2 = W(3), a2 = W(4), c2 = W(5); \
    OUT(0, vx(s1, B), vx(s1, A)) OUT(1, vx(a1, MG(S, 0)), vx(a1, s1)) D = PB(P4, vx(D, a1)); \
    OUT(2, vx(c1, D), vx(c1, C)) B = PB(P3, vx(B, c1)); \
    OUT(3, vx(s2, B), vx(s2, a1)) OUT(4, vx(a2, MG(S, 1)), vx(a2, s2)) D = PB(P2, vx(D, a2)); \
    OUT(5, vx(c2, D), vx(c2, c1)) S[0] = a2; \
    S[1] = W(6); \
    S[2] = PB(PC, c2); \
    S[3] = PB(PD, D); \
  }
#define KL6 \
  __mmask64 MK = MKV; \
  const int dg = hr & 1; \
  const u8 *sg = SG[hr >> 1] + 8 * dg; \
  for (int i = 0; i < 8; i++) RV[i] = B4(8 * ((sg[i] - (i >> 1)) & 3)); \
  long m00 = 4 + sg[0] / 4, m01 = 4 + sg[1] / 4, m10 = 4 + sg[2] / 4, m11 = 4 + sg[3] / 4, m20 = 4 + sg[4] / 4, \
       m21 = 4 + sg[5] / 4, m30 = 4 + sg[6] / 4, m31 = 4 + sg[7] / 4; \
  BM[0] = B4(0xff00ff00); \
  BM[1] = B4(0xffff0000); \
  V P4 = PV_[0], P3 = PV_[1], P2 = PV_[2], PC \
  = PV_[3], PD = PV_[dg ? 4 : 5], p[6], n[6]; \
  KV[0] = BC(k->a); \
  KV[1] = BC(k->b); \
  KV[2] = BC(k->m); \
  KV[3] = BC(k[1].a); \
  KV[4] = BC(k[1].m); \
  asm volatile("" ::: "memory"); \
  U() for (int i = 0; i < 6; i++) p[i] = VZ; \
  V *pa = DUM;
#define W3(i, a, b, c, KA, KB, KC, x, y, z) pa[i] = vx3(vx(CL(a, KA, x), pa[i]), CL(b, KB, y), CL(c, KC, z));
#define WS(i) \
  if (i == 0) { \
    W3(0, p[0], p[2], p[4], KV[0], KV[1], KV[3], 0, 0, 0) \
  } \
  if (i == 1) { \
    W3(1, p[0], p[2], p[4], KV[0], KV[1], KV[3], 1, 1, 1) \
    p[0] = vx(p[0], p[1]); \
    p[2] = vx(p[2], p[3]); \
    p[4] = vx(p[4], p[5]); \
  } \
  if (i == 2) { \
    W3(4, p[1], p[3], p[5], KV[0], KV[1], KV[3], 0x10, 0x10, 0x10) \
  } \
  if (i == 3) { \
    W3(5, p[1], p[3], p[5], KV[0], KV[1], KV[3], 0x11, 0x11, 0x11) \
  } \
  if (i == 4) { \
    W3(2, p[0], p[2], p[4], KV[2], KV[2], KV[4], 0, 0x10, 0) \
  } \
  if (i == 5) { \
    W3(3, p[0], p[2], p[4], KV[2], KV[2], KV[4], 1, 0x11, 1) \
  } \
  BAR;
#define OUTP(i, a, b) \
  n[i] = GT(GMUL(a, b), SEL); \
  WS(i)
#define NXT(q) \
  U() for (int i_ = 0; i_ < 6; i_++) p[i_] = PB(PERM, n[i_]); \
  pa = q;
#define FLUSH \
  WS(0) \
  WS(1) \
  WS(2) \
  WS(3) \
  WS(4) \
  WS(5)
static void ext(const V *B, int nl) {
  for (int x = 0; x < nl; x++) {
    for (int g = 0; g < 8; g++) {
      V a[16];
      U() for (int h = 0; h < 8; h++) {
        V r = B[OS * x + 8 * g + h];
        a[2 * h] = gab(r, M0 + 8 * g + h);
        a[2 * h + 1] = GA(r, M1);
      }
      U() for (int k2 = 1; k2 < 4; k2++) U() for (int b = 0; b < 16; b += 2 << k2) {
        u64 t = MW[(16 * g + b) >> k2];
        U() for (int i = b; i < b + (1 << k2); i++) IB(a[i], a[i + (1 << k2)], t)
      }
      U() for (int i = 0; i < 16; i++) E1[16 * g + i] = a[i];
    }
    for (int i = 0; i < 16; i += 2) {
      V a[8], c[8];
      U() for (int h = 0; h < 8; h++) {
        a[h] = E1[16 * h + i];
        c[h] = E1[16 * h + i + 1];
      }
#define I2(u, v, t) \
  IB(a[u], a[v], MW[t]) \
  IB(c[u], c[v], MW[t])
#define F2(u, v, t) \
  FB(a[u], a[v], MW[t]) \
  FB(c[u], c[v], MW[t])
      I2(6, 7, 6)
      I2(4, 5, 4)
      I2(2, 3, 2)
      a[1] = vx(a[1], a[0]);
      c[1] = vx(c[1], c[0]);
      I2(5, 7, 2)
      I2(4, 6, 2)
      a[3] = vx(a[3], a[1]);
      c[3] = vx(c[3], c[1]);
      a[2] = vx(a[2], a[0]);
      c[2] = vx(c[2], c[0]);
      U() for (int h = 3; h >= 0; h--) {
        V t = GA(vx(a[h], a[h + 4]), MW[2]), u = GA(vx(c[h], c[h + 4]), MW[2]);
        a[h] = vx(a[h], t);
        a[h + 4] = vx(a[h + 4], t);
        c[h] = vx(c[h], u);
        c[h + 4] = vx(c[h + 4], u);
      }
      F2(1, 3, 4)
      F2(5, 7, 6)
      F2(0, 2, 4)
      F2(4, 6, 6)
      F2(0, 1, 8)
      F2(2, 3, 10)
      F2(4, 5, 12)
      F2(6, 7, 14)
      U() for (int h = 0; h < 8; h++) {
        E2[ES * h + 16 * x + i] = a[h];
        E2[ES * h + 16 * x + i + 1] = c[h];
      }
    }
  }
}
static void skip9(const V *B, int hr, const KW *k, V *acc, const V *pf) {
  KL6
  static __thread V ob[12];
  for (int h = 0; h < 64; h++) {
    V *S = SD + 8 * h;
    const V *Bh = B + h;
#define WB_(i) Bh[(i) * OS]
#define OUTD(i, a, b) \
  { \
    V u = a, v = b; \
    ob[2 * i] = u; \
    ob[2 * i + 1] = v; \
    OUTP(i, gab(u, &PH0), gab(v, &PH0)) \
  }
    PROG(WB_, S, OUTD)
    NXT(acc + 12 * h)
    OUTP(0, gab(ob[0], &PH1), gab(ob[1], &PH1))
    OUTP(1, gab(ob[2], &PH1), gab(ob[3], &PH1))
    OUTP(2, gab(ob[4], &PH1), gab(ob[5], &PH1))
    OUTP(3, gab(ob[6], &PH1), gab(ob[7], &PH1))
    OUTP(4, gab(ob[8], &PH1), gab(ob[9], &PH1))
    OUTP(5, gab(ob[10], &PH1), gab(ob[11], &PH1))
    NXT(acc + 12 * h + 6)
    PF1(pf + h);
    U() for (int x = 0; x < 7; x++) _mm_prefetch((char *)(Bh + x * OS + 2), _MM_HINT_T0);
    U() for (int x = 0; x < 8; x++) _mm_prefetch((char *)(S + 16 + x), _MM_HINT_T0);
  }
  FLUSH
  ext(B, 7);
  U() for (int i = 0; i < 6; i++) p[i] = VZ;
  pa = DUM;
  for (int g = 0; g < 8; g++) {
    for (int x = 0; x < 7; x++) {
      V a[16];
      U() for (int i = 0; i < 16; i++) a[i] = E2[ES * g + 16 * x + i];
      fft16(a, 128 + 16 * g);
      U() for (int i = 0; i < 16; i++) E3[9 * i + x] = a[i];
      PF1(pf + 64 + 11 * g + x);
      U() for (int i = 0; i < 19; i++) _mm_prefetch((char *)(SX + 128 * g + 19 * x + i), _MM_HINT_T0);
    }
    PF1(pf + 71 + 11 * g);
    PF1(pf + 72 + 11 * g);
    PF1(pf + 73 + 11 * g);
    PF1(pf + 74 + 11 * g);
#define WE_(i) Ei[i]
    for (int i = 0; i < 16; i++) {
      V *S = SX + 8 * (16 * g + i);
      const V *Ei = E3 + 9 * i;
      PROG(WE_, S, OUTP)
      NXT(acc + 6 * (128 + 16 * g + i))
    }
  }
  FLUSH
}
static void skip0(const V *B) {
  for (int h = 0; h < 64; h++) U() for (int j = 0; j < 8; j++) SD[8 * h + j] = B[j * OS + h];
  ext(B, 8);
  for (int g = 0; g < 8; g++)
    for (int x = 0; x < 8; x++) {
      V a[16];
      U() for (int i = 0; i < 16; i++) a[i] = E2[ES * g + 16 * x + i];
      fft16(a, 128 + 16 * g);
      U() for (int i = 0; i < 16; i++) SX[8 * (16 * g + i) + x] = a[i];
    }
}
typedef struct {
  u64 FM[128], CT[16][16], RM[16][16];
  u8 IY[32];
} KT;
static KT kt_;
#define TB(u, v, t) \
  { \
    u = vx(u, v); \
    v = vx(v, GA(u, t)); \
  }
static V ZR[128];
static __thread V L1[160];
static void fold_l(const KT *kt, const V *B, V *o, V *loc, const V *add, const V *pf, const V *pg) {
  V s[16];
  U() for (int i = 0; i < 16; i++) s[i] = add[i];
  for (int g = 0; g < 8; g++) {
    PF1(pf + 3 * g);
    PF1(pf + 3 * g + 1);
    PF1(pf + 3 * g + 2);
    PF1(pg + g);
    PF1(pg + 32 + g);
    PF1(pg + 64 + g);
    PF1(pg + 96 + g);
    PF1(pg + 128 + g);
    _mm_prefetch((char *)(add + 16 + 2 * g), _MM_HINT_T0);
    _mm_prefetch((char *)(add + 17 + 2 * g), _MM_HINT_T0);
    U() for (int h = 0; h < 8; h++) _mm_prefetch((char *)(B + OS + 8 * g + h), _MM_HINT_T0);
    U() for (int b = 0; b < 2; b++) {
      V a[8];
      U() for (int h = 0; h < 8; h++) a[h] = gab(B[8 * g + h], kt->FM + 2 * (8 * g + h) + b);
      U() for (int q = 0; q < 4; q++) TB(a[2 * q], a[2 * q + 1], MW[8 * g + 2 * q])
      TB(a[0], a[2], MW[4 * g])
      TB(a[1], a[3], MW[4 * g])
      TB(a[4], a[6], MW[4 * g + 2])
      TB(a[5], a[7], MW[4 * g + 2])
      U() for (int i = 0; i < 4; i++) {
        V h = vx(a[i], a[i + 4]);
        s[b + 2 * i] = vx(s[b + 2 * i], h);
        s[b + 2 * i + 8] = vx3(s[b + 2 * i + 8], a[i + 4], GA(h, MW[2 * g]));
      }
    }
  }
  U() for (int i = 0; i < 16; i++) {
    loc[i] = s[i];
    if (o) _mm512_stream_si512(o + i, s[i]);
  }
}
AI void toev(const KT *kt, const V *a, int x, const V *pf) {
  V s[16], n[16];
  U() for (int i = 0; i < 16; i++) s[i] = a[i];
  U() for (int l = 0; l < 16; l++) {
    V t = gab(s[0], &kt->CT[0][l]);
    int j = 1;
    U() for (; j + 1 <= 15 - l; j += 2) t = vx3(t, gab(s[j], &kt->CT[j][l]), gab(s[j + 1], &kt->CT[j + 1][l]));
    if (j <= 15 - l) t = vx(t, gab(s[j], &kt->CT[j][l]));
    E1[l] = t;
    PF1(pf + l);
  }
  asm volatile("" ::: "memory");
  U() for (int i = 0; i < 16; i++) n[i] = E1[i];
  fft16z(n);
  U() for (int i = 0; i < 16; i++) E3[9 * i + x] = n[i];
  asm volatile("" ::: "memory");
  U() for (int i = 0; i < 16; i++) n[i] = E1[i];
  fft16(n, 16);
  U() for (int i = 0; i < 15; i++) E3[9 * (16 + i) + x] = n[i];
}
static void toevn(const KT *kt, const V *s, int nl, const V *pf) {
  for (int x = 0; x < nl; x++) toev(kt, s + 16 * x, x, pf + 16 * x);
}
static void inf0(const KT *kt, const V *s) {
  toevn(kt, s, 8, s);
  for (int i = 0; i < 31; i++) U() for (int j = 0; j < 8; j++) SX[8 * i + j] = E3[9 * i + j];
}
static void inf9(const KT *kt, const V *s, int hr, const KW *k, V *acc, const V *pf) {
  toevn(kt, s, 7, pf);
  KL6
  for (int i = 0; i < 31; i++) {
    V *S = SX + 8 * i;
    const V *Ei = E3 + 9 * i;
    PROG(WE_, S, OUTP)
    NXT(acc + 6 * i)
  }
  FLUSH
}
static void rho_lane(const KT *kt, V *a0, const V *s1, const V *add) {
  V s[16];
  U() for (int i = 0; i < 16; i++) s[i] = s1[i];
  for (int l = 0; l < 16; l++) {
    const u64 *R = kt->RM[l];
    PF1(s1 + 256 + l);
    PF1(a0 + 256 + l);
    V t = a0[l], u = vx3(add[l], gab(s[0], R), gab(s[1], R + 1));
    U() for (int j = 2; j < 14; j += 4) {
      t = vx3(t, gab(s[j], R + j), gab(s[j + 1], R + j + 1));
      u = vx3(u, gab(s[j + 2], R + j + 2), gab(s[j + 3], R + j + 3));
    }
    a0[l] = vx3(vx(t, u), gab(s[14], R + 14), gab(s[15], R + 15));
  }
}

typedef struct {
  F tau[4], om[128], r[24], th, sx, q[8], v;
} St;
extern u32 tr_n0, tr_nn;
static F (*MC)[512];
static KW *kc;
const u32 *ly_ct; // public constants [1664][8]
static __thread V ACC[256 * 6];
static __thread F M3[512];
static V *TBL;
static F (*MA)[2048], Q[16], BW[248], *KA_, *KB_, *KC_, *KO_, *KX_;
static LM Lto, Lq, Lqi, Lam;
static u64 Lev[16][32];
static KW *kw;
#define FM kt_.FM
#define CT kt_.CT
#define RM kt_.RM
#define IY kt_.IY
#include "skip_layers.h"
static void cjs(const St *s, F *c) {
  F b[4];
  for (int i = 0; i < 4; i++) b[i] = IO[th[i]];
  conj8(s->tau, b, 4, c);
}
static int small(F z) { return fe(fsn(z, 64), z); }
void ly_init(int pr) {
  f_init();
  k_init();
  NH = GNH;
  nE = (long)GnEu << Gg;
  NE = NH + 4;
  for (int s = 0; s < 4; s++) {
    u8 c[8];
    for (int b = 0; b < 8; b++) c[b] = 1 << ((b & 4) | ((b - s) & 3));
    CRM[s] = mat_cols(c);
    for (int q = 0; q < 4; q++) {
      memset(c, 0, 8);
      c[s] = 1 << q;
      c[4 + s] = 16 << q;
      GX[s][q] = mat_cols(c);
    }
  }
  {
    int pk[6] = {4, 3, 2, 0, 0, 0}, pc[6] = {0, 0, 0, 2, 1, 3};
    for (int i = 0; i < 6; i++)
      for (int z = 0; z < 64; z++)
        ((u8 *)(PV_ + i))[z ^ 7] = ((z & 32) | (((z >> 2) + pk[i]) & 7) << 2 | ((z + pc[i]) & 3)) ^ 7;
  }
  {
    V x = _mm512_set_epi64(1, 22, 333, 4444, 0x123456789abcdefULL, -7, 99, 0x8000000000000001ULL);
    if (_mm512_cmpneq_epi64_mask(x, PB(PERM, GT(TP(x), SEL)))) abort();
  }
  if (!pr) return;
  NEED(((size_t)CLV << NH) * 234 * 1024 + (4 << 20))
  MA = big(32768 << NH);
  MC = big(8192 << NH);
  kw = big(sizeof(KW) * 56 * 16);
  kc = big(sizeof(KW) * 56 * 16);
  KA_ = big(16 << 17);
  KB_ = big(16 << 17);
  KC_ = big(16 << 17);
  KO_ = big(16 << 17);
  KX_ = big(16 * 64 * 298 * 16);
}
typedef F W[64];
#define Z_ for (int z = 0; z < 64; z++)
#define ZI(z, k, c) (((z) & 32) | ((((z) >> 2) + (k)) & 7) << 2 | (((z) + (c)) & 3))
#define AC(p, v) p = fx(p, v)
#define XL(S, x) S[XI(x)]
static F *b0(W *S, int hr, int z) {
  return hr == 13 ? S[39] + z : hr > 9 ? XL(S, 74 + hr) + z : XL(S, 8 * hr + (z >> 2 & 7)) + (z & 35);
} // committed place of b2, plane 0
static int NX(int l) { return l % 3 ? 32 : 128; }
// X = [committed lanes NX | 168 operands | c0,d0]; wires Wd[128][64], C[128][64]
static void derive(int l, W *X, W *Wd, W *C) {
  W *io = X + IOI(l), *o = X + NX(l), a, b, c, d, t, e;
  memcpy(a, io[0], 1024);
  memcpy(b, io[1], 1024);
  memcpy(c, o[168], 2048 / 2);
  memcpy(d, o[169], 1024);
  memset(Wd, 0, 128 * 1024);
  for (int hr = 0; hr < 14; hr++, o += 12) {
    W *K = Wd + 8 * hr;
    int sb = hr & 1 ? 3 : 1;
    Z_ {
      K[0][z] = fx(o[0][z], a[z]);
      b[z] = fx(o[1][z], K[0][z]);
      if (hr) K[-2][z] = b[z];
      a[z] = fx(o[0][z], b[z]);
      K[1][z] = fx(o[2][z], a[z]);
      AC(a[z], o[3][z]);
      t[z] = fx(d[z], a[z]);
    }
    Z_ {
      d[z] = t[ZI(z, 4, 0)];
      K[2][z] = fx(o[4][z], c[z]);
      c[z] = fx(o[4][z], d[z]);
    }
    Z_ t[z] = fx(b[z], c[z]);
    Z_ {
      b[z] = t[ZI(z, 3, 0)];
      K[3][z] = fx(o[6][z], a[z]);
      a[z] = fx(o[6][z], b[z]);
      K[4][z] = fx(o[8][z], a[z]);
      AC(a[z], o[9][z]);
    }
    Z_ t[z] = fx(d[z], a[z]);
    Z_ {
      d[z] = t[ZI(z, 2, 0)];
      K[5][z] = fx(o[10][z], c[z]);
      c[z] = fx(o[10][z], d[z]);
      e[z] = fx(b[z], c[z]);
    }
    Z_ t[z] = c[ZI(z, 0, 2)];
    memcpy(c, t, 1024);
    Z_ t[z] = d[ZI(z, 0, 4 - sb)];
    memcpy(d, t, 1024);
    if (C) Z_ {
        for (int j = 0; j < 6; j++)
          C[8 * hr + j][z] = l < 3 ? K[j][z] : (z & 28) == 28 ? F0 : fx(K[j][z], XL(X, 6 * hr + j)[z + 4]);
        C[8 * hr + 6][z] = l < 3 ? e[ZI(z, 2, sb)] : fx(e[ZI(z, 1, sb)], *b0(X, hr, z));
      }
  }
  memcpy(Wd[110], io[7], 1024);
  if (C) Z_ {
      C[112][z] = fx(a[z], io[6][z]);
      C[113][z] = F0;
      C[114][z] = fx(c[z], io[8][z]);
      C[115][z] = fx(d[z], io[9][z]);
    }
}
// transposed program: u on committed lanes, uw on wires of plane l (and rows of plane l-1), uc on the constant lanes
static void utr(int l, const F *rp, F al, W *u, W *uw, W *uc) {
  F kq[128], E[64], a2 = fs(al), a3 = fm(a2, al);
  W eA, eB, eC, a, b, c, d, t, *io = u + IOI(l);
  eqt(rp, 7, kq);
  eqt(rp + 7, 6, E);
  memset(u, 0, 128 * 1024);
  memset(uw, 0, 128 * 1024);
  Z_ {
    eC[z] = l == 3 && (z & 28) == 28 ? F0 : E[z];
    eA[z] = fm(al, eC[z]);
    eB[z] = fm(a2, E[z]);
    io[6][z] = a[z] = fm(kq[112], E[z]);
    io[7][z] = b[z] = fm(kq[113], E[z]);
    io[8][z] = c[z] = fm(kq[114], E[z]);
    io[9][z] = d[z] = fm(kq[115], E[z]);
    uw[112][z] = fm(a3, a[z]);
    uw[113][z] = fm(a3, b[z]);
    uw[114][z] = fm(a3, c[z]);
    uw[115][z] = fm(a3, d[z]);
  }
#define ADT(j, sum, p, q) \
  Z_ { \
    F A = fm(k[j], eA[z]), B = fm(k[j], eB[z]), Cc = fm(k[j], eC[z]), w = sum; \
    K[j][z] = fx(fx(w, A), fx(B, Cc)); \
    if (l == 3 && (z & 28) != 28) AC(XL(u, 6 * hr + j)[z + 4], Cc); \
    p = fx(w, A); \
    AC(q, fx(w, B)); \
  }
#define MW_(i) io[2 + (sg[2 * (z & 3) + i] >> 2)][(z & 60) | (sg[2 * (z & 3) + i] & 3)]
  for (int hr = 13; hr >= 0; hr--) {
    W *K = uw + 8 * hr;
    F *k = kq + 8 * hr;
    int sb = hr & 1 ? 3 : 1;
    const u8 *sg = SG[hr >> 1] + 8 * (hr & 1);
    memcpy(K[6], b, 1024);
    Z_ t[ZI(z, 0, 2)] = c[z];
    memcpy(c, t, 1024);
    Z_ t[ZI(z, 0, 4 - sb)] = d[z];
    memcpy(d, t, 1024);
    Z_ {
      F w = fm(k[6], E[z]);
      b[ZI(z, l < 3 ? 2 : 1, sb)] = w;
      if (l == 3) AC(*b0(u, hr, z), w);
    }
    Z_ AC(c[z], b[z]);
    ADT(5, c[z], c[z], d[z])
    Z_ t[ZI(z, 2, 0)] = d[z];
    memcpy(d, t, 1024);
    Z_ AC(a[z], d[z]);
    ADT(4, a[z], a[z], MW_(1))
    ADT(3, a[z], a[z], b[z])
    Z_ t[ZI(z, 3, 0)] = b[z];
    memcpy(b, t, 1024);
    Z_ AC(c[z], b[z]);
    ADT(2, c[z], c[z], d[z])
    Z_ t[ZI(z, 4, 0)] = d[z];
    memcpy(d, t, 1024);
    Z_ AC(a[z], d[z]);
    ADT(1, a[z], a[z], MW_(0))
    ADT(0, a[z], a[z], b[z])
  }
  memcpy(io[0], a, 1024);
  memcpy(io[1], b, 1024);
  memcpy(uc[0], c, 1024);
  memcpy(uc[1], d, 1024);
  if (!l)
    for (int hr = 0; hr < 14; hr++) Z_ {
        for (int j = 0; j < 6; j++)
          if (z & 28) AC(XL(u, 6 * hr + j)[z], uw[8 * hr + j][z]);
        AC(*b0(u, hr, z), uw[8 * hr + 6][z]);
      }
}
static void cfold(int l, int e, const F *L7, F w, W *o) {
  for (int h = 0; h < 64; h++) {
    F x = fm(w, fx(L7[2 * h], L7[2 * h + 1]));
    for (int n = 0; n < 2; n++)
      for (int i = 0; i < 8; i++)
        for (u32 b = ly_ct[8 * (128 * e + 2 * h + n) + i] >> l & 0x11111111; b; b &= b - 1)
          AC(o[i >> 2][32 * n + __builtin_ctz(b) + (i & 3)], x);
  }
}
static void vfold1(F *a, size_t h, F r) {
  V r0 = BC(r), r1 = BC(fm(r, _mm_set_epi64x(1, 0)));
  if (h < 4) {
    for (size_t i = 0; i < h; i++) a[i] = fx(a[i], fm(r, fx(a[i], a[i + h])));
    return;
  }
  for (size_t i = 0; i < h; i += 4) {
    V x = VL(a + i);
    VS(a + i, fma_(x, vx(x, VL(a + i + h)), r0, r1));
  }
}
static F qd(F v, F *m, F r) { return fx(m[0], fm(r, fx(fx(v, m[1]), fm(r, m[1])))); }
static F EU[1 << 12];
static void setw(int L, St *s, F z, const F *rho, const F *rs, Wt *w) {
  for (int i = 0; i < 4; i++) s->tau[i] = IO[rv[i]];
  lagr(z, 7, s->om);
  memcpy(s->r, rho, 16 * NE);
  F q[4];
  eqt(rs, 2, q);
  memcpy(w->rl, rho + NH - Gg, 16 * Gg);
  memset(w->top, 0, 16 * GnU);
  for (int i = 0; i < 4 * GnEu; i++) w->top[i] = fm(EU[i >> 2], q[i & 3]);
  for (int n = 0; n < 512; n++) w->in[n] = fm(s->tau[n & 3], s->om[n >> 2]);
}
static void top(Tr *t, St *s) {
  F c[48];
  tr_xof(t, 8, c, 17 + NE);
  eqt(c, 2, s->tau);
  eqt(c + 2, 7, s->om);
  memcpy(s->q, c + 9, 112);
  s->th = c[16];
  s->sx = fsn(c[16], 6);
  memcpy(s->r, c + 17, 16 * NE);
  s->v = F0;
}
static W UU[128], UW[128], UC[2], CF[2], Wd[128];
// n quadratic rounds on <U,S>=v, then S in clear (m elements)
F eb_u[8][2048], eb_v[8];
static int ebk;
static int ipr(Tr *t, F *u, F *S, int n, int m_, F v, F *r, F *so) {
  F m[2];
  for (int i = 0; i < n; i++) {
    int hf = m_ << (n - 1 - i);
    {
      V c0[3] = {VZ, VZ, VZ}, c2[3] = {VZ, VZ, VZ};
      for (int k = 0; k < hf; k += 4) {
        V a = VL(u + k), b = VL(S + k);
        MAC(c0, a, b)
        a = vx(a, VL(u + k + hf));
        b = vx(b, VL(S + k + hf));
        MAC(c2, a, b)
      }
      m[0] = vh(red3(c0));
      m[1] = vh(red3(c2));
    }
    tr_send(t, m, 2);
    r[i] = tr_ch(t, 1);
    v = qd(v, m, r[i]);
    vfold1(u, hf, r[i]);
    vfold1(S, hf, r[i]);
  }
  memcpy(so, S, 16 * m_);
  if (m_ == 2048) {
    memcpy(eb_u[ebk], u, 32768);
    eb_v[ebk] = v;
    return 1;
  }
  tr_send(t, so, m_);
  return fe(v, fdot(u, so, m_));
}
// end batching: six (U,S) pairs -> one s. w[0..1] glue, w[2..5] layers
F eb_p[2][2048];
#define KS(a) \
  for (int k = a; k < 6; k++) \
    if (k != 1 || GNL > 1 || Gmo)
int eb(Tr *t, Wt *w, F *s, int P) {
  static F S[8][2048], e[2048];
  F mu = tr_ch(t, 3), x = F1, v = eb_v[0], m[2], r[11], a[8];
  int ok = 1, n = 0;
  KS(1) {
    x = fm(x, mu), v = fx(v, fm(x, eb_v[k]));
    for (int i = 0; i < 2048; i += 4) VS(eb_u[k] + i, vm(VL(eb_u[k] + i), BC(x)));
  }
  memcpy(S, s, sizeof S);
  for (int i = 0; i < 4096; i++) S[0][i] = fx(S[0][i], eb_p[0][i]);
  for (int i = 0; i < 11; i++) {
    int hf = 1024 >> i;
    m[0] = m[1] = F0;
    KS(0)
      for (int j = 0; j < hf; j++)
        m[0] = fx(m[0], fm(eb_u[k][j], S[k][j])),
        m[1] = fx(m[1], fm(fx(eb_u[k][j], eb_u[k][j + hf]), fx(S[k][j], S[k][j + hf])));
    tr_send(t, m, 2);
    r[i] = tr_ch(t, 1);
    v = qd(v, m, r[i]);
    KS(0) {
      vfold1(eb_u[k], hf, r[i]);
      vfold1(S[k], hf, r[i]);
      if (k < 2) vfold1(eb_p[k], hf, r[i]);
    }
  }
  x = v;
  KS(0) x = fx(x, fm(S[k][0], eb_u[k][0])), a[n++] = k < 2 ? fx(S[k][0], eb_p[k][0]) : S[k][0];
  if (getenv("DBG")) printf("eb ok %d\n", fz(x));
  extern int gk_ch; // tests: from 2 a cheating prover moves the error into a value, from 3 on into a symbol's value
  F lie = gk_ch > 1 ? fm(x, finv(eb_u[0][0])) : F0;
  a[0] ^= lie;
  tr_send(t, a, n);
  F nu = tr_ch(t, 3);
  x = F1;
  v = a[n = 0];
  KS(1) {
    x = fm(x, nu);
    v = fx(v, fm(x, a[++n]));
    for (int i = 0; i < 2048; i++) s[i] = fx(s[i], fm(x, s[2048 * k + i]));
    F *y = w[k].top;
    for (int i = 0; i < GnU; i++) y[i] = fm(x, y[i]);
  }
  extern F pc_xi[6], pc_s32[32];
  extern const F *pc_s;
  F q[6] = {r[0], r[1], r[2], r[5], r[6], r[7]}, qc[5] = {r[3], r[4], r[8], r[9], r[10]};
  for (int i = 0; i < 6; i++) pc_xi[i] = q[5 - i];
  eqt(q, 6, e);
  eqt(qc, 5, e + 64);
  pc_s = s;
  if (P)
    for (int c = 0; c < 32; c++) {
      x = F0;
      for (int g = 0; g < 64; g++) x = fx(x, fm(e[g], s[64 * (g / 8 * 4 + c / 8) + g % 8 * 8 + c % 8]));
      pc_s32[c] = x;
    }
  IF_BLOCK(void pc_test_ring(const Wt *); pc_test_ring(w);)
  n = tr_pl;
  tr_pl = 0;
  F s0 = pc_s32[0];
  if (gk_ch > 2) pc_s32[0] ^= fm(lie, finv(e[64]));
  tr_send(t, pc_s32, 32);
  pc_s32[0] = s0;
  tr_pl = n;
  return ok && fe(v, fdot(e + 64, pc_s32, 32)) && !t->bad;
}
// For control tests: a prover that mends a false last claim of a layer step, and hides the difference in the hand-over.
int ly_mend;
static F ly_shift;
static int fin_(Tr *t, St *s, int L, F *b, F z, F *rho, Wt *w, F *so, W *X) {
  F al = tr_ch(t, 2), v = fx(b[2], fm(al, fx(b[0], fm(al, b[1])))), L7[128], rs[6], sw[128], vw = F0;
  int ok = 1;
  utr(L, rho + NE, al, UU, UW, UC);
  lagr(z, 7, L7);
  {
    F re[24];
    memcpy(re, rho + NH, 64);
    memcpy(re + 4, rho, 16 * NH);
    if (NE - Gg > 12) abort();
    eqt(re, NE - Gg, EU);
  }
  memset(CF, 0, sizeof CF);
  for (int e = 0; e < C0 + C1; e++) {
    int l = e >= C0;
    F x = F0;
    for (int a = 0; a < Ga[l]; a++) x = fx(x, EU[l ? C0 * Ga[0] + C1 * a + e - C0 : C0 * a + e]);
    cfold(L, e, L7, x, CF);
  }
  v = fx(v, fdot(UC[0], CF[0], 128));
  if (L) {
    derive(L, X, Wd, 0);
    vw = fx(fdot(UW[0], Wd[0], 8192), ly_shift);
    tr_send(t, &vw, 1);
    ok &= ipr(t, UW[0], Wd[0], 7, 64, vw, s->q, sw);
  }
  if (!L) {
    derive(0, X, Wd, 0);
    for (int x = 0; x < 88; x++)
      Z_ XL(X, x)[z] = x < 84   ? (z & 28   ? Wd[x / 6 * 8 + x % 6][z]
                                   : x < 80 ? Wd[(x & ~7) + 6][z + 4 * (x & 7)]
                                            : F0)
                       : x < 87 ? Wd[8 * (x - 74) + 6][z]
                                : F0;
  }
  rs[0] = rs[1] = F0;
  ebk = 2 + L;
  ok &= ipr(t, UU[0], X[0], L % 3 ? 0 : 2, 2048, fx(v, vw), rs, so);
  setw(L, s, z, rho, rs, w);
  if (L) {
    F tn, x = fx(F1, s->q[6]), iv;
    if (fz(x)) return 0;
    iv = finv(x);
    s->sx = fm(s->q[6], iv);
    for (Tr o = *t;; *t = o, tr_n0 = tr_nn + 1) {
      tn = tr_ch(t, 6);
      F c[128], e[128];
      x = F1;
      for (int i = 0; i < 64; i++) c[i] = x, c[64 + i] = fm(x, s->sx), x = fm(x, tn);
      if (lm_inv(c, e)) break;
    }
    tr_n0 = 0;
    x = F0;
    for (int i = 63; i >= 0; i--) x = fx(fm(x, tn), sw[i]);
    s->v = fm(x, iv);
    s->th = tn;
  }
  return ok && !t->bad;
}
static int jrd(Tr *t, St *s, F *c, F *v, F (*B)[256], F *g, F *z, F *Lg) {
  static F A[8][128];
  F m[2], r[3], b[256];
  for (int d = 0; d < 128; d++) {
    F x = s->om[d];
    for (int j = 0; j < 8; j++) A[j][d] = fm(x, c[j]), x = fs(x);
  }
  for (int i = 0; i < 3; i++) {
    int h = 4 >> i;
    {
      m[0] = m[1] = F0;
      for (int j = 0; j < h; j++)
        for (int d = 0; d < 128; d++)
          m[0] = fx(m[0], fm(A[j][d], B[j][d])),
          m[1] = fx(m[1], fm(fx(A[j][d], A[j + h][d]), fx(B[j][d], B[j + h][d])));
    }
    tr_send(t, m, 2);
    r[i] = tr_ch(t, 1);
    *v = qd(*v, m, r[i]);
    vfold1(A[0], 128 * h, r[i]);
    vfold1(B[0], 256 * h, r[i]);
  }
  memcpy(b, B[0], 4096);
  tr_send(t, b + 1, 254);
  if (fz(A[0][0])) return 0;
  b[0] = F0;
  b[0] = fm(fx(*v, fdot(A[0], b, 128)), finv(A[0][0]));
  b[255] = F0;
  for (int i = 0; i < 255; i++) b[255] = fx(b[255], b[i]);
  *z = tr_ch(t, 8);
  if (small(*z)) return 0;
  lagr(*z, 8, Lg);
  *v = fdot(Lg, b, 256);
  eqt(r, 3, g);
  return 1;
}
static void player(Tr *t, St *s, int L, Wt *w, F *so) {
  MKV = L == 3 ? 0xF0FFFFFFF0FFFFFFULL : -1ULL;
  int nq = 6, nx = NX(L), NL = 106 + nx, N2 = nx + 170, TZ = 16 * NL, na = 1 << NH, nt = CLV << NH;
  KT *kt = &kt_;
  F col[256], inv[128], x = F1, kq[128], et[16];
  {
    F c2[256];
    for (int i = 0; i < 128; i++) {
      col[i] = x;
      col[128 + i] = fm(x, s->sx);
      c2[i] = c2[128 + i] = fm(col[128 + i], s->sx);
      x = fm(x, s->th);
    }
    ev_make(Lev, col);
    ev_make(LV2, c2);
    memcpy(col + 64, col + 128, 1024);
  }
  if (!lm_inv(col, inv)) abort();
  lm_make(&Lto, inv);
  eqt(s->q, nq, kq);
  eqt(s->r + NH, 4, et);
  for (int e = 0; e < CLV; e++) {
    F q[64];
    for (int i = 0; i < 56; i++) q[i] = lm_ap(&Lto, fm(et[e], kq[i]));
    for (int g = 0; g < 49; g++) {
      int u = 2 * g, w = u + 1;
      F a = g < 21 ? q[u / 3 * 4 + u % 3] : q[u - 42], b = g < 21 ? q[w / 3 * 4 + w % 3] : q[w - 42];
      kw[56 * e + g] = (KW){a, b, fx(_mm_unpacklo_epi64(a, b), _mm_unpackhi_epi64(a, b))};
    }
  }

  _Pragma("omp parallel for schedule(dynamic)")
  for (int a = 0; a < na; a++) {
    memset(ACC, 0, sizeof ACC);
    memset(CA, 0, sizeof CA);
    for (int e = 0; e < CLV; e++)
      if (EI(a, e) < nE) {
        const V *pf = RW(a, e + 1);
        for (int q = 0; q < 7; q++) {
          opg(a, e, L, q, L < 3 ? kw + 56 * e + 21 + 4 * q : 0);
          if (!q) skip0(OP + 14 * OS);
          for (int i = 0; i < 2; i++)
            skip9(OP + 7 * i * OS, 2 * q + i, kw + 56 * e + 21 + 4 * q + 2 * i, ACC, pf + 148 * (2 * q + i));
        }
      }
    acc_red(ACC, 256, Lev, MA[a]);
    acc_red(CA, 64, Lev, MC[a]);
  }
  static F M[2048], bw[2048], T[2048][8], I[1024][8], ea[2048], M2[512], bc[512];
  static V MJ[2][512], OJ[2][512], CJ[2][256];
  F c[8], y[8], g[8], Lg[256], L7[128], rho[48], m[3], bas[8], ps[8], tv = F0;
  eqt(s->r, NH, ea);
  _Pragma("omp parallel for")
  for (int i = 0; i < 2048; i += 4) {
    V q = VZ;
    for (int a = 0; a < na; a++) q = vx(q, vm(VL(MA[a] + i), BC(ea[a])));
    VS(M + i, q);
  }
  for (int i = 0; i < 512; i += 4) {
    V q = VZ;
    for (int a = 0; a < na; a++) q = vx(q, vm(VL(MC[a] + i), BC(ea[a])));
    VS(M2 + i, q);
  }
  F vb[4];
  for (int i = 0; i < 4; i++) vb[i] = IO[rv[i]];
  for (int i = 0; i < 8; i++) {
    bas[i] = IO[1 << i];
    u8 q = 0;
    for (int k = 0; k < 4; k++)
      if (gtr(GM[th[k]][1 << i])) q ^= rv[k];
    ps[i] = L < 3 ? F0 : IO[q];
  }
  cjs(s, c);
  for (int p = 0; p < 256; p++) {
    conj8(M + 8 * p, bas, 8, g);
    MJ[0][p] = VL(g);
    MJ[1][p] = VL(g + 4);
  }
  for (int d = 0; d < 128; d++) {
    x = s->om[d];
    for (int j = 0; j < 8; j++) {
      g[j] = x;
      x = fs(x);
    }
    OJ[0][d] = VL(g);
    OJ[1][d] = VL(g + 4);
    if (L < 3)
      conj8(M2 + 4 * d, vb, 4, g);
    else
      conj8(M + 8 * d, ps, 8, g);
    CJ[0][d] = CJ[0][d + 128] = VL(g);
    CJ[1][d] = CJ[1][d + 128] = VL(g + 4);
  }
  for (int q = 0; q < 2; q++) {
    ifft4(CJ[q] + 128, 7, 0);
    fft4(CJ[q] + 128, 7, 128);
    for (int p = 0; p < 256; p++) MJ[q][p] = vx(MJ[q][p], CJ[q][p]);
    V a = VZ;
    for (int d = 0; d < 128; d++) a = vx(a, vm(MJ[q][d], OJ[q][d]));
    VS(y + 4 * q, vm(a, VL(c + 4 * q)));
  }
  if (tr_pl && L < 3) tr_send(t, &s->v, 1);
  tr_send(t, y, 7);
  F ga = tr_ch(t, 3);
  x = F1;
  for (int j = 0; j < 8; j++) {
    c[j] = fm(c[j], x);
    x = fm(x, ga);
  }
  y[7] = fsn(s->v, 7);
  for (int j = 0; j < 7; j++) y[7] = fx(y[7], fsn(y[j], 7 - j));
  for (int j = 7; j >= 0; j--) tv = fx(fm(tv, ga), y[j]);
  static F BJ[8][256];
  F z;
  for (int p = 0; p < 256; p++)
    for (int j = 0; j < 8; j++) BJ[j][p] = ((F *)&MJ[j >> 2][p])[j & 3];
  if (!jrd(t, s, c, &tv, BJ, g, &z, Lg)) abort();
  lagr(z, 7, L7);
  for (int p = 0; p < 256; p++)
    for (int i = 0; i < 8; i++) bw[8 * p + i] = fx(fm(Lg[p], bas[i]), p < 128 ? fm(L7[p], ps[i]) : F0);
  for (int i = 0; i < 512; i++) bc[i] = fm(L7[i >> 2], vb[i & 3]);
  _Pragma("omp parallel for schedule(dynamic)")
  for (int a = 0; a < na; a++) {
    F y[8];
    conj8(MA[a], bw, 2048, T[a]);
    if (L < 3) {
      conj8(MC[a], bc, 512, y);
      for (int j = 0; j < 8; j++) AC(T[a][j], y[j]);
    }
  }
  goppa(z);
  for (int r = 0; r < NH; r++) {
    int half = nt >> (r + 1), ns = 1 << (NH - r - 1);
    F T0[8], T1[8], TI[8], rc[8];

    _Pragma("omp parallel for schedule(dynamic)")
    for (int a = 0; a < ns; a++) {
      memset(ACC, 0, 64 * 6 * 32);
      for (int e = 0; e < CLV; e++) {
        size_t e0 = (size_t)a * CLV + e, e1 = e0 + half;
        V *a0 = TBL + e0 * TZ, *a1 = TBL + e1 * TZ;
        if (r == 0)
          for (int sd = 0; sd < 2; sd++) {
            int aa = a + sd * ns;
            static __thread V LA[296 * 16];
            V *o = sd ? a1 : a0;
            const V *pf = sd ? RW(a, e + 1) : RW(a + ns, e);
            for (int q = 0; q < 7; q++) {
              int ne = L == 3 ? 16 : L ? 4 : 6, k0 = q * ne / 7, k1 = (q + 1) * ne / 7;
              const V *gp[3] = {0, 0, OP};
              for (int k = k0; k < k1; k++) {
                int u = L ? 8 * k : k / 3 * 32 + k % 3 * 8;
                gp[k - k0] = SLP(u >> 5, EI(aa, e)) + (u & 31);
              }
              pq0 = gp[0];
              pq1 = gp[1];
              opg(aa, e, L, q, 0);
              pq0 = pq1 = 0;
              if (!q) {
                for (int i = 0; i < 8; i++) {
                  int k = 16 * (nx + i);
                  fold_l(kt, OP + (14 + i) * OS, o + k, sd ? L1 + 16 * i : LA + k, sd ? LA + k : ZR, pf + 24 * (78 + i),
                         OP);
                }
                if (sd) inf0(kt, L1);
              }
              for (int i = 0; i < 14; i++) {
                int n = 14 * q + i, k = 16 * (nx + 8 + n);
                fold_l(kt, OP + i * OS, o + k, sd ? L1 + 16 * (i % 7) : LA + k, sd ? LA + k : ZR,
                       n < 78 ? pf + 24 * n : OP, i < 13 && k1 - k0 > 2 ? gp[2] + 160 * i : OP);
                if (sd && i % 7 == 6) {
                  inf9(kt, L1, 2 * q + i / 7, kw + 56 * e + 21 + 4 * q + 2 * (i / 7), ACC, L1);
                }
              }
              for (int k = k0; k < k1; k++) {
                int u = L ? 8 * k : k / 3 * 32 + k % 3 * 8;
                tpl(gp[k - k0], OP);
                for (int i = 0; i < 8; i++)
                  fold_l(kt, OP + i * OS, o + 16 * (u + i), sd ? L1 : LA + 16 * (u + i), sd ? LA + 16 * (u + i) : ZR,
                         OP, OP);
              }
            }
          }
        else
          for (int k = 0; k < NL; k++) {
            if (!L && k < 128 && (k > 63 || (k & 24) == 24)) continue;
            int i = 16 * k, u = k - nx - 7;
            rho_lane(kt, a0 + i, a0 + i + (size_t)half * 2 * TZ, ZR);
            rho_lane(kt, a1 + i, a1 + i + (size_t)half * 2 * TZ, a0 + i);
            if (!u)
              inf0(kt, a1 + i - 112);
            else if (u > 0 && u % 7 == 0)
              inf9(kt, a1 + i - 96, u / 7 - 1, kw + 56 * e + 19 + 2 * (u / 7), ACC, a1 + i + 128);
          }
      }
      acc_red(ACC, 31, Lev, M3);
      conj8(M3, BW, 248, I[a]);
      _mm_sfence();
    }
    _mm_sfence();
    x = s->r[r];
    for (int j = 0; j < 8; j++) {
      rc[j] = x;
      x = fs(x);
    }
    eqt(s->r + r + 1, NH - r - 1, ea);
    for (int j = 0; j < 8; j++) {
      T0[j] = T1[j] = TI[j] = F0;
      for (int a = 0; a < ns; a++) {
        T0[j] = fx(T0[j], fm(ea[a], T[a][j]));
        T1[j] = fx(T1[j], fm(ea[a], T[a + ns][j]));
        TI[j] = fx(TI[j], fm(ea[a], I[a][j]));
        ea[a] = fs(ea[a]);
      }
    }
    m[0] = m[1] = m[2] = F0;
    for (int j = 0; j < 8; j++) {
      F q = fm(g[j], fx(F1, rc[j]));
      m[0] = fx(m[0], fm(q, T0[j]));
      m[2] = fx(m[2], fm(g[j], TI[j]));
      m[1] = fx(m[1], fx(fm(q, TI[j]), fm(g[j], fx(fx(T0[j], T1[j]), TI[j]))));
    }
    tr_send(t, m, 3);
    F p = rho[r] = tr_ch(t, 2), p2 = fx(p, fs(p));
    tv = cub(tv, m, p);
    for (int j = 0; j < 8; j++) {
      g[j] = fm(g[j], fx(fx(F1, rc[j]), p));
      for (int a = 0; a < ns; a++) T[a][j] = fx(fx(T[a][j], fm(p, fx(T[a][j], T[a + ns][j]))), fm(p2, I[a][j]));
    }
    for (int j = 0; j < 16; j++) {
      u8 b[16];
      F q = lm_ap(&Lqi, fm(p, Q[j]));
      memcpy(b, &q, 16);
      for (int k = 0; k < 16; k++) RM[k][j] = MM[b[k]];
    }
  }
  {
    static u64 EQ[16][32];
    F cq[256];
    for (int j = 0; j < 16; j++)
      for (int u = 0; u < 8; u++) cq[8 * j + u] = cq[128 + 8 * j + u] = fm(Q[j], IO[1 << u]);
    ev_make(EQ, cq);
    u8 ib[64];
    for (int o = 0; o < 16; o++)
      for (int e = 0; e < 4; e++) ib[16 * (3 - e) + o] = 4 * o + e;
    V IB_ = VL(ib);

    _Pragma("omp parallel for")
    for (size_t i = 0; i < (size_t)CLV * NL; i++) {
      V *p = TBL + 16 * i, a[16];
      rho_lane(kt, p, p + (size_t)CLV * TZ, ZR);
      for (int o = 0; o < 16; o++) {
        V q = VZ;
        U() for (int j = 0; j < 16; j += 2) q = vx3(q, gab(p[j], EQ[o] + j), gab(p[j + 1], EQ[o] + j + 1));
        E1[o] = q;
      }
      U() for (int o = 0; o < 16; o++) a[o] = E1[o];
      t16(a);
      U() for (int j = 0; j < 16; j++) VS(KX_ + 64 * (i / NL * N2 + i % NL) + 4 * (j ^ 1), PB(IB_, a[j]));
    }
  }
  size_t PT = 128 << nq, n = 16 * PT;
  memset(KA_, 0, 16 * n);
  memset(KB_, 0, 16 * n);
  memset(KC_, 0, 16 * n);
  memset(KX_ + 64 * CLV * N2, 0, 1024 * (16 - CLV) * N2);

  _Pragma("omp parallel for schedule(dynamic)")
  for (int e = 0; e < CLV; e++) {
    W *X = (W *)KX_ + e * N2;
    static __thread W Wd[128];
    {
      static __thread W Y[106];
      W *w = Y + 8, *io = Y + 2, *o = X + nx, t, u;
      F *A = Y[0], *B = Y[1], *C = Y[2], *D = Y[3];
      memcpy(Y, o, sizeof Y);
      memcpy(o + 168, C, 2048);
      for (int hr = 0; hr < 14; hr++, w += 7, o += 12) {
        const u8 *sg = SG[hr >> 1] + 8 * (hr & 1);
        Z_ {
          o[0][z] = fx(w[0][z], B[z]);
          o[1][z] = fx(w[0][z], A[z]);
          o[2][z] = fx(w[1][z], MW_(0));
          o[3][z] = fx(w[1][z], w[0][z]);
          int y = ZI(z, 4, 0);
          t[z] = fx(D[y], w[1][y]);
          o[4][z] = fx(w[2][z], t[z]);
          o[5][z] = fx(w[2][z], C[z]);
          y = ZI(z, 3, 0);
          o[6][z] = fx(w[3][z], fx(B[y], w[2][y]));
          o[7][z] = fx(w[3][z], w[1][z]);
          o[8][z] = fx(w[4][z], MW_(1));
          o[9][z] = fx(w[4][z], w[3][z]);
          o[11][z] = fx(w[5][z], w[2][z]);
        }
        Z_ {
          int y = ZI(z, 2, 0);
          u[z] = fx(t[y], w[4][y]);
          o[10][z] = fx(w[5][z], u[z]);
        }
        A = w[4];
        B = w[6];
        Z_ C[z] = w[5][ZI(z, 0, 2)], D[z] = u[ZI(z, 0, hr & 1 ? 1 : 3)];
      }
    }
    derive(L, X, Wd, (W *)(KC_ + e * PT));
    for (int k = 0; k < 84; k++) {
      size_t o = e * PT + 64 * (k / 6 * 8 + k % 6);
      memcpy(KA_ + o, X[nx + 2 * k], 1024);
      if (L == 3) memset(KA_ + o + 28, 0, 64), memset(KA_ + o + 60, 0, 64);
      memcpy(KB_ + o, X[nx + 1 + 2 * k], 1024);
    }
  }
  {
    F cl[128];
    for (int k = 0; k < 128; k++) {
      F a = F0, e = uf((u128)1 << k);
      for (int j = 0; j < 8; j++) {
        a = fx(a, fm(g[j], e));
        e = fs(e);
      }
      cl[k] = a;
    }
    lm_make(&Lam, cl);
    _Pragma("omp parallel for schedule(dynamic)")
    for (int e = 0; e < 16; e++)
      for (int p = 0; p < 1 << nq; p++) {
        V q = BC(fm(et[e], kq[p]));
        F *o = KO_ + e * PT + 128 * p;
        for (int i = 0; i < 128; i += 4) VS(o + i, vm(q, VL(col + i)));
        for (int i = 0; i < 128; i++) o[i] = lm_ap(&Lam, o[i]);
      }
  }
  for (int i = NH; i < NE + nq + 7; i++) {
    n >>= 1;
    F *A = KA_, *B = KB_, *C = KC_, *O = KO_;
    if (n >= 4) {
      V c0[3] = {VZ, VZ, VZ}, c1[3] = {VZ, VZ, VZ}, c2[3] = {VZ, VZ, VZ};
      for (size_t k = 0; k < n; k += 4) {
        V a0 = VL(A + k), a1 = VL(A + k + n), b0 = VL(B + k), b1 = VL(B + k + n), o0 = VL(O + k), o1 = VL(O + k + n),
          p0 = vm(a0, b0), p1 = vm(a1, b1), p2 = vm(vx(a0, a1), vx(b0, b1)), od = vx(o0, o1);
        p0 = vx(p0, VL(C + k)), p1 = vx(p1, VL(C + k + n));
        p1 = vx(p1, p0);
        MAC(c0, o0, p0)
        MAC(c2, od, p2)
        MAC(c1, o1, p2)
        MAC(c1, od, p1)
      }
      m[0] = vh(red3(c0));
      m[1] = vh(red3(c1));
      m[2] = vh(red3(c2));
    } else {
      m[0] = m[1] = m[2] = F0;
      for (size_t k = 0; k < n; k++) {
        F p0 = fx(fm(A[k], B[k]), C[k]), p1 = fx(fm(A[k + n], B[k + n]), C[k + n]),
          p2 = fm(fx(A[k], A[k + n]), fx(B[k], B[k + n])), od = fx(O[k], O[k + n]);
        m[0] = fx(m[0], fm(O[k], p0));
        m[2] = fx(m[2], fm(od, p2));
        m[1] = fx(m[1], fx(fm(O[k + n], p2), fm(od, fx(p0, p1))));
      }
    }
    tr_send(t, m, 3);
    F p = rho[i] = tr_ch(t, 2);
    tv = cub(tv, m, p);
    vfold1(A, n, p);
    vfold1(B, n, p);
    vfold1(O, n, p);
    vfold1(C, n, p);
    if (i < NE) vfold1(KX_, (size_t)64 * N2 << (NE - 1 - i), p);
  }
  F b[3] = {KA_[0], KB_[0], KC_[0]};
  if (ly_mend) ly_shift = fx(fx(fm(tv, finv(KO_[0])), fm(b[0], b[1])), b[2]), b[2] = fx(b[2], ly_shift);
  tr_send(t, b, 3);
  fin_(t, s, L, b, z, rho, w, so, (W *)KX_);
}
#include "plain_layers.h"
void ly_prove(Tr *t, Wt *w, F *so) {
  if (Gpl) return plain(t, w, so);
  TBL = (V *)pool_;
  ly_shift = F0;
  St s;
  top(t, &s);
  for (int l = 3; l >= 0; l--) player(t, &s, l, w + l, so + 2048 * l);
}
