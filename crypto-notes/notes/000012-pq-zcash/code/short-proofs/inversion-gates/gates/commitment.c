// The commitment of section C: commit to the columns, fold the rows, open, verify.
// Four positions share a vector register, one in each 128-bit lane, so position i is lane i % 4 of group i / 4.
// kap, k, nx: depth of a tree, dimension and length of the code; n: nx rounded up to whole groups; N: leaves of a tree.
// U, V: the columns u_i and v_i; Wk: the rows over K; B0: the rows of weights; rnd: the last challenge, as leaf numbers.
#include "../../../shared/simd/primitives.h"
#define MB 56
static int n, k, kap, N, R0, hs, nb, ng, kg, nz; // rows 0 and R0 are the mask rows; hs cells hold the check part
static u8 Gm[128][128], lab[256];
static Z GC[32][32][4];
static Z AL nd[9][24 * 256 * SW + 8], com[24 * 256 * 2 + 16], U[64][MB], V[64][MB], PL[8][MB], T[6][MB][16], Wk[MB + 1][48], Bk[MB + 1][48],
    B0[MB + 1][48], rnd[80];
static u64 WM[3][MB][36];
typedef struct {
  uint32_t salt[8], root[8], hv[8], hy[8];
  Z up[64 * MB];
  Z ut[3 * 32], y[32];
  u128 c[8][2];
  u8 path[256][8][SB], cm[256][32];
  u128 claim;
  u64 sk;
  uint32_t nonce, pd, dg[24][8];
} Proof;
int col_skips = 12; // z, the number of corrections that the proof skips
static int zz, rkbad;
static const void *statement; // 256 bytes
static Z DG[32];
INL Z twk(Z s, int g, int id, int c) {
  return X(s, _mm512_setr_epi32(c, id, 4 * g, 0, c, id, 4 * g + 1, 0, c, id, 4 * g + 2, 0, c, id, 4 * g + 3, 0));
}
static void setup(void) {
  N = 1 << kap;
  ng = n / 4;
  kg = k / 4;
  nz = (ng + kg + 15) / 16;
  nb = R0 + 1 + hs;
  lab[N - 1] = 0;
  for (int t = N - 2; t >= 0; t--) lab[t] = lab[t + 1] ^ (1 << __builtin_ctz(t + 1));
  for (int i = 0; i < k; i++)
    for (int j = 0; j < n - k; j++) Gm[i][j] = gi(i ^ (k + j));
  for (int p = 0; p < ng - kg; p++)
    for (int g = 0; g < kg; g++)
      for (int s = 0; s < 4; s++) {
        u64 AL q[8];
        for (int c = 0; c < 4; c++) q[2 * c] = q[2 * c + 1] = MT[Gm[4 * g + c][4 * p + ((c - s) & 3)]];
        GC[p][g][s] = _mm512_load_si512(q);
      }
}
INL void node(const Z *s, Z *o, Z salt, int g, int id) {
  Z rk[NR + 1];
  sched(s, rk);
  Z t = twk(salt, g, id, 0);
  for (int c = 0; c < 2 * SW; c++) o[c] = enc(X(t, _mm512_set4_epi32(0, 0, 0, c)), rk);
}
INL void node2(const Z *s, Z *o, Z salt, int g, int id) {
#if SB == 16
  const Z rot = _mm512_set1_epi32(0x0c0f0e0d), one = _mm512_set4_epi32(0, 0, 0, 1);
  Z k0 = s[0], k1 = s[1], a = X(twk(salt, g, id, 0), k0), b = X(a, one), c = X(twk(salt, g, id + 1, 0), k1), d = X(c, one);
  int rc = 1;
  _Pragma("GCC unroll 10") for (int i = 1; i <= 10; i++) {
    Z r = _mm512_set1_epi32(rc);
    k0 = ks(k0, _mm512_aesenclast_epi128(_mm512_shuffle_epi8(k0, rot), r));
    k1 = ks(k1, _mm512_aesenclast_epi128(_mm512_shuffle_epi8(k1, rot), r));
    rc = (rc << 1) ^ ((rc >> 7) * 0x11b);
    if (i < 10) {
      a = _mm512_aesenc_epi128(a, k0);
      b = _mm512_aesenc_epi128(b, k0);
      c = _mm512_aesenc_epi128(c, k1);
      d = _mm512_aesenc_epi128(d, k1);
    }
  }
  o[0] = _mm512_aesenclast_epi128(a, k0);
  o[1] = _mm512_aesenclast_epi128(b, k0);
  o[2] = _mm512_aesenclast_epi128(c, k1);
  o[3] = _mm512_aesenclast_epi128(d, k1);
#else
  node(s, o, salt, g, id);
  node(s + SW, o + 2 * SW, salt, g, id + 1);
#endif
}
// Digests of all leaves.
static void coms(const uint32_t *salt) {
  Z key[8], m[16];
  for (int i = 0; i < 8; i++) key[i] = _mm512_set1_epi32(salt[i]);
  for (int i = 0; i < 16; i++) m[i] = _mm512_setzero_si512();
  for (int q = 0; q < ng * N / 4; q++) {
    for (int w = 0; w < SW; w++) {
      Z *s = nd[kap] + 4 * q * SW + w;
      Z a = _mm512_unpacklo_epi32(s[0], s[SW]), b = _mm512_unpackhi_epi32(s[0], s[SW]), c = _mm512_unpacklo_epi32(s[2 * SW], s[3 * SW]),
        d = _mm512_unpackhi_epi32(s[2 * SW], s[3 * SW]);
      m[4 * w] = _mm512_unpacklo_epi64(a, c);
      m[4 * w + 1] = _mm512_unpackhi_epi64(a, c);
      m[4 * w + 2] = _mm512_unpacklo_epi64(b, d);
      m[4 * w + 3] = _mm512_unpackhi_epi64(b, d);
    }
    b3(key, m, q, 1, com + 8 * q);
  }
}
static void wmat(int s, int b, const u8 *a) {
  for (int s2 = 0; s2 < 3; s2++)
    for (int s1 = 0; s1 < 3; s1++) {
      uint32_t x = 0;
      const uint32_t *w = (const uint32_t *)a;
      if (s2 != 1) {
        if (s1 != 1) x ^= w[0];
        if (s1) x ^= w[1];
      }
      if (s2) {
        if (s1 != 1) x ^= w[2];
        if (s1) x ^= w[3];
      }
      u64 *o = WM[s][b] + 4 * (3 * s2 + s1);
      o[0] = MT[x & 255];
      o[1] = MT[x >> 8 & 255];
      o[2] = MT[x >> 16 & 255];
      o[3] = MT[x >> 24];
    }
}
// Weighted sums of the cells of 64 columns, with weights in K, computed on byte planes.
INL void kmac(const int ns, int z, int rows, Z out[][16]) {
  Z res[3][31];
  memset(res, 0, sizeof(Z) * 31 * ns);
  _Pragma("GCC unroll 9") for (int q = 0; q < 9; q++) {
    const int s2 = q / 3, s1 = q % 3;
    Z a[3][7];
    for (int s = 0; s < ns; s++)
      for (int i = 0; i < 7; i++) a[s][i] = _mm512_setzero_si512();
    for (int b = 0; b < rows; b++) {
      Z d[4];
      const Z *t = T[z][b];
      _Pragma("GCC unroll 4") for (int i = 0; i < 4; i++) d[i] =
          s2 < 2 ? (s1 < 2 ? t[8 * s2 + 4 * s1 + i] : X(t[8 * s2 + i], t[8 * s2 + 4 + i]))
                 : (s1 < 2 ? X(t[4 * s1 + i], t[8 + 4 * s1 + i]) : X(X3(t[i], t[4 + i], t[8 + i]), t[12 + i]));
      _Pragma("GCC unroll 3") for (int s = 0; s < ns; s++) {
        const u64 *w = WM[s][b] + 4 * q;
        Z *c = a[s];
#define P(i, j) AF(d[i], B64(w[j]))
        c[0] = X(c[0], P(0, 0));
        c[1] = X3(c[1], P(0, 1), P(1, 0));
        c[2] = X(X3(c[2], P(0, 2), P(1, 1)), P(2, 0));
        c[3] = X3(X3(c[3], P(0, 3), P(1, 2)), P(2, 1), P(3, 0));
        c[4] = X(X3(c[4], P(1, 3), P(2, 2)), P(3, 1));
        c[5] = X3(c[5], P(2, 3), P(3, 2));
        c[6] = X(c[6], P(3, 3));
      }
    }
    for (int s = 0; s < ns; s++)
      for (int i = 0; i < 7; i++) {
        Z c = a[s][i];
        Z *r = res[s] + i;
        r[12] = X(r[12], c);
        if (s1 < 2) r[8 + 8 * s1] = X(r[8 + 8 * s1], c);
        if (s2 < 2) {
          r[4 + 16 * s2] = X(r[4 + 16 * s2], c);
          if (s1 < 2) r[8 * s1 + 16 * s2] = X(r[8 * s1 + 16 * s2], c);
        }
      }
  }
  for (int s = 0; s < ns; s++) {
    for (int i = 30; i >= 16; i--) {
      Z c = res[s][i];
      for (int j = 0; j < 16; j++) res[s][i - 16 + j] = X(res[s][i - 16 + j], AF(c, B64(MT[F[j]])));
    }
    memcpy(out[s], res[s], 1024);
    tr16(out[s]);
  }
}
static void k1(int z, int r, Z o[][16]) { kmac(1, z, r, o); }
static void k2(int z, int r, Z o[][16]) { kmac(2, z, r, o); }
static void k3(int z, int r, Z o[][16]) { kmac(3, z, r, o); }
INL Z *cat(int g) {
  static Z zero[MB];
  return g < ng ? V[g] : g < ng + kg ? U[g - ng] : zero;
}
static int cheat, nx, hb;
// For the tests: a prover that sends a false hashed column, skips other zeros than the first, or does not grind for zeros.
enum { FALSE_HASH = 1, LATER_ZEROS, FEW_ZEROS };
int col_lie;
static __mmask64 mp, mh;
#define MZ(m, x) x = _mm512_maskz_mov_epi8(m, x)
static void mcom(void) {
  for (int i = 2 * N * (ng - 1); i < 2 * N * ng; i++) MZ(mp, com[i]);
}
static void mv(Z *v, int sets) {
  for (int s = 0; s < sets; s++) MZ(mp, v[s * ng + ng - 1]);
  if (sets > 1)
    for (int g = 0; g < ng; g++) MZ(mh, v[(sets - 1) * ng + g]);
}
static void mup(Proof *pf, int ut) {
  for (int b = 0; b < nb; b++) MZ(mp, pf->up[(ng - kg - 1) * nb + b]);
  for (int p = 0; p < ng - kg; p++) MZ(mh, pf->up[p * nb + nb - 1]);
  if (ut)
    for (int g = 0; g < kg; g++) MZ(mh, pf->ut[(hs - 1) * kg + g]);
}
static u8 guess[256];
// Digests of the corrections.
static void cols(const Proof *pf) {
  int np = ng - kg;
  for (int t = 0; 4 * t < np; t++) {
    Z *cv = DG + 8 * t, m[16], s[4];
    for (int i = 0; i < 8; i++) cv[i] = _mm512_set1_epi32(pf->salt[i]);
    for (int j = 0; 4 * j < nb; j++) {
      for (int w = 0; w < 4; w++) {
        for (int i = 0; i < 4; i++) s[i] = 4 * t + i < np && 4 * j + w < nb ? pf->up[(4 * t + i) * nb + 4 * j + w] : _mm512_setzero_si512();
        Z a = _mm512_unpacklo_epi32(s[0], s[1]), b = _mm512_unpackhi_epi32(s[0], s[1]), c = _mm512_unpacklo_epi32(s[2], s[3]),
          d = _mm512_unpackhi_epi32(s[2], s[3]);
        m[4 * w] = _mm512_unpacklo_epi64(a, c);
        m[4 * w + 1] = _mm512_unpackhi_epi64(a, c);
        m[4 * w + 2] = _mm512_unpacklo_epi64(b, d);
        m[4 * w + 3] = _mm512_unpackhi_epi64(b, d);
      }
      b3(cv, m, 16 * t + j, 12, cv);
    }
  }
}
#define DP(c, w) ((uint32_t *)(DG + 8 * ((c) / 16) + (w)) + 4 * ((c) % 4) + (c) / 4 % 4)
// The last challenge. The prover (P = 1) takes the least nonce with zz zeros above position k, and the verifier checks its zeros.
static int delta(uint32_t *st, uint32_t *nonce, int P, u64 *sk) {
  Z key[8], m[16], o[8];
  for (int i = 0; i < 8; i++) key[i] = _mm512_set1_epi32(st[i]);
  for (int i = 0; i < 16; i++) m[i] = _mm512_setzero_si512();
  int np = nx - k, need = !P ? zz : col_lie == LATER_ZEROS ? zz + 1 : zz;
  for (uint32_t c = P ? 0 : *nonce / 16;; c++) {
    b3(key, m, c, 13, o);
    Z n = _mm512_setzero_si512();
    for (int w = 0; 8 * w < np; w++) {
      Z x = _mm512_set1_epi32(np - 8 * w >= 8 ? 0x11111111 : 0x11111111 & ((1 << 4 * (np - 8 * w)) - 1));
      for (int j = 0; j < kap; j++) x = _mm512_and_si512(x, _mm512_srli_epi32(o[w], j));
      n = AD(n, _mm512_popcnt_epi32(x));
    }
    int g = _mm512_cmpge_epi32_mask(n, _mm512_set1_epi32(need));
    if (P && col_lie == FEW_ZEROS) g ^= 0xffff;
    if (!P) {
      if (!(g >> *nonce % 16 & 1)) return 1;
      break;
    }
    if (g) {
      *nonce = 16 * c + __builtin_ctz(g);
      break;
    }
  }
  for (int i = 0; i < 8; i++) st[i] = ((uint32_t *)(o + i))[*nonce % 16];
  xof(st, rnd, 4, 11);
  *sk = 0;
  for (int i = 0, z = 0; i < np; i++) {
    int t = st[i / 8] >> 4 * (i % 8) & (N - 1);
    ((u8 *)rnd)[k + i] = t;
    if (t == N - 1 && z < need) z++, *sk |= 1ULL << i;
  }
  if (need > zz) *sk &= *sk - 1;
  return 0;
}
static int RP;
static void padr(void *a, int sz) {
  if (RP - 1 > R0) {
    memcpy((char *)a + (RP - 1) * sz, (char *)a + R0 * sz, sz);
    memset((char *)a + R0 * sz, 0, sz * (RP - 1 - R0));
  }
}
// Step 1, and the hashed columns of step 2.
static void commit(Proof *pf, const Z *seed, uint32_t *st) {
  Z salt = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)pf->salt));
  memcpy(nd[1], seed, 128 * SW * ng);
  for (int l = 1; l < kap; l++)
    for (int q = 0; q < ng << l; q += 2) node2(nd[l] + q * SW, nd[l + 1] + 2 * q * SW, salt, q >> l, (1 << l) + (q & ((1 << l) - 1)));
  coms(pf->salt);
  memcpy(st, pf->salt, 32);
  mcom();
  hash(st, com, ng * N * 2, 1);
  memcpy(pf->root, st, 32);
  Z rk[NR + 1], nx[NR + 1];
  sched(nd[kap], nx);
  Z cb[MB];
  for (int b = 0; b < nb + 4; b++) cb[b] = _mm512_set4_epi32(0, 0, 0, b);
  for (int g = 0; g < ng; g++) {
    Z *u = U[g], ku = _mm512_setzero_si512(), kv = ku;
    for (int t = 0; t < N; t++) {
      memcpy(rk, nx, sizeof rk);
      sched(nd[kap] + (g * N + t + 1) * SW, nx);
      Z c = twk(salt, g, N + t, 0);
      int j = __builtin_ctz(t + 1);
      Z *p = PL[j & 7];
      c = X(c, rk[0]);
      if (t) ku = X(ku, rk[NR]);
      if (t < N - 1) kv = X(kv, AF(ku, B64(MT[1 << j])));
#define E5(S)                                                                                                                              \
  for (int b0 = 0; b0 < nb; b0 += 5) {                                                                                                     \
    Z y[5];                                                                                                                                \
    _Pragma("unroll") for (int i = 0; i < 5; i++) y[i] = X(c, cb[b0 + i]);                                                                 \
    _Pragma("unroll") for (int r = 1; r < NR; r++) {                                                                                       \
      _Pragma("unroll") for (int i = 0; i < 5; i++) y[i] = _mm512_aesenc_epi128(y[i], rk[r]);                                              \
    }                                                                                                                                      \
    _Pragma("unroll") for (int i = 0; i < 5; i++) {                                                                                        \
      int b = b0 + i;                                                                                                                      \
      S;                                                                                                                                   \
    }                                                                                                                                      \
  }
#define EL(k) _mm512_aesenclast_epi128(y[i], k)
      if (t == 0) E5(p[b] = u[b] = EL(rk[NR]))
      else if (t == N - 1) E5(u[b] = X(ku, EL(u[b])))
      else if (t + 1 == 1 << j) E5(p[b] = u[b] = EL(u[b]))
      else E5(Z x = u[b] = EL(u[b]); p[b] = X(p[b], x))
    }
    for (int b = 0; b < nb; b++) {
      Z v = X(PL[0][b], kv);
      for (int j = 1; j < kap; j++) v = X(v, AF(PL[j][b], B64(MT[1 << j])));
      V[g][b] = v;
    }
  }
#define CP(q, a, w) ((uint32_t *)(com + 8 * ((q) / 4) + (w)) + 4 * (a) + (q) % 4)
  Z *up = pf->up;
  for (int p = 0; p < ng - kg; p++)
    for (int b = 0; b < nb; b += 5) {
      Z a[5][4];
      for (int i = 0; i < 20; i++) a[i / 4][i % 4] = _mm512_setzero_si512();
      for (int g = 0; g < kg; g += 2) {
        _Pragma("GCC unroll 5") for (int i = 0; i < 5; i++) {
          Z x = U[g][b + i], y = U[g + 1][b + i];
          _Pragma("GCC unroll 4") for (int s = 0; s < 4; s++) a[i][s] = X3(a[i][s], AF(x, GC[p][g][s]), AF(y, GC[p][g + 1][s]));
        }
      }
      for (int i = 0; i < 5 && b + i < nb; i++)
        up[p * nb + b + i] = X3(X3(U[kg + p][b + i], a[i][0], _mm512_alignr_epi64(a[i][1], a[i][1], 2)),
                                _mm512_alignr_epi64(a[i][2], a[i][2], 4), _mm512_alignr_epi64(a[i][3], a[i][3], 6));
    }
  mup(pf, 0);
  cols(pf);
  hash(st, statement, 4, 14);
  hash(st, DG, 8 * ((ng - kg + 3) / 4), 2);
  for (int z = 0; z < nz; z++) {
    Z *s[16];
    for (int j = 0; j < 16; j++) s[j] = cat(16 * z + j);
    for (int b = 0; b < nb - hs; b++) {
      Z a[16];
      for (int j = 0; j < 16; j++) a[j] = s[j][b];
      tr16(a);
      memcpy(T[z][b], a, 1024);
    }
  }
  int rw = nb - hs;
  xof(st, rnd, (hs * rw + 3) / 4, 3);
  for (int s = 0; s < hs; s++)
    for (int b = 0; b < rw; b++) wmat(s, b, (u8 *)rnd + 16 * (s * rw + b));
  static Z vt[3 * 64];
  for (int z = 0; z < nz; z++) {
    Z o[3][16];
    (hs == 2 ? k2 : k3)(z, rw, o);
    for (int s = 0; s < hs; s++)
      for (int j = 0; j < 16; j++) {
        int g = 16 * z + j;
        if (g < ng) vt[s * ng + g] = X(o[s][j], V[g][rw + s]);
        else if (g < ng + kg) pf->ut[s * kg + g - ng] = X(o[s][j], U[g - ng][rw + s]);
      }
  }
  memcpy(pf->hv, pf->salt, 32);
  mv(vt, hs);
  mup(pf, 1);
  if (col_lie == FALSE_HASH) *(u8 *)pf->ut ^= 1;
  hash(pf->hv, vt, hs * ng, 4);
  h1(st, pf->hv, 32, 5);
  hash(st, pf->ut, hs * kg, 6);
  int z0 = ng / 16;
  for (int b = 0; b <= R0; b++)
    for (int z = z0; z < nz; z++) conv(T[z][b], 1, FM, Wk[b] + 16 * (z - z0));
}
// Steps 3 and 4. A run that is not good sets rkbad and opens nothing.
static void opn(Proof *pf, uint32_t *st) {
  int of = ng % 16;
  if (RP - 1 > R0) memcpy(Wk[RP - 1] + of, Wk[R0] + of, 64 * kg), memcpy(B0[RP - 1], B0[R0], 64 * kg);
#define ZR (!nr && b + h >= R0 && b + h < RP - 1)
  int R = RP, nr = 0, Rs[8];
  u128 rs[8];
  Z(*Bs)[48] = B0;
  Z pr[12][3];
  while (R > 1) {
    int h = (R + 1) / 2;
    memcpy(pr[2 * nr], Bs[h] + 1, 192);
    memcpy(pr[2 * nr + 1], Bs[h - 1] + 1, 192);
    Z l0 = _mm512_setzero_si512(), m0 = l0, h0 = l0, l2 = l0, m2 = l0, h2 = l0;
    for (int b = 0; b + h < R; b++)
      if (!ZR)
        for (int g = 0; g < kg; g += 2) {
          Z a = Wk[b][of + g], c = Bs[b + h][g], a2 = Wk[b][of + g + 1], c2 = Bs[b + h][g + 1];
          l0 = X3(l0, CL(a, c, 0), CL(a2, c2, 0));
          h0 = X3(h0, CL(a, c, 0x11), CL(a2, c2, 0x11));
          Z p = X(_mm512_unpacklo_epi64(a, a2), _mm512_unpackhi_epi64(a, a2)),
            q = X(_mm512_unpacklo_epi64(c, c2), _mm512_unpackhi_epi64(c, c2));
          m0 = X3(m0, CL(p, q, 0), CL(p, q, 0x11));
          a = Wk[b + h][of + g], c = Bs[b][g], a2 = Wk[b + h][of + g + 1], c2 = Bs[b][g + 1];
          l2 = X3(l2, CL(a, c, 0), CL(a2, c2, 0));
          h2 = X3(h2, CL(a, c, 0x11), CL(a2, c2, 0x11));
          p = X(_mm512_unpacklo_epi64(a, a2), _mm512_unpackhi_epi64(a, a2)),
          q = X(_mm512_unpacklo_epi64(c, c2), _mm512_unpackhi_epi64(c, c2));
          m2 = X3(m2, CL(p, q, 0), CL(p, q, 0x11));
        }
    pf->c[nr][0] = hx(red(l0, X3(m0, l0, h0), h0));
    pf->c[nr][1] = hx(red(l2, X3(m2, l2, h2), h2));
    h1(st, pf->c[nr], 32, 7);
    u128 r;
    memcpy(&r, st, 16);
    rs[nr] = r;
    Rs[nr] = R;
    Z r0 = bk(r), r1 = bk(kf(r, (u128)1 << 64));
    for (int b = 0; b < h; b++)
      for (int g = 0; g < kg; g++) {
        if (!ZR) {
          Wk[b][of + g] = mfix(Wk[b + h][of + g], r0, r1, Wk[b][of + g]);
          if (h > 1) Bk[b][g] = mfix(Bs[b][g], r0, r1, Bs[b + h][g]);
        } else Bk[b][g] = mfix(Bs[b][g], r0, r1, _mm512_setzero_si512());
      }
    nr++;
    Bs = Bk;
    R = h;
  }
  memcpy(pf->y, Wk[0] + of, 64 * kg);
  rkbad = !rs[nr - 1] | !((u128 *)B0[0])[0];
  for (int i = 0; i < 2 * nr - 2; i++) {
    u128 p = ((u128 *)pr[i])[i];
    rkbad |= !p | !rs[i / 2];
    Z P = bk(p);
    for (int j = i + 1; j < 2 * nr - 2; j++) {
      Z a = bk(((u128 *)pr[j])[i]);
      for (int g = i / 4; g < 2; g++) {
        Z x = pr[j][g], y = pr[i][g];
        pr[j][g] =
            red(X(CL(x, P, 0), CL(y, a, 0)), X3(X(CL(x, P, 1), CL(x, P, 16)), CL(y, a, 1), CL(y, a, 16)), X(CL(x, P, 17), CL(y, a, 17)));
      }
    }
  }
  if (rkbad) return;
  u128 AL e[64];
  e[0] = 1;
  for (int i = nr - 1; i >= 0; i--) {
    int h = (Rs[i] + 1) / 2;
    for (int b = h; b < Rs[i]; b++) e[b] = kf(e[b - h], rs[i]);
  }
  e[R0] = e[RP - 1];
  {
    Z a[16], o[16];
    memcpy(a, e, 1024);
    tr16(a);
    conv(a, 1, BM, o);
    for (int b = 0; b <= R0; b++) wmat(0, b, (u8 *)o + 16 * b);
  }
  static Z vy[80];
  for (int z = 0; z * 16 < ng; z++) k1(z, R0 + 1, (Z(*)[16])(vy + 16 * z));
  if (cheat) {
    u128 er = pf->claim;
    for (int i = 0; i < nr; i++) er = km(er, rs[i]);
    u128 b0 = km(((u128 *)Bk[0])[0], rs[nr - 1]) ^ ((u128 *)Bk[1])[0], iv = 1;
    for (int i = 0; i < 127; i++) {
      b0 = km(b0, b0);
      iv = km(iv, b0);
    }
    er = km(er, iv);
    u128 d = app(BW, er);
    ((u128 *)pf->y)[0] ^= er;
    for (int j = 0; j < 16; j++) {
      u8 x = d >> 8 * j;
      ((u8 *)vy)[j] ^= gm(x, lab[guess[0]]);
      for (int c = k; c < n; c++) ((u8 *)vy)[16 * c + j] ^= gm(gm(x, Gm[0][c - k]), lab[guess[c]]);
    }
  }
  memcpy(pf->hy, pf->salt, 32);
  mv(vy, 1);
  hash(pf->hy, vy, ng, 8);
  h1(st, pf->hy, 32, 9);
  hash(st, pf->y, kg, 10);
  delta(st, &pf->nonce, 1, &pf->sk);
  for (int c = 0, z = 0; c < nx - k; c++)
    if (pf->sk >> c & 1) {
      for (int w = 0; w < 8; w++) pf->dg[z][w] = *DP(c, w);
      z++;
      for (int b = 0; b < nb; b++) memset((u8 *)(pf->up + c / 4 * nb + b) + 16 * (c % 4), 0, 16);
    }
  for (int i = 0; i < n; i++) {
    int t = ((u8 *)rnd)[i] & (N - 1), g = i / 4, a = i % 4;
    for (int l = 1; l <= kap; l++)
      for (int w = 0; w < SW; w++)
        memcpy(pf->path[i][l - 1] + 16 * w, (u8 *)(nd[l] + ((g << l) + ((t >> (kap - l)) ^ 1)) * SW + w) + 16 * a, 16);
    int q = g * N + t;
    for (int w = 0; w < 8; w++) memcpy(pf->cm[i] + 4 * w, CP(q, a, w), 4);
  }
}

#include <math.h>
static u8 GT[256][256], Q[256][MB * 16];
static void tmul(const u8 *a, const u8 *b, u8 *o) {
  u8 r[31] = {0};
  for (int i = 0; i < 16; i++)
    for (int j = 0; j < 16; j++) r[i + j] ^= GT[a[i]][b[j]];
  for (int i = 30; i >= 16; i--)
    for (int j = 0; j < 16; j++) r[i - 16 + j] ^= GT[r[i]][F[j]];
  for (int i = 0; i < 16; i++) o[i] ^= r[i];
}
static void encadd(const u8 *m, const u8 *D, u8 *o) {
  for (int c = 0; c < n; c++)
    for (int j = 0; j < 16; j++) {
      u8 x = 0;
      if (c < k) x = m[16 * c + j];
      else
        for (int i = 0; i < k; i++) x ^= GT[m[16 * i + j]][Gm[i][c - k]];
      o[16 * c + j] ^= GT[x][D[c]];
    }
}
// All leaves but number t[i] of tree i, from the sibling seeds.
static void opened_leaves(const Proof *pf, const u8 *t) {
  Z salt = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)pf->salt));
  memset(nd, 0, sizeof nd);
  for (int l = 1; l <= kap; l++) {
    if (l > 1)
      for (int q = 0; q < ng << (l - 1); q++)
        node(nd[l - 1] + q * SW, nd[l] + 2 * q * SW, salt, q >> (l - 1), (1 << (l - 1)) + (q & ((1 << (l - 1)) - 1)));
    for (int i = 0; i < n; i++)
      for (int w = 0; w < SW; w++)
        memcpy((u8 *)(nd[l] + (((i / 4) << l) + ((t[i] >> (kap - l)) ^ 1)) * SW + w) + 16 * (i % 4), pf->path[i][l - 1] + 16 * w, 16);
  }
}
// Phase 0 runs the chain up to the top challenges, and phase 1 from the fold on. The value 0 means success.
static int verify(const Proof *pf, uint32_t *st, int ph) {
  uint32_t h[8];
  Z salt = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)pf->salt));
  static Z r1[80], o[3 * 64];
  static u128 B[MB + 1][128];
  int rw = nb - hs;
  if (!GT[1][1])
    for (int i = 0; i < 65536; i++) GT[i >> 8][i & 255] = gm(i >> 8, i & 255);
  if (!ph) {
    static Proof AL c;
    c = *pf;
    mup(&c, 1);
    if (__builtin_popcountll(pf->sk) != zz) return 8;
    if (pf->pd) return 8;
    cols(pf);
    for (int i = 0, z = 0; i < nx - k; i++)
      if (pf->sk >> i & 1) {
        for (int w = 0; w < 8; w++) *DP(i, w) = pf->dg[z][w];
        z++;
        for (int b = 0; b < nb; b++) memset((u8 *)(c.up + i / 4 * nb + b) + 16 * (i % 4), 0, 16);
      }
    if (memcmp(&c, pf, sizeof c)) return 7;
    memcpy(st, pf->root, 32);
    hash(st, statement, 4, 14);
    hash(st, DG, 8 * ((ng - kg + 3) / 4), 2);
    xof(st, r1, (hs * rw + 3) / 4, 3);
    h1(st, pf->hv, 32, 5);
    hash(st, pf->ut, hs * kg, 6);
    return 0;
  }
  for (int b = 0; b <= R0; b++) memcpy(B[b], B0[b], 16 * k);
  padr(B, 2048);
  int R = RP, nr = 0, Rs[8];
  u128 rs[8], v = pf->claim, e[64];
  while (R > 1) {
    int hh = (R + 1) / 2;
    h1(st, pf->c[nr], 32, 7);
    u128 r;
    memcpy(&r, st, 16);
    v = pf->c[nr][0] ^ km(r, v) ^ km(km(r, r), pf->c[nr][1]);
    for (int b = 0; b < hh; b++)
      for (int i = 0; i < k; i++) B[b][i] = kf(r, B[b][i]) ^ (b + hh < R ? B[b + hh][i] : 0);
    rs[nr] = r;
    Rs[nr++] = R;
    R = hh;
  }
  for (int i = 0; i < k; i++) v ^= km(B[0][i], ((u128 *)pf->y)[i]);
  if (v) return 1;
  h1(st, pf->hy, 32, 9);
  hash(st, pf->y, kg, 10);
  uint32_t no = pf->nonce;
  u64 sk;
  if (delta(st, &no, 0, &sk)) return 5;
  if (sk != pf->sk) return 5;
  u8 t[256], D[256];
  for (int i = 0; i < n; i++) t[i] = ((u8 *)rnd)[i] & (N - 1), D[i] = lab[t[i]];
  opened_leaves(pf, t);
  coms(pf->salt);
  for (int i = 0; i < n; i++) {
    int q = i / 4 * N + t[i];
    for (int w = 0; w < 8; w++) memcpy(CP(q, i % 4, w), pf->cm[i] + 4 * w, 4);
  }
  memcpy(h, pf->salt, 32);
  mcom();
  hash(h, com, ng * N * 2, 1);
  if (memcmp(h, pf->root, 32)) return 2;
  memset(Q, 0, sizeof Q);
  for (int g = 0; g < ng; g++)
    for (int x = 0; x < N; x++) {
      Z rk[NR + 1];
      sched(nd[kap] + (g * N + x) * SW, rk);
      for (int b = 0; b < nb; b++) {
        u8 AL y[64];
        _mm512_store_si512(y, enc(X(twk(salt, g, N + x, 0), _mm512_set4_epi32(0, 0, 0, b)), rk));
        for (int j = 0; j < 64; j++) Q[4 * g + j / 16][16 * b + j % 16] ^= GT[y[j]][lab[x] ^ D[4 * g + j / 16]];
      }
    }
  for (int c = k; c < n; c++)
    for (int b = 0; b < nb; b++)
      for (int j = 0; j < 16; j++) Q[c][16 * b + j] ^= GT[((u8 *)(pf->up + (c - k) / 4 * nb + b))[16 * (c % 4) + j]][D[c]];
  for (int s = 0; s < hs; s++) {
    u8 *p = (u8 *)(o + s * ng);
    for (int c = 0; c < n; c++) {
      memcpy(p + 16 * c, Q[c] + 16 * (rw + s), 16);
      for (int b = 0; b < rw; b++) tmul((u8 *)r1 + 16 * (s * rw + b), Q[c] + 16 * b, p + 16 * c);
    }
    encadd((u8 *)(pf->ut + s * kg), D, p);
  }
  memcpy(h, pf->salt, 32);
  mv(o, hs);
  hash(h, o, hs * ng, 4);
  if (memcmp(h, pf->hv, 32)) return 3;
  e[0] = 1;
  for (int i = nr - 1; i >= 0; i--) {
    int hh = (Rs[i] + 1) / 2;
    for (int b = hh; b < Rs[i]; b++) e[b] = km(e[b - hh], rs[i]);
  }
  e[R0] = e[RP - 1];
  memset(o, 0, 64 * ng);
  u128 yt[128];
  for (int b = 0; b <= R0; b++) {
    u128 w = app(BW, e[b]);
    for (int c = 0; c < n; c++) tmul((u8 *)&w, Q[c] + 16 * b, (u8 *)o + 16 * c);
  }
  for (int i = 0; i < k; i++) yt[i] = app(BW, ((u128 *)pf->y)[i]);
  encadd((u8 *)yt, D, (u8 *)o);
  memcpy(h, pf->salt, 32);
  mv(o, 1);
  hash(h, o, ng, 8);
  if (memcmp(h, pf->hy, 32)) return 4;
  return 0;
}
static Proof AL pf;
// Sets the parameters and returns the bytes of the commitment's part of the proof.
int col_init(int a, int b, int c, int R) {
  static int o;
  if (!o) {
    o = 1;
    fields();
  }
  kap = a;
  k = b;
  nx = c;
  n = (c + 3) / 4 * 4;
  R0 = R - 1;
  int he = ceil((128 + (lgamma(nx + 1) - lgamma(k + 2) - lgamma(nx - k)) / log(2)) / 8);
  hs = (he + 15) / 16;
  hb = he - 16 * (hs - 1);
  mp = ~0ULL >> 16 * (n - nx);
  mh = ((1ULL << hb) - 1) * 0x0001000100010001ULL;
  setup();
  memset(B0, 0, sizeof B0);
  int ph = 0;
  while (1 << ph < R) ph++;
  RP = 1 << ph;
  zz = col_skips;
  if (nx - k > 64 || kap > 4 || zz > 24) abort(); // the last challenge takes one nibble of a digest for each position above k
  return 12 - zz * (16 * R + he - 32) + (nx - k) * (16 * R + he) + (he + 16) * k + nx * (kap * SB + 32) + 128 + 32 * ph;
}
void col_statement(const void *x) { statement = x; }
int col_seed_bytes(void) { return SB; }
// sd: the salt in the first 32 of 64 bytes, then two seeds per position
void col_commit(const void *sd, uint32_t *st) {
  memcpy(pf.salt, sd, 32);
  commit(&pf, (const Z *)sd + 1, st);
}
void *col_row(int b) { return Wk[b] + ng % 16; }
void *col_b(int b) { return B0[b]; }
int col_open(uint32_t *st) {
  opn(&pf, st);
  return rkbad;
}
// For the tests: moves a false claim into one entry of y, and guesses the leaves that stay closed.
void col_cheat(const void *e) {
  cheat = 1;
  memcpy(&pf.claim, e, 16);
  memset(guess, N - 1, 256);
}
void col_hash(uint32_t *st, const void *d, int nz, int dom) { hash(st, d, nz, dom); }
void col_xof(uint32_t *st, void *o, int nz, int dom) { xof(st, o, nz, dom); }
int col_ver(uint32_t *st, int ph, const void *cl) {
  if (ph) memcpy(&pf.claim, cl, 16);
  return verify(&pf, st, ph);
}
// For the tests: a field of the proof and its length.
unsigned char *col_fld(int i, int *l) {
  switch (i) {
  case 0: *l = 64 * (ng - kg) * nb; return pf.up;
  case 1: *l = 64 * hs * kg; return pf.ut;
  case 2: *l = 64 * kg; return pf.y;
  case 3: *l = 160; return pf.c;
  case 4: *l = SB * kap; return pf.path[rand() % nx];
  case 5: *l = 32 * nx; return pf.cm;
  case 6:
    if (rand() & 1) {
      *l = 16 + 32 * zz;
      return &pf.sk;
    }
  default: *l = 128; return pf.salt;
  }
}
// For the tests: the padding word of the proof, and a byte of the first skipped correction.
unsigned char *col_padding(void) { return (u8 *)&pf.pd; }
unsigned char *col_skipped(void) {
  int c = __builtin_ctzll(pf.sk);
  return (u8 *)(pf.up + c / 4 * nb) + 16 * (c % 4);
}
#include "recover.h"
