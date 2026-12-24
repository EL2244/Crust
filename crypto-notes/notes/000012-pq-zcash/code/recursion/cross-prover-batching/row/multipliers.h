// multipliers.h: the values of all multipliers at the opened points.
// A block is eight points by eight rows: word s, byte k of a vector belongs to point 8 half + s and row 8 group + k.
// W[group][half] has 14 planes: eight for the multiplier in g, then two each for z1, z2 and z3.
#include "weights.h"
typedef struct { V p[14]; } Blk;
static V CT[12][RG][12];      // y_j alpha_j^i: word j mod 8, byte i mod 8; low, high and sum for each of the four coordinates

AI V k64_matrix(u64 a) { V x = BQ(a), m = ZE; U_ for (int k = 0; k < 8; k += 2) m = vx3(m, GMU(_mm512_shuffle_epi8(x, BB(k)), KM[k]), GMU(_mm512_shuffle_epi8(x, BB(k + 1)), KM[k + 1])); return m; }
AI V sum_bytes(V t) { t = vx(t, _mm512_srli_epi64(t, 32)); t = vx(t, _mm512_srli_epi64(t, 16)); return vx(t, _mm512_srli_epi64(t, 8)); }      // into the low byte of each word
AI u64 k64_apply(V m, u64 v) { return _mm512_cvtepi64_epi8(sum_bytes(GMU(m, BQ(v))))[0]; }
static void pin_table(const Chal* c) {
  for (int J = 0; J < 12; J++) { V s[8], m[8], M[8][8];
    for (int j = 0; j < 8; j++) { u64 AL p[8], a = c->al[8 * J + j]; V x = k64_matrix(a); p[0] = c->y[8 * J + j]; for (int i = 1; i < 8; i++) p[i] = k64_apply(x, p[i - 1]);
      for (int i = 0; i < 3; i++) a = k64_apply(x, a), x = k64_matrix(a); s[j] = PB(VL(p)); m[j] = x; }
    t8(s); t8(m); V k = _mm512_set4_epi32(0x08080808, 0x08080808, 0, 0); for (int a = 0; a < 8; a++) U_ for (int b = 0; b < 8; b++) M[a][b] = _mm512_shuffle_epi8(m[a], vx(k, BB(b)));
    for (int g = 0;; g++) { V* o = CT[J][g], n[8]; U_ for (int v = 0; v < 4; v++) o[3 * v] = s[2 * v], o[3 * v + 1] = s[2 * v + 1], o[3 * v + 2] = vx(s[2 * v], s[2 * v + 1]);
      if (g == RG - 1) break;
      U_ for (int a = 0; a < 8; a++) n[a] = vx(vx3(vx3(GMU(s[0], M[a][0]), GMU(s[1], M[a][1]), GMU(s[2], M[a][2])), GMU(s[3], M[a][3]), GMU(s[4], M[a][4])), vx3(GMU(s[5], M[a][5]), GMU(s[6], M[a][6]), GMU(s[7], M[a][7])));
      U_ for (int a = 0; a < 8; a++) s[a] = n[a]; } }
}
// Planes 0..7: the sum over j of y_j alpha_j^i x^j
static void pin_values(const u16* x, Blk (*W)[2]) {
  static B3 X[2][RR + 1];
  for (int h = 0; h < 2; h++) { B3 a = b3words(x + 8 * h); X[h][0] = b3const(1); for (int j = 1; j <= RR; j++) X[h][j] = b3mul(X[h][j - 1], a); }
  for (int g = 0; g < RG; g++) for (int h = 0; h < 2; h++) { V a[12]; U_ for (int i = 0; i < 12; i++) a[i] = ZE;
    for (int j = 0; j <= RR; j += 2) { const u64* c = (u64*)CT[j >> 3][g] + (j & 7); B3 p = X[h][j], q = X[h][j + 1];
      U_ for (int v = 0; v < 12; v += 3) { a[v] = vx3(a[v], GMU(BQ(c[8 * v]), p.l), GMU(BQ(c[8 * v + 1]), q.l)); a[v + 1] = vx3(a[v + 1], GMU(BQ(c[8 * v + 8]), p.h), GMU(BQ(c[8 * v + 9]), q.h));
        a[v + 2] = vx3(a[v + 2], GMU(BQ(c[8 * v + 16]), p.s), GMU(BQ(c[8 * v + 17]), q.s)); } }
    U_ for (int v = 0; v < 4; v++) FIN(a[3 * v], a[3 * v + 2], a[3 * v + 1], W[g][h].p[2 * v], W[g][h].p[2 * v + 1]) }
}
// The high half of an unreduced product
AI E high_half(E a, E b) { V x = vx(a.l, a.h), y = vx(b.l, b.h), l0 = CL(a.l, b.l, 0), l1 = CL(a.l, b.l, 0x11), h0 = CL(a.h, b.h, 0), h1 = CL(a.h, b.h, 0x11), m0 = vx3(CL(x, y, 0), l0, h0), m1 = vx3(CL(x, y, 0x11), l1, h1);
  return (E){vx(UL(h0, h1), UH(m0, m1)), UH(h0, h1)}; }
// For a term, y -> the value at x of the multiplier with weights y C_c is F2-linear. G_b, the image of theta^b, obeys G_(b+1) = x^2 G_b + m(x^2) (the top coefficients),
// and the top coefficients are the bits of the quotient of T^128 [C_c] by m. We run eight terms at once, one in each byte.
static V PV[TERMS][16][2][2];      // the matrices of these maps: input byte, half, output byte; word s is for point s
static void binary_values(const Dv* d, const u16* x, Blk (*W)[2]) {
  static u64 AL feed[2][2][3][256]; static V GS[128][2][2]; static u64 DM[4]; V mn[2][2][2];
  if (!DM[0]) for (int i = 0; i < 4; i++) { u8 c[8]; for (int k = 0; k < 8; k++) c[k] = DUAL[8 * (i & 1) + k] >> 8 * (i >> 1); DM[i] = mat_cols(c); }
  u128 mu = 0, r = d->m2; for (int i = 127; i >= 0; i--) { u128 t = r >> 127; mu |= t << i; r = r << 1 ^ (d->m2 & -t); }
  E emu = eb(uf(mu)); B3 G[2][2], x1[2], x2[2], one = b3const(1);
  for (int n = 0; n < 2; n++) for (int p = 0; p < 2; p++) { V f[2][4][8];
    for (int t = 0; t < 8; t++) { int T = 8 * n + t; V b[2][4];
      for (int h = 0; h < 2; h++) { E c, q;
        if (T == T_ONE || T >= T_MIN1) { E v = eb(T == T_ONE ? F1 : T == T_MIN1 ? uf(d->m1) : T == T_MIN2 ? uf(d->m2) : F0); u8 k = p ? TRM >> 8 * h : 0; c = (E){_mm512_maskz_mov_epi64(k, v.l), _mm512_maskz_mov_epi64(k, v.h)}; }
        else c = map8(&d->inv2, load8(d->C[T] + 16 * p + 8 * h));
        q = ex(c, high_half(c, emu)); V z[4] = {q.l, q.h, c.l, c.h};
        U_ for (int w = 0; w < 4; w++) b[h][w] = AF(BQ(0x8040201008040201ULL), _mm512_permutexvar_epi8(PMR, z[w])); }
      U_ for (int w = 0; w < 4; w++) f[0][w][t] = vx(AF(b[0][w], BQ(DM[0])), AF(b[1][w], BQ(DM[1]))), f[1][w][t] = vx(AF(b[0][w], BQ(DM[2])), AF(b[1][w], BQ(DM[3]))); }
    for (int w = 0; w < 4; w++) { t8(f[0][w]); t8(f[1][w]); U_ for (int i = 0; i < 8; i++) { V l = PB(f[0][w][i]), h = PB(f[1][w][i]); u64* o = feed[n][p][0] + 64 * w + 8 * i; VS(o, l); VS(o + 256, h); VS(o + 512, vx(l, h)); } } }
#define STEP(G, n, i, a, b) { const u64 *u = feed[n][0][0] + (i), *v = feed[n][1][0] + (i); V m0 = vx3(GMU(G.l, y.l), GMU(BQ(u[0]), a.l), GMU(BQ(v[0]), b.l)), \
    m2 = vx3(GMU(G.h, y.h), GMU(BQ(u[256]), a.h), GMU(BQ(v[256]), b.h)), m1 = vx3(GMU(G.s, y.s), GMU(BQ(u[512]), a.s), GMU(BQ(v[512]), b.s)); G = b3of(vx(m0, GMU(m2, VNU)), vx(m0, m1)); }
  for (int h = 0; h < 2; h++) { B3 a = x1[h] = b3words(x + 8 * h), y = x2[h] = b3mul(a, a), g0 = b3of(ZE, ZE), g1 = b3of(BQ(0x0101ULL << 8 * (T_MIN1 - 8)), ZE);
    for (int i = 255; i >= 128; i--) { STEP(g0, 0, i, a, one) STEP(g1, 1, i, a, one) } G[0][h] = g0; G[1][h] = g1;
    V k = _mm512_set4_epi32(0x08080808, 0x08080808, 0, 0); for (int i = 0; i < 2; i++) mn[i][h][0] = _mm512_shuffle_epi8(g1.l, vx(k, BB(T_MIN1 - 8 + i))), mn[i][h][1] = _mm512_shuffle_epi8(g1.h, vx(k, BB(T_MIN1 - 8 + i))); }
  for (int n = 0; n < 2; n++) {
    B3 b0 = b3of(mn[1][0][0], mn[1][0][1]), b1 = b3of(mn[1][1][0], mn[1][1][1]), a0 = b3mul(b0, x1[0]), a1 = b3mul(b1, x1[1]), g0 = G[n][0], g1 = G[n][1], y;
    for (int b = 0; b < 128; b++) { GS[b][0][0] = g0.l; GS[b][0][1] = g0.h; GS[b][1][0] = g1.l; GS[b][1][1] = g1.h; y = x2[0]; STEP(g0, n, 127 - b, a0, b0) y = x2[1]; STEP(g1, n, 127 - b, a1, b1) }
    for (int b = 0; b < 16; b++) for (int i = 0; i < 4; i++) { V s[8]; U_ for (int k = 0; k < 8; k++) s[7 - k] = PB(GS[8 * b + k][i >> 1][i & 1]); t8(s); U_ for (int t = 0; t < 8; t++) PV[8 * n + t][b][i >> 1][i & 1] = TRN(PB(s[t])); } }
#define APPLY(T, pl, o) { V (*M)[2][2] = PV[T]; U_ for (int b = 0; b < 16; b += 2) { V p = BQ(pl[b]), q = BQ(pl[b + 1]); U_ for (int i = 0; i < 4; i++) o[i] = vx3(o[i], AF(p, M[b][i >> 1][i & 1]), AF(q, M[b + 1][i >> 1][i & 1])); } }
  for (int g = 0; g < RG; g++) for (int h = 0; h < 2; h++) U_ for (int i = 8; i < 14; i++) W[g][h].p[i] = ZE;
  for (int k = 0; k < 2; k++) for (int g = 0; g < 20; g++) { F l[8]; memcpy(l, d->L + 8 * g, 128); if (g == 19) l[4 + k] = d->Z;
    E AL e = map_to_planes(k ? &d->inv2 : &d->inv1, load8(l)); u64* pl = (u64*)&e; V o[4] = {ZE, ZE, ZE, ZE}; APPLY(T_ONE, pl, o)
    for (int i = 0; i < 4; i++) W[24 + g][i >> 1].p[8 + 2 * k + (i & 1)] = g < 19 ? o[i] : _mm512_mask_mov_epi8(o[i], 0x0101010101010101ULL << (6 + k), mn[k][i >> 1][i & 1]); }
  for (int s = 0; s < 11; s++) for (int g = 0; g < SEG[s].n; g++) { Blk* w = W[SEG[s].group + g];
    E AL e = map_to_planes(&d->inv2, load8(d->R + SEG[s].at + 8 * g)); u64* pl = (u64*)&e; V o[4] = {w[0].p[12], w[0].p[13], w[1].p[12], w[1].p[13]}; APPLY(SEG[s].term, pl, o)
    w[0].p[12] = o[0]; w[0].p[13] = o[1]; w[1].p[12] = o[2]; w[1].p[13] = o[3]; }
  for (int h = 0; h < 2; h++) { V* w = W[45][h].p + 12; for (int i = 0; i < 2; i++) w[i] = _mm512_mask_mov_epi8(w[i], 0x0101010101010101ULL << (R_M3 & 7), mn[1][h][i]); w[0] = vx(w[0], BQ(1ULL << 8 * (R_MP & 7))); }
}
