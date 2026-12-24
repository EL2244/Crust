// Step 0, and the prover's sums over the table of level 0: the samples' rows, the folded row, and the tests on the low places.
#include "encode.c"
struct Commit {
  Code code[4]; Dg root[4]; const Table *T;
  F zeta[4][14][32];            // samples: row coordinates, then place coordinates
  F val[14], slope[14];         // current values and slopes
  F row[14][128], pis[14];      // prover: the rows R and pi at each sample
};
AI V vb(F a) { return _mm512_broadcast_i32x4(a); }
// sum of a[i] lo[i mod 256] hi[i / 256]; n is a multiple of 4
static F tensor_dot(const F *a, size_t n, const F *lo, const F *hi) {
  F s = F0; for (size_t i = 0; i < n; i += 256) s = fx(s, fm(hi[i / 256], fdot(a + i, lo, n - i < 256 ? n - i : 256))); return s;
}
// the first n entries of the table eq(r, .) in nv variables
static void eqn(const F *r, int nv, size_t n, F *o) {
  int b = lg(n); F c = F1; for (int i = b; i < nv; i++) c = fm(c, fx(r[i], F1));
  o[0] = c; for (int t = 0; t < b; t++) { size_t h = (size_t)1 << t; for (size_t i = 0; i < h; i++) { F x = fm(o[i], r[t]); if (h + i < n) o[h + i] = x; o[i] = fx(o[i], x); } }
}
// matrices that send byte e of a symbol, times w, to byte o of a word
static void sym_mats(__m256i M[16], F w) {
  F col[32]; for (int c = 0; c < 32; c++) col[c] = fm(w, SYM[c]);
  for (int o = 0; o < 16; o++) for (int e = 0; e < 4; e++) M[o][e] = mbyte(col + 8 * e, o);
}
// R[p][rho] = sum over I of eq(zeta_p, I) f_rho(I). The two coded coordinates lie in GF(2^8) and are folded first.
#define SB 16
#define AM(x, i) AF(x, _mm512_broadcast_i64x4(M[p][i][o]))
static void sample_rows(Commit *C, const Format *f) {
  int nv = f->lv[0].nv; size_t k = f->lv[0].k, nb = (k + 1023) / 1024;
  __m256i (*M)[SB][16] = mem(14 * sizeof *M); F (*mid)[256 / SB] = mem(14 * sizeof *mid), *hi = mem(14 * 16 * nb); u64 co[14][3];
  for (int p = 0; p < 14; p++) {
    const F *z = C->zeta[0][p] + 8; F lo[SB]; eqlo(z, lg(SB), lo); for (int i = 0; i < SB; i++) sym_mats(M[p][i], lo[i]);
    eqlo(z + lg(SB), 8 - lg(SB), mid[p]); eqn(z + 10, nv - 10, nb, hi + p * nb);
    co[p][0] = byte_mat(z[8], 0, 0); co[p][1] = byte_mat(z[9], 0, 0); co[p][2] = byte_mat(fm(z[8], z[9]), 0, 0);
  }
  V idx[2]; for (int g = 0; g < 2; g++) for (int i = 0; i < 64; i++) { int r = i / 8, o = i % 8; ((u8 *)&idx[g])[i] = 64 * (o / 4) + 32 * (o / 2 & 1) + 16 * g + 8 * (o & 1) + r; }
  memset(C->row, 0, sizeof C->row);
#pragma omp parallel
  { Ac (*acc)[16] = zmem(14 * sizeof *acc); V (*d)[SB * 8] = mem(5 * sizeof *d);
#pragma omp for schedule(dynamic, 16)
    for (size_t s = 0; s < nb * 256; s += SB) {
      size_t at = s / 256 * 1024 + s % 256; const V *q = (const V *)C->T->f[at];
      for (int i = 0; i < SB * 8; i++) { V a[4]; U_ for (int j = 0; j < 4; j++) a[j] = at + 256 * j < k ? q[2048 * j + i] : ZE;
        d[0][i] = a[0]; d[1][i] = vx(a[0], a[1]); d[2][i] = vx(a[0], a[2]); d[3][i] = vx3(d[1][i], a[2], a[3]); }
      for (int p = 0; p < 14; p++) {
        V c0 = _mm512_set1_epi64(co[p][0]), c1 = _mm512_set1_epi64(co[p][1]), c2 = _mm512_set1_epi64(co[p][2]);
        for (int i = 0; i < SB * 8; i++) d[4][i] = vx3(vx(d[0][i], AF(d[1][i], c0)), AF(d[2][i], c1), AF(d[3][i], c2));
        E w = eb(fm(mid[p][s % 256 / SB], hi[p * nb + s / 256]));
        for (int z = 0; z < 8; z++) {
          V a[16]; U_ for (int o = 0; o < 16; o++) a[o] = AM(d[4][z], 0);
          for (int i = 1; i < SB - 1; i += 2) { V x = d[4][8 * i + z], y = d[4][8 * i + 8 + z]; U_ for (int o = 0; o < 16; o++) a[o] = vx3(a[o], AM(x, i), AM(y, i + 1)); }
          U_ for (int o = 0; o < 16; o++) a[o] = vx(a[o], AM(d[4][8 * SB - 8 + z], SB - 1));
          U_ for (int o = 0; o < 8; o++) a[o] = vx(UL(a[2 * o], a[2 * o + 1]), UH(a[2 * o], a[2 * o + 1]));
          U_ for (int o = 0; o < 4; o++) a[o] = vx(_mm512_shuffle_i64x2(a[2 * o], a[2 * o + 1], 0x88), _mm512_shuffle_i64x2(a[2 * o], a[2 * o + 1], 0xdd));
          U_ for (int g = 0; g < 2; g++) mac(&acc[p][2 * z + g], (E){_mm512_permutex2var_epi8(a[0], idx[g], a[1]), _mm512_permutex2var_epi8(a[2], idx[g], a[3])}, w);
        }
      }
    }
#pragma omp for
    for (int p = 0; p < 14; p++) { F lo[256], *h = mem(16 * (k / 256 + 1)); eqlo(C->zeta[0][p] + 8, 8, lo); eqn(C->zeta[0][p] + 16, nv - 8, (k + 255) / 256, h); C->pis[p] = tensor_dot(C->T->pi, k, lo, h); free(h); }
#pragma omp critical
    for (int p = 0; p < 14; p++) for (int g = 0; g < 16; g++) { E x = red(acc[p][g]); for (int r = 0; r < 8; r++) C->row[p][8 * g + r] = fx(C->row[p][8 * g + r], eg(&x, r)); }
    free(acc); free(d); }
  free(M); free(mid); free(hi);
}
// psi(I) = sum over rho of sigma_rho f_rho(I)
static void fold_rows(const Table *T, size_t k, const F sigma[128], F *psi) {
  V (*M)[16] = mem(64 * sizeof *M);   // lane 4 g + e of a column; the matrix for its byte r stands in lane r
  for (int q = 0; q < 64; q++) for (int r = 0; r < 8; r++) { F col[8]; for (int b = 0; b < 8; b++) col[b] = fm(sigma[q / 4 * 8 + r], SYM[q % 4 * 8 + b]); for (int o = 0; o < 16; o++) ((u64 *)&M[q][o])[r] = mbyte(col, o); }
#pragma omp parallel for
  for (size_t i = 0; i < k; i += 16) {   // sixteen places at a time, so that each matrix serves twice
    V x[2][64], r[2][2];
    for (int z = 0; z < 16; z++) { V *y = x[z / 8] + z % 8 * 8; const V *p = (const V *)T->f[i + z / 8 * 8] + z % 8; U_ for (int j = 0; j < 8; j++) y[j] = p[8 * j]; t8(y); U_ for (int j = 0; j < 8; j++) y[j] = PB(y[j]); }
    for (int h = 0; h < 2; h++) {
      V a[2][8]; U_ for (int o = 0; o < 8; o++) a[0][o] = a[1][o] = ZE;
      for (int q = 0; q < 64; q += 2) { U_ for (int o = 0; o < 8; o++) { V m = M[q][8 * h + o], n = M[q + 1][8 * h + o]; U_ for (int s = 0; s < 2; s++) a[s][o] = vx3(a[s][o], AF(x[s][q], m), AF(x[s][q + 1], n)); } }
      U_ for (int s = 0; s < 2; s++) { V *b = a[s];
        U_ for (int o = 0; o < 4; o++) b[o] = vx(UL(b[2 * o], b[2 * o + 1]), UH(b[2 * o], b[2 * o + 1]));
        U_ for (int o = 0; o < 2; o++) b[o] = vx(_mm512_shuffle_i64x2(b[2 * o], b[2 * o + 1], 0x88), _mm512_shuffle_i64x2(b[2 * o], b[2 * o + 1], 0xdd));
        r[s][h] = PB(vx(_mm512_shuffle_i64x2(b[0], b[1], 0x88), _mm512_shuffle_i64x2(b[0], b[1], 0xdd))); }
    }
    U_ for (int s = 0; s < 2; s++) VS(psi + i + 8 * s, _mm512_permutex2var_epi64(r[s][0], _mm512_set_epi64(11, 3, 10, 2, 9, 1, 8, 0), r[s][1])), VS(psi + i + 8 * s + 4, _mm512_permutex2var_epi64(r[s][0], _mm512_set_epi64(15, 7, 14, 6, 13, 5, 12, 4), r[s][1]));
  }
  free(M);
}
// rank over GF(2) of vectors of 256 bits, added one at a time
typedef struct { int rank; u64 v[256][4]; u8 has[256]; } Span;
static void span_add(Span *s, F a, F b) {
  __m256i x = _mm256_set_m128i(b, a);
  for (int w = 0; w < 4; w++) for (u64 y; (y = x[w]);) { int i = 64 * w + __builtin_ctzll(y);
    if (!s->has[i]) { s->has[i] = 1; s->rank++; memcpy(s->v[i], &x, 32); return; }
    x = _mm256_xor_si256(x, _mm256_loadu_si256((void *)s->v[i])); }
}
// (H4) at the distinct points x, and if y is given the test on unopened columns
static int test_low(const Commit *C, const Format *f, const u64 *x, int t, const F *y) {
  int n = 56 + t, ok = 1; F (*A)[LOW] = mem(n * sizeof *A), (*W)[LOW] = mem(n * sizeof *W), v[LOW], b[192]; int piv[192];
  for (int p = 0; p < 14; p++) { const F *z = C->zeta[0][p]; ok &= !fe(z[7], F1); for (int j = 10; j < f->lv[0].nv; j++) ok &= !fe(z[8 + j], F1);
    F c[10]; memcpy(c, z + 8, sizeof c); for (int j = 0; j < 4; j++) { eqlo(c, 10, A[4 * p + j]); for (int i = 0; i < 8; i++) c[i] = fsn(c[i], 32); } }
  for (int i = 0; i < t; i++) novel(x[i], LOW, A[56 + i]);
  if (y) { v[0] = *y; for (int i = 1; i < LOW; i++) v[i] = fm(v[i - 1], *y); }
  // eliminate on a few places from each quarter first, and on all places if these fall short
  int r = 0;
  for (int m = (n + 15) & ~3; ok && r < n && m <= LOW; m = m < LOW ? LOW : LOW + 1) {
    for (int i = 0; i < n; i++) { for (int j = 0; j < m; j++) W[i][j] = A[i][j % 4 * 256 + j / 4]; if (y) b[i] = fdot(A[i], v, LOW); }
    for (r = 0; r < n; r++) {
      int c = 0; while (c < m && fz(W[r][c])) c++;
      if (c == m) break;
      piv[r] = c; F s = finv(W[r][c]); K ks = kof(s); for (int j = c & ~3; j < m; j += 4) VS(W[r] + j, kmul(VL(W[r] + j), ks));
      b[r] = fm(b[r], s);
      for (int i = y ? 0 : r + 1; i < n; i++) if (i != r && !fz(W[i][c])) { F u = W[i][c]; K ku = kof(u); for (int j = c & ~3; j < m; j += 4) VS(W[i] + j, vx(VL(W[i] + j), kmul(VL(W[r] + j), ku))); b[i] = fx(b[i], fm(u, b[r])); }
    }
  }
  ok &= r == n;
  if (ok && y) {
    for (int i = 0; i < n; i++) { int j = piv[i] % 4 * 256 + piv[i] / 4; v[j] = fx(v[j], b[i]); }
    long roots = 0;
#pragma omp parallel for reduction(+ : roots)
    for (u64 s = 0; s < f->lv[0].N; s += LOW) { V w[LOW / 4]; memcpy(w, v, sizeof w); fft_row(w, 10, s);
      for (int i = 0; i < LOW / 4; i++) { u32 z = _mm512_testn_epi64_mask(w[i], w[i]); roots += __builtin_popcount(z & z >> 1 & 0x55); } }
    ok = roots == t;   // it vanishes at the opened points
  }
  free(A); free(W); return ok;
}
// value and slope in the first variable of a table of n rows at the point z
static void value_slope(const F *row, int n, const F *z, F *val, F *slope) {
  F e[64], a = F0, s = F0; eqlo(z + 1, lg(n) - 1, e);
  for (int i = 0; i < n / 2; i++) a = fx(a, fm(e[i], row[2 * i])), s = fx(s, fm(e[i], fx(row[2 * i], row[2 * i + 1])));
  *val = fx(a, fm(z[0], s)); *slope = s;
}
Commit *commit0(Tr *t, const Format *f, const Table *T) {
  static Commit *C; encode_init(); if (!C) C = zmem(sizeof *C);
  commit_free(C); C->T = T;
  const Level *q = f->lv; int n = 8 + q->nv; F w[14 * 32], m[130];
  if (T) { LAP("before"); C->code[0] = (Code){.kind = WIRE, .k = q->k, .N = q->N, .f = (const V *)T->f, .pi = T->pi, .sid = t->sid}; C->root[0] = code_commit(C->code); LAP("encode 0"); }
  tr_root(t, C->root, 0, lg(q->N)); tr_draw(t, q->gf + f->X, w, 14 * n);
  for (int p = 0; p < 14; p++) { F *z = C->zeta[0][p]; for (int i = 0; i < n; i++) z[i] = w[n * p + (i < 7 ? i : i == 7 ? n - 1 : i - 1)]; z[16] = omega(p); z[17] = omega(p / 2); }
  if (T) {
    LAP("grind"); tr_test(t, test_low(C, f, 0, 0, 0)); LAP("H4"); sample_rows(C, f); LAP("samples");
    for (int p = 0; p < 14; p++) { F z = C->zeta[0][p][7]; value_slope(C->row[p], 128, C->zeta[0][p], m + p, m + 14 + p);
      m[p] = fx(fm(m[p], fx(z, F1)), fm(z, C->pis[p])); m[14 + p] = fm(m[14 + p], fx(z, F1)); }
  }
  if (CHEATS_AT(FALSE_VALUE, 0)) m[13] = fx(m[13], F1);
  if (CHEATS_AT(FALSE_SLOPE, 0)) m[27] = fx(m[27], F1);
  tr_words(t, m, 28); memcpy(C->val, m, 16 * 14); memcpy(C->slope, m + 14, 16 * 14);
  for (int i = 0; i < 130; i++) m[i] = uf(i);
  tr_absorb(t, m, 130); return C;
}
// Frees the trees. The record itself is kept for the next attempt, which may follow a jump out of this one.
void commit_free(Commit *C) { for (int l = 0; l < 4; l++) code_free(C->code + l); }
