// Steps 7 to 9: the folds of level 0 and the levels of the opening.
#include "commit.c"
AI F fold(F a, F b, F y) { return fx(a, fm(y, fx(a, b))); }
static void fold_row(F *a, size_t n, F y) {   // on the low bit; n is even
  K k = kof(y); size_t i = 0; const V ev = _mm512_set_epi64(13, 12, 9, 8, 5, 4, 1, 0), od = _mm512_set_epi64(15, 14, 11, 10, 7, 6, 3, 2);
  for (; i + 8 <= n; i += 8) { V p = VL(a + i), q = VL(a + i + 4), x = _mm512_permutex2var_epi64(p, ev, q); VS(a + i / 2, vx(x, kmul(vx(x, _mm512_permutex2var_epi64(p, od, q)), k))); }
  for (; i < n; i += 2) a[i / 2] = fold(a[i], a[i + 1], y);
}
static void round_words(const F *a, const F *b, size_t n, F m[2]) {   // the coefficients of 1 and Y^2
  V l = ZE, h = ZE, c = ZE; size_t i = 0;
  for (; i + 4 <= n; i += 4) { V x = VL(a + i), y = VL(b + i);
    x = _mm512_mask_xor_epi64(x, 0xcc, x, _mm512_shuffle_i64x2(x, x, 0xa0)); y = _mm512_mask_xor_epi64(y, 0xcc, y, _mm512_shuffle_i64x2(y, y, 0xa0));
    l = vx(l, CL(x, y, 0)); h = vx(h, CL(x, y, 0x11)); c = vx3(c, CL(x, y, 1), CL(x, y, 0x10)); }
  F o[4]; VS(o, vred(vx(l, _mm512_bslli_epi128(c, 8)), vx(h, _mm512_bsrli_epi128(c, 8)))); m[0] = fx(o[0], o[2]); m[1] = fx(o[1], o[3]);
  for (; i < n; i += 2) m[0] = fx(m[0], fm(a[i], b[i])), m[1] = fx(m[1], fm(fx(a[i], a[i + 1]), fx(b[i], b[i + 1])));
}
// the samples follow a fold: the verifier moves its values, the prover folds its rows (n values per row before the fold)
static void follow(Commit *C, int l, int np, int j, F y, int n) {
  for (int p = 0; p < np; p++) { C->val[p] = fx(C->val[p], fm(fx(y, C->zeta[l][p][j]), C->slope[p])); for (int i = 0; i < n / 2; i++) C->row[p][i] = fold(C->row[p][2 * i], C->row[p][2 * i + 1], y); }
}
static int cmp64(const void *a, const void *b) { u64 x = *(u64 *)a, y = *(u64 *)b; return (x > y) - (x < y); }
static int distinct(u64 *x, int n) { int m = 0; for (int i = 0; i < n; i++) if (!m || x[m - 1] != x[i]) x[m++] = x[i]; return m; }
// The opened columns and their paths. col[i] = column x[i], as lanes.
static void open_columns(Tr *t, const Format *f, Commit *C, int l, const u64 *x, int nx, u64 (*col)[66]) {
  int nl = 2 * col_words(f, l), dp = lg(f->lv[l].N); u64 N = f->lv[l].N, u[128], g[128]; Dg d[128], low[128][3][8]; u64 c[136][66] = {{0}};
  memcpy(u, x, 8 * nx); qsort(u, nx, 8, cmp64); int n = distinct(u, nx), ng = 0;
  if (t->prover) {
    for (int i = 0; i < n; i++) g[i] = u[i] >> 3;
    ng = distinct(g, n); V (*lane)[66] = mem(ng * sizeof *lane); code_groups(C->code + l, g, ng, lane);
    for (int i = 0, j = 0; i < ng; i++) { V a[4], z[4] = {ZE, ZE, ZE, ZE}; hash_lanes(lane[i], nl, l, _mm512_add_epi64(_mm512_set1_epi64(g[i] << 35), LANE), t->sid, a, 0);
      for (int h = 0; h < 3; h++) { for (int s = 0; s < 8; s++) for (int w = 0; w < 4; w++) low[i][h][s].w[w] = ((u64 *)&a[w])[s]; hash_nodes(l, h + 1, g[i] << (2 - h), a, z, a); }
      for (; j < n && u[j] >> 3 == g[i]; j++) for (int w = 0; w < nl; w++) c[j][w] = ((u64 *)&lane[i][w])[u[j] & 7]; }
    free(lane);
  }
  for (int i = 0; i < n; i++) tr_bytes(t, c[i], 8 * nl);
  for (int i = 0; i < nx; i++) memcpy(col[i], c[(u64 *)bsearch(x + i, u, n, 8, cmp64) - u], sizeof *c);
  if (!t->prover) for (int i = 0; i < n; i += 8) { V lane[72], a[4], ix; for (int w = 0; w < 72; w += 8) { for (int s = 0; s < 8; s++) lane[w + s] = _mm512_maskz_loadu_epi64(w < 64 ? 255 : 3, c[i + s] + w); t8(lane + w); }
    for (int s = 0; s < 8; s++) ((u64 *)&ix)[s] = i + s < n ? u[i + s] << 32 : 0;
    hash_lanes(lane, nl, l, ix, t->sid, a, 0); for (int s = 0; s < 8 && i + s < n; s++) for (int w = 0; w < 4; w++) d[i + s].w[w] = ((u64 *)&a[w])[s]; }
  for (int h = 0; h < dp; h++) {
    u64 in[128][16]; int m = 0;
    for (int i = 0; i < n; m++) {
      u64 p = u[i] >> 1, s = u[i] ^ 1; memset(in[m], 0, 128); in[m][0] = tag(5, l, h + 1, 0, 0, p); memcpy(in[m] + 5 + 4 * (u[i] & 1), d + i, 32);
      if (i + 1 < n && u[i + 1] == s) memcpy(in[m] + 9, d + ++i, 32);
      else if (s << h < N) { u64 *o = in[m] + 5 + 4 * (s & 1);
        if (t->prover && h < 3) { u64 q = s >> (3 - h); memcpy(o, &low[(u64 *)bsearch(&q, g, ng, 8, cmp64) - g][h][s & (7 >> h)], 32); }
        else if (t->prover) for (int w = 0; w < 4; w++) o[w] = C->code[l].node[h][w][s];
        tr_bytes(t, o, 32); }
      i++; u[m] = p;
    }
    n = m;
    if (!t->prover) for (int i = 0; i < n; i += 8) { V a[16], o[4]; for (int s = 0; s < 8; s++) a[s] = VL(in[i + s < n ? i + s : i]), a[8 + s] = VL(in[i + s < n ? i + s : i] + 8);
      t8(a); t8(a + 8); G8d(a, o); for (int s = 0; s < 8 && i + s < n; s++) for (int w = 0; w < 4; w++) d[i + s].w[w] = ((u64 *)&o[w])[s]; }
  }
  if (!t->prover) tr_check(t, !memcmp(d, C->root + l, 32));
}
// the words of a column of level l
static void column_words(const Format *f, int l, const u64 *col, F *d) {
  const u8 *b = (const u8 *)col;
  if (!l) { for (int r = 0; r < 128; r++) { const u8 *p = b + r / 8 * 32 + r % 8; d[r] = fx(fx(SYMV.t[0][p[0]], SYMV.t[1][p[8]]), fx(SYMV.t[2][p[16]], SYMV.t[3][p[24]])); } memcpy(d + 128, b + 512, 16); }
  else if (f->lv[l].R == 5) memcpy(d, b, 512);
  else for (int j = 0; j < 16; j++) { d[j] = F0; for (int i = 0; i < 16; i++) d[j] = fx(d[j], SYMV.t[i][b[4 * j + i / 4 + 64 * (i % 4)]]); }
}
static void points(const Level *q, const F *w, u64 *x) { for (int i = 0; i < q->t; i++) x[i] = ((const u64 *)w)[i] % q->N; }
// the table of level l from the row g of the level below, and its root
static V *commit_level(Tr *t, const Format *f, Commit *C, int l, const F *g) {
  const Level *q = f->lv + l; V *tab = 0;
  if (t->prover) {
    if (q->R == 4) { tab = mem(256 * q->k);
#pragma omp parallel for
      for (size_t i = 0; i < q->k; i++) { const V ev = _mm512_set_epi64(14, 12, 10, 8, 6, 4, 2, 0), od = _mm512_set_epi64(15, 13, 11, 9, 7, 5, 3, 1); E a[2];
        for (int j = 0; j < 2; j++) { V x = VL(g + 16 * i + 8 * j), y = VL(g + 16 * i + 8 * j + 4); a[j] = ap((E){_mm512_permutex2var_epi64(x, ev, y), _mm512_permutex2var_epi64(x, od, y)}, COORD); }
        const V e0 = _mm512_set_epi32(30, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2, 0), e1 = _mm512_add_epi32(e0, _mm512_set1_epi32(1));
        tab[4 * i] = _mm512_permutex2var_epi32(a[0].l, e0, a[1].l); tab[4 * i + 1] = _mm512_permutex2var_epi32(a[0].l, e1, a[1].l);
        tab[4 * i + 2] = _mm512_permutex2var_epi32(a[0].h, e0, a[1].h); tab[4 * i + 3] = _mm512_permutex2var_epi32(a[0].h, e1, a[1].h); }
    } else tab = memcpy(mem(512 * q->k), g, 512 * q->k);
    C->code[l] = (Code){.kind = q->R == 4 ? PLANES : WORDS, .tree = l, .k = q->k, .N = q->N, .f = tab, .sid = t->sid}; LAP("level"); C->root[l] = code_commit(C->code + l); LAP("encode");
  }
  tr_root(t, C->root + l, l, lg(q->N)); return tab;
}
// A(I) += sum over the samples and points of level l of their challenges times their weights
static void add_weights(const Format *f, const Commit *C, int l, const F *w, const u64 *x, F *A) {
  const Level *q = f->lv + l; int n = q->t + q->np; size_t nh = (q->k + 63) / 64; F (*lo)[64] = mem(n * sizeof *lo), *hi = mem(16 * n * nh);
#pragma omp parallel for
  for (int s = 0; s < n; s++) { F *h = hi + s * nh, c;
    if (s < q->t) novel(x[s], 64, lo[s]), novel(x[s] >> 6, nh, h), c = w[s];
    else { const F *z = C->zeta[l][s - q->t] + q->R; eqlo(z, 6, lo[s]); eqn(z + 6, q->nv - 6, nh, h); c = w[s + (q->t + 1) / 2]; }
    for (int i = 0; i < 64; i++) lo[s][i] = fm(lo[s][i], c); }
#pragma omp parallel for
  for (size_t i = 0; i < nh; i++) for (int j = 0; j < 64 && 64 * i + j < q->k; j += 16) {
    V a[4][3]; U_ for (int e = 0; e < 4; e++) a[e][0] = a[e][1] = a[e][2] = ZE;
    for (int s = 0; s < n; s++) { V y = vb(hi[s * nh + i]);
      U_ for (int e = 0; e < 4; e++) { V z = VL(lo[s] + j + 4 * e); a[e][0] = vx(a[e][0], CL(z, y, 0)); a[e][1] = vx(a[e][1], CL(z, y, 0x11)); a[e][2] = vx3(a[e][2], CL(z, y, 1), CL(z, y, 0x10)); } }
    U_ for (int e = 0; e < 4; e++) { F *o = A + 64 * i + j + 4 * e; VS(o, vx(VL(o), vred(vx(a[e][0], _mm512_bslli_epi128(a[e][2], 8)), vx(a[e][1], _mm512_bsrli_epi128(a[e][2], 8))))); }
  }
  free(lo); free(hi);
}
// D at a point of B, or against eq(z, .) in nv variables
static F at_point(u64 x, const F *D, int n) { F a[512]; memcpy(a, D, 16 * n); for (; n > 1; n = (n + 1) / 2, x >>= 1) { F w = omega(x); for (int i = 0; 2 * i < n; i++) a[i] = 2 * i + 1 < n ? fx(a[2 * i], fm(w, a[2 * i + 1])) : a[2 * i]; } return a[0]; }
static F at_eq(const F *z, int nv, const F *D, int n) { F a[512]; memcpy(a, D, 16 * n); a[n] = F0; for (int b = 0; b < nv; b++, n = (n + 1) / 2) { for (int i = 0; 2 * i < n; i++) a[i] = fold(a[2 * i], a[2 * i + 1], z[b]); a[(n + 1) / 2] = F0; } return a[0]; }
// for tests: changes the first places of g, keeping the claim and the last values of the samples
static void other_row(const Commit *C, int l, const Level *p, const F *A, F *g) {
  int n = p->np + 1; F M[16][16], e[16];
  for (int i = 0; i < n; i++) { if (i < p->np) eqlo(C->zeta[l][i] + p->R, 4, e); memcpy(M[i], i < p->np ? e : A, sizeof e); }
  int piv[16], r = 0, c = 0;
  for (; c < 16; c++) { int i = r; while (i < n && fz(M[i][c])) i++;
    if (i == n) break;
    for (int j = 0; j < 16; j++) { F x = M[i][j]; M[i][j] = M[r][j]; M[r][j] = x; }
    F s = finv(M[r][c]); for (int j = 0; j < 16; j++) M[r][j] = fm(M[r][j], s);
    for (i = 0; i < n; i++) if (i != r) { s = M[i][c]; for (int j = 0; j < 16; j++) M[i][j] = fx(M[i][j], fm(s, M[r][j])); }
    piv[r++] = c; }
  g[c] = fx(g[c], F1); for (int i = 0; i < r; i++) g[piv[i]] = fx(g[piv[i]], M[i][c]);
}
static void scratch(void **slot, size_t n) { free(*slot); *slot = zmem(n + 1024); }

void opening(Tr *t, const Format *f, Commit *C, Claim *c, const Weight *W, F (*X)[128][32]) {
  const Level *q = f->lv; const int P = t->prover, last = f->nlv - 1, pb = f->ub - 7; size_t k = q->k;
  static F *g, *A; static V *tab[4]; static F a[64][128], D[64][128];
  F y[32], m[2 + 14], z[2][32][24], lam[PADS], w[160], cf[2][32];
  for (int s = 0; s < 2; s++) for (int j = 0; j < 32; j++) { cf[s][j] = W->sg[j]; for (int i = 0; i < f->ub; i++) z[s][j][i] = j ? fs(z[s][j - 1][i]) : W->pt[s][i]; }
  if (P) for (int s = 0; s < 2; s++) {
    for (int j = 0; j < 32; j++) { eqlo(z[s][j], 7, a[32 * s + j]); for (int r = 0; r < 128; r++) a[32 * s + j][r] = fm(a[32 * s + j][r], W->sg[j]); }
    for (int r = 0; r < 128; r++) { V x[8]; memcpy(x, X[s][r], 512); for (int j = 0; j < 32; j++) { D[32 * s + j][r] = fdot((F *)x, SYM, 32); for (int i = 0; i < 8; i++) x[i] = vs(x[i]); } }
  }
  // seven folds under pads
  for (int j = 0; j < 7; j++) {
    int n = 128 >> j;
    if (P) { m[0] = m[1] = F0; for (int s = 0; s < 64; s++) { F u[2]; round_words(a[s], D[s], n, u); m[0] = fx(m[0], u[0]); m[1] = fx(m[1], u[1]); }
      for (int p = 0; j && p < 14; p++) { F v; value_slope(C->row[p], n, C->zeta[0][p] + j, &v, m + 2 + p); m[2 + p] = fm(m[2 + p], fx(C->zeta[0][p][7], F1)); } }
    if (j && CHEATS_AT(FALSE_SLOPE, j)) m[2] = fx(m[2], F1);
    cl_send(t, c, m, 2); if (j) tr_words(t, m + 2, 14), memcpy(C->slope, m + 2, 16 * 14);
    y[j] = tr_coin(t, q->gf + f->X); cl_quad(c, y[j], y[j], m); follow(C, 0, 14, j, y[j], P ? n : 0);
    if (P) for (int s = 0; s < 64; s++) fold_row(a[s], n, y[j]), fold_row(D[s], n, y[j]);
    for (int s = 0; s < 2; s++) for (int i = 0; i < 32; i++) cf[s][i] = fm(cf[s][i], fx(fx(z[s][i][j], y[j]), F1));
  }
  tr_check(t, c->j <= PADS && c->n < 2 * PADS && c->ns < 2 * PADS); cl_form(c, lam);
  F sigma[129]; eqlo(y, 7, sigma);
  if (P) {   // psi and alpha', the tests (H2) and (H3), and the words of the eighth fold
    LAP("folds"); scratch((void **)&g, 16 * k); scratch((void **)&A, 16 * k); fold_rows(C->T, k, sigma, g);
    size_t un = (size_t)1 << pb; F *e = mem(32 * un); V M[2][32];
    for (int s = 0; s < 2; s++) { F col[128]; eqlo(W->pt[s] + 7, pb, e + s * un);
      for (int i = 0; i < 128; i++) { F x = uf((u128)1 << i), o = F0; for (int j = 0; j < 32; j++) o = fx(o, fm(cf[s][j], x)), x = fs(x); col[i] = o; }
      mk_ap(M[s], col);
      for (size_t i = 0; i < un; i += 8) { E x; for (int j = 0; j < 8; j++) ep(&x, j, e[s * un + i + j]); memcpy(e + s * un + i, &x, 128); } }
#pragma omp parallel for
    for (int u = f->MU - 1; u < W->nh; u++) { E h0 = eb(W->h[0][u]), h1 = eb(W->h[1][u]);
      for (size_t i = 0; i < un; i += 8) { E x = ex(ap(em(*(E *)(e + i), h0), M[0]), ap(em(*(E *)(e + un + i), h1), M[1]));
        VS(A + u * un + i, _mm512_permutex2var_epi64(x.l, _mm512_set_epi64(11, 3, 10, 2, 9, 1, 8, 0), x.h)); VS(A + u * un + i + 4, _mm512_permutex2var_epi64(x.l, _mm512_set_epi64(15, 7, 14, 6, 13, 5, 12, 4), x.h)); } }
    static Span S; F er[128]; eqlo(W->pt[0], 7, er); memset(&S, 0, sizeof S);
    for (u32 i = 0, j = 0; i < 1 << 15 && S.rank < 256; i++, j = (j + 12345) & 32767) span_add(&S, fm(W->h[0][f->MU - 1], fm(er[j & 127], eg((E *)e + (j >> 10), j >> 7 & 7))), fm(A[RING + (j >> 7)], sigma[j & 127]));
    tr_test(t, S.rank == 256); memset(&S, 0, sizeof S);
    for (int i = 0; i < 4096 && S.rank < 128; i++) span_add(&S, fm(sigma[i / 32 * 37 % 128], SYM[i % 32]), F0);
    tr_test(t, S.rank == 128); free(e);
    m[0] = fdot(A, g, k); m[1] = fx(fx(m[0], fdot(A, C->T->pi, k)), fx(fdot(lam, g + LOW, PADS), fdot(lam, C->T->pi + LOW, PADS)));
    for (int p = 0; p < 14; p++) m[2 + p] = fx(C->row[p][0], C->pis[p]);
    LAP("psi, alpha");
  }
  if (CHEATS_AT(FALSE_SLOPE, 7)) m[2] = fx(m[2], F1);
  tr_words(t, m, 16); memcpy(C->slope, m + 2, 16 * 14); y[7] = tr_coin(t, q->gf + f->X); follow(C, 0, 14, 7, y[7], 0);
  F v = fx(m[0], fm(y[7], fx(fx(c->v, m[1]), fm(y[7], m[1])))), y8 = y[7], n8 = fx(y8, F1);
  if (P) { tr_test(t, !fz(y8) && !fz(n8)); K a1 = kof(y8), a0 = kof(n8);
#pragma omp parallel for
    for (size_t i = 0; i < k; i += 4) { V x = VL(g + i); VS(g + i, vx(x, kmul(vx(x, VL(C->T->pi + i)), a1))); VS(A + i, kmul(VL(A + i), a0)); }
    for (int i = 0; i < PADS; i++) A[LOW + i] = fx(A[LOW + i], fm(y8, lam[i]));
  }
  // the levels; r = the challenges of all later folds
  F *r = y + 8, cw[3][160], seed[128], g1[512], h[512], d[129], val[14]; u64 x[4][128], col[128][66]; int nr = 0, at[4] = {0};
  for (int l = 1; l <= last; l++) {
    const Level *p = f->lv + l - 1; q = f->lv + l; int R = q->R, n = R + q->nv, ns = q->r0 + 1;
    if (CHEATS_AT(OTHER_TABLE, l - 1)) other_row(C, l - 1, p, A, g);
    memcpy(val, C->val, sizeof val); free(tab[l]); tab[l] = 0; tab[l] = commit_level(t, f, C, l, g);
    if (l < last) {
      F u[8 * 32]; tr_draw(t, q->gf + f->X, u, q->np * n);
      for (int s = 0; s < q->np; s++) memcpy(C->zeta[l][s], u + n * s, 16 * n);
      if (P) {
#pragma omp parallel for
        for (int s = 0; s < q->np; s++) { F *e = mem(16 * q->k); eqn(C->zeta[l][s] + R, q->nv, q->k, e);
          for (int j = 0; j < 1 << R; j += 4) { V a0 = ZE, a1 = ZE, a2 = ZE;
            for (size_t i = 0; i < q->k; i++) { V u = VL(g + (i << R) + j), b = vb(e[i]); a0 = vx(a0, CL(u, b, 0)); a1 = vx(a1, CL(u, b, 0x11)); a2 = vx3(a2, CL(u, b, 1), CL(u, b, 0x10)); }
            VS(C->row[s] + j, vred(vx(a0, _mm512_bslli_epi128(a2, 8)), vx(a1, _mm512_bsrli_epi128(a2, 8)))); }
          free(e); value_slope(C->row[s], 1 << R, C->zeta[l][s], u + s, u + q->np + s); }
      }
      if (CHEATS_AT(FALSE_VALUE, l)) u[0] = fx(u[0], F1);
      tr_words(t, u, 2 * q->np); memcpy(C->val, u, 16 * q->np); memcpy(C->slope, u + q->np, 16 * q->np);
    } else {
      tr_draw(t, q->gf + f->X, seed, 2 * ns);
      if (P) {   // g' on 512 points, and back to coefficients
        memset(g1, 0, sizeof g1);
        for (int j = 0; j < ns; j++) { F pw[32], u[512] = {0}; pw[0] = seed[j]; for (int i = 1; i < 1 << R; i++) pw[i] = fm(pw[i - 1], seed[ns + j]);
          for (size_t i = 0; i < q->k; i++) u[i] = fdot(g + (i << R), pw, 1 << R);
          fft(u, 9, 0);
          for (int i = 0; i < 512; i++) { F s = u[i]; for (int b = 0; j >> b; b++) if (j >> b & 1) s = fm(s, WF[i >> b]); g1[i] = fx(g1[i], s); } }
        ifft(g1, 9, 0);
      }
      if (CHEATS_AT(FALSE_PRODUCT, 0)) g1[0] = fx(g1[0], F1);
      tr_words(t, g1, q->k + q->r0);
    }
    // the points of the level below
    F *u = cw[l - 1]; int o = p->t + (p->t + 1) / 2; tr_draw(t, p->gq, u, o + p->np); points(p, u + p->t, x[l - 1]);
    if (P && l == 1) { LAP("grind"); u64 s[128]; memcpy(s, x[0], 8 * p->t); qsort(s, p->t, 8, cmp64); tr_test(t, test_low(C, f, s, distinct(s, p->t), y)); }
    if (P) LAP("points");
    open_columns(t, f, C, l - 1, x[l - 1], p->t, col);
    if (P) { LAP("columns"); add_weights(f, C, l - 1, u, x[l - 1], A); code_free(C->code + l - 1); LAP("weights"); }
    else {
      F e[32]; if (l > 1) eqlo(r + nr - p->R, p->R, e);
      for (int s = 0; s < p->np; s++) v = fx(v, fm(u[o + s], val[s]));
      for (int s = 0; s < p->t; s++) { column_words(f, l - 1, col[s], d); v = fx(v, fm(u[s], l > 1 ? fdot(e, d, 1 << p->R) : fold(fdot(sigma, d, 128), d[128], y8))); }
    }
    at[l - 1] = nr;
    for (int j = 0; j < R; j++) {
      int np = j ? q->np : 0;
      if (P) { round_words(A, g, p->k >> j, m); for (int s = 0; s < np; s++) { F v; value_slope(C->row[s], 1 << (R - j), C->zeta[l][s] + j, &v, m + 2 + s); } }
      if (np && CHEATS_AT(FALSE_SLOPE, 8 * l + j)) m[2] = fx(m[2], F1);
      tr_words(t, m, 2 + np); memcpy(C->slope, m + 2, 16 * np);
      F b = r[nr++] = tr_coin(t, (l < last ? q->gf : 2) + f->X); v = fx(m[0], fm(b, fx(fx(v, m[1]), fm(b, m[1]))));
      follow(C, l, q->np, j, b, P ? 1 << (R - j) : 0);
      if (P) fold_row(A, p->k >> j, b), fold_row(g, p->k >> j, b);
    }
  }
  // the last row and its points
  int kl = q->k, ns = q->r0 + 1; if (P) memcpy(h, g, 16 * kl);
  if (CHEATS_AT(FALSE_ROW, 0)) h[0] = fx(h[0], A[1]), h[1] = fx(h[1], A[0]);   // the inner product stays
  tr_words(t, h, kl); tr_draw(t, q->gq, w, (q->t + 1) / 2); points(q, w, x[last]); open_columns(t, f, C, last, x[last], q->t, col);
  if (P) { LAP("last"); commit_free(C); return; }
  F e[32]; eqlo(r + nr - q->R, q->R, e);
  for (int s = 0; s < q->t; s++) { F u[64]; column_words(f, last, col[s], d);
    for (int j = 0; j < ns; j++) { F b = F0; for (int i = (1 << q->R) - 1; i >= 0; i--) b = fx(fm(b, seed[ns + j]), d[i]); u[j] = fm(b, seed[j]); }
    tr_check(t, fe(at_point(x[last][s], g1, kl + q->r0), at_point(x[last][s], u, ns)) && fe(fdot(e, d, 1 << q->R), at_point(x[last][s], h, kl))); }
  // the folded weight against h: alpha', the pads, then samples and points level by level
  F s0 = F0, s1 = F0; int eb_ = nr - pb; F *E4 = zmem(16 * (W->nh + 4)), ez[64]; eqlo(r + pb, eb_, ez);
  for (int i = 0; i < W->nh; i++) if (i >> eb_ < kl) E4[i] = fm(ez[i & ((1 << eb_) - 1)], h[i >> eb_]);
  for (int s = 0; s < 2; s++) {
    V acc[32][3]; memset(acc, 0, sizeof acc);
    for (int i = 0; i < W->nh; i += 4) { V u = _mm512_maskz_loadu_epi64(W->nh - i < 4 ? (1 << 2 * (W->nh - i)) - 1 : 255, W->h[s] + i), b = VL(E4 + i);
      for (int j = 0; j < 32; j++) { acc[j][0] = vx(acc[j][0], CL(u, b, 0)); acc[j][1] = vx(acc[j][1], CL(u, b, 0x11)); acc[j][2] = vx3(acc[j][2], CL(u, b, 1), CL(u, b, 0x10)); u = vs(u); } }
    for (int j = 0; j < 32; j++) { F b = fm(cf[s][j], vh(vred(vx(acc[j][0], _mm512_bslli_epi128(acc[j][2], 8)), vx(acc[j][1], _mm512_bsrli_epi128(acc[j][2], 8)))));
      for (int i = 0; i < pb; i++) b = fm(b, fx(fx(z[s][j][7 + i], r[i]), F1));
      s0 = fx(s0, b); }
  }
  free(E4);
  F pad[RING] = {0}; memcpy(pad + LOW, lam, sizeof lam); int n = RING;
  for (int i = 0; i < nr; i++) { if (n & 1) pad[n++] = F0; fold_row(pad, n, r[i]); n /= 2; }
  for (int i = 0; i < n && i < kl; i++) s1 = fx(s1, fm(pad[i], h[i]));
  F s = fold(s0, s1, y8);
  for (int l = 0; l < last; l++) { const Level *p = f->lv + l; int n = nr - at[l], o = p->t + (p->t + 1) / 2; const F *rr = r + at[l];
    for (int i = 0; i < p->np; i++) { const F *zz = C->zeta[l][i] + p->R; F b = cw[l][o + i]; for (int j = 0; j < n; j++) b = fm(b, fx(fx(zz[j], rr[j]), F1)); s = fx(s, fm(b, at_eq(zz + n, p->nv - n, h, kl))); }
    for (int i = 0; i < p->t; i++) { F b = cw[l][i]; for (int j = 0; j < n; j++) b = fm(b, fold(F1, omega(x[l][i] >> j), rr[j])); s = fx(s, fm(b, at_point(x[l][i] >> n, h, kl))); } }
  tr_check(t, fe(s, v));
}
