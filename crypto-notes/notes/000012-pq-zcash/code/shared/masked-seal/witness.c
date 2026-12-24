// The prover's data: the table, the bits of W and of Out by slots, and the wires that are factors; and its side of step 2.
typedef struct {
  const u64 *W;                 // committed lanes, Z for each slot of the list
  int ng, gpb; u32 nfac, *fac;  // groups of eight slots; factor wires, and their numbers
  Table tab; V *WT, *OT; E *FW, *G, *A, *B, *A1, *B1; Dg dg;
  F (*S)[64], (*U)[64], (*Wt[2])[64], (*Ut[2])[64], *w[2], *u[2];
  Layers Y;
} Prover;
typedef struct { int kind, z, s; u64 l, h; V *M; } Map;   // 0 identity, 1 one bit, 2 shift and mask, 3 general
static Map *MAP; static u8 *NEEDW; static u32 *FAC, NFAC, *CODE, NCODE, NREG;   // CODE: the needed wires, on registers that are reused
static void prover_load(const Image *I) {
  const Prog *P = &I->P; MAP = calloc(P->nm, sizeof *MAP); NEEDW = calloc(P->nw, 1); FAC = malloc(4 * P->nw);
  for (u32 m = 1; m < P->nm; m++) { Map *a = MAP + m; int n = 0, sel = 1; u128 k = 0;
    for (int i = 0; i < 128; i++) { u128 c = fu(P->mp[m][i]); if (!c) continue;
      int at = (u64)c ? __builtin_ctzll(c) : 64 + __builtin_ctzll(c >> 64); if (!n++) a->z = i, a->s = i - at;
      sel &= !(c & (c - 1)) && i - at == a->s && a->s >= 0 && a->s < 64 && i < 64; k |= c; }
    if (n == 1) a->kind = 1, a->l = k, a->h = k >> 64; else if (sel) a->kind = 2, a->l = k; else a->kind = 3, a->M = aligned_alloc(64, 2048), mk_ap(a->M, P->mp[m]); }
  memset(FAC, 255, 4 * P->nw);
  for (int l = 1; l <= I->DM; l++) { for (u32 j = 0; j < I->cov[l].n; j++) NEEDW[I->cov[l].a[j]] = 2; for (u32 j = 0; j < I->tv[l].n; j++) NEEDW[I->tv[l].a[j]] = 2; }
  for (u32 i = P->nw; i--;) if (NEEDW[i] && P->w[i].kind == 1) { const Wire *w = P->w + i;
    for (u32 j = 0; j < w->xn; j++) NEEDW[P->X[w->x0 + j]] |= 1;
    for (u32 j = 0; j < w->ln_; j++) NEEDW[P->L[w->l0 + j][0]] |= 1;
    for (u32 j = 0; j < w->tn; j++) NEEDW[P->T[w->t0 + j][0]] |= 1, NEEDW[P->T[w->t0 + j][1]] |= 1; }
  for (int l = I->DM; l; l--) for (u32 e = 0; e < I->cov[l].n; e++) { u32 u = I->cov[l].a[e]; if (FAC[u] == NOL) FAC[u] = NFAC++;   // in the order of use
    for (u32 j = I->t0[l].a[e]; j < I->t0[l].a[e + 1]; j++) if (FAC[u = I->tv[l].a[j]] == NOL) FAC[u] = NFAC++; }
  u32 *last = calloc(P->nw, 4), *reg = malloc(4 * P->nw), *spare = malloc(4 * P->nw), ns = 0, *c = CODE = malloc(4 * (8 * (size_t)P->nw + P->nx + 2 * P->nl + 2 * P->nt));
#define OPERANDS(DO) for (u32 j = 0; j < w->xn; j++) DO(P->X[w->x0 + j], ) for (u32 j = 0; j < w->ln_; j++) DO(P->L[w->l0 + j][0], *c++ = P->L[w->l0 + j][1]) for (u32 j = 0; j < 2 * w->tn; j++) DO(((const u32 *)(P->T + w->t0))[j], )
#define USE(x, more) last[x] = i;
#define EMIT(x, more) { *c++ = reg[x]; more; }
#define FREE(x, more) { if (last[x] == i) last[x] = 0, spare[ns++] = reg[x]; }
  for (u32 i = 0; i < P->nw; i++) if (NEEDW[i] && P->w[i].kind == 1) { const Wire *w = P->w + i; OPERANDS(USE) }
  for (u32 i = 0; i < P->nw; i++) if (NEEDW[i]) { const Wire *w = P->w + i; u32 *h = c; c += 3; h[0] = w->kind % 3; h[2] = FAC[i]; NCODE++;
    if (w->kind == 1) { *c++ = w->c, *c++ = w->xn, *c++ = w->ln_, *c++ = w->tn; OPERANDS(EMIT) OPERANDS(FREE) }
    else if (w->kind == 2) *c++ = w->c;
    else { *c++ = w->map; for (int j = 0; j < 4; j++) *c++ = w->ln[j] == NOL ? 2 * I->nlane : w->ln[j]; }
    h[1] = reg[i] = ns ? spare[--ns] : NREG++; if (!last[i]) spare[ns++] = reg[i]; }
  free(last); free(reg); free(spare);
}
// first place of the unit (a, u), and the place of (group, position / 64)
static long place(const Format *f, int g, u32 p6) { int hb = f->hb - 1; return ((long)(f->MU + g / 16 * f->NU + (p6 >> hb)) << (f->ub - 7)) + ((p6 & ((1 << hb) - 1)) << 3) + (g % 16 << (3 + hb)); }

static void witness(Prover *v, const Image *I, const List *L) {
  const Prog *P = &I->P; const Format *f = L->f; u32 Z = I->Z, nl = I->nlane, live = 1600 * I->neu; int ng = v->ng = f->n / 8, gpb = v->gpb = f->n < 128 ? ng : 16;
  K3 *K = mem(24 * (size_t)P->nk); for (u32 i = 0; i < P->nk; i++) K[i] = k3(P->k[i]);
  long k = f->lv[0].k, used = (long)(f->MU + f->blk * f->NU) << (f->ub - 7); Dg *d = malloc(32 * f->n);
  v->tab.f = mem(512 * k); v->tab.pi = mem(16 * k); v->WT = mem(64l * Z * ng); v->OT = mem(64l * live * ng); v->FW = mem(128l * NFAC * ng);
  memset(v->tab.f + used, 0, 512 * (k - used));
#pragma omp parallel
  { V *ln = mem(128l * nl + 64), *w = mem(64l * (Z + 64)), *h = mem(64l * (4 * P->nc + 2 * P->nh)); E *val = mem(128l * NREG); ln[2 * nl] = ZE;
#pragma omp for schedule(dynamic)
    for (int g = 0; g < ng; g++) { const u64 *r[8]; V pub[12];
      for (int j = 0; j < 8; j++) { u32 i = 8 * g + j; r[j] = v->W + (size_t)Z * (i < L->nc ? i : L->nc - 1); for (int t = 0; t < 12; t++) ((u64 *)&pub[t])[j] = pubword(L, i, t); }
      for (u32 c = 0; c < (u32)f->NU << (f->hb - 1); c++) { u64 (*col)[64] = v->tab.f + place(f, g, c);
        for (u32 p = 64 * c; p < 64 * c + 64; p += 8) { V x[8]; __mmask8 m = p + 8 <= Z ? 255 : p < Z ? (1 << (Z - p)) - 1 : 0;
          U_ for (int j = 0; j < 8; j++) x[j] = _mm512_maskz_loadu_epi64(m, r[j] + p), VS(col[j] + p % 64, x[j]);
          if (!m) continue;
          t8(x); U_ for (int j = 0; j < 8; j++) w[p + j] = x[j];
          for (u32 j = 0; j < 8 && p + j < Z; j++) _mm512_stream_si512(v->WT + ((long)(g / 16) * Z + p + j) * gpb + g % 16, bit_t(x[j])); } }
      for (u32 s = 0; s < nl / 25; s++) { V a[25];
        for (int j = 0; j < 25; j++) { u32 i = 25 * s + j; ln[2 * i] = a[j] = I->pos[i] == NOL ? BC(I->kap[i]) : vx(w[I->pos[i]], BC(I->kap[i])); }
        if (25 * s >= live) continue;
        kp8(a, 24); for (int j = 0; j < 25; j++) ln[50 * s + 2 * j + 1] = a[j], _mm512_stream_si512(v->OT + ((long)(g / 16) * live + 25 * s + j) * gpb + g % 16, bit_t(a[j])); }
#ifdef WITH_LANE
      for (u32 i = 0; i < I->nword; i++) { u32 a = I->word[i], b = I->word[I->nword + i]; lane_words(f->LN)[(long)i * ng + g] = vx(ln[a == NOL ? 2 * nl : a], ln[b == NOL ? 2 * nl : b]); }
#endif
      int n = 0; V o[4];
      for (u32 i = 0; i < P->nh; i++) for (int e = 0; e < 2; e++) h[n++] = ln[50 * (P->nc + i / 12) + i % 12 * 4 + 2 * e];
      for (u32 s = 0; s < P->nc; s++) for (int j = 0; j < 4; j++) h[n++] = ln[50 * s + 2 * j + 1];
      dg_chain8(h, n, o); for (int j = 0; j < 8; j++) for (int t = 0; t < 4; t++) d[8 * g + j].w[t] = ((u64 *)&o[t])[j];
      E *fw = v->FW + (long)g * NFAC;
      const u32 *c = CODE;
      for (u32 i = 0; i < NCODE; i++) { u32 kind = c[0], to = c[1], fac = c[2]; E y; c += 3;
        if (kind == 2) y = (E){pub[*c++], ZE};
        else if (!kind) { y = (E){vx(ln[c[1]], ln[c[2]]), vx(ln[c[3]], ln[c[4]])}; const Map *m = MAP + c[0]; c += 5;
          if (m->kind == 1) { __mmask8 b = _mm512_test_epi64_mask(m->z < 64 ? y.l : y.h, BC(1ull << m->z % 64)); y = (E){_mm512_maskz_set1_epi64(b, m->l), _mm512_maskz_set1_epi64(b, m->h)}; }
          else if (m->kind == 2) y = (E){_mm512_and_si512(_mm512_srli_epi64(y.l, m->s), BC(m->l)), ZE};
          else if (m->kind == 3) y = ap(y, m->M); }
        else { u32 nx = c[1], nl = c[2], nt = c[3]; y = eb(P->k[c[0]]); c += 4;
          for (; nx; nx--) y = ex(y, val[*c++]);
          if (nl | nt) { Ac a = A0;
            for (; nl; nl--, c += 2) mack(&a, val[c[0]], K[c[1]]);
            for (; nt; nt--, c += 2) mac(&a, val[c[0]], val[c[1]]);
            y = ex(y, red(a)); } }
        val[to] = y; if (fac != NOL) _mm512_stream_si512(&fw[fac].l, y.l), _mm512_stream_si512(&fw[fac].h, y.h); } }
    free(ln); free(w); free(h); free(val); }
  _mm_sfence(); v->dg = dg_join(d, f->n); free(d); free(K);
  u32 e = 0; for (int l = 1; l <= I->DM; l++) if (I->cov[l].n > e) e = I->cov[l].n;
  v->B = mem(128l * e * ng); v->A1 = mem(128l * e * ((ng + 1) / 2)); v->B1 = mem(128l * e * ((ng + 1) / 2)); v->G = mem(128 * ng); memset(v->G, 0, 128 * ng);
}

// The eq rounds of stage l. G = the bracket of step 1 in each slot, after the expansion; o = weights. Gives the folded A and B.
static void stage_rounds(Tr *t, Claim *c, Prover *v, const Image *I, const Format *f, int l, F *r, const F *o, F *A, F *B) {
  long n = I->cov[l].n; int ng = v->ng; const u32 *cu = I->cov[l].a, *t0 = I->t0[l].a, *tv = I->tv[l].a; K3 *K = mem(24 * (size_t)I->tv[l].n + 24);
  E *g0 = mem(128 * 4 * ng), *g1 = g0 + ng, *q = g1 + ng, *G = q + ng; F w[1024], el[8]; eqlo(r, 3, el); E wl = eload(el);
  for (u32 j = 0; j < I->tv[l].n; j++) K[j] = k3(o[I->tw[l].a[j]]);
  memcpy(G, v->G, 128 * ng);
  for (int k = 3, cnt = ng; k < f->LN; k++, cnt = (cnt + 1) / 2) { int np = (cnt + 1) / 2, s = 1 << (k - 3) >> 1; eqv(r + k + 1, f->LN - k - 1, w);
#pragma omp parallel for schedule(dynamic)
    for (int p = 0; p < np; p++) { Ac a = A0; int two = 2 * p + 1 < cnt;
      if (k == 3) { for (long e = 0; e < n; e++) { E x = E0, y = E0;
          for (int h = 0; h <= two; h++) { const E *fw = v->FW + (long)(2 * p + h) * NFAC; Ac b = A0; for (u32 j = t0[e]; j < t0[e + 1]; j++) mack(&b, fw[FAC[tv[j]]], K[j]);
            E z = v->B[(2 * p + h) * n + e] = red(b); y = ex(y, z); x = ex(x, fw[FAC[cu[e]]]); }
          mac(&a, x, y); } }
      else { const E *a0 = v->A1 + 2 * p * s * n, *b0 = v->B1 + 2 * p * s * n;
        if (two) for (long e = 0; e < n; e++) mac(&a, ex(a0[e], a0[s * n + e]), ex(b0[e], b0[s * n + e])); else for (long e = 0; e < n; e++) mac(&a, a0[e], b0[e]); }
      q[p] = red(a); g0[p] = G[2 * p]; g1[p] = two ? G[2 * p + 1] : E0; }
    F y = group_round(t, c, f->X, r + k, np, g0, g1, q, w, wl, G); K3 ky = k3(y);
#pragma omp parallel for schedule(dynamic)
    for (int p = 0; p < np; p++) { int two = 2 * p + 1 < cnt;
      if (k == 3) { const E *fw = v->FW + 2l * p * NFAC, *b = v->B + 2 * p * n;
        for (long e = 0; e < n; e++) { u32 u = FAC[cu[e]]; v->A1[p * n + e] = ex(fw[u], emk(two ? ex(fw[u], fw[NFAC + u]) : fw[u], ky)); v->B1[p * n + e] = ex(b[e], emk(two ? ex(b[e], b[n + e]) : b[e], ky)); } }
      else efold(v->A1 + 2 * p * s * n, two ? v->A1 + (2 * p + 1) * s * n : 0, y, n), efold(v->B1 + 2 * p * s * n, two ? v->B1 + (2 * p + 1) * s * n : 0, y, n); } }
  E *a = v->A1, *b = v->B1;
  for (int k = 2; k >= 0; k--) { Ac s = A0; for (long e = 0; e < n; e++) mac(&s, ex(a[e], eswap(a[e], 1 << k)), ex(b[e], eswap(b[e], 1 << k)));
    lane_weights(el, r, (1 << k) - 1); lane_round(t, c, f->X, r + k, 1 << k, G, red(s), el); K3 y = k3(r[k]);
    for (long e = 0; e < n; e++) a[e] = ex(a[e], emk(ex(a[e], eswap(a[e], 1 << k)), y)), b[e] = ex(b[e], emk(ex(b[e], eswap(b[e], 1 << k)), y)); }
  for (long e = 0; e < n; e++) A[e] = eg(a + e, 0), B[e] = eg(b + e, 0);
  free(K); free(g0);
}
// after the inner product: the products leave the bracket, and the factors enter it with weights al and be
static void stage_update(Prover *v, const Image *I, int l, const F *al, const F *be) {
  long n = I->cov[l].n; F s = dot(al, be, n);
#pragma omp parallel for schedule(dynamic)
  for (int g = 0; g < v->ng; g++) { Ac a = A0; const E *fw = v->FW + (long)g * NFAC, *b = v->B + g * n;
    for (long e = 0; e < n; e++) mac(&a, ex(fw[FAC[I->cov[l].a[e]]], eb(be[e])), ex(b[e], eb(al[e])));
    v->G[g] = ex3(v->G[g], red(a), eb(s)); }
}
