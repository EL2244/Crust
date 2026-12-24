// Steps 1 to 6, for the verifier and (with v set) for the prover.
static void eq_round(Tr *t, Claim *c, int X, F *r, F *m) { cl_send(t, c, m, 2); F y = tr_coin(t, 1 + X); cl_take(c, fx(*r, y), m[0]); cl_take(c, fx(*r, fs(y)), m[1]); *r = y; }
static F sum_round(Tr *t, Claim *c, int X, F *m) { cl_send(t, c, m, 2); F y = tr_coin(t, 1 + X); cl_quad(c, y, y, m); return y; }
// IP(E): the prover gives A and B, with room for E + 1; returns the product of the challenges, and the weights of both sides
static F inner(Tr *t, Claim *c, int X, int g, int E, F *A, F *B, F *al, F *be) {
  int idle = c->j++, n = lg(E + 1), e[20]; F y[20], m[2], p = F1, a;
  if (t->prover) A[E] = c->pi[LOW + idle], B[E] = F0;
  e[0] = E + 1;
  for (int k = 0; k < n; k++) { int h = e[k + 1] = (e[k] + 1) / 2, s = e[k] - h;
    if (t->prover) m[0] = dot(A, B + h, s), m[1] = dot(A + h, B, s);
    cl_send(t, c, m, 2); y[k] = tr_coin(t, 1 + X); cl_quad(c, y[k], F0, m); p = fm(p, y[k]);
    if (t->prover) { axpy(A, A + h, y[k], s); scale(B, B, y[k], h); for (int i = 0; i < s; i++) B[i] = fx(B[i], B[h + i]); } }
  if (t->prover) tr_test(t, !fz(p)), a = A[0];
  tr_words(t, &a, 1); al[0] = tr_coin(t, g + X); be[0] = a; cl_add(c, fm(al[0], a));
  for (int k = n - 1; k >= 0; k--) { int h = e[k + 1], s = e[k] - h; scale(al + h, al, y[k], s); memcpy(be + h, be, 16 * s); scale(be, be, y[k], h); }
  cl_on(c, idle, al[E]); return p;
}

// Views and lane constraints as weights on (half of a map, lane): the distinct pairs, sorted, Out after In
typedef struct { u32 hm, lane; F kap; } Key;
static Key *KEY; static u32 NKEY, NIN, NENT, (*ENT)[2], NPUB, *PUB, NKAP, *KAP; static u64 *NZ;
static int cmp_ent(const void *a, const void *b) { const u64 *x = a, *y = b; return *x < *y ? -1 : *x > *y; }
static void front_load(const Image *I) {
  const Prog *P = &I->P; u64 (*e)[2] = malloc(16 * (4 * (size_t)I->ord.n + 6 * P->nfx + 2 * I->nword)); u32 n = 0; PUB = malloc(4 * I->ord.n);
#define ADD(hm, l, w) if ((l) != NOL) e[n][0] = (u64)((l) & 1) << 63 | (u64)(hm) << 32 | (l) / 2, e[n++][1] = (w)
  for (u32 i = 0; i < I->ord.n; i++) { u32 w = I->ord.a[i]; const Wire *x = P->w + w; if (x->kind == 2) PUB[NPUB++] = w; else if (x->kind != 1) for (int j = 0; j < 4; j++) ADD(2 * x->map + j / 2, x->ln[j], w); }
  for (u32 i = 0; i < P->nfx; i++) for (int j = 0; j < 6; j++) ADD(j == 2 || j == 3 || j == 5, P->fx[i].ln[j], P->nw + i);
  for (u32 i = 0; i < 2 * I->nword; i++) ADD(2 * P->nm - 2, I->word[i], P->nw + P->nfx + i % I->nword);
  qsort(e, n, 16, cmp_ent); KEY = mem(sizeof(Key) * (n + 1)); ENT = malloc(8 * n); NENT = n;
  for (u32 i = 0; i < n; i++) { if (!i || e[i][0] != e[i - 1][0]) { u32 hm = e[i][0] >> 32 & 0x7fffffff, l = e[i][0], out = e[i][0] >> 63; u64 k = out ? 0 : I->kap[l];
      KEY[NKEY++] = (Key){hm, l, view(P, hm / 2, hm & 1 ? 0 : k, hm & 1 ? k : 0)}; if (!out) NIN = NKEY; }
    ENT[i][0] = NKEY - 1; ENT[i][1] = e[i][1]; }
  NZ = calloc(2 * P->nm, 8); for (u32 h = 0; h < 2 * P->nm; h++) for (int z = 0; z < 64; z++) NZ[h] |= (u64)!fz(P->half[64 * h + z]) << z;
  if (I->nword) NZ[2 * P->nm - 2] = ~0ull;
  KAP = malloc(4 * I->nlane); for (u32 i = 0; i < 1600 * I->neu; i++) if (I->kap[i]) KAP[NKAP++] = i;
  free(e);
}
AI void add_map(F *o, const Prog *P, u32 hm, F x) { const F *m = P->half + 64 * hm; V y = B4(x); for (int z = 0; z < 64; z += 4) if (NZ[hm] >> z & 15) VS(o + z, vx(VL(o + z), vm(VL(m + z), y))); }
static F eq_below(const F *r, int n, int cnt) { F e[256], s = F0; eqlo(r, n, e); for (int i = 0; i < cnt; i++) s = fx(s, e[i]); return s; }
static F present(const Format *f, const F *r) { return f->LN > 7 ? eq_below(r + 7, f->LN - 7, f->blk) : F1; }
static F expand(const Image *I, int l, F *o) { const Prog *P = &I->P; F c = F0;
  for (u32 j = 0; j < I->pull[l].n; j++) { const Wire *w = P->w + I->pull[l].a[j]; F x = o[I->pull[l].a[j]]; if (!fz(P->k[w->c])) c = fx(c, fm(x, P->k[w->c]));
    for (u32 i = 0; i < w->xn; i++) o[P->X[w->x0 + i]] = fx(o[P->X[w->x0 + i]], x);
    for (u32 i = 0; i < w->ln_; i++) { const u32 *q = P->L[w->l0 + i]; o[q[0]] = fx(o[q[0]], fm(x, P->k[q[1]])); } }
  return c; }
static const int CL3[3] = {1, 3, 4}, CE5[5] = {0, 1, 1, 2, 0}, CR5[5] = {2, 2, 4, 0, 0};
// the weights on the input of chi, pulled back through the linear layer
static void pull_back(F *U, F s, const F *al, const F *be) {
  static F W[1600], P[5][68]; memset(W, 0, sizeof W); memset(P, 0, sizeof P);
  for (int l = 0; l < 25; l++) { int b = l / 5 * 5, x = l % 5; const F *u = U + 64 * l; F *w0 = W + 64 * l, *w2 = W + 64 * (b + (x + 2) % 5), *wr = W + 64 * (b + CR5[x]);
    for (int z = 0; z < 64; z += 4) { V a = VL(u + z), t = vm(a, B4(s)); VS(w0 + z, vx(VL(w0 + z), t)); VS(w2 + z, vx(VL(w2 + z), t)); VS(wr + z, vx(VL(wr + z), vm(a, VL(be + l / 5 * 192 + 64 * CE5[x] + z)))); } }
  for (int e = 0; e < 960; e++) { F *w = W + e / 192 * 320 + CL3[e / 64 % 3] * 64 + e % 64; *w = fx(*w, al[e]); }
  for (int l = 0; l < 25; l++) for (int z = 0; z < 64; z++) { F a = U[64 * l + z] = W[64 * PIx(l % 5, l / 5) + ((z + RHO[l]) & 63)]; P[l % 5][z] = fx(P[l % 5][z], a); }
  for (int x = 0; x < 5; x++) P[x][64] = P[x][0];
  for (int l = 0; l < 25; l++) for (int z = 0; z < 64; z += 4) VS(U + 64 * l + z, vx3(VL(U + 64 * l + z), VL(P[(l + 1) % 5] + z), VL(P[(l + 4) % 5] + z + 1)));
}
// 1 if the eq values of r, times x, span F over GF(2)
static int spans(F x, const F *r, int n) { u128 b[128] = {0}; F g[128]; int d = 0;
#define INSERT(a) { u128 u = fu(a); for (int i = 127; i >= 0 && u; i--) if (u >> i & 1) { if (!b[i]) { b[i] = u; g[d++] = a; break; } u ^= b[i]; } }
  INSERT(x) for (int j = 0; j < n && d < 128; j++) for (int i = 0, d0 = d; i < d0 && d < 128; i++) { F a = fm(g[i], r[j]); INSERT(a) }
  return d == 128; }

static void front(Tr *t, const Image *I, const List *L, Prover *v, Claim *c, Weight *wt, F (*Xt)[128][32]) {
  const Prog *P = &I->P; const Format *f = L->f; int X = f->X, LN = f->LN, mb = I->LC + 6; u32 Z = I->Z, nsite = 64 * I->neu;
  static F *o, *s, *al, *be, *A, *B, *em, *ep, *acc, U[1600] __attribute__((aligned(64))); F r[32], m[2], w[64];
  if (!o) o = mem(16l * (P->nw + P->nfx + I->nword)), s = mem(16l << 16), al = mem(16 << 17), be = al + (1 << 15), A = be + (1 << 15), B = A + (1 << 15), em = mem(16 << 14), ep = mem(16 << 17), acc = mem(16l * (NKEY + 50 * P->nm));
  // 1. constraints
#ifdef WITH_LANE
  tr_check(t, lane_draw(t, LN, I->NRB, X, w, &c->v, o + P->nw + P->nfx, P->mp[P->nm - 1], v ? v->G : 0));
  for (u32 i = 0; i < NIN; i++) if (KEY[i].hm == 2 * P->nm - 2) KEY[i].kap = view(P, P->nm - 1, I->kap[KEY[i].lane], 0);
#else
  tr_draw(t, 5 + X, w, LN + I->NRB);
#endif
  for (int i = 0; i < LN; i++) r[LN - 1 - i] = w[i];
  u32 nc = P->naz + P->nfx; s[0] = F1; for (int i = 0; 1u << i < nc; i++) scale(s + (1 << i), s, w[LN + i], 1 << i);
  memset(o, 0, 16l * P->nw); for (u32 i = 0; i < P->naz; i++) o[P->az[i]] = fx(o[P->az[i]], s[i]);
  memcpy(o + P->nw, s + P->naz, 16l * P->nfx);
  // 2. stages
  for (int l = I->DM; l; l--) { F k = expand(I, l, o); int n = I->cov[l].n; cl_add(c, fm(k, present(f, r)));
    if (v) { for (int g = 0; g < v->ng; g++) v->G[g] = ex(v->G[g], eb(k)); stage_rounds(t, c, v, I, f, l, r, o, A, B); }
    else for (int i = 0; i < LN; i++) eq_round(t, c, X, r + (i + 3 < LN ? i + 3 : LN - 1 - i), m);
    F p = inner(t, c, X, 1, n, A, B, al, be); tr_check(t, !fz(p)); p = finv(p); cl_scale(c, p); scale(al, al, p, n); scale(be, be, p, n);
    if (v && l > 1) stage_update(v, I, l, al, be);
    for (int e = 0; e < n; e++) { F *u = o + I->cov[l].a[e]; *u = fx(*u, al[e]); for (u32 j = I->t0[l].a[e]; j < I->t0[l].a[e + 1]; j++) { u = o + I->tv[l].a[j]; *u = fx(*u, fm(be[e], o[I->tw[l].a[j]])); } } }
  if (v) free(v->FW), free(v->B), free(v->A1), free(v->B1), v->FW = v->B = v->A1 = v->B1 = 0, PHASE(2);
  // 3. split
  F k = expand(I, 0, o), r1[16], pm[12], v1; memcpy(r1, r, sizeof r1);
  for (u32 i = 0; i < P->nfx; i++) if (P->fx[i].c[0] | P->fx[i].c[1]) k = fx(k, fm(o[P->nw + i], _mm_set_epi64x(P->fx[i].c[1], P->fx[i].c[0])));
  cl_add(c, fm(k, present(f, r))); eqv(r, LN, s);
  for (u32 i = L->nc; i < (u32)f->n; i++) s[L->nc - 1] = fx(s[L->nc - 1], s[i]);
  for (int j = 0; j < 12; j++) { F l = F0, h = F0; if (j < 9) for (u32 i = 0; i < L->nc; i++) { F x = _mm_cvtsi64_si128(pubword(L, i, j)); l = fx(l, _mm_clmulepi64_si128(s[i], x, 0)); h = fx(h, _mm_clmulepi64_si128(s[i], x, 1)); }
    pm[j] = fred(fx(l, _mm_slli_si128(h, 8)), _mm_srli_si128(h, 8)); }
  for (u32 i = 0; i < NPUB; i++) cl_add(c, fm(o[PUB[i]], pm[P->w[PUB[i]].c]));
  F *kw = acc, *a = acc + NKEY, kin = F0; memset(kw, 0, 16l * NKEY); for (u32 i = 0; i < NENT; i++) kw[ENT[i][0]] = fx(kw[ENT[i][0]], o[ENT[i][1]]);
  for (u32 i = 0; i < NIN; i++) if (!fz(KEY[i].kap)) kin = fx(kin, fm(kw[i], KEY[i].kap));
  kin = fm(kin, present(f, r));
  if (v) { u8 *on = calloc(25 * nsite + 50, 1);
    for (int j = 0; j < 2; j++) v->Wt[j] = mem(1024l * Z), v->Ut[j] = mem(1024l * Z);
    fold_slots(v->WT, Z, f, r, v->Wt[0]); v1 = kin;
#pragma omp parallel
    { D3 d = D0; for (u32 p = 0; p < Z; p++) if (MINE(p / 16)) memset(v->Ut[0][p], 0, 1024);
      for (u32 i = 0; i < NIN; i++) { u32 p = I->pos[KEY[i].lane]; if (p != NOL && MINE(p / 16)) add_map(v->Ut[0][p], P, KEY[i].hm, kw[i]); }
      for (u32 p = 0; p < Z; p++) if (MINE(p / 16)) for (int z = 0; z < 64; z += 4) dmac(&d, VL(v->Ut[0][p] + z), VL(v->Wt[0][p] + z));
      COLLECT(v1, d) }
    v->S = mem(1024l * 25 * nsite); v->U = mem(1024l * 25 * nsite); fold_slots(v->OT, 25 * nsite, f, r, v->S);
#pragma omp parallel
    for (u32 i = NIN; i < NKEY; i++) { u32 l = KEY[i].lane; if (!MINE(l / 64)) continue; if (!on[l]) on[l] = 1, memset(v->U[l], 0, 1024); add_map(v->U[l], P, KEY[i].hm, kw[i]); }
    cl_send(t, c, &v1, 1); cl_take(c, F1, v1);
    static F zero[64];
    for (int j = 0, n = nsite; j < mb; j++, n = (n + 1) / 2) { m[0] = m[1] = F0;
#pragma omp parallel
      { D3 c0 = D0, c2 = D0;
#pragma omp for
      for (int i = 0; i < 25 * ((n + 1) / 2); i++) { int x = i / 25 * 50 + i % 25, y = x + 25, two = y < 25 * n; if (on[x] || (two && on[y])) sum2(&c0, &c2, on[x] ? v->U[x] : zero, two && on[y] ? v->U[y] : zero, v->S[x], two ? v->S[y] : zero, 64); }
      COLLECT(m[0], c0) COLLECT(m[1], c2) }
      F y_ = r[LN + j] = sum_round(t, c, X, m);
#pragma omp parallel for schedule(dynamic)
      for (int l = 0; l < 25; l++) for (int i = l; i < 25 * ((n + 1) / 2); i += 25) { int x = i / 25 * 50 + l, y = x + 25, two = y < 25 * n, u = on[x] || (two && on[y]);
        if (u) fold2(v->U[i], on[x] ? v->U[x] : zero, two && on[y] ? v->U[y] : zero, y_, 64);
        fold2(v->S[i], v->S[x], two ? v->S[y] : zero, y_, 64); on[i] = u; } }
    free(on); free(v->S); free(v->U); v->S = v->U = 0; layers_start(&v->Y, I, f, v->OT); free(v->OT); v->OT = 0; PHASE(3);
  } else { cl_send(t, c, &v1, 1); cl_take(c, F1, v1); for (int j = 0; j < mb; j++) r[LN + j] = sum_round(t, c, X, m); }
  int pad1 = c->j - 1 - 2 * mb;
  eqv(r + LN, mb, em); memset(a, 0, 16 * 50 * P->nm); memset(U, 0, sizeof U);
  for (u32 i = NIN; i < NKEY; i++) { F *x = a + 25 * KEY[i].hm + KEY[i].lane % 25; *x = fx(*x, fm(kw[i], em[KEY[i].lane / 25])); }
  for (u32 i = 0; i < 50 * P->nm; i++) if (!fz(a[i])) add_map(U + 64 * (i % 25), P, i / 25, a[i]);
  // 4. layers
  int ord[32], n = 0; for (int i = 0; i < 3; i++) ord[n++] = i;
  for (int i = 0; i < 4; i++) ord[n++] = LN + i;
  for (int i = 7; i < LN; i++) ord[n++] = i;
  for (int i = LN + 6 + f->jj; i < LN + mb; i++) ord[n++] = i;
  ord[n++] = LN + 4; ord[n++] = LN + 5; for (int i = 0; i < 4; i++) { int b = (int[]){6, 3, 4, 5}[i]; ord[n++] = b < LN ? b : b + 6; }
  for (int l = 23; l >= 0; l--) { F x = F0, q[32]; static F th[1600];
    for (int z = 0; z < 64; z++) if (RC[l] >> z & 1) x = fx(x, U[z]);
    cl_add(c, fm(x, fm(present(f, r), eq_below(r + LN + 6, I->LC, I->neu))));
    for (int i = 0; i < n; i++) q[i] = r[ord[i]];
    if (v) { layer(t, c, X, &v->Y, l, q, U, th); memset(B, 0, 16 * 960);
      for (int e = 0; e < 960; e++) A[e] = th[e / 192 * 320 + CL3[e / 64 % 3] * 64 + e % 64];
      for (int y = 0; y < 1600; y++) { F *b = B + y / 320 * 192 + CE5[y / 64 % 5] * 64 + y % 64; *b = fx(*b, fm(U[y], th[y / 320 * 320 + CR5[y / 64 % 5] * 64 + y % 64])); } }
    else for (int i = 0; i < n; i++) eq_round(t, c, X, q + i, m);
    for (int i = 0; i < n; i++) r[ord[i]] = q[i];
    pull_back(U, inner(t, c, X, 0, 960, A, B, al, be), al, be); }
  if (v) layers_end(&v->Y), memset(&v->Y, 0, sizeof v->Y), PHASE(4);
  // 5. end batching
  F mu = tr_coin(t, X), x = F0, b[32]; eqv(r + LN, mb, em);
  for (u32 i = 0; i < NKAP; i++) { u32 l = KAP[i]; F y = F0; for (u64 z = I->kap[l]; z; z &= z - 1) y = fx(y, U[64 * (l % 25) + __builtin_ctzll(z)]); x = fx(x, fm(y, em[l / 25])); }
  cl_add(c, fm(x, present(f, r))); cl_scale(c, mu); cl_on(c, pad1, F1); cl_add(c, fx(v1, kin));
  if (v) { fold_slots(v->WT, Z, f, r, v->Wt[1]); free(v->WT); v->WT = 0; scale(em, em, mu, nsite);
#pragma omp parallel
    { for (u32 p = 0; p < Z; p++) if (MINE(p / 16)) memset(v->Ut[1][p], 0, 1024);
      for (u32 l = 0; l < 25 * nsite; l++) if (I->pos[l] != NOL && MINE(I->pos[l] / 16)) axpy(v->Ut[1][I->pos[l]], U + 64 * (l % 25), em[l / 25], 64); }
    scale(em, em, finv(mu), nsite);
    F *W[2], *Q[2]; long np = 1l << f->PB; for (int j = 0; j < 2; j++) W[j] = v->w[j] = mem(512l * (Z + np)), Q[j] = v->u[j] = mem(64 * np);
    for (int j = 0; j <= 4; j++) { int h = 32 >> j; m[0] = m[1] = F0;   // z5 to z2, inside each position; a fold comes just before the next sums
#pragma omp parallel
      { D3 c0 = D0, c2 = D0;
#pragma omp for collapse(2)
      for (int e = 0; e < 2; e++) for (long p = 0; p < Z; p++) { F *u = v->Ut[e][p], *y = j ? W[e] + 32 * p : v->Wt[e][p], *z = j > 1 ? y : v->Wt[e][p];
        if (j) fold2(u, u, u + 2 * h, b[6 - j], 2 * h), fold2(y, z, z + 2 * h, b[6 - j], 2 * h);
        if (j < 4) sum2(&c0, &c2, u, u + h, y, y + h, h); }
      COLLECT(m[0], c0) COLLECT(m[1], c2) }
      if (j < 4) b[5 - j] = sum_round(t, c, X, m); }
    for (int e = 0; e < 2; e++) { F *y = W[e] + 32l * Z; for (long p = 0; p < np; p++) for (int z = 0; z < 4; z++) y[z * np + p] = p < Z ? W[e][32 * p + z] : F0, Q[e][z * np + p] = p < Z ? v->Ut[e][p][z] : F0; W[e] = y; }
    for (int j = f->PB + 1; j >= 0; j--) { long h = 1l << j; D3 c0 = D0, c2 = D0; for (int e = 0; e < 2; e++) sum2(&c0, &c2, Q[e], Q[e] + h, W[e], W[e] + h, h);
      m[0] = vh(dred(c0)), m[1] = vh(dred(c2)); F y_ = b[j >= f->PB ? j - f->PB : 6 + j] = sum_round(t, c, X, m);
      for (int e = 0; e < 2; e++) fold2(Q[e], Q[e], Q[e] + h, y_, h), fold2(W[e], W[e], W[e] + h, y_, h); }
  } else for (int j = 0; j < f->PB + 6; j++) b[j < 6 ? 5 - j : f->PB + 11 - j] = sum_round(t, c, X, m);
  F ez[64], du[25], co[2] = {F0, F0}, ec[32], er[128]; eqlo(b, 6, ez); eqv(b + 6, f->PB, ep);
  for (u32 i = 0; i < NIN;) { u32 hm = KEY[i].hm; F y = F0; for (; i < NIN && KEY[i].hm == hm; i++) { u32 p = I->pos[KEY[i].lane]; if (p != NOL) y = fx(y, fm(kw[i], ep[p])); } co[0] = fx(co[0], fm(y, dot(ez, P->half + 64 * hm, 64))); }
  for (int l = 0; l < 25; l++) du[l] = dot(ez, U + 64 * l, 64);
  { F g[28] = {0}, d[28] = {0}; memcpy(d, du, 400); for (u32 i = 0; i < nsite; i++) { for (int l = 0; l < 25; l++) { u32 p = I->pos[25 * i + l]; g[l] = p == NOL ? F0 : ep[p]; } s[i] = dot(g, d, 28); } co[1] = fm(mu, dot(s, em, nsite)); }
  int hb = f->hb, pl = f->ub - 7; wt->nh = f->MU + f->blk * f->NU; F eu[256], ea[64]; eqlo(b + 11 + hb, f->PB - 5 - hb, eu);
  for (int e = 0; e < 2; e++) { const F *q = e ? r : r1; F *p = wt->pt[e]; int j = 0;
    for (int i = 0; i < 3; i++) p[j++] = b[3 + i];
    for (int i = 8; i < 12; i++) p[j++] = b[i];
    for (int i = 0; i < 3; i++) p[j++] = q[i];
    for (int i = 12; i < 11 + hb; i++) p[j++] = b[i];
    for (int i = 3; j < f->ub; i++) p[j++] = q[i];
    eqlo(q + 7, LN > 7 ? LN - 7 : 0, ea); memset(wt->h[e], 0, 16 * f->MU);
    for (int i = 0; i < f->blk; i++) scale(wt->h[e] + f->MU + i * f->NU, eu, fm(co[e], ea[i]), f->NU); }
  F bc[5] = {b[0], b[1], b[2], b[6], b[7]}, a1, xi[32]; eqlo(bc, 5, ec); static F ring[128][32];
  if (v) { eqlo(wt->pt[0], 7, er); eqv(b + 12, f->PB - 6, s);
#pragma omp parallel for collapse(2)
    for (int e = 0; e < 2; e++) for (int p = 0; p < 64; p++) { F y[64] = {0}; for (u32 h = 0; 64 * h + p < Z; h++) axpy(y, v->Wt[e][64 * h + p], s[h], 64);
      for (int z = 0; z < 64; z++) Xt[e][z / 8 + p / 4 * 8][z % 8 + p % 4 * 8] = fm(co[e], y[z]); }
    eqv(wt->pt[0] + 7, pl, s); memset(ring, 0, sizeof ring);
    for (int i = 0; i < 1 << pl; i++) for (int p = 0; p < 64; p++) for (u64 z = v->tab.f[RING + i][p]; z; z &= z - 1) { int j = __builtin_ctzll(z); F *y = &ring[j / 8 + p / 4 * 8][j % 8 + p % 4 * 8]; *y = fx(*y, s[i]); }
    a1 = F0; for (int i = 0; i < 128; i++) a1 = fx(a1, fm(er[i], dot(ring[i], ec, 32))); }
  cl_send(t, c, &a1, 1); F mu1 = tr_coin(t, X); cl_take(c, mu1, a1); wt->h[0][f->MU - 1] = mu1;
  // 6. ring switch
  if (v) { axpy(Xt[0][0], ring[0], mu1, 4096); memset(xi, 0, sizeof xi); for (int e = 0; e < 2; e++) for (int i = 0; i < 128; i++) axpy(xi, Xt[e][i], er[i], 32);
    tr_test(t, spans(pl > 8 ? fm(mu1, fx(F1, wt->pt[0][15])) : mu1, wt->pt[0], 15)); }
  tr_words(t, xi, 32); tr_draw(t, X, wt->sg, 33); cl_add(c, dot(ec, xi, 32)); cl_scale(c, wt->sg[32]);
  for (int j = 0; j < 32; j++) { cl_add(c, fm(wt->sg[j], dot(SYM, xi, 32))); for (int i = 0; i < 32; i += 4) VS(xi + i, vs(VL(xi + i))); }
  tr_check(t, c->j + 14 <= PADS);
  if (v) { for (int j = 0; j < 2; j++) free(v->Wt[j]), free(v->Ut[j]), free(v->w[j]), free(v->u[j]), v->Wt[j] = v->Ut[j] = 0, v->w[j] = v->u[j] = 0; PHASE(5); }
}
