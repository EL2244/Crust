// The short form of the two-level private read (Appendix A.4 of notes/sets/pruned-epoch-nonspend.md):
// entries of 192 bytes, and a request is the sum of up to three entries of one block.
// A block has R entries (rows here) of 256 bytes (columns). Eight blocks lie side by side in one tile of the shared kernels.
#include "../private-read/pack.h"
#include "../private-read/wire.h"
#define EW 192           // bytes in an entry
#define GA 256           // coefficients kept by the partial packing
#define G2 625           // the key's automorphism X -> X^625, of order 256
#define MB 18            // bits of a mask coefficient
#define MASK (N * MB / 8)
#define NS (MASK / GA)   // static blocks of the second level
#define ON (EW * BB / 8) // bytes of a first-level answer
#define LIM2 1.1e11      // limits on squared row norms (Lemma 15): key digits, dropped digits
#define LIM0 9e11

typedef struct { u8 *D; u32 *U; u32 a[8][N]; } Tile;   // entries, compiled key digits, masks
typedef struct { size_t R, R2; int nb, id, own; u32 par[8]; Tile *B, T[3]; } Table;
typedef struct { i8 s[N]; double S[N][2]; u32 nu[8], y[2 * N]; } Key;
static int GP[GA];       // powers of 625 mod 2N
static Pub *level(const u32 *par, int id, int l, size_t R, int srv) {
  if (!GP[0]) for (int l = 0, g = 1; l < GA; l++, g = g * G2 % (2 * N)) GP[l] = g;
  return pubs(par, 128 + 2 * id + l, R, srv);
}
static size_t rows2(int nb) { return (nb + N - 1) / N * N; }
long st_up(long R, int nb) { return R * ubits(R) / 8 + (nb * ubits(rows2(nb)) + 7) / 8 + 2 * 4 * N + 32; }
long st_down() { return (NS + 1) * GA * BB / 8 + MASK + 1; }
long st_shared() { return NS * MASK; }

// Row (k, i) of the key matrix is coefficients 0..255 of sum_g d_{g,k} X^{ig}. With g = 1 + 16t this is X^i times a transform over t.
// X[t] holds the polynomial that was decomposed at g. Writes lane l of U if given; returns 0 if a norm limit fails.
static int compile_short(const i32 *X, u32 *U, int l) {
  static __thread i16 *P[4]; i16 t[3][N] __attribute__((aligned(64))); float n2[GA] = {0}, n0[GA] = {0}; int ok = 1;
  if (!P[0]) for (int k = 0; k < 4; k++) P[k] = al(2 * GA * XS);
  for (size_t j = 0; j < GA; j++) {   // digits at 2^12 and 2^22, then the dropped 12 bits in two halves
    const i32 *restrict x = X + j * XS; i16 *restrict p0 = P[0] + j * XS, *restrict p1 = P[1] + j * XS, *restrict p2 = P[2] + j * XS, *restrict p3 = P[3] + j * XS;
    for (int i = 0; i < N; i++) { i32 h = (x[i] >> 12) + (x[i] >> 11 & 1), lo = x[i] << 20 >> 20;
      p0[i] = h << 22 >> 22; p1[i] = (h >> 10) + (h >> 9 & 1); p2[i] = lo << 26 >> 26; p3[i] = (lo >> 6) + (lo >> 5 & 1); } }
  for (int k = 0; k < 4; k++) { i64 s0 = sq(P[k], GA); dif(P[k], GA, t[2]); ok &= sq(P[k], GA) == s0 * GA; }   // an isometry up to scale, so a wrap shows
#define ROW(o, k, i) { const i16 *p = P[k] + (size_t)(PS[2 * ((i) % GA) + 1] >> 3) * XS; int r = (i), e = r < GA ? r : GA; \
    for (int c = 0; c < e; c++) o[c] = -p[N + c - r]; for (int c = e; c < GA; c++) o[c] = p[c - r]; }
  for (int i = 0; i < N; i++) { ROW(t[0], 2, i) ROW(t[1], 3, i) for (int c = 0; c < GA; c++) { float x = t[0][c] + 64.f * t[1][c]; n0[c] += x * x; } }
  for (int k = 0; k < 2; k++) for (int i = 0; i < N; i += 2) {
    ROW(t[0], k, i) ROW(t[1], k, i + 1)
    for (int c = 0; c < GA; c++) n2[c] += (float)t[0][c] * t[0][c] + (float)t[1][c] * t[1][c];
    if (U) for (int c = 0; c < GA; c++) U[uof(k * N + i, GA * l + c)] = (u16)t[0][c] | (u32)(u16)t[1][c] << 16; }
  for (int c = 0; c < GA; c++) ok &= n2[c] <= LIM2 && n0[c] <= LIM0;
  return ok;
}
// Packs the eight blocks of a tile. With yk (one client's keys a lane), bo gets the key term. Returns the lanes that are not small.
static u32 pack_short(const Pub *p, Tile *B, int m, vd (*yk)[N], vd *bo) {
  static __thread i32 *H, *X[8]; static __thread vi *AG; static __thread vd *a, *d; u32 bad = 0;
  if (!H) { H = al(4 * N * HS); AG = al(sizeof(vi) * GA * N); a = al(N * sizeof(vd)); d = al(2 * N * sizeof(vd));
    for (int l = 0; l < 8; l++) X[l] = al(4 * GA * XS); }
  hint(p, B->D, H);
  u32 nd[N] = {0};   // squared norm of each column, below 2^30
  for (size_t r = 0; r < p->rows; r += 4) for (int b = 0; b < 4 * m; b++) { const u8 *x = B->D + dof(r, 64 * b);
    for (int c = 0; c < 64; c++) for (int k = 0; k < 4; k++) nd[64 * b + c] += (x[4 * c + k] - 128) * (x[4 * c + k] - 128); }
  for (int c = 0; c < GA * m; c++) if (nd[c] > 6100 * p->rows) bad |= 1u << c / GA;
  for (int l0 = 0; l0 < m; l0 += VL) {
    // a_g at psi^e is (1/256) sum_c psi^{ec} h_c(psi^{eg}); H holds h_c(psi^{-v}) / N
    for (int v = 0; v < N; v++) {
      int f = 2 * N - EX[v], b = PS[f] / GA, k = 8 + b; vd *e = a + GA * b;   // these exponents are one eighth of the transform
      for (int c = 0; c < GA; c++) { vi x; for (int l = 0; l < VL; l++) x[l] = H[(size_t)v * HS + GA * (l0 + l) + c]; e[c] = rd(I2D(x) * S1(N / GA)); }
      f4(e, 64, k); for (int i = 0; i < 4; i++) f4(e + 64 * i, 16, 4 * k + i);
      for (int i = 0; i < 16; i++) f4(e + 16 * i, 4, 16 * k + i); for (int i = 0; i < 64; i++) f4(e + 4 * i, 1, 64 * k + i);
      for (int l = 0; l < GA; l++) { int w = PS[f * GP[(GA - l) % GA] & 2 * N - 1]; AG[(size_t)l * N + w] = D2I(rd(a[w])); } }
    if (yk) memset(bo + l0 / VL * N, 0, N * sizeof(vd));
    for (int w = 0; w < N; w++) a[w] = I2D(AG[(size_t)(GA - 1) * N + w]);
    for (int l = 0; l < VL; l++) memset(X[l0 + l] + (size_t)(GP[GA - 1] / 16) * XS, 0, 4 * N);
    for (int s = GA - 2; s >= 0; s--) { int g = GP[s];   // switch from s(X^{625 g}) to s(X^g)
      intt(a);
      for (int i = 0; i < N; i++) { vi h = D2I(a[i]); for (int l = 0; l < VL; l++) X[l0 + l][(size_t)(g / 16) * XS + i] = h[l];
        dg(&h, 12); d[i] = I2D(dg(&h, 10)); d[N + i] = I2D(h); }
      ntt(d); ntt(d + N);
      for (int w = 0; w < N; w++) { int z = PS[EX[w] * g & 2 * N - 1];
        a[w] = I2D(AG[(size_t)s * N + w]) + mw(d[w], p->k1[0][z][0], p->k1[0][z][1]) + mw(d[N + w], p->k1[1][z][0], p->k1[1][z][1]);
        if (yk) { vd *o = bo + l0 / VL * N + w; *o = rd(*o + mv(rd(d[w]), yk[l0 / VL * 2][z]) + mv(rd(d[N + w]), yk[l0 / VL * 2 + 1][z])); } } }
    intt(a); vd nr = {0};
    for (int i = 0; i < N; i++) { vd x = a[i] * S1((double)(1 << MB) / Q); vi y = D2I(x); x -= I2D(y); nr += x * x;
      for (int l = 0; l < VL; l++) B->a[l0 + l][i] = y[l] & (1 << MB) - 1; }
    for (int l = 0; l < VL && l0 + l < m; l++) if (nr[l] > 190 || !compile_short(X[l0 + l], B->U, l0 + l)) bad |= 1u << (l0 + l);
  }
  return bad & (1u << m) - 1;
}
static Tile tile(size_t R, int u) { Tile t = {al(R * N), u ? al(4 * N * N) : 0}; memset(t.D, 128, R * N); if (u) memset(t.U, 0, 4 * N * N); return t; }

// The second level's static blocks: row j holds the bytes of block j's mask.
static int finish(Table *t) { u32 bad = 0;
  for (int k = 0; k < 3; k++) { free(t->T[k].D); free(t->T[k].U); t->T[k] = tile(t->R2, 1); }
  for (int j = 0; j < t->nb; j++) { u8 m[MASK]; put(m, t->B[j / 8].a[j % 8], N, MB, 0); for (int i = 0; i < MASK; i++) t->T[i / N].D[dof(j, i % N)] = m[i] ^ 128; }
  for (int k = 0; k < 3; k++) bad |= pack_short(level(t->par, t->id, 1, t->R2, 1), t->T + k, k < 2 ? 8 : NS - 16, 0, 0);
  return !bad;
}
static void fill(Table *t, int b, int m, const u8 *ent, u8 *ctr) { int k = m - 8 * b < 8 ? m - 8 * b : 8; long R = t->R;
  for (u32 bad = (1u << k) - 1; bad;) {
    for (int l = 0; l < k; l++) if (bad >> l & 1) for (long r = 0; r < R; r++) { u8 x[EW]; xof(x, EW, t->par, 10 + 256 * ctr[8 * b + l], 8 * b + l, r);
      for (int c = 0; c < EW; c++) t->B[b].D[dof(r, GA * l + c)] = (u8)(x[c] + ent[((8 * b + l) * R + r) * EW + c]) ^ 128; }
    bad = pack_short(level(t->par, t->id, 0, R, 1), t->B + b, k, 0, 0);
    for (int l = 0; l < k; l++) ctr[8 * b + l] += bad >> l & 1; }
}
// A table of nb blocks of R entries, whitened under counters ctr[nb]. Only the first m blocks (a multiple of 8, or all) are built; the rest repeat them.
Table *st_new(const u32 *par, long R, int id, int nb, int m, const u8 *ent, u8 *ctr) {
  Table *t = calloc(1, sizeof *t); t->R = R; t->R2 = rows2(nb); t->nb = nb; t->id = id; t->own = (m + 7) / 8; memcpy(t->par, par, 32);
  t->B = calloc((nb + 7) / 8, sizeof(Tile)); memset(ctr, 0, nb);
  for (int b = 0; b < t->own; b++) t->B[b] = tile(R, 1), fill(t, b, m, ent, ctr);
  for (int b = t->own; b < (nb + 7) / 8; b++) t->B[b] = t->B[b % t->own];
  for (int j = m; j < nb; j++) ctr[j] = ctr[j % m];
  while (!finish(t) && m == nb) ctr[0]++, fill(t, 0, m, ent, ctr);   // repeated masks are not uniform, so a filled table skips this test
  return t;
}
void st_grow(Table *t, int nb) {   // another number of blocks
  t->B = realloc(t->B, (t->own + nb / 8 + 1) * sizeof(Tile)); for (int b = t->own; b < (nb + 7) / 8; b++) t->B[b] = t->B[b % t->own];
  t->nb = nb; t->R2 = rows2(nb); finish(t);
}
void st_pub(const Table *t, u8 *sh) { for (int k = 0; k < NS; k++) sh = put(sh, t->T[k / 8].a[k % 8], N, MB, 0); }
void st_free(Table *t) { for (int b = 0; b < t->own; b++) free(t->B[b].D), free(t->B[b].U); for (int k = 0; k < 3; k++) free(t->T[k].D), free(t->T[k].U); free(t->B); free(t); trim(); }

static void keys_short(const Pub *p, Key *o, const u32 *sd) {   // y_k = -k_k s + e + z_k s(X^625), z = 2^12, 2^22
  static __thread vd *a; if (!a) a = al(N * sizeof(vd)); i8 e[2][N]; gau(o->s, sd, 0, 0);
  for (int i = 0; i < N; i++) a[i] = S1(o->s[i]); ntt(a);
  for (int i = 0; i < N; i++) { double x = rd(a[i])[0]; o->S[i][0] = x; o->S[i][1] = x / Q; }
  gau(e[0], sd, 1, 0); gau(e[1], sd, 1, 1);
  for (int i = 0; i < N; i++) a[i] = (vd){e[0][i], e[1][i]}; ntt(a);
  for (int i = 0; i < N; i++) a[i] = rd(a[i] - mw((vd){p->k1[0][i][0], p->k1[1][i][0]}, o->S[i][0], o->S[i][1]) + mv(S1(o->S[PS[EX[i] * G2 & 2 * N - 1]][0]), (vd){1 << 12, 1 << 22}));
  intt(a); for (int k = 0; k < 2; k++) for (int i = 0; i < N; i++) o->y[k * N + i] = cn(a[i][k]);
  xof(o->nu, 32, sd, 4, 0, 0);
}
// Asks for the sum of the ns entries sel[] of block j. Each request needs its own secret seed sd.
void st_query(const u32 *par, long R, int nb, int id, int j, const u32 *sel, int ns, const u32 *sd, u8 *up) {
  size_t R2 = rows2(nb); Pub *p = level(par, id, 0, R, 0), *p2 = level(par, id, 1, R2, 0); u32 *q = al(4 * (R + R2)), x = j; Key *k = al(sizeof(Qry));
  keys_short(p, k, sd); enc(p, (Qry *)k, sd, 16, sel, ns, ubits(R), q); enc(p2, (Qry *)k, sd, 17, &x, 1, ubits(R2), q + R);
  up = put(put(up, q, R, ubits(R), 32 - ubits(R)), q + R, nb, ubits(R2), 32 - ubits(R2));
  memcpy(up, k->nu, 32); memcpy(up + 32, k->y, 8 * N); memset(k, 0, sizeof(Key)); free(q); free(k);
}
static void products(const Tile *B, const Co *cq, const Co *ck, const u32 *sum, int C, u32 tiles, u32 *Y) {
  memset(Y, 0, 4 * (size_t)N * C); TM = tiles; scan(B->D, cq, Y); packk((u8 *)B->U, ck, Y); TM = ~0u;
  for (int c = 0; c < C; c++) for (int i = 0; i < N; i++) Y[(size_t)c * N + i] = (Y[(size_t)c * N + i] - sum[c] + (1u << (31 - BB))) >> (32 - BB);
}
// Answers C requests together, over all blocks of the table.
void st_answer(const Table *t, const u8 *up, int C, u8 *out) {
  size_t R = t->R, R2 = t->R2; int nb = t->nb, b1 = ubits(R), b2 = ubits(R2); Pub *p2 = level(t->par, t->id, 1, R2, 1);
  u32 *w = al(4 * (R + R2 + 4 * N) * C), *Y = al(4 * (size_t)N * (C + VL)), *s1 = calloc(2 * C, 4), *s2 = s1 + C, (*nu)[8] = malloc(32 * C);
  const u32 **q1 = malloc(24 * C), **q2 = q1 + C, **kv = q2 + C; u8 *o = al((size_t)C * nb * ON); u16 *oa = al(2 * (size_t)C * MASK);
  memset(w, 0, 4 * (R + R2 + 4 * N) * C);
  for (int c = 0; c < C; c++) { u32 *x = w + c * (R + R2 + 4 * N), *y = x + R + R2, *z = y + 2 * N; q1[c] = x; q2[c] = x + R; kv[c] = z;
    const u8 *u = get(get(up + c * st_up(R, nb), x, R, b1, 32 - b1), x + R, nb, b2, 32 - b2); memcpy(nu[c], u, 32); memcpy(y, u + 32, 8 * N);
    xof(z, 8 * N, nu[c], 9, 0, 0); for (int i = 0; i < 2 * N; i++) z[i] = swd(y[i], 32, z[i]);   // the keys, scaled to 2^32 with a dither from the nonce
    for (size_t i = 0; i < R; i++) s1[c] += 128 * x[i]; for (size_t i = 0; i < R2; i++) s2[c] += 128 * x[R + i]; }
  Co c1 = cohort(q1, C, R, 0, b1), c2 = cohort(q2, C, R2, 0, b2), ck = cohort(kv, C, 2 * N, 1, 32);
  for (int b = 0; 8 * b < nb; b++) { int m = nb - 8 * b < 8 ? nb - 8 * b : 8;
    products(t->B + b, &c1, &ck, s1, C, 0x77777777u >> 4 * (8 - m), Y);   // 192 of each block's 256 columns
    for (int c = 0; c < C; c++) for (int l = 0; l < m; l++) put(o + ((size_t)c * nb + 8 * b + l) * ON, Y + (size_t)c * N + GA * l, EW, BB, 0); }
  for (int k = 0; k < 3; k++) { int m = k < 2 ? N : MASK - 2 * N; products(t->T + k, &c2, &ck, s2, C, k < 2 ? ~0u : (1u << m / 64) - 1, Y);
    for (int c = 0; c < C; c++) for (int i = 0; i < m; i++) oa[(size_t)c * MASK + k * N + i] = Y[(size_t)c * N + i]; }
  Tile L = tile(R2, 0); vd (*yk)[N] = al(16 / VL * N * sizeof(vd)), *bo = al(8 / VL * N * sizeof(vd)); u32 z[MASK + GA];
  for (int g = 0; g < C; g += 8) { int m = C - g < 8 ? C - g : 8, ct[8] = {0};   // online blocks, one client a lane
    for (int h = 0; h < 8 / VL; h++) for (int k = 0; k < 2; k++) { vd *y = yk[2 * h + k];
      for (int i = 0; i < N; i++) { vd x = {0}; for (int l = 0; l < VL && h * VL + l < m; l++) x[l] = kv[g + h * VL + l][k * N + i - 2 * N]; y[i] = x; }
      ntt(y); for (int i = 0; i < N; i++) y[i] = rd(y[i]); }
    for (u32 bad = (1u << m) - 1; bad;) {
      for (int l = 0; l < m; l++) if (bad >> l & 1) for (int j = 0; j < nb; j++) { u8 x[GA]; xof(x, GA, nu[g + l], 8, j, ct[l]);
        for (int i = 0; i < GA; i++) L.D[dof(j, GA * l + i)] = (u8)(x[i] + (i < ON ? o[((size_t)(g + l) * nb + j) * ON + i] : 0)) ^ 128; }
      bad = pack_short(p2, &L, m, yk, bo);
      for (int l = 0; l < m; l++) if (bad >> l & 1) { if (ct[l] < 3) ct[l]++; else bad &= ~(1u << l); } }
    for (int h = 0; h * VL < m; h++) intt(bo + h * N);
    for (int l = 0; l < m; l++) { Co cq = cohort(q2 + g + l, 1, R2, 0, b2); memset(Y, 0, 4 * N); TM = 15u << 4 * l; scan(L.D, &cq, Y); TM = ~0u; cofree(&cq);
      for (int i = 0; i < MASK; i++) z[i] = oa[(size_t)(g + l) * MASK + i];
      for (int i = 0; i < GA; i++) z[MASK + i] = (Y[GA * l + i] - s2[g + l] + sw(bo[l / VL * N + i][l % VL], 32) + (1u << (31 - BB))) >> (32 - BB);
      *put(put(out + (g + l) * st_down(), z, MASK + GA, BB, 0), L.a[l], N, MB, 0) = ct[l]; } }
  cofree(&c1); cofree(&c2); cofree(&ck); free(L.D); free(w); free(Y); free(s1); free(nu); free(q1); free(o); free(oa); free(yk); free(bo);
}
static void unmask(const Key *k, const u32 *a, const u32 *b, int nb, int n, u8 *m) {   // nb blocks: n bytes each from masks a and answers b
  static __thread vd *x; if (!x) x = al(N * sizeof(vd));
  for (int j = 0; j < nb; j += VL) {
    for (int i = 0; i < N; i++) { vi y = {0}; for (int l = 0; l < VL && j + l < nb; l++) y[l] = a[(j + l) * N + i]; x[i] = I2D(y << (32 - MB) >> (32 - MB)); }
    ntt(x); for (int i = 0; i < N; i++) x[i] = mw(x[i], k->S[i][0], k->S[i][1]); intt(x);
    for (int l = 0; l < VL && j + l < nb; l++) for (int i = 0; i < n; i++) m[(j + l) * n + i] = ((b[(j + l) * n + i] << (MB - BB)) + (i32)x[i][l] + (1 << (MB - 9))) >> (MB - 8); }
}
// src is the block whose whitening applies: j, or the block that j repeats.
void st_decode(const u32 *par, long R, int id, int j, int src, int ctr, const u32 *sel, int ns, const u32 *sd, const u8 *sh, const u8 *re, u8 *ent) {
  Key *k = al(sizeof(Qry)); keys_short(level(par, id, 0, R, 0), k, sd); u32 *a = al(4 * (NS + 1) * N), z[MASK + GA]; u8 m[MASK + GA], x[GA];
  get(sh, a, NS * N, MB, 0); int ct = *get(get(re, z, MASK + GA, BB, 0), a + NS * N, N, MB, 0); unmask(k, a, z, NS + 1, GA, m);
  xof(x, GA, k->nu, 8, j, ct); for (int i = 0; i < ON; i++) m[MASK + i] -= x[i];
  get(m, a, N, MB, 0); get(m + MASK, z, EW, BB, 0); unmask(k, a, z, 1, EW, ent);
  for (int s = 0; s < ns; s++) { xof(x, EW, par, 10 + 256 * ctr, src, sel[s]); for (int i = 0; i < EW; i++) ent[i] -= x[i]; }
  memset(k, 0, sizeof(Key)); free(a); free(k);
}
