// The prover's side of step 4. The state is kept bit-sliced and walked backward, one Keccak round for each layer.
// A tile is 1600 vectors; a byte holds the 8 sites of the layer's first three variables, and the 64 bytes run over its last six.
// Tiles are numbered by the next four variables (b) and by those in the middle (mid).
// Rounds 1-5 come from the values at {0, 1, infinity}^5, which are bits; rounds 6 and 7 from differences of tiles; later rounds work on words.
#define POS(l, z) (((l) / 5 * 64 + (z)) * 5 + (l) % 5)
typedef V Tile[1600];
typedef E WTile[8][1600];   // words: three of the six last variables, position; the other three in the lanes
// A slot holds eight points of the grid, one in each byte of a lane. The 27 points over each point of variables 4 and 5 fill three slots,
// and the three left over go into one or two of four further slots. k = the sites to add for each point.
typedef struct { int pt[8]; u64 k; } Slot;
static Slot SL[31]; static u64 RK[9][2]; static int RS_[9][2];
typedef struct { int nI, nM, cI, cM, nmid; V **T, *pool; u64 *live; WTile *W; E (*raw)[243], *G; } Layers;

static u64 sites(int g) { int m = 0; for (int a = 0; a < 8; a++) { int in = 1; for (int t = 0, h = g; t < 3; t++, h /= 3) in &= h % 3 == 2 || h % 3 == (a >> t & 1); m |= in << a; } return m; }
static void layers_init(void) {
  memset(SL[30].pt, 255, sizeof SL[30].pt);
  for (int cb = 0; cb < 9; cb++) { int n = 0; RS_[cb][0] = 27 + 3 * cb / 8; RS_[cb][1] = 27 + (3 * cb + 2) / 8;
    for (int pass = 0; pass < 2; pass++) for (int g = 0; g < 27; g++) if (pass == (g % 3 == 2 || g / 3 % 3 == 2 || g / 9 == 2)) {   // Boolean points first
      if (n < 24) SL[3 * cb + n / 8].pt[n % 8] = g + 27 * cb, SL[3 * cb + n / 8].k |= sites(g) << n % 8 * 8;
      else { int j = 3 * cb + n - 24; SL[27 + j / 8].pt[j % 8] = g + 27 * cb; RK[cb][27 + j / 8 != RS_[cb][0]] |= sites(g) << j % 8 * 8; }
      n++; } }
}

#define CHI_INV(o, b) U_ for (int x = 0; x < 5; x++) (o)[x] = _mm512_ternarylogic_epi64(b[x], b[(x + 1) % 5], _mm512_ternarylogic_epi64(b[(x + 2) % 5], b[(x + 3) % 5], b[(x + 4) % 5], 0xd2), 0xd2)
// from L S_(l+1), or from S_24 if first, to L S_l, written to another tile
static void step_back(V *O, const V *T, int l, u64 live, int first) {
  static __thread V C[64][5]; V m = _mm512_movm_epi8(live);
  if (first) { for (int r = 0; r < 320; r++) { V b[5]; U_ for (int x = 0; x < 5; x++) b[x] = T[5 * r + x]; if (r < 64 && RC[l] >> r & 1) b[0] = vx(b[0], m); CHI_INV(O + 5 * r, b); } return; }
#define PRE(x, y, z) T[POS(PIx(x, y), ((z) + RHO[(x) + 5 * (y)]) & 63)]
  // theta acts on column parities as g = 1 + X + Z/X, of order 192. Its inverse g^191 has seven sparse factors g^(2^k), k = 7, 0, ..., 5.
  for (int z = 0; z < 64; z++) { V p[5]; U_ for (int x = 0; x < 5; x++) p[x] = vx3(vx3(PRE(x, 0, z), PRE(x, 1, z), PRE(x, 2, z)), PRE(x, 3, z), PRE(x, 4, z));
    U_ for (int x = 0; x < 5; x++) C[z][x] = vx3(p[x], p[(x + 2) % 5], p[(x + 3) % 5]); }
  U_ for (int k = 0; k < 6; k++) { const int s = (1 << k) % 5, t = 1 << k;
    for (int z0 = 64 - t; z0 < 64; z0++) { V a[5], w[5]; U_ for (int x = 0; x < 5; x++) w[x] = a[x] = C[z0][x];
      for (int z = z0; z >= 0; z -= t) { V b[5]; U_ for (int x = 0; x < 5; x++) b[x] = z >= t ? C[z - t][x] : w[x];
        U_ for (int x = 0; x < 5; x++) C[z][x] = vx3(a[x], a[(x + 5 - s) % 5], b[(x + s) % 5]);
        U_ for (int x = 0; x < 5; x++) a[x] = b[x]; } } }
  for (int z = 0; z < 64; z++) { V d[5]; U_ for (int x = 0; x < 5; x++) d[x] = vx(C[z][(x + 4) % 5], C[(z - 1) & 63][(x + 1) % 5]);
    U_ for (int y = 0; y < 5; y++) { V b[5]; U_ for (int x = 0; x < 5; x++) b[x] = vx(PRE(x, y, z), d[x]); if (!y && RC[l] >> z & 1) b[0] = vx(b[0], m); CHI_INV(O + POS(5 * y, z), b); } }
}

// The values at the grid, weighted by U and by eq on three of the last variables. In the basis of Section S6 a weight is a multilinear polynomial
// in these three challenges with coefficients of 16 bits, so a weight times the extension of eight bits takes 27 products of a bit with 16 bits.
#ifndef ZG
#define ZG 2   // groups of eight rows in a chunk
#endif
#define NX (5 * ZG)
typedef struct { u64 w[200][3][9][2], out[54][16]; } GridW;
AI void expand_bits(V (*t)[8], V (*s)[8], u64 k0, int mode) { V k = BC(k0);   // mode 0: products, 1: chi, 2: products, added to t
  for (int r = 0; r < NX; r += 5) for (int u = 0; u < 8; u++) { V d[5];
    U_ for (int x = 0; x < 5; x++) d[x] = AF(k, s[r + x][u]);
    U_ for (int x = 0; x < 5; x++) t[r + x][u] = mode == 1 ? _mm512_ternarylogic_epi64(d[x], d[(x + 1) % 5], d[(x + 2) % 5], 0xd2) : mode ? _mm512_ternarylogic_epi64(t[r + x][u], d[(x + 1) % 5], d[(x + 2) % 5], 0x78) : _mm512_and_si512(d[(x + 1) % 5], d[(x + 2) % 5]); } }
AI void weigh9(V *acc, V (*t)[8], const u64 (*M)[3][9][2], int e, const V *next) {
  V a[18]; U_ for (int o = 0; o < 18; o++) a[o] = acc[o];
  for (int i = 0; i < NX; i += 2) { V p[4], q[4]; __builtin_prefetch(next + i / 2, 0, 2);
    U_ for (int j = 0; j < 4; j++) p[j] = e < 2 ? t[i][4 * e + j] : vx(t[i][j], t[i][4 + j]), q[j] = e < 2 ? t[i + 1][4 * e + j] : vx(t[i + 1][j], t[i + 1][4 + j]);
#define PT9(g, x, y) { V u = x, w = y; U_ for (int h = 0; h < 2; h++) a[2 * g + h] = vx3(a[2 * g + h], AFM(u, M[i][e][g][h]), AFM(w, M[i + 1][e][g][h])); }
    PT9(0, p[0], q[0]) PT9(1, p[1], q[1]) PT9(3, p[2], q[2]) PT9(4, p[3], q[3]) PT9(6, vx(p[0], p[2]), vx(q[0], q[2])) PT9(7, vx(p[1], p[3]), vx(q[1], q[3]))
    p[0] = vx(p[0], p[1]), q[0] = vx(q[0], q[1]), p[2] = vx(p[2], p[3]), q[2] = vx(q[2], q[3]);
    PT9(2, p[0], q[0]) PT9(5, p[2], q[2]) PT9(8, vx(p[0], p[2]), vx(q[0], q[2])) }
  U_ for (int o = 0; o < 18; o++) acc[o] = a[o];
}
static void weigh(V *acc, V (*t)[8], const u64 (*M)[3][9][2], const V *next) { weigh9(acc, t, M, 0, next); weigh9(acc + 18, t, M, 1, next + NX / 2); weigh9(acc + 36, t, M, 2, next + NX); }
static void grid(V **T, const GridW *W, E *raw, V **next) {
  static __thread V acc[31][54], c[5][NX][8], t[5][NX][8]; memset(acc, 0, sizeof acc);
  for (int p = 0; p < 200; p += NX) {
    for (int i = 0; i < NX; i++) for (int b = 0; b < 4; b++) { V x[8];   // eight rows: from (byte, bit) = (variable, first three) to vector = variable, byte = row
      U_ for (int j = 0; j < 8; j++) x[j] = T[b][(p + i) / 5 * 40 + 5 * j + i % 5];
      tr8(x); U_ for (int j = 0; j < 8; j++) c[b][i][j] = x[j]; }
    for (int cb = 0; cb < 9; cb++) { int x = cb % 3, y = cb / 3, bo = x < 2 && y < 2; V (*s)[8] = c[bo ? x + 2 * y : 4], *o = c[4][0], *z = (V *)c;
      if (x == 2 && y == 2) for (int i = 0; i < 8 * NX; i++) o[i] = vx(vx3(z[i], z[8 * NX + i], z[16 * NX + i]), z[24 * NX + i]);
      else if (!bo) { V *u = c[x == 2 ? 2 * y : x][0], *w = c[x == 2 ? 2 * y + 1 : x + 2][0]; for (int i = 0; i < 8 * NX; i++) o[i] = vx(u[i], w[i]); }
      for (int j = 0; j < 3; j++) { int q = 3 * cb + j; if (bo && !j) expand_bits(t[0], s, SL[q].k, 1); else expand_bits(t[0], s, SL[q].k, 0);
        weigh(acc[q], t[0], W->w + p, next && q < 24 ? next[q / 6] + 8 * p + q % 6 * (4 * NX / 3) : T[0]); }
      for (int j = 0; j < 2; j++) if (RK[cb][j] & 255) expand_bits(t[RS_[cb][j] - 26], s, RK[cb][j], 0); else if (RK[cb][j]) expand_bits(t[RS_[cb][j] - 26], s, RK[cb][j], 2); }
    for (int q = 27; q < 31; q++) weigh(acc[q], t[q - 26], W->w + p, T[0]);
  }
  for (int s = 0; s < 31; s++) { V a[16]; U_ for (int o = 0; o < 16; o++) a[o] = ZE;
    for (int g = 0; g < 54; g += 2) { V x = acc[s][g], y = acc[s][g + 1]; U_ for (int o = 0; o < 16; o++) a[o] = vx3(a[o], AFM(x, W->out[g][o]), AFM(y, W->out[g + 1][o])); }
    tr8(a); tr8(a + 8); for (int j = 0; j < 8; j++) if (SL[s].pt[j] >= 0) raw[SL[s].pt[j]] = (E){a[j], a[8 + j]}; }
}
// the search for the basis (GF(2^16), then up to nine draws), and the matrices
static void grid_weights(Tr *t, GridW *W, const F *r, const F *U) {
  F e[8], u[16], col[128], inv[128], L[27]; static LM co; int ok = 0; eqlo(r, 3, e); memcpy(u, CB, sizeof u);
  for (int d = 0; d < 10 && !ok; d++) {
    if (d) { u64 in[16] = {tag(10, 0, 2, d, 0, 0)}, o[8]; memcpy(in + 1, &t->st, 32); G(in, o); for (int k = 0; k < 8; k++) u[8 + k] = fm(CB[k], _mm_set_epi64x(o[1], o[0])); }
    for (int i = 0; i < 128; i++) col[i] = fm(e[i / 16], u[i % 16]);
    ok = lm_inv(col, inv); }
  tr_test(t, ok); if (!ok) return;
  lm_make(&co, inv); L[0] = F1;
  for (int k = 0, s = 1; k < 3; k++, s *= 3) for (int g = 0; g < s; g++) { L[s + g] = fm(L[g], r[k]); L[2 * s + g] = fm(L[g], fx(r[k], fs(r[k]))); L[g] = fx(L[g], L[s + g]); }
  for (int g = 0; g < 54; g++) { F x[8]; for (int k = 0; k < 8; k++) x[k] = fm(L[g / 2], u[g % 2 * 8 + k]); mats(W->out[g], x); }
  for (int i = 0; i < 200; i++) { u8 b[56][8] = {0};
    for (int j = 0; j < 8; j++) { F c = lm_ap(&co, U[64 * (i / 40 * 5 + i % 5) + i / 5 % 8 * 8 + j]); uint16_t x[8], v[27]; memcpy(x, &c, 16);
      for (int k = 0; k < 8; k++) v[(k & 1) + 3 * (k >> 1 & 1) + 9 * (k >> 2)] = x[k];
      for (int k = 0; k < 4; k++) { int g = 3 * (k & 1) + 9 * (k >> 1); v[g + 2] = v[g] ^ v[g + 1]; }
      for (int k = 0; k < 6; k++) { int g = k % 3 + 9 * (k / 3); v[g + 6] = v[g] ^ v[g + 3]; }
      for (int g = 0; g < 9; g++) v[g + 18] = v[g] ^ v[g + 9];
      for (int g = 0; g < 27; g++) b[2 * g][j] = v[g], b[2 * g + 1][j] = v[g] >> 8; }
    for (int g = 0; g < 54; g += 8) _mm512_mask_storeu_epi64((u64 *)W->w[i] + g, g < 48 ? 255 : 63, AF(BC(0x0102040810204080), VL(b[g]))); }
}
// n positions from p on: the bytes of NB tiles (or of their differences with the next NB) to words
#define CONV(NB, DIFF) static void conv##NB##DIFF(V **T, const u64 (*M)[16], int p, int n, E *o, int stride) { \
  for (int i = 0; i < n; i++) { V a[16]; U_ for (int b = 0; b < NB << DIFF; b++) __builtin_prefetch(&T[b][p + i + 24]); \
    U_ for (int b = 0; b < NB; b += 2) { V x = T[b][p + i], y = T[b + 1][p + i]; if (DIFF) x = vx(x, T[NB + b][p + i]), y = vx(y, T[NB + b + 1][p + i]); \
      U_ for (int k = 0; k < 16; k++) a[k] = b ? vx3(a[k], AFM(x, M[b][k]), AFM(y, M[b + 1][k])) : vx(AFM(x, M[b][k]), AFM(y, M[b + 1][k])); } \
    tr8(a); tr8(a + 8); U_ for (int k = 0; k < 8; k++) o[k * stride + i] = (E){a[k], a[8 + k]}; } }
CONV(4, 1) CONV(8, 1) CONV(16, 0)
// the products of chi, weighted by U, on a + b (b may be absent), over n positions
static void prods(Ac *acc, const E *a, const E *b, const K3 *U, int n) {
  Ac c = *acc;
  for (int r = 0; r < n; r += 5) { E d[5]; U_ for (int x = 0; x < 5; x++) d[x] = b ? ex(a[r + x], b[r + x]) : a[r + x];
    mac2(&c, d[1], emk2(d[2], U[r], d[0], U[r + 4]), d[3], emk2(d[2], U[r + 1], d[4], U[r + 2])); mac(&c, d[4], emk(d[0], U[r + 3])); }
  *acc = c;
}
static void efold(E *a, const E *b, F y, int n) { K3 k = k3(b ? y : fx(y, F1)); if (b) for (int i = 0; i < n; i++) { __builtin_prefetch(a + i + 40), __builtin_prefetch((V *)(a + i + 40) + 1), __builtin_prefetch(b + i + 40), __builtin_prefetch((V *)(b + i + 40) + 1); a[i] = ex(a[i], emk(ex(a[i], b[i]), k)); } else for (int i = 0; i < n; i++) a[i] = emk(a[i], k); }
static E tau_sum(const Ac *c, const F *e) { Ac s = A0; for (int t = 0; t < 8; t++) mack(&s, red(c[t]), k3(e[t])); return red(s); }
static E diff_prods(V **T, int nb, const u64 (*M)[16], const K3 *U, const F *et) {
  static __thread E buf[8][80]; Ac c[8]; memset(c, 0, sizeof c);
  for (int p = 0; p < 1600; p += 80) { (nb == 4 ? conv41 : conv81)(T, M, p, 80, buf[0], 80); for (int t = 0; t < 8; t++) prods(c + t, buf[t], 0, U + p, 80); }
  return tau_sum(c, et);
}

extern double PT[16]; static double tick(void);
#define PHASE(i) (PT[i] += tick())
static void eq_round(Tr *t, Claim *c, int X, F *r, F *m);
// an eq round on np pairs of groups with values g0, g1 and products q; w = weights of the pairs, wl = of the lanes; new values to out
static F group_round(Tr *t, Claim *c, int X, F *r, int np, const E *g0, const E *g1, const E *q, const F *w, E wl, E *out) {
  Ac c1 = A0, c2 = A0; for (int i = 0; i < np; i++) { K3 k = k3(w[i]); mack(&c1, ex3(g0[i], g1[i], q[i]), k); mack(&c2, q[i], k); }
  F m[2] = {eh(em(red(c1), wl)), eh(em(red(c2), wl))}; eq_round(t, c, X, r, m);
  for (int i = 0; i < np; i++) out[i] = equad(g0[i], g1[i], q[i], *r);
  return *r;
}
// a round on a bit of the lanes (distance d), where only lanes with the bits in done clear count
static void lane_round(Tr *t, Claim *c, int X, F *r, int d, E *g, E q, const F *wl) {
  E w = eload(wl), s = eswap(*g, d); F m[2] = {eh(em(ex3(*g, s, q), w)), eh(em(q, w))}; eq_round(t, c, X, r, m); *g = equad(*g, s, q, *r);
}
// weights of the lanes for such a round: eq on the bits in rest, zero where any other bit is set
static void lane_weights(F *w, const F *r, int rest) { for (int i = 0; i < 8; i++) { w[i] = i & ~rest ? F0 : F1; for (int b = 0; b < 3; b++) if (rest >> b & 1) w[i] = fm(w[i], i >> b & 1 ? r[b] : fx(r[b], F1)); } }

// One layer: r holds the point in the order of the rounds and is renewed; th = the folded input of chi, by 64 lane + z
static void layer(Tr *t, Claim *c, int X, Layers *Y, int l, F *r, const F *U, F *th) {
  int nI = Y->nI, nM = Y->nM, nmid = Y->nmid, cI = Y->cI, cM = Y->cM; F *rl = r + 7 + nI + nM, et[8], es[8], eb[4];
  static GridW M; static u64 Mc[16][16]; static K3 K[1600]; static F *wI, *wM, *w; static E *g0, *g1, *q;
  if (!w) wI = mem(16 << 10), wM = mem(16 << 10), w = mem(16 << 16), g0 = mem(128 << 14), g1 = mem(128 << 14), q = mem(128 << 14);
  eqlo(rl, 3, et); eqlo(rl + 3, 3, es); E ws = eload(es); eqlo(r + 5, 2, eb); eqlo(r + 7, nI, wI); eqlo(r + 7 + nI, nM, wM);
  for (int i = 0; i < 25; i++) for (int z = 0; z < 64; z++) K[POS(i, z)] = k3(U[64 * i + z]);
  grid_weights(t, &M, rl, U);
  PHASE(4);  // rounds 1 to 5
#pragma omp parallel
  { V **spare = Y->T + 16 * nmid + omp_get_thread_num();
#pragma omp for schedule(static)
    for (int i = 0; i < 4 * nmid; i++) { for (int b = 4 * i; b < 4 * i + 4; b++) { V *o = *spare; step_back(o, Y->T[b], l, Y->live[i / 4], l == 23); *spare = Y->T[b]; Y->T[b] = o; }
      grid(Y->T + 4 * i, &M, Y->raw[i], i + 1 < 4 * nmid ? Y->T + 4 * i + 4 : 0); } }
  PHASE(8); F P[243], L[243];
  for (int i = 0; i < 4 * nmid; i++) w[i] = fm(eb[i % 4], fm(wI[i / 4 % cI], wM[i / 4 / cI]));
#pragma omp parallel for
  for (int g = 0; g < 243; g++) { Ac a = A0; for (int i = 0; i < 4 * nmid; i++) mack(&a, Y->raw[i][g], k3(w[i])); P[g] = eh(em(red(a), ws)); }
  L[0] = F1;
  for (int k = 0, n = 81, s = 1; k < 5; k++, n /= 3, s *= 3) { F e[16], m[2] = {F0, F0}; eqlo(r + k + 1, 4 - k, e);
    for (int j = 0; j < 1 << (4 - k); j++) { int g = 0; for (int b = 3 - k; b >= 0; b--) g = 3 * g + (j >> b & 1); g *= 3; m[0] = fx(m[0], fm(e[j], fx(fx(P[g], P[g + 1]), P[g + 2]))); m[1] = fx(m[1], fm(e[j], P[g + 2])); }
    eq_round(t, c, X, r + k, m); F y = r[k], z = fx(y, fs(y));
    for (int g = 0; g < n; g++) P[g] = fx(P[3 * g], fx(fm(y, fx(P[3 * g], P[3 * g + 1])), fm(z, P[3 * g + 2])));
    for (int g = 0; g < s; g++) { L[s + g] = fm(L[g], y); L[2 * s + g] = fm(L[g], z); L[g] = fx(L[g], L[s + g]); } }
  E *G = Y->G; F e[128];
#pragma omp parallel for
  for (int i = 0; i < 4 * nmid; i++) { Ac a = A0; for (int g = 0; g < 243; g++) mack(&a, Y->raw[i][g], k3(L[g])); G[i] = red(a); }
  PHASE(9);  // rounds 6 and 7
  for (int k = 5; k < 7; k++) { int nb = 1 << (k - 3), np = nmid << (6 - k); eqlo(r, k, e); for (int b = 0; b < nb; b++) mats(Mc[b], e + 8 * b);
#pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < np; i++) q[i] = diff_prods(Y->T + 2 * nb * i, nb, Mc, K, et);
    for (int i = 0; i < np; i++) { int mid = i >> (6 - k); g0[i] = G[2 * i], g1[i] = G[2 * i + 1], w[i] = fm(wI[mid % cI], wM[mid / cI]); if (k == 5) w[i] = fm(w[i], i & 1 ? r[6] : fx(r[6], F1)); }
    group_round(t, c, X, r + k, np, g0, g1, q, w, ws, G); }
  PHASE(10);  // the middle variables: node (i, j) after k rounds sits in the tile of its first leaf; folding a pair of nodes comes just before their products
  eqlo(r, 7, e); for (int b = 0; b < 16; b++) mats(Mc[b], e + 8 * b);
  int sI = 1, sM = 1, pI = 0, pM = 0;   // strides of the current nodes; (pI, pM) = offset of the second child in the fold still to be made
  for (int k = 0; k <= nI + nM; k++) { int last = k == nI + nM, onI = k < nI, aI = (cI + sI - 1) / sI, aM = (cM + sM - 1) / sM, bI = onI ? (aI + 1) / 2 : aI, bM = onI || last ? aM : (aM + 1) / 2; F y = k ? r[6 + k] : F0;
#pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < bI * bM * 8; i++) { int p = i / 8, tau = i % 8, mid[2] = {-1, -1}; E *n[2] = {0, 0}, *o[2] = {0, 0}, *res = (E *)Y->raw + i; if (!k && tau) continue;
      for (int h = 0; h < 2 - last; h++) { int x = (p % bI * (1 + onI) + (onI ? h : 0)) * sI, z = (p / bI * (onI || last ? 1 : 2) + (onI ? 0 : h)) * sM; if (x >= cI || z >= cM) continue;
        mid[h] = z * cI + x; n[h] = Y->W[mid[h]][tau]; if (x + pI < cI && z + pM < cM) o[h] = Y->W[mid[h] + pM * cI + pI][tau]; }
      if (k) { Ac a = A0;
        for (int j = 0; j < 1600; j += 80) { for (int h = 0; h < 2; h++) if (n[h]) efold(n[h] + j, o[h] ? o[h] + j : 0, y, 80); if (!last) prods(&a, n[0] + j, n[1] ? n[1] + j : 0, K + j, 80); }
        *res = emk(red(a), k3(et[tau])); continue; }
      static __thread E buf[2][8][80]; Ac a[8]; memset(a, 0, sizeof a);
      for (int j = 0; j < 1600; j += 80) {
        for (int h = 0; h < 2; h++) if (n[h]) { conv160(Y->T + 16 * mid[h], Mc, j, 80, buf[h][0], 80);
          for (int u = 0; u < 8; u++) for (int e = 0; e < 160; e++) _mm512_stream_si512((V *)(n[h] + 1600 * u + j) + e, ((V *)buf[h][u])[e]); }
        if (!last) for (int u = 0; u < 8; u++) prods(a + u, buf[0][u], n[1] ? buf[1][u] : 0, K + j, 80); }
      _mm_sfence(); for (int u = 0; u < 8; u++) res[u] = emk(red(a[u]), k3(et[u])); }
    PHASE(k ? 12 : 11); if (last) break;
    if (onI) eqlo(r + 8 + k, nI - k - 1, wI); else wI[0] = F1, eqlo(r + 8 + k, nI + nM - k - 1, wM);
    for (int p = 0; p < bI * bM; p++) { int x = p % bI, z = p / bI, i0 = onI ? z * aI + 2 * x : 2 * z * aI + x, has = onI ? 2 * x + 1 < aI : 2 * z + 1 < aM;
      q[p] = E0; for (int u = 0; u < 8; u++) q[p] = ex(q[p], ((E *)Y->raw)[8 * p + u]);
      g0[p] = G[i0]; g1[p] = has ? G[i0 + (onI ? 1 : aI)] : E0; w[p] = fm(wI[x], wM[z]); }
    group_round(t, c, X, r + 7 + k, bI * bM, g0, g1, q, w, ws, G);
    pI = onI ? sI : 0, pM = onI ? 0 : sM; if (onI) sI *= 2; else sM *= 2; }
  // the last six variables, on one tile
  E (*W)[1600] = Y->W[0];
#pragma omp parallel for
  for (int u = 0; u < 8; u++) { Ac a = A0; prods(&a, W[u], 0, K, 1600);
    for (int p = 0; p < 1600; p++) { K3 x = K[p], z = K[p - p % 5 + (p + 3) % 5]; mack(&a, W[u][p], (K3){x.l ^ z.l, x.h ^ z.h, x.x ^ z.x}); } G[u] = red(a); }
  for (int k = 0; k < 3; k++) { int np = 4 >> k; eqlo(rl + k + 1, 2 - k, w);
    for (int p = 0; p < np; p++) { Ac a = A0; prods(&a, W[2 * p << k], W[(2 * p + 1) << k], K, 1600); q[p] = red(a); g0[p] = G[2 * p]; g1[p] = G[2 * p + 1]; }
    F y = group_round(t, c, X, rl + k, np, g0, g1, q, w, ws, G); for (int p = 0; p < np; p++) efold(W[2 * p << k], W[(2 * p + 1) << k], y, 1600); }
  for (int k = 0; k < 3; k++) { for (int p = 0; p < 1600; p++) W[1][p] = eswap(W[0][p], 1 << k);
    Ac a = A0; prods(&a, W[0], W[1], K, 1600); lane_weights(es, rl + 3, 6 << k & 7); lane_round(t, c, X, rl + 3 + k, 1 << k, G, red(a), es); efold(W[0], W[1], rl[3 + k], 1600); }
  for (int i = 0; i < 25; i++) for (int z = 0; z < 64; z++) th[64 * i + z] = eg(&W[0][POS(i, z)], 0);
}

// tiles from O[block][25 site + lane][group]
static void layers_start(Layers *Y, const Image *I, const Format *f, const V *O) {
  int d = f->jj, gpb = f->n < 128 ? f->n / 8 : 16, var[4] = {6, 3, 4, 5}; long items = 1600 * I->neu;
  Y->nI = f->LN - 7 + d; Y->nM = I->LC - d; Y->cI = f->blk; Y->cM = (I->neu + (1 << d) - 1) >> d; Y->nmid = Y->cI * Y->cM;
  int nt = 16 * Y->nmid + omp_get_max_threads(); Y->pool = mem(sizeof(Tile) * nt); Y->T = malloc(8 * nt); for (int i = 0; i < nt; i++) Y->T[i] = Y->pool + 1600l * i;
  Y->live = calloc(Y->nmid, 8); Y->raw = mem(128 * 243 * 4 * Y->nmid); Y->G = mem(128 * (4 * Y->nmid + 8)); Y->W = mem(sizeof(WTile) * Y->nmid);
#pragma omp parallel for schedule(dynamic)
  for (int i = 0; i < 16 * Y->nmid; i++) { int mid = i / 16, b = i % 16; const V *s[64]; u64 live = 0;
    for (int k = 0; k < 64; k++) { int m = b + 16 * (k & 3) + (mid / Y->cI << (6 + d)), g = 0;
      for (int j = 0; j < 4; j++) if (k >> (2 + j) & 1) { if (var[j] < f->LN) g |= 1 << (var[j] - 3); else m |= 64 << (var[j] - f->LN); }
      s[k] = m < 64 * (int)I->neu ? O + (mid % Y->cI * items + 25 * m) * gpb + g : 0; live |= (u64)!!s[k] << k; }
    if (!b) Y->live[mid] = live;
    for (int l = 0; l < 25; l++) { V a[8][8];
      for (int h = 0; h < 8; h++) { V x[8]; for (int k = 0; k < 8; k++) x[k] = s[8 * h + k] ? s[8 * h + k][l * gpb] : ZE; tr8(x); for (int k = 0; k < 8; k++) a[k][h] = x[k]; }
      for (int k = 0; k < 8; k++) { t8(a[k]); for (int h = 0; h < 8; h++) Y->T[i][POS(l, 8 * h + k)] = a[k][h]; } } }
}
static void layers_end(Layers *Y) { free(Y->T); free(Y->pool); free(Y->live); free(Y->raw); free(Y->G); free(Y->W); }
