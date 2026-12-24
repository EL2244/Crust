// prover.h: the messages P, z1, z2, z3, the chain of digests, and the whole prover.
#include "wallet.h"
// o[j] = the sum over the given rows of R_i times bit j of component c
static void fold_rows(F* o, int c, int first, int step, int n, const F* R) {
  for (int b = 0; b < 32; b++) { V l = ZE, h = ZE; for (int i = 0; i < n; i++) { u8 m = ((u8*)wb[first + step * i][c])[b]; l = _mm512_mask_xor_epi64(l, m, l, BQ(R[i][0])); h = _mm512_mask_xor_epi64(h, m, h, BQ(R[i][1])); } store8(o + 8 * b, (E){l, h}); } }
// Products of polynomials, four at a time, summed on 512 points
static V pa[512], pb[512], pacc[512]; static int pn;
static void prod_flush(void) { if (!pn) return; TO_NOVEL(pa, 9, vx) TO_NOVEL(pb, 9, vx) fft4(pa, 9, 0); fft4(pb, 9, 0); for (int i = 0; i < 512; i++) pacc[i] = vx(pacc[i], vm(pa[i], pb[i])), pa[i] = pb[i] = ZE; pn = 0; }
static void prod_left(const F* a, int n) { for (int i = 0; i < n; i++) ((F*)(pa + i))[pn] = a[i]; }
static void prod_right(const F* f, F k, int shift) { for (int j = 0; j < 256; j++) { F* o = (F*)(pb + 255 + shift - j) + pn; *o = fx(*o, fm(k, f[j])); } }      // adds k Y^(255 + shift) f(1/Y)
static void prod_next(void) { if (++pn == 4) prod_flush(); }
static void lin_inv_t(const F* u, F* b) { F c[5][64], d[5][64]; memset(d, 0, sizeof d); for (int i = 0; i < 1600; i++) d[i / 64 % 5][i % 64] = fx(d[i / 64 % 5][i % 64], u[i]);
  for (int x = 0; x < 5; x++) for (int z = 0; z < 64; z++) c[x][z] = fx(d[(x + 1) % 5][z], d[(x + 4) % 5][(z + 1) & 63]);
  for (int i = 0; i < 7; i++) { int s = i < 6 ? (1 << i) % 5 : 2, r = i < 6 ? 1 << i : 0; for (int x = 0; x < 5; x++) for (int z = 0; z < 64; z++) d[x][z] = fx(c[x][z], fx(c[(x + s) % 5][z], c[(x + 5 - s) % 5][(z + r) & 63])); memcpy(c, d, sizeof c); }
  for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) for (int z = 0; z < 64; z++) b[64 * PIx(x, y) + ((z + RHO[x + 5 * y]) & 63)] = fx(u[64 * (x + 5 * y) + z], c[x][z]); }
// The 512 coefficients of P, from Y^-255 on
static void laurent(const Chal* c, const Dv* d, F* P) { static F fl[27][256], a[27][256], b[27][256], t[256], tj[256], u[1600], T[3][1600], R[192], pv1[56], pz[32], z30[8];
  const F *L = d->L, *kg = d->kg; powers(c->tau, F1, 256, tj); powers(c->v1, c->v1, 56, pv1); powers(c->zeta, F1, 32, pz); powers(pz[30], d->Z, 8, z30); memset(pacc, 0, sizeof pacc); memset(P, 0, 8192);
  for (int k = 0; k < 27; k++) { fold_rows(fl[k], k, R_LANE, 1, LANES, L); for (int j = 0; j < 256; j++) a[k][j] = fm(tj[j], bit(wb[R_N1][k], j) ? fx(fl[k][j], d->Z) : fl[k][j]), b[k][j] = bit(wb[R_N2][k], j) ? fx(fl[k][j], d->Z) : fl[k][j]; }
  F gp = c->gam; for (int g = 0; g < GATES; g++, gp = fm(gp, c->gam)) { prod_left(a[READ_A(g)], 256); prod_right(b[READ_B(g)], kg[g], 0); prod_next(); for (int j = 0; j < 256; j++) P[256 + j] = fx(P[256 + j], fm(gp, a[g][j])); }
  prod_left(tj, 256); for (int g = 0; g < 25; g++) { prod_right(fl[g], fx(kg[g], kg[NEXT(g, 3)]), 0); fold_rows(t, g, R_OUT, 1, GROUPS, L + 143); prod_right(t, kg[g], 0); }
  for (int i = 0; i < 192; i++) R[i] = fm(kg[i / 6], z30[i % 6]); for (int k = 0; k < 30; k++) fold_rows(t, k, R_Q, 1, 192, R), prod_right(t, pz[k], 0); prod_next();
  for (int i = 0; i < 1600; i++) u[i] = fm(kg[i / 64], tj[i % 64]); lin_inv_t(u, T[0]);
  for (int i = 0; i < 1600; i++) u[i] = i < 256 ? fm(kg[C_SEL], tj[i]) : F0; lin_inv_t(u, T[1]);
  F v256 = fm(d->pv[255], c->v2), w = fs(v256); for (int i = 0; i < 1600; i++) { u[i] = i < 512 ? d->pv[i & 255] : fm(w, d->pv[i & 255]); if (i > 512 && i % 256 == 255) w = fm(w, v256); } lin_inv_t(u, T[2]);
  F Rm[4][13], Rc[4][13], Rv[4][13]; for (int n = 0; n < CALLS; n++) Rm[n & 3][n >> 2] = n ? L[MUX(n)] : F0, Rc[n & 3][n >> 2] = n + 1 < CALLS ? L[MUX(n + 1)] : F0, Rv[n & 3][n >> 2] = pv1[n], R[MUX(n)] = pv1[n];
  for (int g = 0; g < 25; g++) { for (int j = 0; j < 256; j++) t[j] = fm(tj[j & 192], T[0][64 * g + (j & 63)]); prod_left(t, 256); fold_rows(t, g, R_LANE + 13, 1, 143, L); prod_right(t, F1, 0); prod_next();
    for (int k = 1; k < 3; k++) { prod_left(T[k] + 64 * g, 64); for (int q = 0; q < 4; q++) fold_rows(t, g, R_LANE, 1, GROUPS, k == 1 ? Rm[q] : Rv[q]), prod_right(t, F1, 64 * q); prod_next(); } }
  prod_left(tj, 64); for (int g = 0; g < 4; g++) for (int q = 0; q < 4; q++) fold_rows(t, g, R_OUT, 1, GROUPS, Rc[q]), prod_right(t, fm(kg[C_SEL], tj[64 * g]), 64 * q); prod_next();
  prod_left(d->pv, 64); for (int g = 0; g < 4; g++) fold_rows(t, g, R_OUT + 12, 1, 1, pv1 + CALLS), prod_right(t, d->pv[64 * g], 192); prod_next();
  prod_left(d->pv, 256); fold_rows(t, C_SUM, R_LANE, 1, CALLS, R); prod_right(t, F1, 0); prod_next();
  memcpy(t, d->pv, 4096); t[0] = fx(F1, geom(c->v2, 8)); prod_left(t, 256); fold_rows(t, C_SEL, R_LANE, 1, CALLS, R); prod_right(t, v256, 0); prod_next();
  prod_flush(); static F s[512]; for (int i = 0; i < 512; i++) s[i] = vh(pacc[i]); ifft(s, 9, 0); FROM_NOVEL(s, 9, fx) for (int i = 0; i < 512; i++) P[i] = fx(P[i], s[i]);
  for (int e = 0; e < 256; e++) { int a = e & 127, r = a < 120 ? R_PAD + a / 15 : R_PAD8, k = a % 15 + 15 * (e >> 7); for (int j = 0; j < 256; j++) if (bit(wb[r][k], j)) P[255 + 256 * (e >> 7) - j] = fx(P[255 + 256 * (e >> 7) - j], xp(a)); } }
// o[c] = the sum over rows of the binary polynomial y_i times component c of row i
static void combine(const F* y, int stride, u64 (*o)[6]) {
  for (int v = 0; v < 16; v += 4) { V l[4], m[4], h[4]; U_ for (int k = 0; k < 4; k++) l[k] = m[k] = h[k] = ZE;
    for (int i = 0; i < ROWS; i++) { F a = y[stride * i]; if (fz(a)) continue; V Y = BF(a); U_ for (int k = 0; k < 4; k++) { V f = VL(wb[i][2 * (v + k)]); l[k] = vx(l[k], CL(f, Y, 0)); h[k] = vx(h[k], CL(f, Y, 0x11)); m[k] = vx3(m[k], CL(f, Y, 1), CL(f, Y, 0x10)); } }
    for (int k = 0; k < 4; k++) for (int s = 0; s < 2; s++) { u64 *a = (u64*)(l + k) + 4 * s, *b = (u64*)(m + k) + 4 * s, *e = (u64*)(h + k) + 4 * s, *r = o[2 * (v + k) + s];
      r[0] = a[0]; r[1] = a[1] ^ b[0]; r[2] = b[1] ^ e[0] ^ a[2]; r[3] = e[1] ^ a[3] ^ b[2]; r[4] = b[3] ^ e[2]; r[5] = e[3]; } } }
static void to_symbols(u64 (*z)[6], u16* o) { memset(o, 0, 2 * ZLEN); for (int c = 0; c < 32; c++) for (int j = 0; j < 384; j++) o[2 * j + (c & 1)] |= bit(z[c], j) << (c >> 1); }
static F binary(const Map* inv, F a) { F t[8] = {a}; store8(t, map8(inv, load8(t))); return t[0]; }
static void combinations(const Dv* d, u16* z) { static F y[ROWS][32], s[ROWS + 8]; u64 o[32][6], a[32][6];
  for (int k = 0; k < 3; k++) { memset(s, 0, sizeof s); int m = R_M1 + k + (k == 2) * (R_M3 - R_M2 - 1);
    if (k < 2) { memcpy(s + R_LANE, d->L, 16 * LANES); s[R_N1 + k] = d->Z; for (int i = R_LANE; i < R_OUT; i += 8) store8(s + i, map8(k ? &d->inv2 : &d->inv1, load8(s + i))); }
    s[m] = uf(k ? d->m2 : d->m1); combine(s, 1, o); for (int c = 0; c < 32; c++) for (int i = 0; i < 4; i++) o[c][2 + i] ^= wb[m][c][i], o[c][i] ^= k == 2 ? wb[R_MP][c][i] : 0;
    if (k == 2) { memset(y, 0, sizeof y);
      for (int g = 0; g < 11; g++) for (int i = 0; i < 8 * SEG[g].n; i++) { V r = BF(d->R[SEG[g].at + i]); F* p = y[8 * SEG[g].group + i]; for (int c = 0; c < 32; c += 4) VS(p + c, vx(VL(p + c), vm(r, VL(d->C[SEG[g].term] + c)))); }
      for (int i = 0; i < ROWS; i++) for (int c = 0; c < 32; c += 8) store8(y[i] + c, map8(&d->inv2, load8(y[i] + c)));
      for (int c = 0; c < 30; c++) { combine(y[0] + CI_(c), 32, a); for (int e = 0; e < 32; e++) { int sh = 1 - (c & 1) + (e & 1); if (sh == 2) for (int i = 5; i >= 0; i--) a[e][i] = a[e][i] << 1 | (i ? a[e][i - 1] >> 63 : 0);
        for (u32 b = bmul(DUAL[c >> 1], 1 << (e >> 1)); b; b &= b - 1) for (int i = 0; i < 6; i++) o[2 * __builtin_ctz(b) + (sh & 1)][i] ^= a[e][i]; } } }
    to_symbols(o, z + k * ZLEN); } }
// Link i of the chain: the least nonce from first on whose challenge has zero grinding bits and is valid. link holds c_(i-1) and rt_i, and gets c_i.
static void next_link(int i, u8* link, u8* w, Chal* c, u64 first) { u8 q[224], d[64]; u32 cv[16], m[16]; query_head(w, q); memcpy(q, QTAG[i - 1], 32); V K[8], A[2][25];
  for (int l = 0; l < 16; l++) link[8 * l] ^= ODD_LINK(i - 1, l);
  if (i == 4) { memcpy(cv, B3IV, 32); for (int b = 0; b < 3; b++) memcpy(m, q + 64 * b, 64), b3c(cv, m, 0, 64, b ? 0 : B3S, cv); for (int k = 0; k < 8; k++) K[k] = _mm512_set1_epi32(cv[k]); }
  for (u64 n = first;; n += 16) { u32 hit = 0xffff;
    if (i == 4) { V x[16], o[8]; for (int h = 0; h < 2; h++) { for (int l = 0; l < 25; l++) A[h][l] = l < 16 ? BQ(((u64*)link)[l]) : ZE; A[h][16] = _mm512_add_epi64(BQ((n + 8 * h) | (CHAIN_PAD ^ ODD(3, H_CHAIN) << 53)), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)); A[h][24] = BQ(ODD(1, H_CHAIN)); kp8(A[h], HR); }
      V ev = _mm512_slli_epi32(IOTA16, 1), od = _mm512_add_epi32(ev, _mm512_set1_epi32(1)); for (int l = 0; l < 4; l++) x[2 * l] = _mm512_permutex2var_epi32(A[0][l], ev, A[1][l]), x[2 * l + 1] = _mm512_permutex2var_epi32(A[0][l], od, A[1][l]), x[8 + l] = x[12 + l] = ZE;
      b3c16(K, x, ZE, 32, B3E | B3R, o, 0); hit = _mm512_testn_epi32_mask(o[0], _mm512_set1_epi32(lax & 1 ? 0 : (1 << GRIND4) - 1)); }
    for (; hit; hit &= hit - 1) { u64 v = n + __builtin_ctz(hit); memcpy(link + 128, &v, 6); h64(H_CHAIN, link, 134, d); memcpy(q + 64 + 32 * i, d, 32);
      if (coin(i, q, c) && (i < 4 || failed == lax)) { memcpy(w + W_STUB + 32 * (i - 1), d, 32); memcpy(w + W_NONCE + 6 * (i - 1), &v, 6); memcpy(link, d, 64); return; } } } }
static double tm_[8]; static u64 first_nonce[5];      // a test starts the search for a nonce elsewhere
// Cheats: 1 a state bit, 11 a coefficient of a quotient; 6, 7, 8 a state bit, with z3, z1 or z2 altered to meet (V0); 9 a coefficient of g; 10 noise on a row;
// 13, 14, 15 a last challenge with no grinding, with a point of lower degree, or with conjugate points; from 256 on, an altered hash (row.h). Returns 0 if an honest prover refuses.
static int prove(const u8* seed_key, const u8* fresh, const u8* x, const Path* p, u8* w, int cheat) { static u8 in[192 + sizeof(Path)]; static Dv d; static Kept k; static u64 g[RK + 104]; static F P[512]; Chal c; u8 link[136];
  if (!rnd) { rnd = big(X_END + 1024); for (int l = 0; l <= RDEP; l++) tree[l] = big((64 << 16 >> l) + 4096); }
  double t = now(), s; odd = cheat & ~255 ? cheat : 0;
#define LAP_(i) (s = now(), tm_[i] += s - t, t = s)
  memcpy(in, "row proof, prover's randomness\0", 32); memcpy(in + 32, seed_key, 32); memcpy(in + 64, fresh, 32); memcpy(in + 96, prover_tag, 32); memcpy(in + 128, row_id, 32); memcpy(in + 160, x, 32); memcpy(in + 192, p, sizeof *p);
  b3(rnd, X_END, in, sizeof in); memcpy(wb, rnd + X_ROWS, sizeof wb); lay_path(p);
  for (int a = 0; a < 128; a++) wb[a < 120 ? R_PAD + a / 15 : R_PAD8][a % 15][0] &= ~1ULL;
  memset(wb[R_PAD8][8], 0, 7 * 32); memset(wb[R_PAD8][23], 0, 7 * 32);      // the components of the last pad row that hold no pad
  { int u0 = __builtin_ctz(TRM); for (int q = 0; q < 4; q++) { u64 e = 0; for (int u = 0; u < 16; u++) if (TRM >> u & 1) e ^= wb[R_MP][2 * u + 1][q]; wb[R_MP][2 * u0 + 1][q] ^= e; } }
  if (cheat == 1 || (cheat >= 6 && cheat <= 8)) wb[R_LANE + fresh[0] % LANES][fresh[1] % 25][fresh[2] % 4] ^= 1ULL << fresh[3] % 64;
  if (!cheat && !satisfied(x)) return 0;
  quotients(); if (cheat == 11) wb[R_Q + fresh[0] % 192][fresh[1] % 30][fresh[2] % 4] ^= 1ULL << fresh[3] % 64;
  memset(w, 0, W_G); memcpy(w, x, 32); memset(g, 0, sizeof g); memcpy(g, rnd + X_U0, 8 * GLEN); coefficients(g); LAP_(0);
  noise = cheat == 10; memcpy(w + W_KEY, rnd + X_KEY, 32); memcpy(link, w + W_KEY, 32); memcpy(link + 32, row_id, 32); commit(link + 64); next_link(1, link, w, &c, first_nonce[1]); LAP_(1);
  pin_message(&c, g); if (cheat == 9) g[fresh[0]] ^= 1; memcpy(w + W_G, g, 8 * GLEN); h64(H_G, g, 8 * GLEN, link + 64); next_link(2, link, w, &c, first_nonce[2]); LAP_(2);
  derive2(x, &c, &d); laurent(&c, &d, P); memcpy(w + W_P, P, 16 * 255); memcpy(w + W_P + 16 * 255, P + 256, 4096); h64(H_P, w + W_P, 16 * PLEN, link + 64); next_link(3, link, w, &c, first_nonce[3]); LAP_(3);
  derive3(&c, &d); u16* z = (u16*)(w + W_Z); combinations(&d, z);
  if (cheat >= 6 && cheat <= 8) { F e = fx(P[255], d.pub), v[32]; static V M[6][16];      // (V0) is off by the error in the constant term
    if (cheat == 6) { e = binary(&d.inv2, e); for (int j = 0; j < 128; j++) z[2 * ZLEN + 2 * j + 1] ^= bit(&e, j) << __builtin_ctz(TRM); }
    else { int k7 = cheat == 7; power_matrices(k7 ? d.p2 : d.p1, M); components_at((u8*)(z + k7 * ZLEN), M, 3, v);      // gate 0 reads component 1 of z1 and component 2 of z2
      e = binary(k7 ? &d.inv1 : &d.inv2, fm(e, finv(k7 ? fx(fm(d.kg[0], v[CI_(2)]), d.gw[1]) : fm(d.kg[0], v[CI_(1)])))); for (int j = 0; j < 128; j++) if (k7) z[2 * j + 1] ^= bit(&e, j); else z[ZLEN + 2 * j] ^= bit(&e, j) << 1; } }
  h64(H_Z, z, 6 * ZLEN, link + 64); LAP_(4); int l0 = lax; lax = cheat >= 13 && cheat <= 15 ? 1 << (cheat - 13) : 0; next_link(4, link, w, &c, first_nonce[4]); lax = l0; LAP_(5);
  for (int s = 0; s < RT; s++) { int q = c.pos[s]; encode_coset(q >> 9); memcpy(w + W_LEAF + s * LEAF, leafbuf[q & 511], LEAF); for (int l = 0; l < RDEP; l++) memcpy(w + W_SIB + 64 * (s * RDEP + l), tree[l] + 64 * ((q >> l) ^ 1), 64); }
  LAP_(6); odd = 0; if (cheat) return 1;
  Kept* kk[8] = {&k, &k, &k, &k, &k, &k, &k, &k}; int ok = coins(w, &c) && !check_algebra(w, &c, &k) && !check_hashes(kk, 0, 0); LAP_(7); return ok; }
