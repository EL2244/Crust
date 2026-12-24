// batch.h: the aggregator's and the validator's sides of the batch proof.
#include "front.h"
static V LamMap[2][2][16], FoldMap[4][2][2][16]; static Map mA, mB, mR; static V Z4;
AI E bcast(F a) { return eb(a); }
AI E maskE(u8 m, E a) { return (E){_mm512_maskz_mov_epi64(m, a.l), _mm512_maskz_mov_epi64(m, a.h)}; }
// Dt for the paths, eight wallets at a time: nu (left + right) at each node, and the sum of nu (child + left)
static void path_entries(void) { E nw[4]; for (int h = 0; h < 4; h++) nw[h] = eb(ch.nw[h]);
  for (int g = 0; g < n / 8; g++) { const V *in = IN + (size_t)g * NCP * 25, *out = OUT + (size_t)g * NCP * 25; Ac u = A0; V l[8], h_[8];
    for (int k = 0; k < NODES; k++) { const E *p = (const E*)(in + 25 * (K_NODE + k)), *o = (const E*)(out + 25 * (k % RDEP ? K_NODE + k - 1 : (k / RDEP + 1) * BLK(LEAF) - 1)); Ac a = A0, b = A0; E nu = eb(ch.nu[k]);
      U_ for (int h = 0; h < 4; h++) mac(&a, ex(p[h], p[4 + h]), nw[h]), mac(&b, ex(p[h], o[h]), nw[h]);
      E x = em(red(a), nu); mac(&u, red(b), nu); l[k & 7] = x.l; h_[k & 7] = x.h; if ((k & 7) == 7) { t8(l); t8(h_); for (int i = 0; i < 8; i++) PD[8 * g + i][k >> 3] = (E){l[i], h_[i]}; } }
    E x = red(u); for (int i = 0; i < 8; i++) PD[8 * g + i][24] = maskE(1, eb(eg(&x, i))); } }
// Wt and Dt of wallet i for everything but the columns. ca, cb: the weights of the two values sent after the cubic sumcheck
static void rest_entries(int i, F ca, F cb, E* W, E* D) { static Sym X[96][2]; static F t[520]; const Kept* k = kept[i]; const u8* w = k->wire; u16 x[RT]; F e = eq0[i], e0 = fm(e, v0w); E ee = eb(e);
  for (int s = 0; s < RT; s++) x[s] = PT[k->pos[s]]; point_powers(x, 96, X);
  for (int b = 0; b < 96; b++) W[E_MSG / 8 + b] = em(over_points(X[b], LamMap), ee), D[E_MSG / 8 + b] = map8(&Tower, message_block(w, 8 * b));
  powers(k->t2, e0, 384, t); for (int b = 0; b < 48; b++) W[E_RD / 8 + b] = load8(t + 8 * b);
  V rev = _mm512_setr_epi64(7, 6, 5, 4, 3, 2, 1, 0); for (int b = 0; b < 32; b++) { E y = W[E_RD / 8 + 31 - b]; W[E_P / 8 + b] = (E){_mm512_permutexvar_epi64(rev, y.l), _mm512_permutexvar_epi64(rev, y.h)}; }
  powers(k->xi, fm(e0, k->xi), 260, t); ep(W + E_P / 8 + 31, 7, t[0]); t[256] = F0; for (int b = 0; b < 32; b++) W[E_P / 8 + 32 + b] = load8(t + 1 + 8 * b);
  for (int b = 0; b < 64; b++) D[E_P / 8 + b] = maskE(b < 63 ? 255 : 127, load8((F*)(w + W_P) + 8 * b));
  powers(k->t1, ca, 384, t); for (int b = 0; b < 48; b++) W[E_A / 8 + b] = load8(t + 8 * b);
  powers(k->t2, cb, 384, t); for (int b = 0; b < 48; b++) W[E_B / 8 + b] = load8(t + 8 * b);
  for (int z = 0; z < 3; z++) for (int b = 0; b < 48; b++) { u64 AL p[8]; VS(p, _mm512_permutexvar_epi8(Z4, VL(w + W_Z + 2 * ZLEN * z + 32 * b))); D[E_A / 8 + 48 * z + b] = planes(map_planes(z == 0 ? &mA : z == 1 ? &mB : &mR, p, 4)); }
  for (int b = 0; b < 24; b++) { u8 m = 0; for (int j = 0; j < 8; j++) m |= (k->pos[(8 * b + j) / RDEP] >> (8 * b + j) % RDEP & 1) << j; W[E_PATH / 8 + b] = maskE(m, ee); D[E_PATH / 8 + b] = PD[i][b]; }
  F u = F0; for (int s = 0; s < RT; s++) u = fx(u, fm(ch.lam[s], emb(*(u64*)(w + W_LEAF + s * LEAF + LEAF - 8)))); W[E_UNIT / 8] = maskE(1, ee); D[E_UNIT / 8] = ex(PD[i][24], maskE(1, eb(u))); }
AI E column_sum(const Kept* a, const Kept* b) { Ac s = A0; for (int h = 0; h < 2; h++) mac(&s, map8(&Tower, column_dot((void*)a->W, (void*)b->D, h)), load8(ch.lam + 8 * h)); return red(s); }
// The first two rounds, from the products of the tables of four wallets. G[3a + b]: the two top bits of i at a, b in {0, 1, infinity}.
static E RW[4][NREST / 8], RD_[4][NREST / 8];
static void first_rounds(F* G) { A3 c[16], q[9]; memset(c, 0, sizeof c); memset(q, 0, sizeof q); F m2 = fs(mu), x[16];
  for (int g = 0; g < n / 4; g++) { for (int a = 0; a < 4; a++) { int i = g + a * (n / 4); rest_entries(i, fm(mu, eqA[i]), fm(m2, eqA[i]), RW[a], RD_[a]); for (int b = 0; b < 4; b++) mc3(c + 4 * a + b, column_sum(kept[i], kept[g + b * (n / 4)]), eb(eq0[i])); }
    for (int e = 0; e < NREST / 8; e++) { E w0 = RW[0][e], w1 = RW[1][e], w2 = RW[2][e], w3 = RW[3][e], d0 = RD_[0][e], d1 = RD_[1][e], d2 = RD_[2][e], d3 = RD_[3][e];
      mc3(q, w0, d0); mc3(q + 1, w1, d1); mc3(q + 3, w2, d2); mc3(q + 6, ex(w0, w2), ex(d0, d2)); mc3(q + 7, ex(w1, w3), ex(d1, d3));
      w0 = ex(w0, w1); d0 = ex(d0, d1); w2 = ex(w2, w3); d2 = ex(d2, d3); mc3(q + 2, w0, d0); mc3(q + 5, w2, d2); mc3(q + 8, ex(w0, w2), ex(d0, d2)); } }
  for (int i = 0; i < 16; i++) x[i] = rd3(c[i]);
  for (int k = 0; k < 9; k++) { G[k] = rd3(q[k]); for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) if ((k / 3 == 2 || (a >> 1 == k / 3 && b >> 1 == k / 3)) && (k % 3 == 2 || ((a & 1) == k % 3 && (b & 1) == k % 3))) G[k] = fx(G[k], x[4 * a + b]); } }
// The tables of four wallets, folded by the first two challenges
static void fold_four(int g, const F* e4) { static Map M[4]; E *W = TW + (size_t)g * (NENT / 8), *D = TD + (size_t)g * (NENT / 8); const Kept* k[4]; F m2 = fs(mu);
  for (int a = 0; a < 4; a++) { int i = g + a * (n / 4); k[a] = kept[i]; E c = eb(fm(e4[a], eq0[i])); for (int b = 0; b < 14; b++) map_byte(M + a, b, em(load8(TB + 8 * b), c)); rest_entries(i, fm(mu, eqA[i]), fm(m2, eqA[i]), RW[a], RD_[a]); }
  for (int r = 0; r < RG; r++) for (int h = 0; h < 2; h++) { V s[16]; E *w = W + 8 * (2 * r + h), *d = D + 8 * (2 * r + h); U_ for (int o = 0; o < 16; o++) s[o] = ZE;
    for (int a = 0; a < 4; a++) for (int p = 0; p < 14; p += 2) { if (p == 8 && (r < 24 || r > 43)) p = 12;      // z1 and z2 read the lanes and their masks only
      V x = k[a]->W[r][h].p[p], y = k[a]->W[r][h].p[p + 1]; const u64 *m = (u64*)M[a].m[p]; U_ for (int o = 0; o < 16; o++) s[o] = vx3(s[o], AF(x, BQ(m[o])), AF(y, BQ(m[16 + o]))); }
    t8(s); t8(s + 8); U_ for (int j = 0; j < 8; j++) w[j] = (E){PB(s[j]), PB(s[8 + j])};
    U_ for (int o = 0; o < 16; o++) s[o] = ZE; for (int a = 0; a < 4; a++) { Sym x = k[a]->D[r][h]; V (*m)[16] = FoldMap[a][h]; U_ for (int o = 0; o < 16; o++) s[o] = vx3(s[o], AF(x.l, m[0][o]), AF(x.h, m[1][o])); }
    t8(s); t8(s + 8); U_ for (int j = 0; j < 8; j++) d[j] = (E){PB(s[j]), PB(s[8 + j])}; }
  E c[4]; for (int a = 0; a < 4; a++) c[a] = eb(e4[a]);
  for (int e = 0; e < NREST / 8; e++) { Ac x = A0, y = A0; U_ for (int a = 0; a < 4; a++) mac(&x, RW[a][e], c[a]), mac(&y, RD_[a][e], c[a]); W[NCOL / 8 + e] = red(x); D[NCOL / 8 + e] = red(y); } }
static size_t part[4];
static size_t batch_prove(const u8* rec, u8* pf, size_t cap) { Tr t; tr_init(&t, pf, cap, 0); start(&t, rec); LAP(3) pc_commit(&t, IN); LAP(4) first_challenge(&t);
  static F *w, *a, *b; if (!w) w = big(3072L * n), a = w + 64 * n, b = a + 64 * n; F m[3], v = F0, pub = F0; V s = ZE; u8 z4[64] = {0}; for (int i = 0; i < 32; i++) z4[i] = 4 * (i & 7) + (i >> 3); Z4 = VL(z4);
  for (int h = 0; h < 2; h++) point_maps(LamMap[h], ch.lam + 8 * h); path_entries();
  for (int i = 0; i < n; i++) { F e = fm(eq0[i], v0w); pub = fx(pub, fm(e, kept[i]->pub)); for (int g = 0; g < 64; g += 4) { V x = vm(BF(e), VL(kept[i]->w + g)), y = VL(kept[i]->a + g), z = VL(kept[i]->b + g); VS(w + 64 * i + g, x); VS(a + 64 * i + g, y); VS(b + 64 * i + g, z); s = vx(s, vm(vm(x, y), z)); } }
  v = vh(s); if (lie == 1 || lie == 4) { memset(&mA, 0, sizeof mA); memset(&mB, 0, sizeof mB); after_products(); map_images(&mR, tR, 4); v = pub;      // the value that makes the linear part true
    for (int i = 0; i < n; i++) { A3 c = {ZE, ZE, ZE}; rest_entries(i, F0, F0, RW[0], RD_[0]); mc3(&c, column_sum(kept[i], kept[i]), eb(eq0[i])); for (int e = 0; e < NREST / 8; e++) mc3(&c, RW[0][e], RD_[0][e]); v = fx(v, rd3(c)); } }
  tr_send(&t, &v, 1); F v2 = v;
  for (int r = 0, h = 32 * n; h; r++, h /= 2) { V c0 = ZE, c2 = ZE, c3 = ZE; if (h < 4) for (int k = 0; k < 3; k++) { F* p = k == 0 ? w : k == 1 ? a : b; F y[2] = {p[h], p[h + 1]}; memset(p + h, 0, 16 * (8 - h)); memcpy(p + 4, y, 16 * h); }
    int st = h < 4 ? 4 : h; for (int i = 0; i < st; i += 4) { V w0 = VL(w + i), dw = vx(w0, VL(w + st + i)), a0 = VL(a + i), a1 = VL(a + st + i), b0 = VL(b + i), b1 = VL(b + st + i), p0 = vm(a0, b0), p2 = vm(vx(a0, a1), vx(b0, b1));
      c0 = vx(c0, vm(w0, p0)); c3 = vx(c3, vm(dw, p2)); c2 = vx3(c2, vm(w0, p2), vm(dw, vx3(p0, p2, vm(a1, b1)))); }
    m[0] = vh(c0); m[1] = vh(c2); m[2] = vh(c3); tr_send(&t, m, 3); rA[r] = tr_ch(&t, 2); v = cubic(v, m, rA[r]); V x = BF(rA[r]);
    for (int k = 0; k < 3; k++) { F* p = k == 0 ? w : k == 1 ? a : b; for (int i = 0; i < st; i += 4) VS(p + i, vx(VL(p + i), vm(x, vx(VL(p + i), VL(p + st + i))))); } }
  m[0] = a[0]; m[1] = b[0]; if (lie == 1 && !fz(w[0])) m[0] = fm(v, finv(fm(w[0], b[0]))); tr_send(&t, m, 2); mu = tr_ch(&t, 1);
  v = fx(fx(v2, pub), fm(mu, fx(m[0], fm(mu, fx(m[1], after_products()))))); map_images(&mA, tA, 4); map_images(&mB, tB, 4); map_images(&mR, tR, 4); LAP(5)
  F G[9], e4[4]; first_rounds(G); m[0] = fx(G[0], G[1]); m[1] = fx(G[6], G[7]); tr_send(&t, m, 2); F x = rw[0] = tr_ch(&t, 1), x2 = fx(x, fs(x)); v = quadratic(v, m, x);
  m[0] = fx(fx(G[0], fm(x, fx(G[0], G[3]))), fm(x2, G[6])); m[1] = fx(fx(G[2], fm(x, fx(G[2], G[5]))), fm(x2, G[8])); tr_send(&t, m, 2); rw[1] = tr_ch(&t, 1); v = quadratic(v, m, rw[1]); LAP(6)
  eqt(rw, 2, e4); for (int k = 0; k < 4; k++) for (int h = 0; h < 2; h++) { F f[8]; for (int j = 0; j < 8; j++) f[j] = fm(e4[k], ch.lam[8 * h + j]); point_maps(FoldMap[k][h], f); }
  const size_t L = NENT / 8;
  for (int r = 2; r <= LN; r++) { int h = n >> (r + 1); A3 c0 = {ZE, ZE, ZE}, c2 = c0; E p = eb(rw[r - 1]);
#define FOLD(T, g) ex(T[(g) * L + e], em(p, ex(T[(g) * L + e], T[((g) + 2 * h + !h) * L + e])))
    if (!h) { for (size_t e = 0; e < L; e++) TW[e] = FOLD(TW, 0), TD[e] = FOLD(TD, 0); break; }
    for (int g = 0; g < h; g++) { if (r == 2) fold_four(g, e4), fold_four(g + h, e4);
      for (size_t e = 0; e < L; e++) { E w0, w1, d0, d1; if (r == 2) w0 = TW[g * L + e], w1 = TW[(g + h) * L + e], d0 = TD[g * L + e], d1 = TD[(g + h) * L + e];
        else TW[g * L + e] = w0 = FOLD(TW, g), TW[(g + h) * L + e] = w1 = FOLD(TW, g + h), TD[g * L + e] = d0 = FOLD(TD, g), TD[(g + h) * L + e] = d1 = FOLD(TD, g + h);
        mc3(&c0, w0, d0); mc3(&c2, ex(w0, w1), ex(d0, d1)); } }
    m[0] = rd3(c0); m[1] = rd3(c2); tr_send(&t, m, 2); rw[r] = tr_ch(&t, 1); v = quadratic(v, m, rw[r]); if (r == 2) LAP(7) }
  static F Wt_[1 << EB], Dt[1 << EB]; static const int at[9][2] = {{0, 0}, {NCOL + E_MSG, V_MSG}, {NCOL + E_P, V_P}, {NCOL + E_A, V_A}, {NCOL + E_B, V_B}, {NCOL + E_RD, V_RD}, {NCOL + E_PATH, V_PATH}, {NCOL + E_UNIT, V_UNIT}, {NENT, 0}};
  memset(Wt_, 0, sizeof Wt_); memset(Dt, 0, sizeof Dt); for (int k = 0; k < 8; k++) for (int e = at[k][0]; e < at[k + 1][0]; e += 8) store8(Wt_ + at[k][1] + e - at[k][0], TW[e / 8]), store8(Dt + at[k][1] + e - at[k][0], TD[e / 8]);
  for (int r = 0, h = 1 << (EB - 1); h; r++, h /= 2) { m[0] = m[1] = F0; for (int i = 0; i < h; i++) m[0] = fx(m[0], fm(Wt_[i], Dt[i])), m[1] = fx(m[1], fm(fx(Wt_[i], Wt_[h + i]), fx(Dt[i], Dt[h + i])));
    tr_send(&t, m, 2); x = rho[r] = tr_ch(&t, 1); v = quadratic(v, m, x); for (int i = 0; i < h; i++) Wt_[i] = fx(Wt_[i], fm(x, fx(Wt_[i], Wt_[h + i]))), Dt[i] = fx(Dt[i], fm(x, fx(Dt[i], Dt[h + i]))); }
  if (lie & 3) Dt[0] = fm(v, finv(Wt_[0])); tr_send(&t, Dt, 1); LAP(8) v = join_fixed(&t, rec, Dt[0], 1); part[0] = t.n; LAP(9)
  static Wt w1, w2; extern int sb_s1; sb_s1 = lie == 3; sb_fold(IN, OUT, rw, Sin, Sout); LAP(10) sb_prove(&t, IN, rw, Sin, Sout, Uin, Uout, v, &w1, &w2); part[1] = t.n; LAP(11) pc_open(&t, IN, &w1, &w2); part[2] = t.n; LAP(12) return t.n; }

// ---- the validator
// The sum over j < N of eq(r, j) a^j, for eight values of a. r[bitpos[k]] belongs to bit k of j.
static E prefix_sum(E a, const F* r, const int* bitpos, int nb, int N) { E lo[10], hi[10], full[11], one = eb(F1), s = E0, p = one; full[0] = one;
  for (int k = 0; k < nb; k++) { E x = eb(r[bitpos[k]]); lo[k] = ex(one, x); hi[k] = em(x, a); if (N >> (k + 1)) full[k + 1] = em(full[k], ex(lo[k], hi[k])); if (k + 1 < nb) a = red((Ac){CL(a.l, a.l, 0), CL(a.l, a.l, 0x11), CL(a.h, a.h, 0), CL(a.h, a.h, 0x11), vx(CL(a.l, a.l, 0), CL(a.h, a.h, 0)), vx(CL(a.l, a.l, 0x11), CL(a.h, a.h, 0x11))}); }
  for (int k = nb - 1; k >= __builtin_ctz(N); k--) if (N >> k & 1) s = ex(s, em(em(p, lo[k]), full[k])), p = em(p, hi[k]); else p = em(p, lo[k]);
  return s; }
static double vt[6]; extern void (*sb_ufold)(const F*, F*, F*);
static int batch_verify(const u8* rec, u8* pf, size_t len) { Tr t; double t0 = now(); if (real < 1 || real > n) return -1; tr_init(&t, pf, len, 1); start(&t, rec); pc_vroot(&t); first_challenge(&t);
  F v, v2, m[3], ab[2], dt, cf = F1; tr_send(&t, &v2, 1); v = v2; for (int r = 0; r < LN + 6; r++) tr_send(&t, m, 3), rA[r] = tr_ch(&t, 2), v = cubic(v, m, rA[r]);
  F end3 = v; tr_send(&t, ab, 2); mu = tr_ch(&t, 1); v = fx(v2, fm(mu, fx(ab[0], fm(mu, fx(ab[1], after_products())))));      // the sum of pub joins later, with the factor cf
  for (int r = 0; r < LN + EB; r++) { tr_send(&t, m, 2); F x = tr_ch(&t, 1); if (r < LN) rw[r] = x; else rho[r - LN] = x; v = quadratic(v, m, x); cf = fm(cf, x); }
  tr_send(&t, &dt, 1); F claim = join_fixed(&t, rec, dt, 0); if (t.bad) return -1;
  static V AM[2][2][16]; static u64 AL BR[3][RG][24]; static F as[16], br[ROWS + 8], sel[RT][2][64], *eqw; static Dv d; static Blk W[RG][2]; static Sym X[12][2]; if (!eqw) eqw = big(16 * n); eqt(rw, LN, eqw);
  static const int rowbit[9] = {13, 12, 11, 6, 5, 4, 3, 2, 1}, low[10] = {13, 12, 11, 10, 9, 8, 7, 6, 5, 4}; F top = fx(F1, rho[0]), e5[32], e3[8], e6[64];
  eqt(rho + 7, 4, as); eqt(rho + 1, 6, e6); eqt(rho + 11, 3, e3); eqt(rho, 5, e5); for (int h = 0; h < 2; h++) point_maps(AM[h], as + 8 * h);
  for (int k = 0; k < 3; k++) for (int g = 0; g < RG; g++) { F y[8]; for (int j = 0; j < 8; j++) y[j] = lm_ap(&to_tower, fm(fm(e6[g], e3[j]), fm(top, TB[64 + 16 * k]))); E AL p = planes(load8(y)); u64* q = (u64*)&p;
    for (int c = 0; c < 8; c++) BR[k][g][3 * c] = q[2 * c], BR[k][g][3 * c + 1] = q[2 * c] ^ q[2 * c + 1], BR[k][g][3 * c + 2] = q[2 * c + 1]; }
  for (int s = 0; s < RT; s++) for (int h = 0; h < 2; h++) for (int j = 1; j < 64; j++) sel[s][h][j] = fx(sel[s][h][j & (j - 1)], eqe[V_PATH + RDEP * s + 6 * h + __builtin_ctz(j)]);
  double t1 = now(); F wt = F0, w3 = F0, pub = F0, kw[64], m2 = fs(mu), fmsg = fx(e5[V_MSG >> 9], e5[(V_MSG >> 9) + 1]);
  for (int i = 0; i < n; i++) { const u8* r = rec + REC * (i < real ? i : 0); Chal c; u16 x[RT]; if (!coins(r, &c)) return -2; derive2(r, &c, &d); derive3(&c, &d); for (int s = 0; s < RT; s++) x[s] = PT[c.pos[s]];
    binary_values(&d, x, W); point_powers(x, 12, X); Ac u = A0;
    for (int h = 0; h < 2; h++) { V a[24], p[16]; U_ for (int j = 0; j < 24; j++) a[j] = ZE;
      for (int k = 0; k < 3; k++) for (int g = k < 2 ? 24 : 0; g < (k < 2 ? 44 : RG); g++) { V l = W[g][h].p[8 + 2 * k], y = W[g][h].p[9 + 2 * k], s = vx(l, y); const u64* b = BR[k][g];
        U_ for (int j = 0; j < 24; j += 3) a[j] = vx(a[j], GMU(BQ(b[j]), l)), a[j + 1] = vx(a[j + 1], GMU(BQ(b[j + 1]), s)), a[j + 2] = vx(a[j + 2], GMU(BQ(b[j + 2]), y)); }
      U_ for (int j = 0; j < 8; j++) { V l, y; FIN(a[3 * j], a[3 * j + 1], a[3 * j + 2], l, y) p[2 * j] = PB(l); p[2 * j + 1] = PB(y); }
      mac(&u, map8(&Tower, (E){PB(sum_words(p)), PB(sum_words(p + 8))}), load8(as + 8 * h));
      mac(&u, em(prefix_sum(map8(&Tower, (E){_mm512_cvtepu16_epi64(ld(x + 8 * h)), ZE}), rho, low, 10, ZLEN), load8(ch.lam + 8 * h)), eb(fmsg)); }
    Ac g = A0; for (int J = 0; J < 12; J++) mac(&g, em(map8(&Tower, (E){VL(c.y + 8 * J), ZE}), prefix_sum(map8(&Tower, (E){VL(c.al + 8 * J), ZE}), rho, rowbit, 9, ROWS)), over_points(X[J], AM));
    mac(&u, red(g), eb(top)); F y = fx(eh(red(u)), eqe[V_UNIT]), th[8] = {d.t1, d.t2}; for (int s = 0; s < RT; s++) y = fx(y, fx(sel[s][0][c.pos[s] & 63], sel[s][1][c.pos[s] >> 6 & 63]));
    store8(th, prefix_sum(load8(th), rho, low, 9, 384)); E xe = eb(c.xi), p1 = prefix_sum(xe, rho, low, 9, 255), p2 = prefix_sum(xe, rho, low, 9, 511); F lo = eg(&p1, 0), all = eg(&p2, 0);
    y = fx(y, fm(v0w, fx(fm(e5[V_P >> 9], fx(fm(d.p2[255], lo), fm(d.p2[254], fx(lo, all)))), fm(e5[V_RD >> 9], th[1]))));
    wt = fx(wt, fm(eqw[i], fx(fm(eq0[i], y), fm(eqA[i], fx(fm(fm(mu, e5[V_A >> 9]), th[0]), fm(fm(m2, e5[V_B >> 9]), th[1]))))));
    gate_weights(&d, kw); F e = fm(eq0[i], v0w); w3 = fx(w3, fm(fm(e, eqA[i]), fdot(kw, eqg, 64))); pub = fx(pub, fm(e, d.pub)); }
  double t2 = now(); if (!(ablate & 16) && !fe(fm(w3, fm(ab[0], ab[1])), end3)) return -6; if (!(ablate & 32) && !fe(fm(wt, dt), fx(v, fm(cf, pub)))) return -7;
  static Wt w1, w2; static F s1[1600], s2[1600]; sb_ufold = fold_hook; if (!sb_verify(&t, rw, 0, 0, claim, &w1, s1, &w2, s2)) return -3; double t3 = now(); if (!pc_verify(&t, &w1, s1, &w2, s2)) return -4;
  vt[0] = t1 - t0; vt[1] = t2 - t1; vt[2] = t3 - t2; vt[3] = now() - t3; return !t.bad && t.n == len ? 1 : -5; }
