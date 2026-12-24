// weights.h: the path statement, Coins, and everything that a verifier derives from a wallet's challenges.
#include "row.h"

typedef struct { u64 y[96], al[96]; F zeta, tau, kap, gam, v1, v2, xi; u16 pos[RT]; } Chal;      // v1, v2: the tuple vartheta
static u8 row_id[32], QTAG[4][32];
static F ETA[LANES], CJ[LANES];
#define PATH_PAD(l) ((l) == 8 ? 0x1f00ULL | H_PATH : (l) == 20 ? 1ULL << 63 : 0)      // lanes 8..24 of a call of the statement (TurboSHAKE128)

// ---- Coins. Query i is G(tag_i, id, x, d_1 .. d_i). Eight bytes hold the grinding bits, and the rest the challenge.
// Tests: lax switches off tests of round 4 (1 grinding, 2 degree 16, 4 not conjugate), failed tells which fail, and plant puts in an invalid challenge.
static int lax, failed, plant;
static int coin(int i, const u8* q, Chal* c) {
  u8 AL o[8 + 16 * (RR + 1) + 64];
  if (i == 1) { b3(o, 8 + 16 * (RR + 1), q, 128); memset(c->y, 0, sizeof c->y * 2); memcpy(c->y, o + 8, 8 * (RR + 1)); memcpy(c->al, o + 8 + 8 * (RR + 1), 8 * (RR + 1)); return 1; }
  if (i == 2) { b3(o, 104, q, 160); memcpy(&c->zeta, o + 8, 96); if (plant == 1) c->tau = F0; if (plant == 2) c->zeta = WF[300]; return !fz(c->tau) && !fe(fsn(c->zeta, 16), c->zeta); }
  if (i == 3) { b3(o, 24, q, 192); c->xi = ld(o + 8); if (plant == 3) c->xi = TB[40]; if (plant == 4) c->xi = fm(TB[40], finv(c->tau)); return !in_k64(c->xi) && !in_k64(fm(c->tau, c->xi)); }
  b3(o, 8 + 2 * RT, q, 224); failed = !!(*(u64*)o & ((1 << GRIND4) - 1));
  for (int s = 0; s < RT; s++) { int p = c->pos[s] = 4096 * s + (((u16*)o)[4 + s] & 4095); failed |= p > 255 ? 0 : p ? 2 : 8; for (int t = 0; t < s; t++) failed |= 4 * (CLS[p] == CLS[c->pos[t]]); }
  return !(failed & ~lax);
}
static void query_head(const u8* rec, u8* q) { memcpy(q + 32, row_id, 32); memcpy(q + 64, rec, REC); }
static int coins(const u8* rec, Chal* c) { u8 q[224]; query_head(rec, q); for (int i = 1; i <= 4; i++) { memcpy(q, QTAG[i - 1], 32); if (!coin(i, q, c)) return 0; } return 1; }

// ---- The weights Omega_ic(xi) are a sum of eleven terms R_i C_c. Term 0 is the multiplier 1, for z1 and z2, and terms 12, 13 give the minimal polynomials.
enum { T_ONE, T_SELF, T_NEXT, T_OUT, T_QUOT, T_PAD, T_PAD8, T_CHILD, T_LEFT, T_IN, T_WIRE, T_LAST, T_MIN1, T_MIN2, TERMS = 16 };
typedef struct { int term, group, n, at; } Seg;      // rows 8 group .. 8 (group + n) - 1, with R from at on
static const Seg SEG[11] = {{T_QUOT, 0, 24, 0}, {T_SELF, 24, 20, 192}, {T_NEXT, 25, 19, 352}, {T_LEFT, 24, 2, 504}, {T_IN, 24, 2, 520}, {T_WIRE, 24, 7, 536},
  {T_OUT, 44, 2, 592}, {T_CHILD, 44, 2, 608}, {T_LAST, 45, 1, 624}, {T_PAD8, 45, 1, 632}, {T_PAD, 46, 1, 640}};
#define CI_(c) (16 * ((c) & 1) + ((c) >> 1))      // components are kept in the order (p, u)
typedef struct {
  F t1, t2, Z, pub, p1[384], p2[384], px[260], pv[256], L[160], kg[32], gw[32];      // theta_1, theta_2 and powers; of xi, vartheta_2; kappa_g; xi gamma^(c+1)
  F R[648], C[TERMS][32]; u128 m1, m2; Map inv1, inv2;                              // y to the bits of [y] at theta_1, theta_2
} Dv;

static u128 min_poly(const F* p) {      // Berlekamp-Massey on the lowest bits of the powers; the coefficients below the leading one
  u128 C = 0, T = 1, w = 0, m = 0; int L = 0;
  for (int n = 0; n < 256; n++) { u64 s = p[n][0] & 1; u128 a = C & w, t = C; u64 d = s ^ __builtin_parityll((u64)a ^ (u64)(a >> 64));
    C ^= T & -(u128)d; if (d && 2 * L <= n) L = n + 1 - L, T = t << 1 | 1; else T <<= 1; w = w << 1 | s; }
  for (int i = 0; i < 128; i++) m |= (C >> (127 - i) & 1) << i;
  return m;
}
// The dual basis of 1, theta, .. is given by the coefficients of m(T)/(T + theta), divided by m'(theta)
static void dual_maps(Dv* d) {
  F a[2][128], r[128], s[2]; V th = _mm512_inserti32x4(BF(d->t1), d->t2, 1), x = BF(F1);
  for (int b = 127; b >= 0; b--) { a[0][b] = _mm512_castsi512_si128(x); a[1][b] = _mm512_extracti32x4_epi32(x, 1); x = vx(vm(x, th), _mm512_setr_epi64(d->m1 >> b & 1, 0, d->m2 >> b & 1, 0, 0, 0, 0, 0)); }
  s[0] = fdot(a[0], d->p1, 128); s[1] = fdot(a[1], d->p2, 128); F i = finv(fm(s[0], s[1]));
  for (int k = 0; k < 2; k++) { E e = eb(fm(i, s[!k])); for (int b = 0; b < 128; b += 8) store8(r + b, map8(&Gram, em(load8(a[k] + b), e))); map_rows(k ? &d->inv2 : &d->inv1, r); }
}
// h = the transpose of theta^-1 + 1 on column sums, applied to t^z in column 0. A[x][z] = sum of xi^z' h[x][z'] over z' < z; A[5] is for t^z itself.
static void theta_sums(F t, const Dv* d, F (*A)[68]) {
  F AL c[5][192], e[5][192], tz[68]; powers(t, F1, 64, tz); tz[64] = tz[0]; memset(c, 0, sizeof c);
  memcpy(c[4], tz, 1024); memcpy(c[1], tz + 1, 1024);
  for (int i = 0; i < 7; i++) { int s = i < 6 ? (1 << i) % 5 : 2, r = i < 6 ? 1 << i : 0; F (*a)[192] = i & 1 ? e : c, (*b)[192] = i & 1 ? c : e;
    for (int x = 0; x < 5; x++) memcpy(a[x] + 64, a[x], 1024);
    for (int x = 0; x < 5; x++) for (int z = 0; z < 64; z += 4) VS(b[x] + z, vx3(VL(a[x] + z), VL(a[(x + s) % 5] + z), VL(a[(x + 5 - s) % 5] + z + r))); }
  for (int x = 0; x < 6; x++) { F* h = x < 5 ? e[x] : tz; for (int z = 0; z < 64; z += 4) VS(h + z, vm(VL(h + z), VL(d->px + z)));
    A[x][0] = F0; for (int z = 0; z < 64; z++) A[x][z + 1] = fx(A[x][z], h[z]); }
}
// C_c = f times the sum over z of xi^z (L^-T u)(c, z), for u(g, z) = k_g t^z
static void through_inverse(const F* k, F (*A)[68], const Dv* d, F f, F* C) {
  F kb[5], tot[5]; for (int x = 0; x < 5; x++) kb[x] = fx(fx(fx(k[x], k[x + 5]), fx(k[x + 10], k[x + 15])), k[x + 20]);
  for (int x = 0; x < 5; x++) { tot[x] = F0; for (int w = 0; w < 5; w++) tot[x] = fx(tot[x], fm(kb[w], A[(x + 5 - w) % 5][64])); }
  for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++) { int g = x + 5 * y, r = RHO[g]; F lo = fm(k[g], A[5][64 - r]), all = fx(tot[x], fm(k[g], A[5][64]));
    for (int w = 0; w < 5; w++) lo = fx(lo, fm(kb[w], A[(x + 5 - w) % 5][64 - r]));
    C[CI_(PIx(x, y))] = fm(f, fx(fm(d->px[r], lo), fm(d->p2[64 - r], fx(lo, all)))); }
}
// What round 2 fixes: Lagrange weights, kappa_g, powers of vartheta_2, pub
static void derive2(const u8* x, const Chal* c, Dv* d) {
  V pre[39], a = BF(F1), b = a, z = BF(c->zeta); F t[4];
  for (int i = 0; i < 39; i++) pre[i] = a, a = vm(a, vx(z, VL(ETA + 4 * i)));
  VS(t, a); F u = fm(t[0], t[1]), w = fm(t[2], t[3]), o[4] = {fm(t[1], w), fm(t[0], w), fm(u, t[3]), fm(u, t[2])}; d->Z = fm(u, w); b = VL(o);
  for (int i = 38; i >= 0; i--) VS(d->L + 4 * i, vm(vm(pre[i], VL(CJ + 4 * i)), b)), b = vm(b, vx(z, VL(ETA + 4 * i)));
  memset(d->L + LANES, 0, 64); F k2 = fs(c->kap); for (int g = 0; g < 32; g++) d->kg[g] = fm(g < 16 ? c->kap : k2, TB[g & 15]);
  powers(c->v2, F1, 256, d->pv); F tp[7], s = F0; tp[0] = F1; t[0] = c->tau; for (int i = 1; i < 7; i++) tp[i] = fm(tp[i - 1], t[0]), t[0] = fs(t[0]);      // tau^(2^i - 1); t[0] = tau^64
  for (int r = 0; r < 12; r++) { F l = F0, k = F0; for (int G = 0; G < GROUPS; G++) l = fx(l, d->L[13 * r + G]); for (int i = 0; i < 7; i++) if (RC[12 + r] >> ((1 << i) - 1) & 1) k = fx(k, tp[i]); s = fx(s, fm(l, k)); }
  d->pub = fm(fm(s, d->kg[0]), geom(t[0], 2));
  F v256 = fm(d->pv[255], c->v2), v512 = fs(v256), pad = fm(fm(fs(v512), v256), d->pv[63]), p = c->v1; s = F0;      // bit 1343
  for (int i = 0; i < 16; i++) if (PATH_PAD(8) >> i & 1) pad = fx(pad, fm(v512, d->pv[i]));
  for (int i = 0; i < CALLS; i++) s = fx(s, p), p = fm(p, c->v1);
  u = F0; for (int e = 0; e < 256; e++) u = fx(u, _mm_and_si128(d->pv[e], _mm_set1_epi32(-bit(x, e))));
  d->pub = fx(d->pub, fx(fm(s, pad), fm(p, u)));
}
// What round 3 adds: the powers, the minimal polynomials and the terms
static void derive3(const Chal* c, Dv* d) {
  d->t1 = fm(c->tau, c->xi); d->t2 = finv(c->xi); powers(d->t1, F1, 384, d->p1); powers(d->t2, F1, 384, d->p2); powers(c->xi, F1, 260, d->px);
  d->m1 = min_poly(d->p1); d->m2 = min_poly(d->p2); dual_maps(d); powers(c->gam, fm(c->xi, c->gam), 32, d->gw);
  memset(d->R, 0, sizeof d->R + sizeof d->C); F (*C)[32] = d->C, *R = d->R, *L = d->L, *kg = d->kg, k[25], A[6][68], pz[32], pv1[56];
  F s64 = geom(d->t1, 6), s4 = geom(d->p1[64], 2), sg = fm(s64, s4), t64 = fsn(c->tau, 6), vxi = fm(c->v2, c->xi), g64 = geom(vxi, 6);
  powers(c->zeta, F1, 32, pz); powers(c->v1, c->v1, 56, pv1);
  for (int g = 0; g < 25; g++) C[T_SELF][CI_(g)] = fm(sg, fx(kg[g], kg[NEXT(g, 3)])), C[T_OUT][CI_(g)] = fm(sg, kg[g]);
  for (int i = 0; i < 30; i++) { C[T_QUOT][CI_(i)] = fm(sg, pz[i]); C[T_PAD][CI_(i)] = i < 15 ? xp(i) : fm(xp(i - 15), d->px[256]); if (i % 15 < 8) C[T_PAD8][CI_(i)] = C[T_PAD][CI_(i)]; }
  theta_sums(c->tau, d, A); through_inverse(kg, A, d, s4, C[T_NEXT]);
  memset(k, 0, sizeof k); k[0] = kg[C_SEL]; for (int g = 1; g < 4; g++) k[g] = fm(k[g - 1], t64); through_inverse(k, A, d, F1, C[T_LEFT]);
  for (int g = 0; g < 4; g++) C[T_CHILD][CI_(g)] = fm(k[g], s64), C[T_LAST][CI_(g)] = fm(d->pv[64 * g], g64);
  F v256 = fm(d->pv[255], c->v2), w = fs(v256); for (int g = 0; g < 25; g++) { k[g] = g < 8 ? d->pv[64 * (g & 3)] : fm(w, d->pv[64 * (g & 3)]); if (g > 8 && g % 4 == 3) w = fm(w, v256); }
  theta_sums(c->v2, d, A); through_inverse(k, A, d, F1, C[T_IN]);
  w = fm(g64, geom(fsn(vxi, 6), 2)); C[T_WIRE][CI_(C_SUM)] = w; C[T_WIRE][CI_(C_SEL)] = fm(v256, fx(w, geom(c->v2, 8)));
  F z30[8]; powers(pz[30], d->Z, 8, z30); for (int g = 0; g < 32; g++) for (int a = 0; a < 6; a++) R[6 * g + a] = fm(kg[g], z30[a]);
  memcpy(R + 192, L, 16 * LANES); memcpy(R + 352 + 5, L, 16 * 143); memcpy(R + 592, L + 143, 16 * 13);
  for (int n = 0; n < CALLS; n++) { int G = n >> 2, q = n & 3; F xq = d->px[64 * q];
    if (n) R[504 + G] = fx(R[504 + G], fm(L[MUX(n)], xq)); R[520 + G] = fx(R[520 + G], fm(pv1[n], xq)); R[536 + MUX(n)] = pv1[n];
    if (n + 1 < CALLS) R[608 + G] = fx(R[608 + G], fm(L[MUX(n + 1)], xq)); }
  R[624 + 4] = fm(pv1[CALLS], d->px[192]); R[632 + 7] = xp(120); for (int i = 0; i < 8; i++) R[640 + i] = xp(15 * i);
}
static void weights_init(void) {
  field_init();
  for (int l = 0; l < LANES; l++) { u32 s = 0; for (int i = 0; i < LANES; i++) if (i != l) s += LG[PT[i ^ l]]; CJ[l] = emb(EX[65535 - s % 65535]); ETA[l] = WF[l]; }
  // id names the relation, the layout, all parameters, the nonce rule and the validity tests
  char s[1024]; int n = sprintf(s, "row proof; path of %d calls of TurboSHAKE128, role %d, selector gate; gates %d, glue monomials v1^(c+1) v2^e; rows Q lanes N1 N2 M1 M2 out M3 M' pads; "
    "m %d r %d t %d depth %d rows %d lanes %d slots %d; h rounds %d; grinding 0 0 0 %d; least nonce; tau nonzero, zeta outside B, theta of degree 128, points of degree 16, not conjugate",
    CALLS, H_PATH, GATES, RM, RR, RT, RDEP, ROWS, LANES, SLOTS, HR, GRIND4); b3(row_id, 32, s, n);
  for (int i = 0; i < 4; i++) sprintf((char*)QTAG[i], "row proof, challenge %d", i + 1);
}
