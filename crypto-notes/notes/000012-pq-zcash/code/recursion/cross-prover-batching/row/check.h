// check.h: the algebraic part of Check, and Check for one proof.
#include "multipliers.h"
typedef struct { V l, h; } Sym;      // a block of symbols
static int skip;                     // tests switch checks off: 1 g, 2 z1, 4 z2, 8 z3, 16 (V0), 32 hashes; lax does so for Coins
static V EVEN, ODD, QIDX[4];
static void check_init(void) { weights_init(); u8 p[6][64];
  for (int i = 0; i < 64; i++) { p[0][i] = 2 * i; p[1][i] = 2 * i + 1; for (int q = 0; q < 4; q++) p[2 + q][i] = 4 * (((i & ~7) + 7 - (i & 7)) & 31) + q; }
  EVEN = VL(p[0]); ODD = VL(p[1]); for (int q = 0; q < 4; q++) QIDX[q] = VL(p[2 + q]); }

// The opened columns as blocks
static void columns(const u8* w, Sym (*D)[2]) {
  for (int h = 0; h < 2; h++) for (int r = 0; r < 6; r++) { V l[8], g[8];
    U_ for (int s = 0; s < 8; s++) { const u8* p = w + W_LEAF + (8 * h + s) * LEAF + 32 + 128 * r; V a = VL(p), b = VL(p + 64); l[s] = _mm512_permutex2var_epi8(a, EVEN, b); g[s] = _mm512_permutex2var_epi8(a, ODD, b); }
    t8(l); t8(g); U_ for (int i = 0; i < 8; i++) if (8 * r + i < RG) D[8 * r + i][h] = (Sym){l[i], g[i]}; }
}
// x^n for n < 8 blocks: word s, byte n mod 8
static void point_powers(const u16* x, int blocks, Sym (*X)[2]) {
  for (int h = 0; h < 2; h++) { u8 AL l[64], g[64]; u16 e[8];
    for (int s = 0; s < 8; s++) { u32 a = LG[x[8 * h + s]]; for (int k = 0; k < 8; k++) { u16 y = EX[a * k % 65535]; l[8 * s + k] = y; g[8 * s + k] = y >> 8; } e[s] = EX[a * 8 % 65535]; }
    B3 y = b3of(VL(l), VL(g)), m = b3words(e); for (int n = 0; n < blocks; n++) X[n][h] = (Sym){y.l, y.h}, y = b3mul(y, m); }
}
// Coefficient n of g, z1, z2, z3 as the tower coordinates of one element of F
AI E message_block(const u8* w, int n) { const u8* z = w + W_Z + 2 * n;
  V g = _mm512_maskz_loadu_epi64(n + 8 <= GLEN ? 255 : n < GLEN ? (1 << (GLEN - n)) - 1 : 0, w + W_G + 8 * n);
  return (E){g, vx3(_mm512_cvtepu16_epi64(ld(z)), _mm512_slli_epi64(_mm512_cvtepu16_epi64(ld(z + 2 * ZLEN)), 16), _mm512_slli_epi64(_mm512_cvtepu16_epi64(ld(z + 4 * ZLEN)), 32))}; }
#define MAC7(a, WP, d) { V dl = (d).l, dh = (d).h, ds = vx(dl, dh); U_ for (int v = 0; v < 7; v++) { V x = WP(2 * v), y = WP(2 * v + 1); \
  a[3 * v] = vx(a[3 * v], GMU(x, dl)); a[3 * v + 1] = vx(a[3 * v + 1], GMU(vx(x, y), ds)); a[3 * v + 2] = vx(a[3 * v + 2], GMU(y, dh)); } }
// The sums over rows, as the tower coordinates of eight elements, one for each point
AI E close7(const V* a) { V p[16]; U_ for (int v = 0; v < 7; v++) { V l, h; FIN(a[3 * v], a[3 * v + 1], a[3 * v + 2], l, h) p[2 * v] = PB(l); p[2 * v + 1] = PB(h); } p[14] = p[15] = ZE;
  return (E){PB(sum_words(p)), PB(sum_words(p + 8))}; }
AI E column_dot(Blk (*W)[2], Sym (*D)[2], int h) { V a[21]; U_ for (int i = 0; i < 21; i++) a[i] = ZE;
#define WP(i) W[g][h].p[i]
  for (int g = 0; g < RG; g++) MAC7(a, WP, D[g][h])
#undef WP
  return close7(a); }
// val[16 p + u] = component (p, u) of z at theta, for the parities in ps. M: the matrices of 64 powers at a time.
static void power_matrices(const F* p, V (*M)[16]) {
  for (int w = 0; w < 6; w++) { V* a = M[w]; U_ for (int b = 0; b < 8; b++) { E e = load8(p + 64 * w + 8 * b); a[b] = TRN(_mm512_permutexvar_epi8(PMR, e.l)); a[8 + b] = TRN(_mm512_permutexvar_epi8(PMR, e.h)); } t8(a); t8(a + 8); } }
static void components_at(const u8* z, V (*M)[16], int ps, F* val) {
  for (int q = 0; q < 4; q++) if (ps >> (q >> 1) & 1) { V a[16]; U_ for (int o = 0; o < 16; o++) a[o] = ZE;
    for (int w = 0; w < 6; w++) { const u8* p = z + 256 * w;
      V x = AF(BQ(0x8040201008040201ULL), _mm512_mask_blend_epi64(0xf0, _mm512_permutex2var_epi8(VL(p), QIDX[q], VL(p + 64)), _mm512_permutex2var_epi8(VL(p + 128), QIDX[q], VL(p + 192))));
      U_ for (int o = 0; o < 16; o++) a[o] = vx(a[o], AF(x, M[w][o])); }
    store8(val + 8 * q, (E){PB(sum_words(a)), PB(sum_words(a + 8))}); } }
// The weight of sent coefficient i of P: exponents -255 .. -1, then 1 .. 256
static void p_weights(const Dv* d, F c, F* o) { V k = BF(c); for (int i = 0; i < 256; i += 4) VS(o + i, vm(k, _mm512_shuffle_i64x2(VL(d->p2 + 252 - i), VL(d->p2 + 252 - i), 0x1b)));
  for (int i = 0; i < 256; i += 4) VS(o + 255 + i, vm(k, VL(d->px + 1 + i))); o[511] = F0; }

// What the aggregator keeps of a wallet proof
typedef struct { Blk W[RG][2]; Sym D[RG][2]; F w[64], a[64], b[64], t1, xi, t2, pub; u16 pos[RT]; const u8* wire; } Kept;
// The 52 products of (V0): the gates, then the terms in gamma as products with 1
static void gate_weights(const Dv* d, F* w) { memset(w, 0, 1024); memcpy(w, d->kg, 16 * GATES); memcpy(w + 32, d->gw, 16 * GATES); }
#define READ_A(g) ((g) < 25 ? NEXT(g, 1) : C_SEL)
#define READ_B(g) ((g) < 25 ? NEXT(g, 2) : C_SUM)
// Returns 0 if the four identities hold at every point and (V0) holds, and otherwise the mask of what fails
static int check_algebra(const u8* w, const Chal* c, Kept* k) {
  static Dv d; static Sym X[96][2]; static V M[6][16]; static F pw[516]; u16 x[RT]; F v[32]; int bad = 0;
  derive2(w, c, &d); derive3(c, &d); for (int s = 0; s < RT; s++) x[s] = PT[c->pos[s]];
  power_matrices(d.p1, M); components_at(w + W_Z, M, 3, v); memset(k->a, 0, 2048); for (int g = 0; g < GATES; g++) k->a[g] = v[CI_(READ_A(g))], k->a[32 + g] = v[CI_(g)];
  power_matrices(d.p2, M); components_at(w + W_Z + 2 * ZLEN, M, 3, v); for (int g = 0; g < GATES; g++) k->b[g] = v[CI_(READ_B(g))], k->b[32 + g] = F1;
  components_at(w + W_Z + 4 * ZLEN, M, 2, v); gate_weights(&d, k->w); p_weights(&d, F1, pw);
  F e = fx(d.pub, fdot((F*)(w + W_P), pw, 512)); for (int u = 0; u < 16; u++) if (TRM >> u & 1) e = fx(e, v[16 + u]);
  V t = ZE; for (int g = 0; g < 64; g += 4) t = vx(t, vm(vm(VL(k->w + g), VL(k->a + g)), VL(k->b + g))); if (!fe(e, vh(t))) bad |= 16;
  k->t1 = d.t1; k->t2 = d.t2; k->xi = c->xi; k->pub = d.pub; memcpy(k->pos, c->pos, 2 * RT); k->wire = w; if (bad & ~skip) return bad;
  pin_table(c); pin_values(x, k->W); binary_values(&d, x, k->W); columns(w, k->D); point_powers(x, 96, X);
  static u64 AL mp[96][16]; for (int n = 0; n < 96; n++) *(E*)mp[n] = planes(message_block(w, 8 * n));
  for (int h = 0; h < 2; h++) { V a[21]; U_ for (int i = 0; i < 21; i++) a[i] = ZE;
#define WP(i) BQ(mp[n][i])
    for (int n = 0; n < 96; n++) MAC7(a, WP, X[n][h])
#undef WP
    E r = ex(close7(a), column_dot(k->W, k->D, h)); r.l = vx(r.l, _mm512_i64gather_epi64(_mm512_mullo_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), BQ(LEAF)), w + W_LEAF + 8 * h * LEAF + LEAF - 8, 1));
    if (_mm512_test_epi64_mask(r.l, r.l)) bad |= 1; for (int i = 0; i < 3; i++) if (_mm512_test_epi64_mask(r.h, BQ(0xffffULL << 16 * i))) bad |= 2 << i; }
  return bad & ~skip;
}
// The hashes of Check for eight proofs at once. Writes the inputs and outputs of all calls, and returns the mask of proofs that fail.
static int check_hashes(Kept* const* k, V* in, V* out) {
  static V tw[RWIRE / 8 + 16]; V d[8], nd[16], rt[2 * RT][8], link[16], df = ZE;
  for (int i = 0; i < RWIRE / 8; i += 8) { V a[8]; U_ for (int j = 0; j < 8; j++) a[j] = VL(k[j]->wire + 8 * i); t8(a); U_ for (int j = 0; j < 8; j++) tw[i + j] = a[j]; }
#define IO_(c) in ? in + 25 * (c) : 0, in ? out + 25 * (c) : 0
  for (int s = 0; s < RT; s++) { h64x8(H_LEAF, tw + (W_LEAF + s * LEAF) / 8, LEAF / 8, IO_(K_LEAF + s * BLK(LEAF)), d);
    for (int l = 0; l < RDEP; l++) { u8 m = 0; for (int j = 0; j < 8; j++) m |= (k[j]->pos[s] >> l & 1) << j; const V* sb = tw + W_SIB / 8 + 8 * (s * RDEP + l);
      U_ for (int i = 0; i < 8; i++) nd[i] = _mm512_mask_blend_epi64(m, d[i], sb[i]), nd[8 + i] = _mm512_mask_blend_epi64(m, sb[i], d[i]);
      h64x8(H_NODE, nd, 16, IO_(K_NODE + s * RDEP + l), l < RDEP - 1 ? d : rt[s]); } }
  for (int i = 0; i < RT - 1; i++) h64x8(H_TOP, rt[2 * i], 16, IO_(K_TOP + i), rt[RT + i]);      // node RT + i has children 2i and 2i + 1
  for (int i = 0; i < 4; i++) link[i] = tw[W_KEY / 8 + i], link[4 + i] = BQ(((u64*)row_id)[i]);
  for (int r = 0; r < 4; r++) { V A[25];
    if (!r) memcpy(link + 8, rt[2 * RT - 2], 512); else h64x8(H_G + r - 1, tw + (r == 1 ? W_G : r == 2 ? W_P : W_Z) / 8, (r == 1 ? 8 * GLEN : r == 2 ? 16 * PLEN : 6 * ZLEN) / 8, IO_(r == 1 ? K_G : r == 2 ? K_P : K_Z), link + 8);
    for (int i = 0; i < 16; i++) A[i] = vx(link[i], BQ(ODD_LINK(r, i))); for (int j = 0; j < 8; j++) { u64 n = 0; memcpy(&n, k[j]->wire + W_NONCE + 6 * r, 6); ((u64*)(A + 16))[j] = n | (CHAIN_PAD ^ ODD(3, H_CHAIN) << 53); } for (int i = 17; i < 25; i++) A[i] = ZE;
    A[24] = BQ(ODD(1, H_CHAIN));
    if (in) memcpy(in + 25 * (K_CHAIN + r), A, 1600); kp8(A, HR); if (in) memcpy(out + 25 * (K_CHAIN + r), A, 1600); memcpy(link, A, 512);
    for (int i = 0; i < 4; i++) df = _mm512_ternarylogic_epi64(df, A[i], tw[W_STUB / 8 + 4 * r + i], 0xf6); }
  return skip & 32 ? 0 : _mm512_test_epi64_mask(df, df);
}
