// wallet.h: the path statement's witness, and the prover.
#include "check.h"
#include "reference.h"
typedef struct { u64 in[CALLS][25]; u64 sel[CALLS][4], sum[CALLS][4]; } Path;      // the inputs of the calls, the selector bits, and left + right
static u64 AL wb[ROWS][32][4];                                                     // bit j of component c of row i
static u8 prover_tag[32];
// Cheats 2 to 5 give paths that break one glue equation and no gate, and cheat 12 a path that breaks only the gate that selects the child
static void make_path(const u8* seed32, int cheat, Path* p, u8* x) { u64 r[CALLS][9], d[25] = {0}; b3(r, sizeof r, seed32, 32); int at = 1 + r[0][8] % (CALLS - 1), j = r[1][8] >> 8 & 255;
  for (int n = 0; n < CALLS; n++) { u64* s = p->in[n]; int b = n && r[n][8] & 1; memcpy(s, r[n], 64); if (n) memcpy(s + 4 * b, d, 32); for (int l = 8; l < 25; l++) s[l] = PATH_PAD(l);
    for (int i = 0; i < 4; i++) p->sel[n][i] = -(u64)b; u64 m = 1ULL << j % 64;
    if (n == at && cheat == 3) { s[4 * !b + j / 64] = (s[4 * !b + j / 64] & ~m) | (d[j / 64] & m); s[4 * b + j / 64] ^= m; p->sel[n][j / 64] ^= m; }      // one bit of the child comes from the other side
    if (n == at && cheat == 12) s[4 * b + j / 64] ^= m;
    for (int i = 0; i < 4; i++) p->sum[n][i] = s[i] ^ s[4 + i];
    if (n == at && cheat == 4) { memcpy(s + 4, d, 32); for (int i = 0; i < 4; i++) p->sel[n][i] = -1, p->sum[n][i] = s[i] ^ s[4 + i]; s[4 + j / 64] ^= m; }   // the stored sum is not left + right
    if (n == at && cheat == 5) s[21 + j % 4] ^= m;                                                                                                        // a bit of the capacity
    memcpy(d, s, 200); kp(d, 12); }
  memcpy(x, d, 32); if (cheat == 2) x[j / 8] ^= 1 << j % 8; }
static void lay_path(const Path* p) {
  for (int l = 0; l < LANES; l++) memset(wb[R_LANE + l][C_SEL], 0, 32);
  for (int n = 0; n < CALLS; n++) { u64 s[25], b[25]; memcpy(s, p->in[n], 200); memcpy(wb[R_LANE + MUX(n)][C_SEL], p->sel[n], 32); memcpy(wb[R_LANE + MUX(n)][C_SUM], p->sum[n], 32);
    for (int r = 0; r < 12; r++) { lin(s, b); for (int g = 0; g < 25; g++) wb[R_LANE + 13 * r + n / 4][g][n % 4] = b[g], s[g] = b[g] ^ (~b[NEXT(g, 1)] & b[NEXT(g, 2)]); s[0] ^= RC[12 + r]; }
    for (int g = 0; g < 25; g++) wb[R_OUT + n / 4][g][n % 4] = s[g]; } }
// The gates and glue equations, read from the table of bits
static int satisfied(const u8* x) { u64 e = 0, b[25], s[25];
  for (int l = 0; l < LANES; l++) for (int q = 0; q < 4; q++) { u64 (*w)[4] = wb[R_LANE + l];
    if (l < 143) { for (int g = 0; g < 25; g++) b[g] = wb[R_LANE + l + 13][g][q]; lin_inv(b, s); } else for (int g = 0; g < 25; g++) s[g] = wb[R_OUT + l - 143][g][q];
    for (int g = 0; g < 25; g++) e |= s[g] ^ w[g][q] ^ (~w[NEXT(g, 1)][q] & w[NEXT(g, 2)][q]) ^ (g ? 0 : RC[12 + l / 13]);
    if (l >= CALLS || !l) e |= w[C_SEL][q] & w[C_SUM][q]; }
  for (int n = 0; n < CALLS; n++) { u64 (*w)[4] = wb[R_LANE + MUX(n)]; for (int g = 0; g < 25; g++) b[g] = wb[R_LANE + n / 4][g][n % 4]; lin_inv(b, s);
    for (int l = 8; l < 25; l++) e |= s[l] ^ PATH_PAD(l);
    for (int i = 0; i < 4; i++) { e |= w[C_SUM][i] ^ s[i] ^ s[4 + i]; e |= w[C_SEL][i] ^ -(w[C_SEL][0] & 1); if (n) e |= (w[C_SEL][i] & w[C_SUM][i]) ^ s[i] ^ wb[R_OUT + (n - 1) / 4][i][(n - 1) % 4]; } }
  for (int i = 0; i < 4; i++) e |= wb[R_OUT + 12][i][3] ^ ((u64*)x)[i];
  return !e; }

// ---- the quotients, from their values at 157 points outside the lanes
enum { NE_ = LANES + 1 };
static u64 ML[NE_][2][20], MZ[NE_][2][2], MB[16][4]; static u8 IV[NE_][NE_][3];
static u64 bmat(const u16* c, int o) { u8 b[8]; for (int k = 0; k < 8; k++) b[k] = c[k] >> 8 * o; return mat_cols(b); }
static void wallet_init(void) { check_init(); b3(prover_tag, 32, "row prover 1: salts, key, rows, U0; tree by cosets; least nonce", 63);
  u16 pt[NE_], N[NE_ + 1] = {1}; for (int e = 0; e < NE_; e++) { pt[e] = PT[256 + e]; for (int k = e + 1; k >= 0; k--) N[k] = (k ? N[k - 1] : 0) ^ bmul(N[k], pt[e]); }
  for (int e = 0; e < NE_; e++) { u16 z = 1, L[160] = {0}, q[NE_], s = 0; for (int l = 0; l < LANES; l++) z = bmul(z, PT[(256 + e) ^ l]);
    for (int l = 0; l < LANES; l++) L[l] = bmul(bmul(z, binv(PT[(256 + e) ^ l])), lm_ap(&to_tower, CJ[l])[0]);
    for (int o = 0; o < 2; o++) { for (int g = 0; g < 20; g++) ML[e][o][g] = bmat(L + 8 * g, o); for (int k = 0; k < 2; k++) { u16 c[8] = {0}; c[4 + k] = z; MZ[e][o][k] = bmat(c, o); } }
    q[NE_ - 1] = 1; for (int k = NE_ - 1; k > 0; k--) q[k - 1] = N[k] ^ bmul(q[k], pt[e]); for (int k = NE_ - 1; k >= 0; k--) s = bmul(s, pt[e]) ^ q[k];
    s = binv(bmul(s, z)); for (int n = 0; n < NE_; n++) { u16 a = bmul(q[n], s); IV[n][e][0] = a; IV[n][e][1] = a >> 8; IV[n][e][2] = a ^ a >> 8; } }
  for (int u = 0; u < 16; u++) for (int i = 0; i < 4; i++) { u16 c[8]; for (int k = 0; k < 8; k++) c[k] = bmul(1 << u, 1 << (8 * (i & 1) + k)); MB[u][i] = bmat(c, i >> 1); } }
AI V bits_across(V x) { return AF(BQ(0x8040201008040201ULL), _mm512_permutexvar_epi8(PMR, x)); }      // word i, bit j to byte j, bit i
static void quotients(void) { static V bt[53][4][20]; static B3 num[NE_][2][4];
  for (int c = 0; c < 53; c++) for (int q = 0; q < 4; q++) for (int g = 0; g < 20; g++) { u64 AL t[8];
    for (int k = 0; k < 8; k++) { u64 (*w)[4] = wb[R_LANE + 8 * g + k]; t[k] = c < 27 ? w[c][q] : w[READ_A(c - 27)][q] & w[READ_B(c - 27)][q]; } bt[c][q][g] = bits_across(VL(t)); }
  for (int e = 0; e < NE_; e++) for (int q = 0; q < 4; q++) { V v[53][2], s[2][2] = {{ZE, ZE}, {ZE, ZE}};
    for (int c = 0; c < 53; c++) { V l = ZE, h = ZE, *b = bt[c][q]; U_ for (int g = 0; g < 20; g += 2) l = vx3(l, AF(b[g], BQ(ML[e][0][g])), AF(b[g + 1], BQ(ML[e][0][g + 1]))), h = vx3(h, AF(b[g], BQ(ML[e][1][g])), AF(b[g + 1], BQ(ML[e][1][g + 1]))); v[c][0] = l; v[c][1] = h; }
    for (int g = 0; g < GATES; g++) { int a = READ_A(g), b = READ_B(g); V na = bt[a][q][19], nb = bt[b][q][19];
      B3 p = b3mul(b3of(vx(v[a][0], AF(na, BQ(MZ[e][0][0]))), vx(v[a][1], AF(na, BQ(MZ[e][1][0])))), b3of(vx(v[b][0], AF(nb, BQ(MZ[e][0][1]))), vx(v[b][1], AF(nb, BQ(MZ[e][1][1])))));
      V l = vx(p.l, v[27 + g][0]), h = vx(p.h, v[27 + g][1]), *o = s[g >> 4]; u64* m = MB[g & 15]; o[0] = vx3(o[0], AF(l, BQ(m[0])), AF(h, BQ(m[1]))); o[1] = vx3(o[1], AF(l, BQ(m[2])), AF(h, BQ(m[3]))); }
    for (int o = 0; o < 2; o++) num[e][o][q] = b3of(s[o][0], s[o][1]); }
  for (int i = 0; i < 192; i++) memset(wb[R_Q + i], 0, 30 * 32);
  for (int n = 0; n < NE_; n++) for (int o = 0; o < 2; o++) { V a[12]; U_ for (int i = 0; i < 12; i++) a[i] = ZE;
    for (int e = 0; e < NE_; e++) { V x = BB(IV[n][e][0]), y = BB(IV[n][e][1]), z = BB(IV[n][e][2]); B3* p = num[e][o]; U_ for (int q = 0; q < 4; q++) a[3 * q] = vx(a[3 * q], GMU(x, p[q].l)), a[3 * q + 1] = vx(a[3 * q + 1], GMU(z, p[q].s)), a[3 * q + 2] = vx(a[3 * q + 2], GMU(y, p[q].h)); }
    for (int q = 0; q < 4; q++) { V l, h; FIN(a[3 * q], a[3 * q + 1], a[3 * q + 2], l, h) for (int u = 0; u < 16; u++) wb[R_Q + 6 * (16 * o + u) + n / 30][n % 30][q] = _mm512_test_epi8_mask(u < 8 ? l : h, BB(1 << (u & 7))); } } }

// ---- the commitment. CO: coefficient n of 64 rows at a time. U0 has degree above 512, so its two halves fill the last eight places.
static V CO[RK][2][6], NOV[6][2][RK]; static u8 *rnd, *tree[RDEP + 1]; static u8 AL leafbuf[512][832]; static int noise;
enum { X_SALT = 0, X_KEY = 32 << 16, X_ROWS = X_KEY + 64, X_U0 = X_ROWS + ROWS * 1024, X_END = X_U0 + 8 * 1024 };
static void coefficients(const u64* u0) {
  for (int g = 0; g < RG; g++) for (int i = 0; i < 16; i++) { int q = i & 3, p = i >> 2 & 1, h = i >> 3; V a[8];
    for (int k = 0; k < 8; k++) { u64 AL t[8]; for (int u = 0; u < 8; u++) t[u] = wb[8 * g + k][2 * (8 * h + u) + p][q]; a[k] = bits_across(VL(t)); }
    t8(a); for (int b = 0; b < 8; b++) { u64 AL t[8]; VS(t, PB(a[b])); for (int j = 0; j < 8; j++) ((u64*)CO[2 * (64 * q + 8 * b + j) + p][h])[g] = t[j]; } }
  static u64 u[1024]; memset(u, 0, sizeof u); memcpy(u, u0, 8 * GLEN);
#define XU(a, b) ((a) ^ (b))
  TO_NOVEL(u, 10, XU)
  for (int r = 0; r < 6; r++) for (int h = 0; h < 2; h++) { V* a = NOV[r][h]; for (int n = 0; n < RK; n++) a[n] = CO[n][h][r]; TO_NOVEL(a, 9, vx)
    if (r == 5) for (int n = 0; n < RK; n++) ((u64*)(a + n))[7] = _pext_u64(u[n], 0x00ff00ff00ff00ffULL << 8 * h) | _pext_u64(u[RK + n], 0x00ff00ff00ff00ffULL << 8 * h) << 32; } }
static void encode_coset(int cs) { static V l[RK], h[RK]; u8 z[2][64]; for (int i = 0; i < 64; i++) z[0][i] = i / 2 + 64 * (i & 1), z[1][i] = 32 + z[0][i]; V z0 = VL(z[0]), z1 = VL(z[1]);
  for (int r = 0; r < 6; r++) { const V *sl = NOV[r][0], *sh = NOV[r][1];
    for (int k = 8; k >= 0; k--, sl = l, sh = h) for (int s = 0; s < RK; s += 2 << k) { u16 t = PT[(RK * cs + s) >> k]; u8 a = t, b = t >> 8; V m0 = BQ(MM[a]), m1 = BQ(MM[GM[NU][b]]), m2 = BQ(MM[b]), m3 = BQ(MM[a ^ b]);
      for (int i = s; i < s + (1 << k); i++) { int j = i + (1 << k); V x = sl[j], y = sh[j], p = vx3(sl[i], AF(x, m0), AF(y, m1)), q = vx3(sh[i], AF(x, m2), AF(y, m3)); l[i] = p; h[i] = q; l[j] = vx(x, p); h[j] = vx(y, q); } }
    B3 t = b3const(PT[cs]);
    for (int i = 0; i < RK; i++) { V x = l[i], y = h[i]; if (r == 5) { B3 p = b3mul(b3of(x, y), t); x = _mm512_mask_xor_epi64(x, 128, x, _mm512_srli_epi64(p.l, 32)); y = _mm512_mask_xor_epi64(y, 128, y, _mm512_srli_epi64(p.h, 32)); }
      VS(leafbuf[i] + 32 + 128 * r, _mm512_permutex2var_epi8(x, z0, y)); VS(leafbuf[i] + 96 + 128 * r, _mm512_permutex2var_epi8(x, z1, y)); } }
  for (int i = 0; i < RK; i++) { memcpy(leafbuf[i], rnd + X_SALT + 32 * (RK * cs + i), 32); if (noise) leafbuf[i][32 + 2 * R_PAD] ^= 1 | leafbuf[i][0]; } }
static void commit(u8* root) {
  for (int cs = 0; cs < 128; cs++) { encode_coset(cs);
    for (int i = 0; i < RK; i += 8) { V m[104], d[8]; for (int k = 0; k < 104; k += 8) { U_ for (int j = 0; j < 8; j++) m[k + j] = VL(leafbuf[i + j] + 8 * k); t8(m + k); }
      h64x8(H_LEAF, m, LEAF / 8, 0, 0, d); t8(d); memcpy(tree[0] + 64 * (RK * cs + i), d, 512); } }
  for (int l = 0; l < RDEP; l++) for (int i = 0; i < 32768 >> l; i += 8) { V m[16], d[8]; U_ for (int j = 0; j < 8; j++) m[j] = VL(tree[l] + 128 * (i + j)), m[8 + j] = VL(tree[l] + 128 * (i + j) + 64);
    t8(m); t8(m + 8); h64x8(H_NODE, m, 16, 0, 0, d); t8(d); memcpy(tree[l + 1] + 64 * i, d, 512); }
  u8* t = tree[RDEP]; for (int i = 0; i < RT - 1; i++) h64(H_TOP, t + 128 * i, 128, t + 64 * (RT + i)); memcpy(root, t + 64 * (2 * RT - 2), 64); }
static void pin_message(const Chal* c, u64* g) { pin_table(c);      // g holds U0
  for (int J = 0; J < 12; J++) for (int n = 0; n < RK; n++) { V a[12], p[8]; U_ for (int i = 0; i < 12; i++) a[i] = ZE; const u64 *l = (u64*)CO[n][0], *h = (u64*)CO[n][1];
    for (int r = 0; r < RG; r++) { V x = BQ(l[r]), y = BQ(h[r]), s = vx(x, y), *t = CT[J][r]; U_ for (int v = 0; v < 12; v += 3) a[v] = vx(a[v], GMU(t[v], x)), a[v + 1] = vx(a[v + 1], GMU(t[v + 2], s)), a[v + 2] = vx(a[v + 2], GMU(t[v + 1], y)); }
    U_ for (int v = 0; v < 4; v++) { V x, y; FIN(a[3 * v], a[3 * v + 1], a[3 * v + 2], x, y) p[2 * v] = PB(x); p[2 * v + 1] = PB(y); }
    VS(g + n + 8 * J, vx(VL(g + n + 8 * J), PB(sum_words(p)))); } }
