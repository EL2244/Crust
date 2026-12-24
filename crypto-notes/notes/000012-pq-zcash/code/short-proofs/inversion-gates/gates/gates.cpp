// Prover and verifier of the gate proof: section B over the commitment of section C.
// cell: the entries of the rows, as 1,309 masks of witness cells, the 128 cells of mu and 66 pads; up: the differences, m* and the statement;
// ms: the messages of section B and the nonce of zeta; sv: the vector s of step 5; wt: the final weights; rb: the top challenges.
#include "../../../shared/gate-statement/clock.h"
#include "../../../shared/gate-statement/statement.h"
alignas(64) static K ms[80], cell[1792], wt[1792], up[1344], sv[128], rb[320], of[1352];
static K *pad = cell + 1437;
static int kk, nn, RR, nm;
extern "C" {
extern int col_skips;
void col_statement(const void *);
int col_seed_bytes(void);
}
enum { TABLE, WITNESS, COMMIT, TOP, STEP1, FOLD, GLUE, STEP23, GLUE_WEIGHTS, STEP4, STEP4_HALVE, STEP5, OPEN, STAGES };
static u64 lap[STAGES];
enum { OK, INVALID = 1, NOT_GOOD = 2, WRONG_TABLE = 4, WRONG_STATEMENT = 8 };
static K params;                     // the parameters, as the statement must name them
static u64 attempt;                  // number of restarts
static const char build[65] = BUILD; // digest of the sources, set by build.sh
// For the tests: a prover that opens after a failed self-check, and one whose seed ignores the parameters (1) or the table (2).
static int insist, omit;
// For the tests: a prover that takes any statement (1), or a nonce at zeta that fails the grinding (2).
static int careless;
static void table_digest(K *d) {
  alignas(64) uint32_t st[8] = {};
  col_hash(st, TT, sizeof TT / 64, 28);
  col_hash(st, TL, sizeof TL / 64, 29);
  memcpy(d, st, 32);
}
static bool table_matches(const Pub &x) {
  K d[2];
  table_digest(d);
  return !memcmp(d, x.tab, 32);
}
// The statement names these parameters, a fee of 51 bits, and an era that leaves the tag byte of its block free.
static bool well_formed(const Pub &x) {
  if (memcmp(&x.par, &params, 16)) return false;
  if ((u64)x.misc[0] >> 51) return false;
  if ((u64)x.misc[1] >> 56) return false;
  return true;
}
#define LP(i)                                                                                                                              \
  if (P) {                                                                                                                                 \
    u64 t = now_ns();                                                                                                                      \
    lap[i] = t - t1;                                                                                                                       \
    t1 = t;                                                                                                                                \
  }
static Z BT[11][4][8], EB[20][32], M[40][2];
static K8 A[128], B[128], TZ[32][16], TG[32][16], O[256];
IN K8 mf(K8 a, K8 r, K8 c) { return mul8(a, r) ^ c; }
extern "C" void sx_sha(uint32_t *st, const void *d) {
  FS f = {};
  memcpy(&f, st, 32);
  const K *m = (const K *)d;
  sha(f, m[0], m[1], m[2], m[3]);
  memcpy(st, &f, 32);
}
// One run of the prover (P = 1) on a 256-bit key sd, or of the verifier (P = 0). The value 0 means success.
template <bool P> static int protocol(const Wit *w, Pub &x, const u64 *sd) {
  u64 t1 = now_ns();
  FS f;
  uint32_t *st = (uint32_t *)&f;
  f.n = 0;
  if (!(P && careless & 1)) {
    if (!well_formed(x)) return WRONG_STATEMENT;
    if (!table_matches(x)) return WRONG_TABLE;
  }
  col_statement(&x);
  LP(TABLE)
  if (P) {
    gen(*w, x);
    LP(WITNESS)
    // Salt and seeds, from the key and everything that the prover reads. The statement holds the digest of the table.
    alignas(64) static char hb[2304];
    static_assert(sizeof *w + 72 <= 2048 && sizeof x == 256, "layout");
    alignas(64) uint32_t k[8];
    static Z seeds[128];
    memcpy(k, sd, 32);
    memcpy(hb, w, sizeof *w);
    memcpy(hb + 2048, &x, sizeof x);
    memcpy(hb + 1976, &attempt, 8);
    memcpy(hb + 1984, build, 64);
    if (omit & 1) ((Pub *)(hb + 2048))->par = zero;
    if (omit & 2) memset(((Pub *)(hb + 2048))->tab, 0, 32);
    col_hash(k, hb, 36, 30);
    col_xof(k, seeds, 1 + (nn + 3) / 4 * col_seed_bytes() / 8, 31);
    col_commit(seeds, st);
    LP(COMMIT)
    for (int b = 1; b < RR - 1; b++) memcpy(cell + (b - 1) * kk, col_row(b), 16 * kk);
    for (int r = 0, i = 0; r < 11; r++)
      for (int q = r < 10 ? 0 : 2; q < 4; q++)
        for (int j = 0; j < 31; j++, i++) up[i] = cell[i] ^ ((K *)&YS[r][j])[q];
    for (int i = 0; i < 7; i++) up[NC + i] = cell[NC + i] ^ aux[i];
    up[1312] = ((K *)col_row(0))[0] ^ ((K *)col_row(RR - 1))[1];
  } else {
    if (col_ver(st, 0, 0)) return 7;
    if (memcmp(up + 1309, up + 1332, 48) || memcmp(up + 1313, up + 1332, 48)) return 7; // unused cells are zero
  }
  memcpy(up + 1316, &x, 256);
  col_hash(st, up, 333, 20);
  col_xof(st, rb, 77, 21);
  const K *a = rb;
  K8 b[8];
  for (int o = 0; o < 8; o++) b[o] = ld8(rb + 16 + 8 * o);
  K be = rb[304], de = rb[306];
  gam = rb[305];
  if (off == -2) be = zero;
  LP(TOP)
  // Step 1: the values of C on the second coset, then zeta
  if (P) {
    for (int r = 0; r < 10; r++) {
      static Z t[5][32];
      const u64 I = 0x0102040810204080ULL;
      extm(XS[r], I, ~0ULL, t[0]);
      extm(YS[r + 1], MRT, ~0ULL, t[1]);
      extm(YS[r + 1], MSQ, ~0ULL, t[2]);
      extm(XS[r], MRT, r == 9 ? HI : ~0ULL, t[3]);
      extm(YS[r + 1], I, ~0ULL, t[4]);
      for (int i = 0; i < 32; i++)
        EB[2 * r][i] = _mm512_gf2p8mul_epi8(t[0][i], t[1][i]) ^ t[3][i],
               EB[2 * r + 1][i] = _mm512_gf2p8mul_epi8(t[0][i], t[2][i]) ^ t[4][i];
      mkm(mul8(bc(a[r]), BP), M[2 * r]);
      mkm(mul8(bc(mul(a[r], be)), BP), M[2 * r + 1]);
    }
    pass(O, 256, (u64 *)EB, 256, M, 20);
    for (int i = 0; i < 32; i++) {
      A3 c = A0;
      for (int o = 0; o < 8; o++) mac(c, O[8 * i + o], b[o]);
      ms[i] = fin(c) ^ pad[i];
    }
  }
  for (int i = 0; i < 28; i += 4) sha(f, ms[i], ms[i + 1], ms[i + 2], ms[i + 3]);
  K r = sha(f, ms[28], ms[29], ms[30], ms[31]);
  {
    FS g;
    if (P) ms[66] = zero;
    for (;; ms[66][0]++) {
      g = f;
      r = ch2(g, ms[66], zero);
      if (!(g.s1[0] & 15) != (P && careless & 2)) break;
      if (!P) return 6;
    }
    f = g;
  }
  nm = 32;
  K W[6] = {r};
  for (int i = 0; i < 5; i++) W[i + 1] = mul(mul(W[i], W[i] ^ one), NW[i + 1]);
  K8 Lg[8];
  for (int o = 0; o < 8; o++) {
    K8 t = bc(W[0]) ^ WHK[0][o];
    for (int i = 1; i < 5; i++) t = mul8(t, bc(W[i]) ^ WHK[i][o]);
    Lg[o] = o < 4 ? t : mul8(t, bc(W[5]));
  }
  Lg[3] = {_mm512_maskz_mov_epi64(127, Lg[3].l), _mm512_maskz_mov_epi64(127, Lg[3].h)};
  A3 cv = A0;
  for (int o = 0; o < 4; o++) mac(cv, Lg[4 + o], ld8(ms + 8 * o));
  K v = fin(cv) ^ up[1312];
  LP(STEP1)
  // Step 2: the pairs of the gates (0 to 639) and of the glue (640 to 1023), halved down to 8
  for (int i = 0; i < 32; i++) st8(wl + 8 * i, mul8(bc(a[10 + i / 8]), b[i % 8]));
  for (int i = 0; i < 32; i++) wl[i] = wl[i / 3 * 3];
  for (int o = 0; o < 4; o++) st8(wl + 32 + 8 * o, mul8(ld8(wl + 8 * o), bc(de)));
  for (int i = 0; i < 128; i++) wl[256 + i] = a[14 + i / 64];
  if (off >= 0) wl[off] = zero;
  wl[125] = a[14];
  wl[126] = a[15];
  memcpy(als, rb + 144, 2560);
  for (int o = 0; o < 20; o++) AL[0][o] = ld8(rb + 144 + 8 * o), AL[1][o] = mul8(AL[0][o], AL[0][o]), AL[2][o] = mul8(AL[0][o], AL[1][o]);
  memcpy(AV, AL[0], sizeof AV);
  AV[6] = {_mm512_maskz_mov_epi64(7, AV[6].l), _mm512_maskz_mov_epi64(7, AV[6].h)};
  K8 psi = mf(PQ, bc(be), PS);
  if (P) {
    alignas(64) K Ls[32];
    for (int o = 0; o < 4; o++) st8(Ls + 8 * o, Lg[o]);
    for (int j = 0; j < 32; j++) mkm(mul8(bc(Ls[j]), BP), M[j]);
    for (int q = 0; q < 10; q++) pass(A + 8 * q, 8, (u64 *)XS[q], 8, M, 32);
    for (int j = 0; j < 32; j++) mkm(mul8(bc(Ls[j]), psi), M[j]);
    for (int q = 0; q < 10; q++) pass(B + 8 * q, 8, (u64 *)YS[q + 1], 8, M, 32);
    for (int i = 0; i < 80; i++) B[i] = mul8(B[i], mul8(bc(a[i / 8]), b[i % 8]));
    LP(FOLD)
    memset(AG, 0, sizeof AG);
    memset(BG + 64, 0, 3072);
    glue<1>(x);
    for (int i = 0; i < 48; i++) A[80 + i] = ld8(AG + 8 * i), B[80 + i] = mul8(ld8(BG + 8 * i), ld8(wl + 8 * i));
    LP(GLUE)
  }
  K rr[12], S = one;
#define RND(q, X, Y, n, h)                                                                                                                 \
  {                                                                                                                                        \
    if (P) {                                                                                                                               \
      A3 c0 = A0, c2 = A0;                                                                                                                 \
      for (int i = 0; i < n; i++) mac(c0, X[i], Y[i + h]), mac(c2, X[i + h], Y[i]);                                                        \
      ms[nm] = fin(c0) ^ pad[nm];                                                                                                          \
      ms[nm + 1] = fin(c2) ^ pad[nm + 1];                                                                                                  \
    }                                                                                                                                      \
    r = rr[q] = ch2(f, ms[nm], ms[nm + 1]);                                                                                                \
    v = ms[nm] ^ mul(r, v ^ mul(r, ms[nm + 1]));                                                                                           \
    nm += 2;                                                                                                                               \
  }
  for (int q = 0, h = 64; h; q++, h /= 2) {
    RND(q, A, B, h, h)
    S = mul(S, r);
    if (P)
      for (int i = 0; i < h; i++) A[i] = mf(A[i + h], bc(r), A[i]), B[i] = mf(B[i], bc(r), B[i + h]);
  }
  // Step 3: r8 is eta
  if (P) {
    A3 c = A0;
    mac(c, ld8(pad + 47), B[0]);
    ms[46] = fin(c) ^ pad[46];
  }
  K r8 = ch2(f, ms[46], zero);
  if (P) st8(ms + 47, mf(ld8(pad + 47), bc(r8), A[0]));
  sha(f, ms[47], ms[48], ms[49], ms[50]);
  sha(f, ms[51], ms[52], ms[53], ms[54]);
  alignas(64) K rh[32];
  col_xof(st, rh, 8, 22);
  K8 rho = ld8(rh), Ac = ld8(ms + 47);
  cv = A0;
  mac(cv, rho, Ac);
  v ^= mul(r8, ms[46]) ^ fin(cv);
  nm = 55;
  LP(STEP23)
  // Step 4: weights of the glue, with the pass over the table; then the 32 terms, TZ for Z and TG for g
  K aX[16] = {one}, mX[8] = {one}, mY[8] = {one};
  aY[0] = one;
  for (int q = 3, h = 1; q >= 0; q--, h *= 2)
    for (int i = 0; i < h; i++) aX[i + h] = mul(aX[i], rr[q]), aY[i + h] = aY[i], aY[i] = mul(aY[i], rr[q]);
  for (int q = 6, h = 1; q > 3; q--, h *= 2)
    for (int i = 0; i < h; i++) mX[i + h] = mul(mX[i], rr[q]), mY[i + h] = mY[i], mY[i] = mul(mY[i], rr[q]);
  K8 bX[8];
  for (int o = 0; o < 8; o++) bX[o] = mul8(rho, bc(mX[o])), bY[o] = mul8(Ac, bc(mY[o]));
  for (int i = 0; i < 48; i++) {
    st8(cA + 8 * i, mul8(bc(aX[10 + i / 8]), bX[i % 8]));
    if (i < 32) {
      K8 t = ld8(wl + 8 * i);
      st8(cB + 8 * i, mul8(mul8(bc(aY[10 + i / 8]), bY[i % 8]), t));
      st8(cL + 8 * i, mul8(t, bc(S)));
    }
    if (i < 8) st8(cL + 384 + 8 * i, mul8(ld8(rb + 80 + 8 * i), bc(S)));
  }
  memset(wa, 0, sizeof wa);
  memset(gb, 0, sizeof gb);
  mk0 = mul(aY[10], rr[4]);
  mk1 = mul(aY[10], de);
  glue<0>(x);
  LP(GLUE_WEIGHTS)
  K am[5][11] = {};
  for (int q = 0; q < 10; q++) {
    am[0][q] = aX[q];
    am[1][q + 1] = mul(aY[q], a[q]);
    K t = am[q < 9 ? 2 : 3][q] = mul(S, a[q]);
    am[4][q + 1] = mul(t, be);
  }
  {
    K c = zero, k = zero;
    for (int q = 0; q < 10; q++) {
      A3 s = A0, t = A0;
      for (int o = 0; o < 8; o++) mac(s, bX[o], CX[0][q][o]), mac(t, b[o], CX[1][q][o]);
      c ^= mul2(fin(s), aX[q], fin(t), am[q < 9 ? 2 : 3][q]);
    }
    for (int i = 896; i < 1152; i++) k ^= wa[i];
    for (int t = 0; t < 4; t++) {
      K z = zero;
      for (int j = 0; j < 32; j++) z ^= wa[SP(t, j)];
      v ^= mul(z, pi_(t, c63k));
    }
    K8 t = Lg[0] ^ Lg[1] ^ Lg[2] ^ Lg[3];
    K sl = zero;
    for (int i = 0; i < 8; i++) sl ^= get(t, i);
    v ^= mul2(c, sl, k, c63k) ^ wa[ONE];
  }
  pull(bX, 0, TG[0]);
  pull(b, 1, TG[8]);
  {
    K8 bh[8] = {};
    for (int o = 4; o < 8; o++) bh[o] = b[o];
    pull(bh, 1, TG[12]);
    alignas(64) K t[64];
    for (int o = 0; o < 8; o++) st8(t + 8 * o, mul8(bY[o], b[o]));
    for (int p = 0; p < 64; p++) TG[4 + p / 16][p % 16] = mul8(bc(t[p]), psi), TG[16 + p / 16][p % 16] = mul8(bc(rb[16 + p]), BP);
  }
  memcpy(TG[20], GO, sizeof GO);
  memcpy(TG[21], GP, sizeof GP);
  for (int i = 0; i < 112; i++) TG[25 + i / 16][i % 16] = gb[i / 16][i % 16] ^ ld8(wa + 8 * i);
  K8 kp[5][4];
  for (int i = 0; i < 20; i++) kp[i / 4][i % 4] = ld8(wa + 1152 + 8 * i);
  static K8 ka[2][4][4];
  for (int h = 0; h < 2; h++)
    for (int g = 0; g < 4; g++)
      for (int q = 0; q < 4; q++) {
        Z ix = _mm512_set_epi64(56, 48, 40, 32, 24, 16, 8, 0);
        u64 *s = (u64 *)(wa + 896 + 128 * h + 32 * g + q);
        ka[h][g][q] = {_mm512_i64gather_epi64(ix, s, 8), _mm512_i64gather_epi64(ix, s + 1, 8)};
      }
  if (P) {
    for (int q = 0; q < 44; q++) {
      Z t[8];
      for (int i = 0; i < 8; i++) t[i] = YS[q / 4][8 * (q % 4) + i];
      q88(t);
      for (int i = 0; i < 8; i++) BT[q / 4][q % 4][i] = GA(BQ(0x8040201008040201ULL), PB(TR, t[i]));
    }
    static const int r0[5] = {0, 1, 0, 9, 1}, nr[5] = {10, 10, 9, 1, 10};
    for (int m = 0; m < 5; m++) {
      for (int i = 0; i < 4 * nr[m]; i++) mkm(mul8(Lg[i % 4], bc(am[m][r0[m] + i / 4])), M[i]);
      pass(TZ[4 * m], 64, (u64 *)BT[r0[m]], 64, M, 4 * nr[m]);
    }
    for (int i = 0; i < 32; i++) mkm(ka[i / 16][i / 4 % 4][i % 4], M[i]);
    pass(TZ[20], 16, (u64 *)BT[0], 16, M, 16);
    pass(TZ[31], 16, (u64 *)BT[10], 16, M + 16, 16);
    for (int o = 0; o < 16; o++) TZ[20][o] = TZ[20][o] ^ TZ[31][o];
    for (int i = 0; i < 20; i++) mkm(kp[i / 4][i % 4], M[i]);
    for (int t = 0; t < 4; t++) pass(TZ[21 + t], 16, (u64 *)BT[0] + 48, 64, M + 4 * t, 4);
    pass(TZ[30], 16, (u64 *)BT[0] + 32, 64, M + 16, 4);
    pass(TZ[31], 16, (u64 *)BT[10] + 32, 64, M + 16, 4);
    for (int o = 0; o < 16; o++) TZ[21][o] = TZ[21][o] ^ TZ[30][o] ^ TZ[31][o];
  }
  LP(STEP4)
  for (int q = 7, h = 256; q < 12; q++, h /= 2) {
    K8 *z = TZ[0], *g = TG[0];
    int n = q == 7 ? 144 : h;
    K e0 = zero, e2 = zero;
    if (P && q == 7) {
      A3 c = A0;
      K8 t = {};
      for (int i = n; i < h; i++) {
        mac(c, z[i], g[i + h]);
        __mmask8 k = ((u8 *)aux)[i - n];
        t = t ^ K8 { _mm512_maskz_mov_epi64(k, g[i].l), _mm512_maskz_mov_epi64(k, g[i].h) };
      }
      e0 = fin(c);
      for (int i = 0; i < 8; i++) e2 ^= get(t, i);
      pad[nm] ^= e0;
      pad[nm + 1] ^= e2;
    }
    RND(q, z, g, n, h)
    pad[nm - 2] ^= e0;
    pad[nm - 1] ^= e2;
    for (int i = 0; i < h; i++) {
      if (P) {
        if (i < n) z[i] = mf(z[i + h], bc(r), z[i]);
        else {
          __mmask8 k = ((u8 *)aux)[i - n];
          z[i] = z[i] ^ K8 { _mm512_maskz_set1_epi64(k, r[0]), _mm512_maskz_set1_epi64(k, r[1]) };
        }
      }
      g[i] = mf(g[i], bc(r), g[i + h]);
    }
  }
  LP(STEP4_HALVE)
  // Step 5
  K8 mu[16], mt[16];
  if (P) {
    for (int o = 0; o < 16; o++) mu[o] = ld8(cell + 1309 + 8 * o);
    t128(mu, mt);
    cv = A0;
    for (int o = 0; o < 16; o++) mac(cv, TG[0][o], mt[o]);
    ms[65] = fin(cv) ^ pad[65];
  }
  K la = ch2(f, ms[65], zero);
  if (P) {
    for (int o = 0; o < 16; o++) mt[o] = mf(TZ[0][o], bc(la), mt[o]);
    t128(mt, mu);
    for (int o = 0; o < 16; o++) st8(sv + 8 * o, mu[o]);
  } else {
    for (int o = 0; o < 16; o++) mu[o] = ld8(sv + 8 * o);
    t128(mu, mt);
  }
  col_hash(st, sv, 32, 23);
  K *th = rb;
  col_xof(st, th, 32, 24);
  cv = A0;
  for (int o = 0; o < 16; o++) {
    K8 t = ld8(th + 8 * o);
    mkm(t, M[o]);
    mac(cv, t, mu[o]);
    mac(cv, TG[0][o], mt[o]);
  }
  v = mul(v, la) ^ ms[65] ^ fin(cv);
  K tc[32] = {la};
  for (int q = 11, h = 1; q > 6; q--, h *= 2)
    for (int i = 0; i < h; i++) tc[i + h] = mul(tc[i], rr[q]);
  for (int q = 0, i = 0; q < 11; q++)
    for (int z = q < 10 ? 0 : 2; z < 4; z++, i += 31) {
      K8 c = bc(mul2(tc[z], am[0][q], tc[4 + z], am[1][q]) ^ mul2(tc[(q < 9 ? 8 : 12) + z], am[q < 9 ? 2 : 3][q], tc[16 + z], am[4][q]));
      for (int g = 0; g < 4; g++) {
        W8 t = wm(Lg[g], c);
        if (q % 10 == 0) t = t ^ wm(ka[q / 10][g][z], bc(tc[20]));
        if (q % 10 == 0 && z == 2) t = t ^ wm(kp[4][g], bc(tc[21]));
        if (!q && z == 3)
          for (int y = 0; y < 4; y++) t = t ^ wm(kp[y][g], bc(tc[21 + y]));
        st8(of + i + 8 * g, red(t));
      }
    }
  memcpy(of + NC, tc + 25, 112);
  alignas(64) u64 xt[16][8];
  for (int y = 0; y < 21; y++) {
    Z l[8], h[8];
    for (int i = 0; i < 8; i++) {
      K8 t = ld8(of + 64 * y + 8 * i);
      l[i] = PB(TB, t.l), h[i] = PB(TB, t.h);
    }
    q88(l);
    q88(h);
    memcpy(xt, l, 512);
    memcpy(xt + 8, h, 512);
    pass(O, 8, xt[0], 8, M, 16);
    for (int i = 0; i < 8; i++) st8(wt + 64 * y + 8 * i, O[i]);
  }
  K s;
  memcpy(wt + 1309, th, 2048);
  K *u = wt + 1437;
  u[65] = one;
  s = la;
  for (int q = 11; q >= 0; q--) {
    int i = q > 6 ? 41 + 2 * q : 32 + 2 * q;
    if (q == 6) {
      u[46] = mul(s, r8);
      st8(u + 47, mul8(rho, bc(u[46])));
    }
    u[i] = s;
    s = mul(s, rr[q]);
    u[i + 1] = mul(s, rr[q]);
  }
  for (int o = 0; o < 4; o++) st8(u + 8 * o, mul8(Lg[4 + o], bc(s)));
  cv = A0;
  if (!P)
    for (int i = 0; i < 164; i++) mac(cv, ld8(wt + 8 * i), ld8(up + 8 * i));
  v ^= fin(cv);
  for (int q = 1; q < RR - 1; q++) memcpy(col_b(q), wt + (q - 1) * kk, 16 * kk);
  ((K *)col_b(0))[0] = ((K *)col_b(RR - 1))[1] = s;
  if (!P) return col_ver(st, 1, &v);
  // Self-check: the last claim holds for a valid witness
  cv = A0;
  for (int i = 0; i < 376; i++) {
    Z p = ((Z *)wt)[i], q = ((Z *)cell)[i];
    if (i < 328) q ^= ((Z *)up)[i];
    cv.l ^= CL(p, q, 0);
    cv.h ^= CL(p, q, 17);
    cv.m ^= CL(p ^ _mm512_bsrli_epi128(p, 8), q ^ _mm512_bsrli_epi128(q, 8), 0);
  }
  v ^= fin(cv) ^ mul(s, up[1312]);
  LP(STEP5)
  int invalid = !!(v[0] | v[1]);
  if (invalid && !insist) return INVALID;
  if (!(r8[0] | r8[1])) return NOT_GOOD;
  if (off == -3) col_cheat(&v);
  int bad = col_open(st);
  LP(OPEN)
  return invalid | NOT_GOOD * bad;
}
static int prove(const Wit &w, Pub &x, const u64 *sd) {
  int r;
  for (attempt = 0; (r = protocol<1>(&w, x, sd)) == NOT_GOOD; attempt++) {}
  return r;
}
static int verify(Pub &x) { return protocol<0>(0, x, 0); }
// Returns the length of a proof.
static int set_parameters(int depth, int dimension, int length, int rows, int skips) {
  kk = dimension, nn = length, RR = rows, col_skips = skips;
  params = K{depth << 24 | kk << 16 | nn << 8 | RR, skips | 4 << 8 | col_seed_bytes() << 16}; // 4 grinding bits at zeta
  return col_init(depth, kk, nn, RR) + 16 * (1310 + 67 + 128);
}
#include "tests.h"
