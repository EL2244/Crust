// second_table.h: the prover's side of the second table. Rows 0..rE-1 hold the answers y (tree A; its names end in E).
// The rows from 4 gE on hold the test polynomial (tree B; its names end in L)
// Saved state of one tree of the second table, T2[0] for tree A and T2[1] for tree B.
// v holds that tree's MW, KE, mm, npts and tid; mp is its column buffer and tr its Merkle levels.
struct Tr {
  int v[5];
  u64 *mp, *tr[24];
} T2[2];
// Exchanges the globals of the first table with those of tree t, including the query parameters (sw2).
// Calling it twice restores the first table.
static void swp(Tr &t) {
  sw2();
  int *g[5] = {&MW, &KE, &mm, &npts, &tid};
  for (int i = 0; i < 5; i++) std::swap(*g[i], t.v[i]);
  std::swap(MP, t.mp);
  std::swap(TR, t.tr);
}
// Second table, prover's data:
// C2[row][e]: 32-bit coefficient e of each row. KR[e][a]: rows 4a..4a+3 at coefficient e, packed into K by CW.
// KX: KR evaluated on the n2 points of the domain. B2: weights of the linear claim on the second table's cells.
// s2[t]: the samples of tree t, in pairs (point, combination coefficient). y2[t]: their answers.
// ap2[t][j]: powers of sample j's coefficient, one exponent per four rows.
// mk2, mh2: logs of k2 and H2, rounded up.
SS u32 C2[256][256];
SS F KR[256][64], KX[256][64], B2[256][64], s2[2][216], y2[2][104], ap2[2][96][64];
static int mk2, mh2;
// Sets mk2 and mh2, and fills the saved state of trees A and B: width, k2, mm = 9, column count n, tree id.
// Allocates each tree's column buffer and Merkle levels.
static void l2_init() {
  while (1 << mk2 < k2) mk2++;
  while (1 << mh2 < H2) mh2++;
  for (int t = 0; t < 2; t++) {
    int n = mt2 + tx2 << d2, w = ((t ? rL : rE) + 7) / 8 * 4;
    T2[t] = {{w, k2, 9, n, 256 * t + 256}, (u64 *)big(8L * w * 640)};
    u64 *p = (u64 *)big(n + 65536);
    for (int h = SL0; h <= d2 + 1; h++) T2[t].tr[h] = p, p += (4L * n >> h) + 256 & ~7;
  }
}
// Builds part t of the second table (0: answers y, tree A; 1: test polynomial, tree B) from the 32-bit
// symbols sy (four per cell, n cells), commits it, draws its samples and absorbs their answers, grinding g bits.
static int l2_com(int t, const u32 *sy, int n, int g) {
  int r = t ? rL : rE, o = 4 * gE * t, p = t ? pL : pE, G = t ? gT : gE;
  // Convert each row's symbols to its k2 coefficients, into C2 and the byte-interleaved column buffer.
  for (int i = 0; i < r; i++)
    for (int e = 0; e < k2; e++) {
      u32 z = 0;
      for (int x : CV2[0][e >> m2]) {
        int j = i * G2 + (e & M2 - 1) + x / 4 * M2;
        if (x < 4 * J2 && j < n) z ^= sy[4 * j + x % 4];
      }
      C2[o + i][e] = z;
      u8 *q = (u8 *)(T2[t].mp + e * T2[t].v[0]) + i / 8 * 32 + i % 8;
      for (int y = 0; y < 4; y++) q[8 * y] = z >> 8 * y;
    }
  // Pack four rows into one element of K for each coefficient.
  for (int e = 0; e < k2; e++)
    for (int a = o / 4; a < G; a++)
      KR[e][a] = lm_ap(&CW, _mm_setr_epi32(C2[4 * a][e], C2[4 * a + 1][e], C2[4 * a + 2][e], C2[4 * a + 3][e]));
  // Commit: build tree t and read off its roots.
  u64 h[100];
  swp(T2[t]);
  if (cheat == 9 + t) MP[k2 * MW] = 1, KE++;
  commit();
  for (int s = 0; s < mt; s++) memcpy(h + 4 * s, TR[sdep(s)] + 4 * (sbase(s) >> sdep(s)), 32);
  swp(T2[t]);
  // Absorb the roots into the transcript, and send the hash state.
  step(h, 32 * mt2, 0, 0);
  if (cheat == 17 && t == ch1 % 2) st[1] ^= 1;
  memcpy(wp, st, 32);
  wp += 32;
  // Draw the p samples of this tree.
  sqz((u64 *)s2[t], 4 * p, 4);
  // Answer each sample: refuse a point in L, evaluate the basis X_e there, and combine the packed rows with
  // powers of the sample's coefficient.
  for (int j = 0; j < p; j++) {
    F x = s2[t][2 * j], X[256] = {F1}, b[8] = {x}, *a = ap2[t][j];
    if (fe(x, fsn(x, 64))) return 0;
    for (int i = 1; i < 8; i++) b[i] = fs(b[i - 1]) ^ b[i - 1];
    for (int e = 1; e < k2; e++) X[e] = fm(X[e & e - 1], b[__builtin_ctz(e)]);
    a[0] = F1;
    for (int i = 1; i < 64; i++) a[i] = i < G ? fm(a[i - 1], s2[t][2 * j + 1]) : F0;
    V z = ZE;
    for (int i = 0; i < G; i += 4) {
      V l = ZE, h = ZE, m = ZE;
      for (int e = 0; e < k2; e++) MACV(l, h, m, bc(X[e]), VL(KR[e] + i));
      z ^= vm(rd(l, h, m), VL(a + i));
    }
    y2[t][j] = vh(z);
  }
  if (cheat == 7 + t) y2[t][ch1 % p] ^= F1;
  // Absorb the answers; for tree A, step also gets LAG as its last argument.
  return step(y2[t], 16 * p, g, 1, t ? 0 : LAG);
}
// Open step of the first table, and the whole proof of the second table's claim. Arguments: xs, the first
// table's q positions; sw, gm, yj, its samples, per-sample weights and answers; z, cells of ẑ; z1, ζ.
// Returns 0 if a challenge is refused or a check fails, else 1.
static int l2_fin(const u32 *xs, const F *sw, const F *gm, const F *yj, const u32 *z, const F *Ts, const F *eh, F z1,
                  F hz) {
  SS F Xe[4][260], At[4][32], iv[32][1540], Xn[32][2100], om_[2100], ps[256][32], fz_[256][32];
  F ga[32], be[32], ds[32], g[32], Q[4] = {}, v = F0, m[64], u0 = uf(LQ[0][0]);
  if (cheat == 14) {
    u8 *q = wp - 16 * MU;
    q[ch1 % MU * 16] ^= 1;
  }
  // nz: cells of ẑ; R: rows of the second table; n2: size of its domain; r4: sample count rounded up to 4.
  int nz = K2 / 4, R = 4 * gT, n2 = 1 << mk2, r4 = rho + 3 & ~3;
  // For each first-table position: inverses 1/(ξ_j + x_s), the factor g_s (a norm if mg, else 1),
  // and the weighted y terms of the sample quotients.
  for (int j = 0; j < r4; j++) om_[j] = j < rho ? fm(gm[j], yj[j]) : F0;
  for (int s = 0; s < tq; s++) {
    for (int j = 0; j < r4; j++) iv[s][j] = sw[2 * (j % rho)] ^ om(xs[s]);
    finvn(iv[s], r4);
    g[s] = mg ? nrm(z1 ^ om(xs[s] >> mb)) : F1;
    be[s] = fm(fm(u0, g[s]), fdot(iv[s], om_, r4));
  }
  // Add ẑ at each position, and join the q agreement tests by powers of GM_ into v and the conjugate sums Q_t.
  for (int n = 0; n < nz; n++) om_[n] = cell((u64 *)z + 2 * n);
  for (int s = 0; s < tq; s++) {
    F *X = Xn[s], a = om(xs[s]), b = om(xs[s] >> 1);
    X[0] = F1;
    for (int k = 0; 1 << k < nz; k++)
      memset(X + (1 << k), 0, 16 << k), axpy(X + (1 << k), om(xs[s] >> k + 2), X, 1 << k);
    ds[s] = u0 ^ fm(a, uf(LQ[0][1])) ^ fm(b, uf(LQ[0][2]) ^ fm(a, uf(LQ[0][3])));
    be[s] ^= fm(ds[s], dot(X, om_, nz));
    ga[s] = s ? fm(ga[s - 1], GM_) : GM_;
    v ^= fm(fm(ga[s], g[s]), sv(lm_ap(&CWI, Ts[s])[0]));
    for (int t = 0; t < 4; t++) Q[t] ^= fm(ga[s], fsn(be[s], 32 * t));
  }
  // With mg set, add the residue claim at ζ to each of the four conjugate sums.
  int c4 = MU / 4;
  for (int t = 0; t < 4 * mg; t++) {
    F y = fsn(z1, -32 * t & 127), s = F0;
    hz = fm(hz, t ? y ^ z1 : u0);
    Xe[t][0] = F1;
    for (int e = 1; e * c4 < nz; e++) Xe[t][e] = fm(Xe[t][e & e - 1], sk(__builtin_ctz(e), y));
    for (int c = 0; c < c4; c++) At[t][c] = fsn(dot(eh + 4 * c, (F *)LQ[t], 4), -32 * t & 127);
    for (int e = 0; e * c4 < nz; e++) s ^= fm(Xe[t][e], dot(At[t], om_ + e * c4, std::min(c4, nz - e * c4)));
    Q[t] ^= fsn(s, 32 * t);
  }
  if (mg) v ^= hz; // the merged residue
  // First round S (h = 2): send ε, draw x1, update v and Q_1.
  m[0] = fsn(Q[2] ^ Q[3], 64);
  memcpy(wp, m, 16);
  wp -= 16 * MU * mg;
  ST(wp, 16 * MU * mg + 16, gb(1));
  F x1 = CI(0);
  v ^= Q[2] ^ Q[3] ^ fm(x1, m[0]);
  Q[1] ^= fm(x1, fsn(Q[3], 64));
  // Second round S (h = 1): send ε, draw x2, update v.
  m[0] = fsn(Q[1], 96);
  ST(m, 16, gb(1));
  F x2 = CI(0);
  v ^= Q[1] ^ fm(x2, m[0]);
  // Fold x1 and x2 into the per-position weights; co holds the weights of the four conjugate terms.
  for (int s = 0; s < tq; s++) ga[s] ^= fm(x1, fsn(ga[s], 64)), ga[s] ^= fm(x2, fsn(ga[s], 96));
  F co[4] = {F1, x2, x1, fm(x2, fsn(x1, 96))};
  // Weights B2 of the linear claim: on the answers y in part A, and on ẑ in part B (rows from 4 gE).
  memset(B2, 0, sizeof B2);
  memset(om_, 0, 16 * r4);
  for (int s = 0; s < tq; s++) axpy(om_, fm(fm(ga[s], g[s]), u0), iv[s], r4);
  for (int j = 0; j < rho; j++) B2[j / G2][j % G2] = fm(om_[j], gm[j]);
  memset(om_, 0, 16 * nz);
  for (int s = 0; s < tq; s++) axpy(om_, fm(ga[s], ds[s]), Xn[s], nz);
  for (int t = 0; t < 4 * mg; t++)
    for (int e = 0; e * c4 < nz; e++) axpy(om_ + e * c4, fm(co[t], Xe[t][e]), At[t], c4);
  for (int n = 0; n < nz; n++) B2[4 * gE + n / G2][n % G2] = om_[n];
  // Second fold: h = sum over rows of lifted weights times row, by FFT.
  // a[0] and a[1] keep the weight and row coefficients.
  SS V a[2][256][64];
  V h[128] = {};
  for (int i = 0; i < R; i++) {
    for (int n = 0; n < G2; n++) B2[i][n] = lm_ap(&CWI, B2[i][n]);
    for (int c = 0; c < M2; c += 4) {
      V p[2][128] = {};
      for (int e = 0; e < 16 * J2; e++) {
        u32 y = 0;
        for (int x : CV2[1][e / 4]) y ^= ((u32 *)(B2[i] + c + e % 4 + x / 4 * M2))[x % 4];
        ((F *)p[0])[e] = sv(y);
        ((F *)p[1])[e] = sv(C2[i][c + e % 4 + e / 4 * M2]);
      }
      for (int u = 0; u < 2; u++) memcpy(a[u][i] + c * J2, p[u], 256 * J2), fft4(p[u], mh2, 0);
      for (int x = 0; x < 1 << mh2; x++) h[x] ^= vm(p[0][x], p[1][x]);
    }
  }
  // Recover h's coefficients and check that λ0(h) = v.
  F hs[128], X[128] = {F1};
  u32 o[520];
  for (int x = 0; x < 1 << mh2; x++) hs[x] = vh(h[x]);
  ifft(hs, mh2, 0);
  F dh = v ^ dot(hs, (F *)LA2, H2);
  if (!cheat && !fz(dh)) {
    puts("second claim differs");
    return 0;
  }
  // Test hook: under a cheat, adjust h so that λ0(h) = v still holds.
  if (cheat > 10 || XF & 8) {
    F y = lm_ap(&CWI, dh);
    for (int e = 0; e < 4 * J2; e++)
      for (int j : CV2[0][e])
        if (j / 4 == J2 - 1) hs[e] ^= sv(((u32 *)&y)[j % 4]);
  }
  // Send h as H2 symbols, ground by gb(H2+2), and draw ζ', which must lie outside L.
  for (int e = 0; e < H2; e++) o[e] = lm_ap(&CWI, hs[e])[0];
  ST(o, 4 * H2, gb(H2 + 2));
  F ze = CI(0), yq[32] = {}, de[2][32] = {}, gl[440];
  if (fe(ze, fsn(ze, 64))) return 0;
  for (int e = 1; e < H2; e++) X[e] = fm(X[e & e - 1], sk(__builtin_ctz(e), ze));
  // rr: inverse FFT, then fold the upper M2 coefficients onto the lower ones with factor ζ'.
  auto rr = [&](F *t) {
    ifft(t, m2 + 1, 0);
    for (int c = 0; c < M2; c++) t[c] ^= fm(ze, t[M2 + c]), t[M2 + c] = F0;
  };
  // Evaluate each row's weights (p) and components (f) at ζ', and accumulate their product into yq.
  for (int i = 0; i < R; i++) {
    F *p = ps[i], *f = fz_[i];
    for (int c = 0; c < 2 * M2; c += 4) {
      V l = ZE, h = ZE, m = ZE;
      for (int e = 0; e < 4 * J2; e++) MACV(l, h, m, bc(X[e]), a[c / M2][i][c % M2 * J2 + e]);
      VS((c < M2 ? p : f) + c % M2, rd(l, h, m));
    }
    for (int b = 1; b < M2; b *= 2)
      for (int c = 0; c < M2; c++)
        if (!(c & b)) {
          F t = p[c];
          p[c] ^= p[c + b];
          p[c + b] = t;
        }
    for (F *q : {p, f}) memcpy(q + M2, q, 16 * M2), fft(q, m2, 0), fft(q + M2, m2, M2);
    for (int c = 0; c < 2 * M2; c += 4) VS(yq + c, VL(yq + c) ^ vm(VL(p + c), VL(f + c)));
  }
  // yq: the final claim's value in the ring; its top coefficient is h(ζ') and is not sent.
  rr(yq);
  yq[M2 - 1] = dot(hs, X, H2);
  ST(yq, 16 * M2 - 16, gp);
  // Draw the second γ: gl holds two projections, each with pE + pL + M2 coefficients.
  int nc = pE + pL + M2;
  sqz((u64 *)gl, 4 * nc, 14);
  // Evaluate yq, and the packed rows on the n2 points of the domain (KX).
  fft(yq, m2 + 1, 0);
  for (int x = 0; x < n2; x++)
    for (int i = 0; i < gT; i += 4) VS(KX[x] + i, x < k2 ? VL(KR[x] + i) : ZE);
  for (int k = mk2; k--;)
    for (int x = 0; x < n2; x++)
      if (!(x >> k & 1))
        for (int i = 0; i < gT; i += 4) {
          V y = VL(KX[x + (1 << k)] + i), t = VL(KX[x] + i) ^ vm(y, bc(WF[x >> k]));
          VS(KX[x] + i, t);
          VS(KX[x + (1 << k)] + i, t ^ y);
        }
  // Two test polynomials zz, one per projection; first the final claim's part, from yq and each row.
  F d01[2][2][16], zz[2][256] = {}, t[256], w[256];
  for (int l = 0; l < 2; l++) memcpy(de[l], gl + l * nc + pE + pL, 16 * M2), fft(de[l], m2 + 1, 0);
  for (int i = -1; i < R; i++) {
    for (int x = 0; x < n2; x++) {
      F y = lm_ap(&CWI, KX[x][i / 4]);
      w[x] = i < 0 ? F1 : sv(((u32 *)&y)[i % 4]);
    }
    for (int l = 0; l < 2; l++) {
      for (int c = 0; c < 2 * M2; c += 4) VS(m + c, vm(VL((i < 0 ? yq : ps[i]) + c), VL(de[l] + c)));
      rr(m);
      if (i == 0 || i == 1) memcpy(d01[l][i], m, 16 * M2);
      for (int x = 0; x < n2; x += M2) memcpy(t + x, m, 16 * M2), fft(t + x, m2, x);
      for (int x = 0; x < n2; x += 4) VS(zz[l] + x, VL(zz[l] + x) ^ vm(VL(t + x), VL(w + x)));
    }
  }
  // Multiply by the inverses that ivs computes from ζ'.
  ivs(t, mk2 - m2, ze, m);
  for (int x = 0; x < 2 * n2; x++) zz[x / n2][x % n2] = fm(zz[x / n2][x % n2], t[x % n2 >> m2]);
  // Add each sample's quotient (row combination minus y, over x − ξ_j), weighted by gl.
  for (int j = 0; j < pE + pL; j++) {
    int u = j >= pE, i = j - u * pE;
    ivs(t, mk2, s2[u][2 * i], m);
    for (int x = 0; x < n2; x++) t[x] = fm(t[x], fdot(KX[x], ap2[u][i], (u ? gT : gE) + 3 & ~3) ^ y2[u][i]);
    for (int l = 0; l < 2; l++) axpy(zz[l], gl[l * nc + j], t, n2);
  }
  // Interpolate each test polynomial and convert it to k2 − 1 symbols.
  for (int l = 0; l < 2; l++) {
    ifft(zz[l], mk2, 0);
    for (int e = 0; e < k2 - 1; e++) o[l * (k2 - 1) + e] = lm_ap(&CWI, zz[l][e])[0];
  }
  // Send both test polynomials with the second table's parameters; this step grinds and gives the q' positions.
  sw2();
  int ok = step(o, 8 * k2 - 8, gq + 64 * !!UP_, 1);
  sw2();
  if (!ok) return 0;
  // Open the q' columns of trees A and B.
  u32 xq[32] = {};
  SS u64 col[2][28][132], pa[2][28][80];
  for (int u = 0; u < 2; u++) {
    swp(T2[u]);
    for (int s = 0; s < tq; s++) xq[s] = xpos(CO, s);
    for (int s = 0; s < tq; s++) {
      if (s % 4 == 0) open4(xq + s, MT_);
      openc(xq[s], sdep(s), col[u][s], pa[u][s], MT_ + 64 * (s % 4) * MW);
    }
    if (cheat == 9 + u) MP[k2 * MW] = 0, KE--;
    swp(T2[u]);
  }
  // Write the opened columns and their paths to the wire, A then B for each position.
  for (int s = 0; s < 2 * q2; s++) {
    if (cheat == 15 && !s) std::swap(pa[0][ch1 % q2], pa[1][ch1 % q2]);
    int r = s & 1 ? rL : rE, d = 32 * (d2 + (s / 2 < tx2));
    for (int i = 0; i < (r + 7) / 8 * 4; i++) {
      int n = std::min(8, r - i / 4 * 8);
      memcpy(wp, col[s & 1][s / 2] + i, n);
      wp += n;
    }
    memcpy(wp, pa[s & 1][s / 2], d);
    wp += d;
  }
  // With U2, also the tops of both trees.
  for (int u = 0; u < 2 && U2; u++) memcpy(wp, T2[u].tr[d2], 32 * mt2), wp += 32 * mt2;
  // At each position, the 2×2 system from which the decoder solves symbols 0 and 1 of the A column;
  // return 0 if it is singular.
  for (int s = 0; s < q2; s++) {
    int n = pE + pL;
    for (int j = 0; j < n; j++) t[j] = s2[j >= pE][2 * (j - pE * (j >= pE))] ^ om(xq[s]);
    t[n] = ze ^ om(xq[s] >> m2);
    finvn(t, n + 1);
    w[0] = t[n];
    for (int c = 1; c < M2; c++) w[c] = fm(w[c & c - 1], om(xq[s] >> __builtin_ctz(c)));
    for (int c = 0; c < 4; c++)
      m[c] = sv(lm_ap(&CWI, fm(uf(KA[c % 2]), dot(t, gl + c / 2 * nc, n)) ^ fdot(w, d01[c / 2][c % 2], M2))[0]);
    if (fe(fm(m[0], m[3]), fm(m[1], m[2]))) return 0;
  }
  return 1;
}
