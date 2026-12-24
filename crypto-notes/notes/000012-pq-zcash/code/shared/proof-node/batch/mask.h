// the mask row P of level 0 and the rank tests (prover)
int pc_rk;
#if FORM != 4
static void encp(void) {
  long m = pc_k0, z = (long)CP << lk[0], n = (long)nco[0] << lk[0];
  int k = PLC + lk[0];
  while (m <= z / 2) z /= 2, k--;
  if (!EP_) EP_ = big(64 * n);
  _Pragma("omp parallel for schedule(dynamic)")
  for (long b = 0; b < n; b += z) {
    for (long i = 0; i < m; i++) EP_[b + i] = _mm512_zextsi128_si512(pc_P[i]);
    kf(EP_ + b, 1, k, b, m, z);
  }
}
#else
// four blocks of points side by side: lane j holds the block that starts at base + j z
static void encode4(V *p, int k, u32 base, long z, long nz) {
  if (!k) return;
  long h = 1L << k - 1, a = nz > h ? nz - h : 0, y = nz < h ? nz : h;
  F w[4];
  for (int j = 0; j < 4; j++) w[j] = om(base + j * z >> k - 1);
  V t = VL(w), t1 = x64(t);
  for (long i = 0; i < a; i++) p[i] = vx(p[i], vf(p[i + h], t, t1)), p[i + h] = vx(p[i + h], p[i]);
  if (y > a) memcpy(p + h + a, p + a, 64 * (y - a));
  encode4(p, k - 1, base, z, y);
  encode4(p + h, k - 1, base + h, z, y);
}
static long EZ_;
static void encp(void) {
  long m = pc_k0, z = (long)CP << lk[0], n = (long)nco[0] << lk[0];
  int k = PLC + lk[0];
  while (m <= z / 2 || 4 * z > n) z /= 2, k--;
  if (m > z) abort();
  if (!EP_) EP_ = big(16 * n);
  EZ_ = z;
  _Pragma("omp parallel for schedule(dynamic)")
  for (long b = 0; b < n; b += 4 * z) {
    V *p = (V *)(EP_ + b);
    for (long i = 0; i < m; i++) p[i] = BF(pc_P[i]);
    encode4(p, k, b, z, m);
  }
}
static F row_value(long x) { return EP_[(x & -4 * EZ_) + 4 * (x & EZ_ - 1) + x / EZ_ % 4]; }
#endif
static void pinp(void) {
  _Pragma("omp parallel for")
  for (int p = 0; p < NP[0]; p++) {
    long m = (long)PCH << lk[0];
    F *a = malloc(16 * m + 32), y = ETA[0][p][NVT];
    memcpy(a, pc_P, 16 * m);
    for (int j = 7; j < NVT; j++, m = (m + 1) / 2) {
      a[m] = F0;
      for (long i = 0; i < m; i += 2) a[i / 2] = a[i] ^ fm(ETA[0][p][j], a[i] ^ a[i + 1]);
    }
    PP_[p] = *a;
    free(a);
    for (int i = 0; i < 128; i++) PT[p][i] ^= fm(y, PT[p][i] ^ PP_[p]);
  }
}
static int rk2(__m256i *b, __m256i x) {
  for (int i = 0; i < 256; i++)
    if (x[i >> 6] >> (i & 63) & 1) {
      if (_mm256_testz_si256(b[i], b[i])) {
        b[i] = x;
        return 1;
      }
      x ^= b[i];
    }
  return 0;
}
static void fold8(Tr *t, const Wt *w, long m) {
  F c[2], k[256] = {0}, e[128], x[64], *A = A2 + 256 * (GnU - 1L << Gg);
  tr_ch(t, 2);
  tr_pl = 0;
  pc_kap(k);
  eql(GV, 7, e);
  eql(pc_xi, 6, x);
  __m256i b[256] = {0}, d[256] = {0};
  int r = 0, s = 0;
  for (int i = 0; i < 8192 && r < 256; i++) {
    int I = 384 + i % 128, g = i / 128;
    r += rk2(b, _mm256_set_m128i(fm(fm(w[1].in[I], w[1].top[GnU - 1 - Gmo]), x[g]),
                                 fm(A[I / 16 * 8 + I % 8], e[g + (I & 8) * 8])));
  }
  for (int i = 0; i < 4096 && s < 128; i++) s += rk2(d, _mm256_zextsi128_si256(fm(e[i % 128], TF[i / 128])));
  pc_rk |= r < 256 || s < 128;
  IF_BLOCK(top_test(3, r == 256 && s == 128);)
  c[0] = fdot(A2, D2, m);
  c[1] = c[0] ^ fdot(A2, pc_P, m) ^ fdot(k, D2 + (A - A2), 256) ^ fdot(k, tr_pad[2], 256);
  tr_send(t, c, 2);
  for (int p = 0; p < NP[0]; p++) PD[p] = fm(PT[p][0] ^ PP_[p], finv(F1 ^ ETA[0][p][NVT]));
  tr_send(t, PD, NP[0]);
  F z = tr_ch(t, gf[0]);
  pc_rk |= fz(z) || fe(z, F1);
  IF_BLOCK(top_test(4, !fz(z) && !fe(z, F1));)
  IF_BLOCK(if (pc_watch) pc_watch(0, D2, m);)
  for (long i = 0; i < m; i++) D2[i] ^= fm(z, D2[i] ^ pc_P[i]), A2[i] ^= fm(z, A2[i]);
  IF_BLOCK(pc_weights = A2, pc_samples = ETA[0];)
  for (int i = 0; i < 256; i++) A[i] ^= fm(z, k[i]);
  IF_BLOCK(if (pc_watch) pc_watch(1, D2, m);)
}
#if FORM == 4
// the weights at the ring places span the field
void pc_test_ring(const Wt *w) {
  F x[64];
  __m256i b[256] = {0};
  int r = 0;
  eql(pc_xi, 6, x);
  for (int i = 0; i < 8192 && r < 128; i++)
    r += rk2(b, _mm256_zextsi128_si256(fm(fm(w[1].in[384 + i % 128], w[1].top[GnU - 1 - Gmo]), x[i / 128])));
  top_test(2, r == 128);
}
#endif
#if FORM == 2 || FORM == 4
// quick test: rank n after summing over the top index bits implies rank n
static int rkq(void) {
  static F a[256][256];
  int n = QN[0] + 4 * NP[0], b = n > 128 ? 8 : 7;
  if (n > 256) return 0;
  n = 0;
  for (int i = 0; i < QN[0]; i++)
    if (!i || QP[0][i] != QP[0][i - 1]) {
      F *o = a[n++];
      *o = F1;
      for (int j = 0; j < 10; j++) {
        F s = om(QP[0][i] >> j);
        if (j >= b) {
          if (fe(s, F1)) return 0;
        } else
          for (int u = 0; u < 1 << j; u++) o[(1 << j) + u] = fm(o[u], s);
      }
    }
  for (int p = 0; p < NP[0]; p++) {
    F y[40];
    memcpy(y, ETA[0][p], 640);
    for (int j = 17; j <= NVT; j++)
      if (fe(y[j], F1)) return 0;
    for (int q = 0; q < 4; q++) {
      eql(y + 7, b, a[n++]);
      for (int j = 7; j < 7 + b; j++) y[j] = fsn(y[j], 32);
    }
  }
  for (int i = 0; i < n; i++) {
    if (fz(a[i][i])) return 0;
    F v = finv(a[i][i]);
    for (int j = i + 1; j < n; j++) {
      V y = BF(fm(v, a[j][i])), y1 = x64(y);
      for (int u = i + 1 & -4; u < n; u += 4) VS(a[j] + u, vx(VL(a[j] + u), vf(VL(a[i] + u), y, y1)));
    }
  }
  return 1;
}
#endif
// opened columns and the four conjugates of each pin are independent on the first 1,024 coefficients (and one more column)
static void rk4(void) {
  IF_RANKED(if (rkq()) return;) IF_BLOCK(if (rkq()) return top_test(QN[0] ? 5 : 0, 1); pc_rk = 0;) static F a[320][1024];
  int n = 0;
  for (int i = 0; i < QN[0]; i++)
    if (!i || QP[0][i] != QP[0][i - 1]) {
      F *o = a[n++];
      *o = F1;
      for (int j = 0; j < 10; j++)
        for (int u = 0; u < 1 << j; u++) o[(1 << j) + u] = fm(o[u], om(QP[0][i] >> j));
    }
  for (int p = 0; p < NP[0]; p++) {
    F y[40];
    memcpy(y, ETA[0][p], 640);
    for (int j = 17; j <= NVT; j++) pc_rk |= fe(y[j], F1);
    for (int q = 0; q < 4; q++) {
      eql(y + 7, 10, a[n++]);
      for (int j = 7; j < 17; j++) y[j] = fsn(y[j], 32);
    }
  }
  for (int i = 0; i < n; i++) {
    int c = 0;
    while (c < 1024 && fz(a[i][c])) c++;
    if (c == 1024) {
      pc_rk |= 2;
      break;
    }
    F v = finv(a[i][c]);
    _Pragma("omp parallel for")
    for (int j = i + 1; j < n; j++) {
      V y = BF(fm(v, a[j][c])), y1 = x64(y);
      for (int u = c & -4; u < 1024; u += 4) VS(a[j] + u, vx(VL(a[j] + u), vf(VL(a[i] + u), y, y1)));
    }
  }
  IF_BLOCK(top_test(QN[0] ? 5 : 0, !pc_rk); return;)
  if (pc_rk || getenv("DBG")) printf("rank tests: %s (%d rows)\n", pc_rk ? "FAILED" : "ok", n);
}
