// The coded table, the noiseless queries and the quotients of (a) and (b); included by build.c.
static u8 *CD_, *W2;
static const u8 *COD;
static i64 *WQ, PHI[3 * N];
static int NE, NX;
static Wide *EQ; // EQ[t][panel]
static void code_rows(void *_, int z) {
  u8 zero[N] = {0}, x[64];
  if (!S.sparse)
    for (long r = 64L * z; r < 64L * z + 64; r++)
      FOR(v, S.np) {
        u8 *o = CD_ + ((r << S.pn) + v) * N;
        int b = panel(v), j = b / (S.L / N);
        code(o, r < S.held ? T->T + r * S.L + b % (S.L / N) * N : zero, j * r, N, 0, N);
        FOR(i, N) o[i] ^= 128;
      }
  else
    for (long p = 512L * z; p < 512L * z + 512; p++) {
      long band = p >> S.a, r = T->pi[p];
      u8 *o = CD_ + p * NX;
      memset(o, 128, NX);
      if (r < S.R)
        FOR(i, NX / 16) {
          code(x, i < S.np * (N / S.G) / 16 ? T->T + r * S.L + 16 * (S.first + i) : zero, T->u[(band << S.a) + r], 16, 0, 16);
          FOR(c, 16) o[16 * i + c] = x[c] ^ 128;
        }
    }
}
void lb_coded(u8 *d) {
  CD_ = d, NX = N / S.G << S.pn;
  pfor(TH, 1 << S.a - 6, code_rows, 0);
}
static void query(void *_, int z) { // 16 masks under one phi
  int t = z % 3, e0 = z / 3 * 16, n = NE - e0 < 16 ? NE - e0 : 16;
  Wide *x = al(16 * sizeof *x);
  i64 *a = al(128 * N), g[N];
  const i64 *in[16];
  memset(x, 0, 16 * sizeof *x);
  FOR(l, n) lb_mask(e0 + l < 8 ? e0 + l : e0 + l + 2, a + l * N), in[l] = a + l * N;
  product(x, in, n, PHI + t * N, 0, 1);
  FOR(l, n) {
    int e = e0 + l;
    if (e < 8 && e != 5) { autom(g, PHI + t * N, e < 5 ? 5 : 2 * N - 1); FOR(i, N) x[l].lo[i] -= shl(g[i], e < 5 ? 13 + 8 * e : 19 + 17 * (e - 6)); }
    u8 *o = W2 + (e < 8 ? (1L << S.pn) + e : (2L << S.pn) + e - 8) * N * 128 + 32 * t;
    i64 *w = WQ + ((long)t * NE + e) * N;
    FOR(i, N) { w[i] = ce((x[l].lo[i] - x[l].hi[i]) % Q); x[l].lo[i] -= w[i]; limbs(o + 128 * i, 1, w[i], 7); }
    quotients(x + l, o + 8, 128);
  }
  free(x), free(a);
}
static vf (*KP)[N]; // the keys in pieces of 27 bits, lane 2 t + piece
static cx (*KN)[N];  // their transforms for X^n + 1, which an automorphism permutes
static void packing_keys(void) {
  cx *c = al(sizeof(cx) * N);
  FOR(k, 7) {
    FOR(i, N) {
      vf u = {};
      FOR(t, 3) { i64 w = WQ[((long)t * NE + (k < 5 ? k : 5)) * N + i] * (k == 6 ? 32 : 1); u[2 * t] = cut(&w, 27); u[2 * t + 1] = w; }
      c[i] = (cx){KP[k][i] = u};
    }
    both(c, KN[k]);
  }
  free(c);
}
static void packing_terms(void *_, int z) { // sum over kappa and 64 values of m of d tau_m(w)
  static __thread cx *b;
  if (!b) b = al(45L * sizeof(cx) * N);
  int pgs = (S.np + 15) / 16;
  cx *acc = b, *in = b + 24 * N, *key = in + 14 * N;
  memset(acc, 0, 24 * sizeof(cx) * N);
  for (int m = z * 64; m < z * 64 + 64; m++) {
    int g = m & 1024 ? 2 * N - P5[m & 1023] : P5[m];
    FOR(k, 7) {
      cx *kc = key + k * N;
      FOR(i, N) { int e = i * g & 2 * N - 1; kc[e & N - 1] = (cx){e & N ? -KP[k][i] : KP[k][i]}; }
      fwd(kc);
    }
    FOR(pg, pgs) {
      FOR(k, 7) {
        cx *c = in + k * N;
        const u64 *x = (u64 *)XL + (((size_t)2 * pg * 7 + k) * N + m) * N, *y = x + 7L * N * N;
        FOR(i, N) {
          c[i].re = CF((vd)_mm512_cvtepu8_epi64(_mm_loadl_epi64((void *)(x + i))) - 128);
          c[i].im = S.np - 16 * pg > 8 ? CF((vd)_mm512_cvtepu8_epi64(_mm_loadl_epi64((void *)(y + i))) - 128) : (vf){};
        }
        both(c, c + 7 * N);
      }
      FOR(h, 2) FOR(i, N) {
        cx s[6] = {}, *o = acc + ((2 * pg + h) * N + i) * 6;
        int f = PS[EX[i] * g & 2 * N - 1];
        FOR(k, 7) { cx c = in[(7 * h + k) * N + i]; const double *p = (double *)(h ? &KN[k][f] : &key[k * N + i]);
          FOR(j, 6) s[j].re += c.re * p[j] - c.im * p[8 + j], s[j].im += c.re * p[8 + j] + c.im * p[j]; }
        FOR(j, 6) o[j].re += s[j].re, o[j].im += s[j].im;
      }
    }
  }
  static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
  FOR(pg, pgs) FOR(j, 6) {
    FOR(h, 2) FOR(i, N) in[h * N + i] = acc[((2 * pg + h) * N + i) * 6 + j];
    pthread_mutex_lock(&mu);
    back(in, in + N, 27 * (j & 1), EQ + j / 2 * S.np + 16 * pg, S.np - 16 * pg < 16 ? S.np - 16 * pg : 16);
    pthread_mutex_unlock(&mu);
  }
}
static i32 *WL; // WL[pair of rows][12]: 14-bit pieces of w_t at both rows
static void table_terms(void *_, int z) { // <D_c, w_t> for 32 columns at a time
  long rows = S.sparse ? 8L << S.a : S.R + 1 & -2, per = S.sparse ? rows / S.G : rows, st = S.sparse ? NX : (long)N << S.pn;
  int blocks = S.sparse ? NX / 32 : 8, f = z / (S.sparse ? 1 : 8), w = N / S.G;
  i128(*s)[3][32] = calloc(blocks, sizeof *s);
  for (long r0 = 0; r0 < per; r0 += 512)
    FOR(b, blocks) {
      const u8 *d = S.sparse ? COD + (f * per + r0) * st + 32 * b : COD + r0 * st + 256L * z + 32 * b;
      const i32 *l = WL + (S.sparse ? f * per + r0 : r0) * 6;
      __m512i A[24];
      FOR(j, 24) A[j] = _mm512_setzero_si512();
      for (long r = 0; r < 512 && r0 + r < per; r += 2, l += 12) {
        __m512i x = _mm512_cvtepi8_epi16(_mm256_loadu_si256((void *)(d + r * st))), y = _mm512_cvtepi8_epi16(_mm256_loadu_si256((void *)(d + r * st + st)));
        __m512i p = _mm512_unpacklo_epi16(x, y), q = _mm512_unpackhi_epi16(x, y);
        _Pragma("unroll") for (int j = 0; j < 12; j++) { __m512i k = _mm512_set1_epi32(l[j]); A[j] = _mm512_dpwssd_epi32(A[j], p, k), A[12 + j] = _mm512_dpwssd_epi32(A[12 + j], q, k); }
      }
      FOR(j, 24) FOR(c, 16) s[b][j % 12 / 4][c / 4 * 8 + j / 12 * 4 + c % 4] += shl(((i32 *)(A + j))[c], 14 * (j % 4));
    }
  FOR(b, blocks) FOR(t, 3) FOR(c, 32) {
    long x = 32 * b + c, v = S.sparse ? x / w : f, i = S.sparse ? f * w + x % w : z % 8 * 256 + x;
    if (v < S.np) EQ[t * S.np + v].lo[i] += s[b][t][c];
  }
  (free)(s);
}
static void ring_terms(void *_, int z) {
  int t = z % 3, v0 = z / 3 * 16, n = S.np - v0 < 16 ? S.np - v0 : 16;
  Wide *x = EQ + t * S.np + v0;
  i64 g[N], *u = al(128 * N);
  const i64 *in[16];
  FOR(j, 8) {
    FOR(l, n) in[l] = RING[v0 + l][j < 6 ? j : 8];
    if (j == 6) FOR(l, n) { FOR(i, N) u[l * N + i] = RING[v0 + l][6][i] + RING[v0 + l][7][i]; in[l] = u + l * N; }
    autom(g, j < 4 ? WQ + ((long)t * NE + 6 + j % 2) * N : PHI + t * N, j < 2 || j == 7 ? 2 * N - 1 : 1);
    product(x, in, n, g, j == 4 ? 19 : j == 5 ? 36 : 0, j < 4 ? 1 : -1);
  }
  FOR(l, n) quotients(x + l, W2 + (long)(v0 + l) * N * 128 + 32 * t + 8, 128);
  free(u);
}
void lb_queries(const u32 *seed, const u8 *d, u8 *w2, i64 *w) {
  COD = d, W2 = w2, WQ = w, NE = 8 + (1 << S.a - 11);
  lb_phi(seed, PHI);
  pfor(TH, (NE + 15) / 16 * 3, query, 0);
  EQ = calloc(3 * S.np, sizeof *EQ);
  if (!KP) KP = al(7 * sizeof *KP), KN = al(7 * sizeof *KN);
  packing_keys();
  pfor(TH, 32, packing_terms, 0);
  long rows = (S.sparse ? 8L : 1L) << S.a;
  WL = calloc(rows, 24);
  FOR(p, rows) {
    long r = S.sparse ? T->pi[p] : p;
    if (r < S.R) FOR(t, 3) { i64 x = w[((long)t * NE + 8) * N + r]; FOR(j, 4) ((i16 *)WL)[(p / 2 * 12 + 4 * t + j) * 2 + (p & 1)] = cut(&x, 14); }
  }
  pfor(TH, S.sparse ? S.G : 8 * S.np, table_terms, 0);
  pfor(TH, (S.np + 15) / 16 * 3, ring_terms, 0);
  (free)(EQ), (free)(WL);
}
