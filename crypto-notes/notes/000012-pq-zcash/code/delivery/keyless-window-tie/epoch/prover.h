// The prover of K. A block is 512 nodes: bits 0 to 2 of a node's number pick a 64-bit slot of a register, and bits 3 to 8
// are bound first, from the values on the grid {0, 1, infinity}^6, while the states are still bits.
#pragma once
#define GF(x, m) _mm512_gf2p8affine_epi64_epi8(x, m, 0)
static V TURN; // byte 8 i + j <- byte 8 j + i
#define BT(x) _mm512_permutexvar_epi8(TURN, x)
AI void turn8(V *a) { // 8 x 8 transpose of 64-bit words
  V b[8], c[8];
  FOR(i, 4) b[2 * i] = _mm512_unpacklo_epi64(a[2 * i], a[2 * i + 1]), b[2 * i + 1] = _mm512_unpackhi_epi64(a[2 * i], a[2 * i + 1]);
  FOR(h, 2) FOR(i, 2) c[4 * h + i] = _mm512_shuffle_i64x2(b[4 * h + i], b[4 * h + i + 2], 0x88), c[4 * h + i + 2] = _mm512_shuffle_i64x2(b[4 * h + i], b[4 * h + i + 2], 0xdd);
  FOR(i, 4) a[i] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0x88), a[i + 4] = _mm512_shuffle_i64x2(c[i], c[i + 4], 0xdd);
}
static u64 byte_map(const F *w, int o) { // bit k of the input adds byte o of w[k]
  u8 c[8];
  FOR(k, 8) c[k] = ((const u8 *)(w + k))[o];
  return mat_cols(c);
}
AI void linear8(V *A) { // theta, rho and pi
  V C[5], B[25];
  FOR(x, 5) C[x] = vx3(vx3(A[x], A[x + 5], A[x + 10]), A[x + 15], A[x + 20]);
  _Pragma("GCC unroll 5") FOR(x, 5) {
    V D = _mm512_rol_epi64(C[(x + 1) % 5], 1);
    _Pragma("GCC unroll 5") FOR(y, 5) B[PIx(x, y)] = _mm512_rolv_epi64(vx3(A[x + 5 * y], D, C[(x + 4) % 5]), _mm512_set1_epi64(RHO[x + 5 * y]));
  }
  memcpy(A, B, sizeof B);
}
AI void before_chi(V *A, int l) { // the input of chi in round l
  FOR(r, l) {
    V B[25];
    linear8(A);
    _Pragma("GCC unroll 25") FOR(i, 25) B[i] = _mm512_ternarylogic_epi64(A[i], A[i / 5 * 5 + (i + 1) % 5], A[i / 5 * 5 + (i + 2) % 5], 0xd2);
    memcpy(A, B, sizeof B);
    A[0] = vx(A[0], _mm512_set1_epi64(RC[12 + r]));
  }
  linear8(A);
}
static void undo_linear(const F *b, F *a) { // theta is 1 + E on the columns' parities, and is inverted there
  static u64 M[320][10];
  if (!M[0][5]) {
    FOR(x, 5) FOR(z, 64) {
      u64 *r = M[64 * x + z];
      r[x] ^= 1ULL << z, r[(x + 4) % 5] ^= 1ULL << z, r[(x + 1) % 5] ^= 1ULL << (z + 63 & 63), r[5 + x] = 1ULL << z;
    }
    FOR(i, 320) {
      int p = i;
      while (!(M[p][i / 64] >> i % 64 & 1)) p++;
      FOR(k, 10) std::swap(M[p][k], M[i][k]);
      FOR(j, 320) if (j != i && M[j][i / 64] >> i % 64 & 1) FOR(k, 10) M[j][k] ^= M[i][k];
    }
  }
  F c[320] = {}, d[320] = {};
  FOR(x, 5) FOR(y, 5) FOR(z, 64) c[64 * x + z] ^= a[64 * (x + 5 * y) + z] = b[64 * PIx(x, y) + (z + RHO[x + 5 * y] & 63)];
  FOR(i, 320) FOR(j, 320) if (M[i][5 + j / 64] >> j % 64 & 1) d[i] ^= c[j];
  FOR(x, 5) FOR(y, 5) FOR(z, 64) a[64 * (x + 5 * y) + z] ^= d[64 * ((x + 4) % 5) + z] ^ d[64 * ((x + 1) % 5) + (z + 63 & 63)];
}
struct Layer {
  int lanes; // those with a weight
  V M[25][16];
  E8 u[200];
  // the weighted sum at the points of the grid below pt; x holds 2^k states, whose bytes are turned
  void grid(const V *x, int k, int pt, int inf, V *room, E8 w, A8 *G) const {
    if (k) {
      long h = 25L << (k - 1);
      grid(x, k - 1, 3 * pt, inf, room, w, G), grid(x + h, k - 1, 3 * pt + 1, inf, room, w, G);
      FOR(i, h) room[i] = vx(x[i], x[h + i]);
      return grid(room, k - 1, 3 * pt + 2, 1, room + h, w, G);
    }
    V a[16] = {};
    FOR(i, lanes) {
      V p = x[i / 5 * 5 + (i + 1) % 5], q = x[i / 5 * 5 + (i + 2) % 5], t = inf ? _mm512_and_si512(p, q) : _mm512_ternarylogic_epi64(x[i], p, q, 0xd2);
      _Pragma("GCC unroll 16") FOR(o, 16) a[o] = vx(a[o], GF(t, M[i][o]));
    }
    turn8(a), turn8(a + 8);
    E8 y = {BT(vx3(vx3(a[0], a[1], a[2]), vx3(a[3], a[4], a[5]), vx(a[6], a[7]))),
            BT(vx3(vx3(a[8], a[9], a[10]), vx3(a[11], a[12], a[13]), vx(a[14], a[15])))};
    G[pt] = a8x(G[pt], e8p(y, w));
  }
  // for two rows of the table: the sum at the first, and the leading coefficient along the line
  void eval(const E8 *a, const E8 *b, F *o) const {
    A8 s = {}, t = {};
    FOR(i, lanes) {
      int j = 8 * (i / 5 * 5 + (i + 1) % 5), k = 8 * (i / 5 * 5 + (i + 2) % 5);
      FOR(z, 8) {
        s = a8x(s, e8p(u[8 * i + z], e8x(e8x(a[8 * i + z], a[k + z]), f8m(a[j + z], a[k + z]))));
        if (b) t = a8x(t, e8p(u[8 * i + z], f8m(e8x(a[j + z], b[j + z]), e8x(a[k + z], b[k + z]))));
      }
    }
    o[0] = e8sum(f8r(s)), o[1] = e8sum(f8r(t));
  }
};
static void bit_sums(F *s, const F *w, const F *f, long n, long step = 1) { // s[c] = sum_J w[J] bit c of f[step J]
  memset(s, 0, 2048);
#pragma omp parallel
  {
    F *h = (F *)calloc(16, 4096);
#pragma omp for schedule(static)
    FOR(j, n) FOR(b, 16) h[256 * b + ((const u8 *)(f + step * j))[b]] ^= w[j];
#pragma omp critical
    FOR(i, 4096) FOR(k, 8) if (i >> k & 1) s[i / 256 * 8 + k] ^= h[i];
    free(h);
  }
}
static void peq(const F *r, int n, F *o, F c) { // feq, in parallel
  int lo = n < 12 ? n : 12;
  std::vector<F> a(1 << lo), b(1L << (n - lo));
  feq(r, lo, &a[0], F1), feq(r + lo, n - lo, &b[0], c);
#pragma omp parallel for schedule(static)
  FOR(h, b.size()) for (long i = 0; i < 1 << lo; i += 4) VS(o + (h << lo) + i, vm(VL(&a[i]), _mm512_broadcast_i32x4(b[h])));
}
struct EpochOut { F share[8], th, value; };
static const char *cheat = ""; // tests
static F gap[8];               // tests: the true top plus that of the committed tree
static F chi_sum(const F *u, const F *a) { // sum_q u(q) chi(L a)(q)
  F c[320] = {}, b[1600], s = F0;
  FOR(i, 1600) c[i % 320] ^= a[i];
  FOR(x, 5) FOR(y, 5) FOR(z, 64)
    b[64 * PIx(x, y) + (z + RHO[x + 5 * y] & 63)] = a[64 * (x + 5 * y) + z] ^ c[64 * ((x + 4) % 5) + z] ^ c[64 * ((x + 1) % 5) + (z + 63 & 63)];
  FOR(i, 1600) {
    int e = i / 64, y = e / 5 * 5;
    s ^= fm(u[i], b[i] ^ fm(b[64 * (y + (e + 1) % 5) + i % 64] ^ F1, b[64 * (y + (e + 2) % 5) + i % 64]));
  }
  return s;
}
static double etime[5];
static EpochOut epoch_prove(Tr *t, Epoch &E, const F *digest, const std::vector<std::vector<F>> &pt) {
  const EShape &s = E.s;
  int m = s.m0() + 1, odd = s.m0() & 1, nv = s.vars(), cl = s.c();
  long N = 1L << nv, nb = 1L << (m - 9);
  double t0 = now();
  u8 tb[64];
  FOR(i, 64) tb[i] = i % 8 * 8 + i / 8;
  TURN = VL(tb);
  OpenShape os = eopen(s);
  EpochOut out = {};
  F spw = uf(E.sp), c[64] = {}, *in = E.in;
  tr_pub(t, digest, 32), tr_pub(t, &spw, 16), tr_pub(t, E.top + (2 << odd), 32 << odd);
  for (auto &p : pt) tr_pub(t, &p[0], 16 * p.size());
  if (pt.size() * pt[0].size() % 2 == 0) tr_pub(t, c, 16);
  Tree T;
  std::vector<const F *> rows;
  FOR(r, 3 << (os.mu[0] - 2)) rows.push_back(in + ((r << os.lk[0]) ^ N / 2));
  T.build(0, rows, os.lk[0], os.lr[0]);
  T.commit(t);
  etime[0] = now() - t0, t0 = now();
  F *a = (F *)huge(16 * N), *w = (F *)huge(16 * N);
  // weights of the shares: row i adds eq(r, i) eq(r', j) at the place of its word j
  std::vector<std::vector<F>> er(s.slices(), std::vector<F>(1L << s.lgR)), ew(s.slices(), std::vector<F>(32));
  FOR(j, s.slices()) feq(&pt[j][0], 5, &ew[j][0], F1), peq(&pt[j][5], s.lgR, &er[j][0], F1);
#pragma omp parallel
  {
    F x[8] = {}, row[256];
#pragma omp for schedule(static)
    FOR(i, E.R) { E.row(i, row); FOR(j, s.slices()) x[j] ^= fm(er[j][i], fdot(&ew[j][0], row + 32 * j, 32)); }
#pragma omp critical
    FOR(j, 8) out.share[j] ^= x[j];
  }
  if (!strcmp(cheat, "share")) out.share[1] ^= F1;
  tr_send(t, out.share, s.slices());
  out.th = tr_ch(t, PREFIX_BITS);
  std::vector<F> tp(1L << s.lgR, F1);
  for (size_t i = 1; i < tp.size(); i++) tp[i] = fm(tp[i - 1], out.th);
  F pre[128], val[128], r[32], vp[33], rho[32], u[2048] = {}, av[1600];
  bit_sums(pre, &tp[0], in + N / 2 + 1, tp.size(), 8L << cl);
  if (!strcmp(cheat, "prefix")) pre[100] ^= F1;
  FOR(i, 32) out.value ^= fm(pre[96 + i], uf((u128)1 << i));
  tr_send(t, pre, 128);
  tr_xof(t, 0, c, m + 8);
  memcpy(r, c, 16 * m), feq(c + m, 8, u, F1);
  vp[0] = c[m + 7], memcpy(vp + 1, r, 16 * m);
  peq(vp, m + 1, w, F1), bit_sums(val, w, in, N / 4);
  F err = F0; // tests: what a false top adds to the verifier's claim
  FOR(x, 4) FOR(p, 256) if (fu(gap[2 * x + p / 128]) >> p % 128 & 1) err ^= fm(u[p], w[2 * x] ^ w[2 * x + 1]);
  if (!strcmp(cheat, "values")) val[0] ^= fm(err, finv(u[0] ^ u[128]));
  tr_send(t, val, 128);
  // blocks that hold only padding are not stored
  std::vector<long> slot(nb, -1), live;
  FOR(g, nb) {
    bool pad = g > 0;
    u64 x = g >= nb / 2 ? ~0ULL : 0, *p = (u64 *)(in + 4096 * g);
    for (long i = 0; pad && i < 8192; i++) pad = p[i] == x;
    if (!pad) slot[g] = live.size(), live.push_back(g);
  }
  V *IN_ = (V *)huge(65536 * live.size());
  E8 *TB_ = (E8 *)huge(8 * 25600 * (live.size() + 8)), *pads = TB_ + 1600 * live.size();
#pragma omp parallel for schedule(static)
  FOR(k, live.size()) FOR(x, 64) FOR(h, 2) {
    V *o = IN_ + 1024 * k + 16 * x + 8 * h;
    FOR(l, 8) o[l] = VL(in + 4096 * live[k] + 64 * x + 8 * l + 4 * h);
    turn8(o);
  }
  auto states = [&](long k, int l, V *x) { // in the order of the grid: bit 3 of the node's number is the top index bit
    FOR(y, 64) {
      int z = 0;
      FOR(b, 6) z |= (y >> b & 1) << (5 - b);
      V *p = x + 25 * z;
      FOR(i, 4) p[i] = _mm512_set1_epi64(E.key[i]), p[21 + i] = ZV;
      memcpy(p + 4, IN_ + 1024 * k + 16 * y, 1024);
      p[20] = _mm512_set1_epi64((live[k] >= nb / 2 ? 4ULL : 5ULL) << 48 | 0xABULL << 56);
      before_chi(p, l);
    }
  };
  etime[1] = now() - t0, t0 = now();
  F v = F0;
  static Layer Y;
  for (int l = 11; l >= 0; l--) {
    Y.lanes = l == 11 ? 4 : 25;
    FOR(i, 25) FOR(j, 8) { Y.u[8 * i + j] = e8load(u + 64 * i + 8 * j); FOR(o, 16) ((u64 *)&Y.M[i][o])[j] = byte_map(u + 64 * i + 8 * j, o); }
    F pc[2], o2[2], lo[8], G[729] = {}, pw[2] = {};
    FOR(j, 2) {
      V x[25];
      u64 k[25], q[16];
      memset(q, j ? 255 : 0, 128), absorb(k, E.key, q, (5ULL - j) << 48, 0x2B);
      FOR(i, 25) x[i] = _mm512_set1_epi64(k[i]);
      before_chi(x, l);
      FOR(p, 1600) e8put(pads + 200 * j, p, uf(((u64 *)(x + p / 64))[0] >> p % 64 & 1));
      Y.eval(pads + 200 * j, 0, o2), pc[j] = o2[0];
    }
    std::vector<F> hi(nb);
    feq(r, 3, lo, F1), feq(r + 9, m - 9, &hi[0], F1);
    FOR(g, nb) if (slot[g] < 0) pw[g >= nb / 2] ^= hi[g];
#pragma omp parallel
    {
      V *x = (V *)aligned_alloc(64, 64 * 3200);
      A8 *A = (A8 *)aligned_alloc(64, sizeof(A8) * 729);
      memset(A, 0, sizeof(A8) * 729);
#pragma omp for schedule(dynamic, 4)
      FOR(k, live.size()) {
        states(k, l, x);
        FOR(i, 1600) x[i] = BT(x[i]);
        Y.grid(x, 6, 0, 0, x + 1600, f8m(e8load(lo), e8b(hi[live[k]])), A);
      }
#pragma omp critical
      FOR(i, 729) G[i] ^= e8sum(f8r(A[i]));
      free(x), free(A);
    }
    FOR(i, 729) { int f = 1; for (int y = i; y; y /= 3) f &= y % 3 < 2; if (f) G[i] ^= fm(pw[0], pc[0]) ^ fm(pw[1], pc[1]); }
    auto send = [&](F h0, F h1, F hinf, int b) {
      F g[2] = {h0 ^ h1 ^ hinf, hinf};
      tr_send(t, g, 2);
      F x = rho[b] = tr_ch(t, 0);
      v = h0 ^ fm(x, g[0] ^ fm(x, g[1]));
      return x;
    };
    for (int i = 0, n = 243; i < 6; i++, n /= 3) {
      F e[32], h[3] = {};
      feq(r + 4 + i, 5 - i, e, F1);
      FOR(y, 32 >> i) {
        int p = 0;
        FOR(b, 5 - i) p = 3 * p + (y >> b & 1);
        FOR(j, 3) h[j] ^= fm(e[y], G[j * n + p]);
      }
      F x = send(h[0], h[1], h[2], 3 + i);
      FOR(p, n) G[p] ^= fm(x, G[p] ^ G[n + p] ^ G[2 * n + p] ^ fm(x, G[2 * n + p]));
    }
    F e6[64];
    static V FM_[8][16];
    feq(rho + 3, 6, e6, F1);
    FOR(g, 8) FOR(o, 16) { // byte z of a turned word has bit 7 - k from state 8 g + k
      F q[8];
      FOR(k, 8) { int z = 8 * g + k, y = 0; FOR(b, 6) y |= (z >> b & 1) << (5 - b); q[7 - k] = e6[y]; }
      FM_[g][o] = _mm512_set1_epi64(byte_map(q, o));
    }
    std::vector<E8 *> e(8 * nb);
    FOR(i, 8 * nb) e[i] = slot[i / 8] < 0 ? pads + 200 * (i >= 4 * nb) : TB_ + 200 * (8 * slot[i / 8] + i % 8);
    E8 *spare = pads + 400;
    for (int i = 6; i <= m; i++) { // fold by the last challenge, then sum
      long n = 1L << (m - i);
      int b = i < 9 ? i - 6 : i;
      F q[32], h[2] = {};
      int k = 0;
      for (int j = i + 1; j < m; j++) q[k++] = r[j < 9 ? j - 6 : j];
      std::vector<F> wt(n / 2 + 1);
      std::vector<E8 *> f(n);
      feq(q, k, &wt[0], F1);
      E8 x = e8b(i > 6 ? rho[i < 10 ? i - 7 : i - 1] : F0);
      auto ispad = [&](E8 *p) { return p == pads || p == pads + 200; };
      auto fold = [&](long j) {
        if (i == 6) return f[j] = e[j];
        E8 *p = e[2 * j], *y = e[2 * j + 1], *o = !ispad(p) ? p : !ispad(y) ? y : p == y ? 0 : spare;
        if (!o) return f[j] = p;
        FOR(z, 200) o[z] = e8x(p[z], f8m(x, e8x(p[z], y[z])));
        return f[j] = o;
      };
      if (i == m) { fold(0), e = f; break; }
#pragma omp parallel
      {
        F s2[2] = {}, o[2];
        V *st = (V *)aligned_alloc(64, 64 * 1600);
#pragma omp for schedule(dynamic, 4)
        FOR(j, n / 2) {
          if (i == 6 && j % 4 == 0 && slot[j / 4] >= 0) { // the whole block, from bits to field elements
            states(slot[j / 4], l, st);
            FOR(ln, 25) {
              V W[8][8];
              FOR(g, 8) {
                V y[8];
                FOR(k2, 8) y[k2] = st[25 * (8 * g + k2) + ln];
                turn8(y);
                FOR(z, 8) W[z][g] = GF(_mm512_set1_epi64(0x8040201008040201ULL), BT(y[z]));
              }
              FOR(z, 8) {
                V ac[16] = {};
                FOR(g, 8) _Pragma("GCC unroll 16") FOR(o_, 16) ac[o_] = vx(ac[o_], GF(W[z][g], FM_[g][o_]));
                turn8(ac), turn8(ac + 8);
                FOR(y, 8) e[2 * j + z][8 * ln + y] = {BT(ac[y]), BT(ac[8 + y])};
              }
            }
          }
          E8 *p = fold(2 * j), *y = fold(2 * j + 1);
          if (p == y) o[0] = pc[p != pads], o[1] = F0;
          else Y.eval(p, y, o);
          FOR(z, 2) s2[z] ^= fm(wt[j], o[z]);
        }
#pragma omp critical
        h[0] ^= s2[0], h[1] ^= s2[1];
        free(st);
      }
      e = f;
      send(h[0], h[0] ^ fm(v ^ h[0], finv(r[b])), h[1], b);
    }
    F bv[1600];
    FOR(p, 1600) bv[p] = e8get(e[0], p);
    undo_linear(bv, av);
    if (!strcmp(cheat, "carried")) { // the test of the round is linear in value 256
      F y = chi_sum(u, av);
      av[256] ^= F1, y ^= chi_sum(u, av);
      av[256] ^= F1 ^ (err = fm(err, finv(y)));
    }
    tr_send(t, l ? av : av + 256, l ? 1600 : 1024);
    memcpy(r, rho, 16 * m);
    if (l) tr_xof(t, 0, c, 11), feq(c, 11, u, F1), err = fm(err, u[256]);
  }
  unhuge(IN_, 65536 * live.size()), unhuge(TB_, 8 * 25600 * (live.size() + 8));
  etime[2] = now() - t0, t0 = now();
  F tau[40], sg[32], sum[128], e3[8], es[128], col[128];
  tr_xof(t, 0, tau, 5), tr_xof(t, 0, sg, 15 + s.slices());
  F t3 = DEL == 33 ? F0 : tau[3], t4 = tau[4], *mu = sg + 7, *nu = mu + s.slices();
  feq(tau, 3, e3, F1), feq(sg, 7, es, F1);
  FOR(i, 128) { sum[i] = fm(t3, val[i]) ^ fm(t4, pre[i]); FOR(k, 8) sum[i] ^= fm(e3[k], av[256 + 128 * k + i]); }
  v = F0;
  FOR(i, 128) {
    F x = F0;
    col[i] = F0;
    FOR(k, 128) x ^= fm(sum[k], fsn(uf((u128)1 << k), i)), col[i] ^= fm(es[k], fsn(uf((u128)1 << i), 128 - k & 127));
    v ^= fm(es[i], fsn(x, 128 - i & 127));
  }
  if (DEL == 31) memset(mu, 0, 16 * s.slices());
  if (DEL == 32) memset(nu, 0, 128);
  FOR(j, s.slices()) v ^= fm(mu[j], out.share[j]);
  static LM lam;
  lm_make(&lam, col);
  memcpy(tau + 3, rho, 16 * m), peq(tau, nv, a, F1);
#pragma omp parallel for schedule(static)
  FOR(j, N / 4) a[j] ^= fm(t3, w[j]);
  FOR(i, tp.size()) a[N / 2 + 1 + (i << (cl + 3))] ^= fm(t4, tp[i]);
#pragma omp parallel for schedule(static)
  FOR(j, N) a[j] = lm_ap(&lam, a[j]);
  FOR(k, 8) a[k] ^= nu[k];
  FOR(j, s.slices()) {
    FOR(k, 32) ew[j][k] = fm(ew[j][k], mu[j]);
#pragma omp parallel for schedule(static)
    FOR(i, E.R) FOR(k, std::min(32L, 2 * s.own() - 32 * j)) {
      long y = (32 * j + k) / 2, z = std::min(y / 3, (1L << cl) - 1);
      a[N / 2 + 8 * ((i << cl) + z) + 2 * (y - 3 * z) + (k & 1)] ^= fm(er[j][i], ew[j][k]);
    }
    for (int l = 2; l < s.hc; l++) FOR(k, 2 * s.sibs(l)) {
      long y = 2 * s.at(l) + k - 32 * j;
      if (y >= 0 && y < 32) FOR(i, E.R) {
        long x = (1L << (s.m0() - 2 * l)) + (i << s.lgm >> 2 * (l - 2));
        a[2 * ((x & -4) + s.child(l, x & 3, k / 2)) + (k & 1)] ^= fm(er[j][i], ew[j][y]);
      }
    }
  }
#pragma omp parallel for schedule(static)
  FOR(j, N / 2) { F x = a[j]; a[j] = a[N / 2 + j], a[N / 2 + j] = x, w[j] = in[N / 2 + j], w[N / 2 + j] = j < N / 4 ? in[j] : F0; }
  etime[3] = now() - t0, t0 = now();
  open_prove(t, os, {&T}, a, w, v);
  T.drop(), unhuge(a, 16 * N), unhuge(w, 16 * N);
  etime[4] = now() - t0;
  return out;
}
