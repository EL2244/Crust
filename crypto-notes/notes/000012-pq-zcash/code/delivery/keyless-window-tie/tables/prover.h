// The prover of Protocol S
#pragma once
static void peq(const F *r, int n, F *o, F c) { // feq, in parallel
  int lo = n < 12 ? n : 12;
  std::vector<F> a(1 << lo), b(1L << (n - lo));
  feq(r, lo, &a[0], F1), feq(r + lo, n - lo, &b[0], c);
#pragma omp parallel for schedule(static)
  FOR(h, b.size()) for (long i = 0; i < 1 << lo; i += 4) VS(o + (h << lo) + i, vm(VL(&a[i]), _mm512_broadcast_i32x4(b[h])));
}
static int cheat; // tests: a false value is carried past this many checks
static double stime_[5];
// pt: the points; val: the claimed values
static void tables_prove(Tr *t, const List &ls, ExactTree &T, F *P, F (*pt)[PB_], const F *val) {
  const TLayout &y = ls.y;
  int m = y.lo + 7;
  double t0 = now();
  tr_pub(t, T.nd + 32, 32), tr_pub(t, pt, 16 * NPT * PB_), tr_pub(t, val, 16 * NT);
  F tau[4], et[16], s[VB], v = F0, g[2], h[2 * NPT][60] = {}, tb[2 * NPT][15][16];
  tr_xof(t, 0, tau, 4), feq(tau, 4, et, F1);
  FOR(i, NT) v ^= fm(et[i], val[i]);
  auto tables = [&] { FOR(k, 2 * NPT) FOR(j, 15) feq(h[k] + 4 * j, 4, tb[k][j], F1); };
  FOR(p, NPT) memcpy(h[2 * p], pt[p], 16 * XB), memcpy(h[2 * p] + XB, tau, 64), memcpy(h[2 * p + 1], pt[p] + XB, 16 * IB);
  F *sum[2] = {(F *)huge(16 << VB), (F *)huge(16 << VB)};
  FOR(b, PARTS) if (ls.used[b]) {
    int k = y.type(b), n = k & 1 ? IB : XB + 4;
    static F e[3][1 << 14];
    if (!b || k != y.type(b - 1)) FOR(j, 3) feq(h[k] + 14 * j, 14, e[j], F1);
    std::vector<F> w(ls.used[b]);
    const u64 *a = ls.addr + (b << y.lo);
#pragma omp parallel for schedule(static)
    FOR(i, ls.used[b]) {
      u64 x = a[i] & (1ULL << n) - 1;
      w[i] = fm(fm(ls.c[(b << y.lo) + i], e[0][x & 16383]), fm(e[1][x >> 14 & 16383], e[2][x >> 28]));
    }
    FOR(i, ls.used[b]) sum[k & 1][a[i] >> n] ^= w[i];
  }
  for (int i = VB; i--;) s[i] = sum_round(t, sum[0], sum[1], 1L << i, &v, 0);
  g[0] = sum[0][0], g[1] = sum[1][0];
  if (cheat > 0) g[0] = fm(v, finv(g[1])); // passes the test on the product
  tr_send(t, g, 2);
  F lam = tr_ch(t, 0), r[40], q[40];
  v = g[0] ^ fm(lam, g[1]);
  FOR(k, 2 * NPT) memcpy(h[k] + (k & 1 ? IB : XB + 4), s, 16 * VB);
  tables();
  stime_[0] = now() - t0, t0 = now();
  // a chunk is 4,096 slots; node j of a layer is an array of 512 registers
  std::vector<long> live;
  long nc = ls.slots() >> 12;
  FOR(c, nc) if ((c << 12 & (1L << y.lo) - 1) < ls.used[c >> (y.lo - 12)]) live.push_back(c);
  E8 *A = (E8 *)huge(128L * 8192 * live.size());
  FOR(k, 4) {
    long n = 512L << k;
    std::vector<F> wc(nc, F1), a(8 * nc, F0), b(8 * nc, F0);
    if (k) feq(r + k + 12, m - 12, &wc[0], F1);
    auto send = [&](F h0, F hi, int i) {
      int u = y.order(k, i);
      if (k) g[0] = fm(v ^ h0, finv(r[u])) ^ hi, g[1] = hi;
      else g[0] = h0, g[1] = hi;
      tr_send(t, g, 2);
      F x = q[u] = tr_ch(t, 0);
      v = k ? h0 ^ fm(x, g[0] ^ fm(x, hi)) : h0 ^ fm(x, v ^ hi ^ fm(x, hi));
      return x;
    };
    F x = F0;
    for (int i = 0; i <= k + 9; i++, n /= 2) { // fold by the last challenge, then sum
      long hf = n / 2;
      std::vector<E8> w(hf + 1);
      if (k && hf) { // weights of the variables that are left inside a chunk: slot bits from the lowest, then j
        F c[16];
        int u = 0;
        FOR(z, 12) if (8 * hf > 1L << z) c[u++] = r[k + z];
        FOR(z, k) if (8 * hf > 4096L << z) c[u++] = r[z];
        std::vector<F> e(8 * hf);
        feq(c, u, &e[0], F1);
        FOR(z, hf) w[z] = e8load(&e[8 * z]);
      }
      F o[2] = {};
      E8 X = e8b(x);
#pragma omp parallel
      {
        F s2[2] = {};
#pragma omp for schedule(dynamic, 4)
        FOR(l, live.size()) {
          E8 *p = A + 8192 * l, *u = p + 4096;
          long c = live[l];
          if (!i) {
            int bl = c >> (y.lo - 12), ty = y.type(bl);
            long left = ls.used[bl] - (c << 12 & (1L << y.lo) - 1);
            FOR(z, 512) {
              E8 f[16];
              __mmask8 mk = left >= 8 * z + 8 ? 255 : left > 8 * z ? (1 << left - 8 * z) - 1 : 0;
              V ad = VL(ls.addr + (c << 12) + 8 * z);
              FOR(j, 15) {
                E8 t0 = e8load(tb[ty][j]), t1 = e8load(tb[ty][j] + 8);
                V ix = _mm512_srli_epi64(ad, 4 * j);
                f[j] = {_mm512_maskz_permutex2var_epi64(mk, t0.l, ix, t1.l), _mm512_maskz_permutex2var_epi64(mk, t0.h, ix, t1.h)};
              }
              f[15] = e8load(ls.c + (c << 12) + 8 * z);
              if (ty & 1) f[15] = f8m(f[15], e8b(lam));
              for (int d = 8; d >= 2 << k; d /= 2) FOR(j, d) f[j] = f8m(f[2 * j], f[2 * j + 1]);
              FOR(j, 1 << k) p[512 * j + z] = f[2 * j], u[512 * j + z] = f[2 * j + 1];
            }
          } else
            FOR(z, n) p[z] = e8x(p[z], f8m(X, e8x(p[z], p[n + z]))), u[z] = e8x(u[z], f8m(X, e8x(u[z], u[n + z])));
          if (!hf) { e8store(&a[8 * c], *p), e8store(&b[8 * c], *u); continue; }
          A8 c0 = {}, c1 = {};
          if (k) FOR(z, hf) c0 = a8x(c0, e8p(w[z], f8m(p[z], u[z]))), c1 = a8x(c1, e8p(w[z], f8m(e8x(p[z], p[hf + z]), e8x(u[z], u[hf + z]))));
          else FOR(z, hf) c0 = a8x(c0, e8p(p[z], u[z])), c1 = a8x(c1, e8p(e8x(p[z], p[hf + z]), e8x(u[z], u[hf + z])));
          s2[0] ^= fm(wc[c], e8sum(f8r(c0))), s2[1] ^= fm(wc[c], e8sum(f8r(c1)));
        }
#pragma omp critical
        o[0] ^= s2[0], o[1] ^= s2[1];
      }
      if (hf) x = send(o[0], o[1], i);
    }
    for (int i = k + 9, u = m - 10; u >= 0; i++, u--) { // chunk << 3 | lane, from the top
      long hf = 1L << u;
      F c[20], o[2] = {};
      FOR(z, u) c[z] = r[k + (z < 3 ? z : z + 9)];
      std::vector<F> e(hf, F1);
      if (k) feq(c, u, &e[0], F1);
      FOR(z, hf) o[0] ^= fm(e[z], fm(a[z], b[z])), o[1] ^= fm(e[z], fm(a[z] ^ a[hf + z], b[z] ^ b[hf + z]));
      x = send(o[0], o[1], i);
      FOR(z, hf) a[z] ^= fm(x, a[z] ^ a[hf + z]), b[z] ^= fm(x, b[z] ^ b[hf + z]);
    }
    g[0] = a[0], g[1] = b[0];
    if (cheat > 1) g[0] = fm(v, finv(g[1]));
    tr_send(t, g, 2);
    r[0] = tr_ch(t, 0), v = g[0] ^ fm(r[0], g[0] ^ g[1]);
    memcpy(r + 1, q, 16 * (m + k));
  }
  unhuge(A, 128L * 8192 * live.size());
  stime_[1] = now() - t0, t0 = now();
  F *Bt = (F *)huge(16 << 16), *Wt = (F *)huge(16 << 16), *B0 = (F *)huge(16 << 16), eb_[128], ej[16];
  std::vector<F> el(1L << y.lo);
  peq(r + 4, y.lo, &el[0], F1), feq(r + 4 + y.lo, 7, eb_, F1), feq(r, 4, ej, F1);
#pragma omp parallel for schedule(dynamic)
  FOR(b, PARTS) {
    int ty = y.type(b);
    if (ty < 0) continue;
    std::vector<F> hs(4096, F0);
    F *o = Bt + 512 * b;
    FOR(i, ls.used[b]) {
      long e = (b << y.lo) + i;
      FOR(j, 15) o[16 * j + (ls.addr[e] >> 4 * j & 15)] ^= el[i];
      FOR(j, 16) hs[256 * j + ((u8 *)(ls.c + e))[j]] ^= el[i];
    }
    FOR(i, 4096) FOR(j, 8) if (i >> j & 1) o[256 + i / 256 * 8 + j] ^= hs[i];
    FOR(i, 240) Wt[512 * b + i] = fm(fm(eb_[b], ej[i / 16]), tb[ty][i / 16][i % 16]);
    FOR(i, 128) Wt[512 * b + 256 + i] = fm(fm(eb_[b], ej[15]), fm(ty & 1 ? lam : F1, uf((u128)1 << i)));
  }
  memcpy(B0, Bt, 16 << 16);
  for (int i = 16; i--;) q[i] = sum_round(t, Wt, Bt, 1L << i, &v, 0);
  F u[128] = {}, e9[512], sg[7], es[128], col[128];
  feq(q + 7, 9, e9, F1);
  FOR(i, 512) FOR(j, 128) u[j] ^= fm(e9[i], B0[128 * i + j]);
  if (cheat > 2) { F e7[128]; feq(q, 7, e7, F1); u[5] ^= fm(fm(v, finv(Wt[0])) ^ fdot(e7, u, 128), finv(e7[5])); }
  tr_send(t, u, 128);
  tr_xof(t, 0, sg, 7), feq(sg, 7, es, F1);
  v = F0;
  FOR(i, 128) {
    F x = F0;
    col[i] = F0;
    FOR(k, 128) x ^= fm(u[k], fsn(uf((u128)1 << k), i)), col[i] ^= fm(es[k], fsn(uf((u128)1 << i), 128 - k & 127));
    v ^= fm(es[i], fsn(x, 128 - i & 127));
  }
  static LM lamb;
  lm_make(&lamb, col);
  memmove(r, r + 4, 16 * y.lo), memcpy(r + y.lo, q + 9, 112), memcpy(r + m, q + 7, 32);
  long N = 1L << y.vars();
  F *a = (F *)huge(16 * N), *f = (F *)huge(16 * N);
  peq(r, y.vars(), a, F1);
#pragma omp parallel for schedule(static)
  FOR(i, N) a[i] = lm_ap(&lamb, a[i]), f[i] = i < N / 4 * 3 ? P[i] : F0;
  stime_[2] = now() - t0, t0 = now();
  open_prove(t, y.open(), {&T}, a, f, v);
  unhuge(a, 16 * N), unhuge(f, 16 * N);
  stime_[3] = now() - t0;
}
