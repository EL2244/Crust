// inside Layer: unit grouping on the layers. nu units of m calls, call c = c' nu + i; weights w_i U_c'; unit digits of
// arity ua, Lagrange points 0..a-1
KBatch *kg = 0;
VI ua;
vector<F> uw, ut, scs;
vector<array<F, 2>> ws;
static const Lg &lag(const GF &f, int n) {
  static map<int, Lg> c;
  auto &l = c[f.s * 99 + n];
  if (l.d.empty()) {
    vector<F> p(n);
    for (int i = 0; i < n; i++) p[i] = i;
    l.init(f, p);
  }
  return l;
}
// one digit: h(1..e(a-1)) is posted, h(0) follows from the sum; returns the weights of the a points; sc collects the
// scale of the old claim
template <class H> vector<F> digit(const GF &f, Val &v, int a, int e, H h, F &sc, Xof &x) {
  int n = e * (a - 1);
  vector<F> c(n, 0);
  if (P)
    for (int t = 1; t <= n; t++) c[t - 1] = h(lag(f, a).at(f, t));
  Msg g = post("unit", f, c, n);
  x = chal("unit", f, n);
  F r = f.rnd(x);
  auto l = lag(f, n + 1).at(f, r);
  v.scale(l[0]);
  sc = f.mul(sc, l[0]);
  for (int t = 1; t <= n; t++) v.add(g, t - 1, l[t] ^ (t < a ? l[0] : 0));
  return lag(f, a).at(f, r);
}
static void vfold(const GF &f, F *o, vector<const F *> p, const vector<F> &l, size_t n) {
  for (size_t z = 0; z < n; z += 4) {
    Z a = _mm512_setzero_si512(), b = a, c = a;
    for (size_t i = 0; i < p.size(); i++) {
      Z x = _mm512_broadcast_i32x4(toX(l[i])), y = LD(p[i] + z);
      a ^= CZ(x, y, 0);
      b = X3(b, CZ(x, y, 1), CZ(x, y, 16));
      c ^= CZ(x, y, 17);
    }
    STO(o + z, f.red(a, b, c));
  }
} // S-form
void sums(int d) {
  auto &B = *kg;
  ws[d] = {0, 0};
  for (int i = 0; i < B.nu; i++) ws[d][0] ^= uw[i], ws[d][1] ^= (B.mm - 1) * B.nu + i < B.N ? uw[i] : 0;
}
F half(int d, int c, F *a, int h) {
  auto &B = *kg;
  F s = 0;
  for (int i = 0; i < B.C; i++)
    s ^= h ? B.pull1(d, c * B.nu * B.C + i, Es[d], a + 5120 * i) : B.pre1(d, i, a + 5120 * i);
  return B.f->mul(s >> B.f->SH, ws[d + !h][c == B.mm - 1]);
}
void topU(int c, F *a) {
  auto &B = *kg;
  memset(a + (B.C - 1) * 5120 + B.ow, 0, (ST - B.ow) * 16);
  memcpy(a + ST, B.Ain(P ? c * B.nu : c), ST * 16);
  memcpy(a + (B.C - 1) * 5120, B.Aout(P ? c * B.nu : c), 16 * B.ow);
  if (B.ht) B.jn0(c, a + ST), memcpy(a + (B.C - 1) * 5120, a + ST, ST * 16);
  for (int i = 1; i < B.C; i++)
    B.junc(c * B.C + i, a + 5120 * i + ST), memcpy(a + 5120 * (i - 1), a + 5120 * i + ST, ST * 16);
}
template <class T> F all(T f) {
  vector<F> s(kg->mm);
  _Pragma("omp parallel for schedule(dynamic)")
  for (int c = 0; c < kg->mm; c++) s[c] = f(c);
  F t = 0;
  for (F x : s) t ^= x;
  return t;
}
void glin(const GF &f, Val &v) {
  auto &B = *kg;
  int nu = B.nu, dn = 1;
  uw.assign(nu, 1);
  F sc = 1;
  Xof x;
  vector<F> je(B.N, 0), uf = ut; // tests: a prover with false junctions counts their errors je in its messages
  if (P && KER >= 0 && !B.ht) {
    alignas(64) F t[ST];
    B.xf = B.xj;
    for (int k = 0; k < B.K; k++)
      if (int c = k / B.C, i = k % B.C; i) {
        B.junc(c / nu * B.C + i, t);
        for (int l = 0; l < 25; l++) je[c] ^= lanesum(B.fe[25 * k - 25 + l] ^ B.ge[25 * k + l], t + 64 * l) >> f.SH;
      }
  }
  for (int a : ua) {
    vector<F> M(a * a, 0);
    if (P) {
      _Pragma("omp parallel for")
      for (int c = 0; c < B.N; c++) {
        int i = c % nu, j = i / dn;
        F s[16];
        for (int y = 0; y < a; y++) {
          F *p = B.Ain(c - i + j / a * a + y), t = 0;
          for (int l = 0; l < 25 + B.ow / 64; l++) t ^= lanesum(B.en(c, l), p + 64 * l);
          s[y] = f.mul(uw[i], t >> f.SH ^ f.mul(uf[j / a * a + y], je[c]));
        }
        _Pragma("omp critical")
        for (int y = 0; y < a; y++) M[j % a * a + y] ^= s[y];
      }
    }
    auto l = digit(
        f, v, a, 2,
        [&](vector<F> l) {
          F s = 0;
          for (int i = 0; i < a * a; i++) s ^= f.mul(M[i], f.mul(l[i / a], l[i % a]));
          return s;
        },
        sc, x);
    for (int i = 0; i < nu; i++) uw[i] = f.mul(uw[i], l[i / dn % a]);
    dn *= a;
    if (P) {
      for (int g = 0; g < nu / dn; g++) {
        F y = 0;
        for (int z = 0; z < a; z++) y ^= f.mul(l[z], uf[g * a + z]);
        uf[g] = y;
      }
      _Pragma("omp parallel for")
      for (int c = 0; c < B.mm; c++)
        for (int g = 0; g < nu / dn; g++) {
          vector<const F *> p;
          for (int y = 0; y < a; y++) p.push_back(B.Ain(c * nu + g * a + y));
          vfold(f, B.Ain(c * nu + g), p, l, ST + B.ow);
        }
    }
  }
  if (!P) {
    vector<F> w(B.N);
    for (int c = 0; c < B.N; c++) w[c] = uw[c % nu];
    v.c ^= f.mul(sc, B.late(w));
  }
  B.xf = B.xj;
  B.js = 0;
  for (int i = 0; i < nu; i++) B.js ^= f.mul(ut[i], uw[i]);
  ws.resize(C.J + 2);
  scs.assign(C.J + 2, 1);
  sums(C.J + 1);
  if (P)
    all([&](int c) {
      topU(c, B.U + (size_t)c * B.C * 5120);
      return 0;
    });
  tick("lin");
}
// Frobenius rounds, then unit digits of degree 3; leaves the packed pair (Y, U = O/e) and the map Phi/e
void glayer(int d, const GF &f, Val &v, And &E, vector<F> &Yo, vector<F> &Uo, size_t ns) {
  auto &B = *kg;
  int nu = B.nu, s = f.s, dn = 1, S = 8 * (E.s8 = B.s8);
  size_t lu = ns * S, n4 = ns;
  F *u = 0;
  vector<F> G, Ln(nu, 0), Ew = uw, lw(nu, 1);
  UV<F> Y, O, R;
  if (P) {
    v.c ^= all([&](int c) { return half(d, c, B.U + (size_t)c * B.C * 5120, 0); });
    u = amalloc<F>(nu * lu + 1024);
    size_t z = B.off(d, (B.mm - 1) * nu * B.C) / B.s8 * 8 * S;
    _Pragma("omp parallel for")
    for (int i = 0; i < nu; i++) memset(u + i * lu + z, 0, 16 * (lu - z));
    Y.assign(nu * n4 + 8, 0);
    B.yu(d, (u64 *)&Y[0], u);
    G.assign(s * s, 0);
    O.resize(nu * n4);
    Map yb;
    yb.build(&f.bsS[0], S, 0);
    int ch = max(1, 48 / nu);
    size_t st = (ns / ch + 8) & -8;
    _Pragma("omp parallel for")
    for (int c = 0; c < B.N; c++) {
      F x = B.val(d, c);
      _Pragma("omp critical")
      Ln[c % nu] ^= x;
    }
    _Pragma("omp parallel")
    {
      F *g = amalloc<F>(160 * 128), *t = g + 128 * 128, *o = amalloc<F>(128 * 128);
      memset(o, 0, 128 * 2048);
      memset(t, 0, 32 * 2048);
      _Pragma("omp for schedule(dynamic)")
      for (int q = 0; q < nu * ch; q++) {
        int i = q / ch;
        memset(g, 0, 128 * 2048);
        for (size_t j = q % ch * st; j < min(ns, q % ch * st + st); j += 8) {
          F *Yi = &Y[i * n4 + j];
          for (int k = 0; k < 8; k++) {
            const F *p = u + i * lu + (j + k) * S;
            F *w = t + k / 4 * 2048;
            for (int a = 0, b = 1 << k % 4; a < b; a++)
              for (int e = 0; e < S; e += 4) STO(w + 128 * (a + b) + e, LD(w + 128 * a + e) ^ LD(p + e));
          }
          Z M[2];
          gmat(Yi, 1, M);
          for (int h = 0; h < S; h++) {
            int b = ((u8 *)M)[h ^ 7];
            F *p = g + 128 * h, *a = t + 128 * (b & 15), *c = t + 2048 + 128 * (b >> 4);
            for (int e = 0; e < S; e += 4) STO(p + e, X3(LD(p + e), LD(a + e), LD(c + e)));
          }
          for (int k = 0; k < 8; k++) Yi[k] = yb(Yi[k]);
        }
        F x = 0;
        Z w = _mm512_broadcast_i32x4(toX(uw[i]));
        for (int h = 0; h < s; h++) {
          x ^= g[129 * h];
          for (int e = 0; e < s; e += 4) STO(o + 128 * h + e, LD(o + 128 * h + e) ^ f.mulX(w, LD(g + 128 * h + e)));
        }
        _Pragma("omp critical")
        Ln[i] ^= x >> f.SH;
      }
      _Pragma("omp critical")
      for (int i = 0; i < s * s; i++) G[i] ^= o[i % s * 128 + i / s];
      free(g);
      free(o);
    }
    tick("gkr.G");
  }
  auto im = frobenius("frob", f, p.V("fa"), 0, 0, 0, v, P ? &G[0] : 0);
  for (F &x : im) x <<= f.SH;
  Map ph;
  ph.build(&im[0], s, f.SH);
  ph.gfni();
  UV<F> I(128 * nu + 8);
  for (int j = 0; j < nu; j++) {
    alignas(64) F t[136];
    tpow(f, uw[j] << f.SH, t, s + 3 & -4);
    ph.many(t, &I[128 * j], s);
  } // I_j = images of t^a under phi(w_j .), S-form
  auto pass = [&](int i, int j, size_t a, size_t b, F *o) {
    alignas(64) F t[264] = {}, w[136];
    f.tabm(lw[i], &I[128 * j], w, s);
    shrS(f, w, w, s);
    memcpy(t + f.SH, w, 16 * s);
    Map m;
    m.b0 = f.SH / 8;
    m.b1 = 16;
    m.gm = 1;
    gmat(t, 16, (Z *)m.GM);
    for (; a < b; a++) m.many(u + i * lu + a * S, t, S), o[a] ^= f.dot(t, &f.beS[0], S);
  }; // normal form
  size_t st = max<size_t>(64, ns * nu / 96);
  if (P) {
    memset(&O[0], 0, 16 * O.size());
    _Pragma("omp parallel for collapse(2) schedule(dynamic)")
    for (int i = 0; i < nu; i++)
      for (size_t a = 0; a < ns; a += st) pass(i, i, a, min(ns, a + st), &O[i * n4]);
  }
  F sc = 1;
  Xof x;
  for (int a : ua) {
    int nt = nu / dn;
    vector<F> M(a * a * a, 0), N(a * a, 0);
    if (P) {
      R
        .assign(nt * a * n4, 0);
      st = max<size_t>(64, ns * nt * (a - 1) / 96);
      _Pragma("omp parallel for collapse(2) schedule(dynamic)")
      for (int j = 0; j < nt * a; j++)
        for (size_t b = 0; b < ns; b += st) {
          int i = j / a;
          size_t n = min(st, ns - b);
          F *r = &R[j * n4], t[16];
          if (i % a == j % a)
            memcpy(r + b, &O[i * n4 + b], 16 * n);
          else
            for (int k = 0; k < dn; k++) pass(i * dn + k, i / a * a + j % a, b, b + n, r);
          for (int z = 0; z < a; z++) t[z] = f.dot(r + b, &Y[(i / a * a + z) * n4 + b], n);
          _Pragma("omp critical")
          for (int z = 0; z < a; z++) M[(z * a + i % a) * a + j % a] ^= t[z];
        }
      for (int j = 0; j < nt * a; j++) N[j % (a * a)] ^= f.mul(Ew[j / a], Ln[j / (a * a) * a + j % a]);
    }
    auto l = digit(
        f, v, a, 3,
        [&](vector<F> l) {
          F s = 0;
          for (int i = 0; i < a * a; i++) {
            F t = N[i];
            for (int z = 0; z < a; z++) t ^= f.mul(l[z], M[z * a * a + i]);
            s ^= f.mul(t, f.mul(l[i / a], l[i % a]));
          }
          return s;
        },
        sc, x);
    for (int i = 0; i < nu; i++) lw[i] = f.mul(lw[i], l[i / dn % a]);
    dn *= a;
    vector<F> l2;
    for (int i = 0; i < a * a; i++) l2.push_back(f.mul(l[i / a], l[i % a]) << f.SH);
    for (int g = 0; g < nt / a; g++) {
      vector<const F *> p[3];
      F e = 0, w = 0;
      for (int z = 0; z < a; z++)
        e ^= f.mul(l[z], Ew[g * a + z]), w ^= f.mul(l[z], Ln[g * a + z]), p[0].push_back(&I[128 * (g * a + z)]);
      Ew[g] = e;
      Ln[g] = w;
      vfold(f, &I[128 * g], p[0], l, s);
      if (P) {
        for (int z = 0; z < a * a; z++) p[2].push_back(&R[(g * a * a + z) * n4]);
        for (int z = 0; z < a; z++) p[1].push_back(&Y[(g * a + z) * n4]);
        vfold(f, &Y[g * n4], p[1], l, ns);
        vfold(f, &O[g * n4], p[2], l2, ns);
        shrS(f, &O[g * n4], &O[g * n4], ns);
      }
    }
  }
  if (!Ew[0]) throw Reject{"zero challenge"};
  F e = f.inv(Ew[0]);
  v.scale(e);
  scs[d] = f.mul(sc, e);
  f.tabm(e, &I[0], &I[0], s);
  shrS(f, &I[0], &I[0], s);
  E.phi.build(&I[0], s, f.SH);
  E.phi.gfni();
  uw = lw;
  sums(d);
  if (P) {
    free(u);
    Yo.resize(ns);
    Uo.resize(ns);
    for (size_t i = 0; i < ns; i++) Yo[i] = Y[i] >> f.SH, Uo[i] = f.mul(e, O[i]) << f.SH;
  }
  tick("gkr.unit");
}
UV<F> gend(const GF &f, Val &v) {
  auto &B = *kg;
  UV<F> g(P * B.mm * B.C * ST);
  scs[0] = 1;
  for (int d = 1; d <= C.J; d++) scs[d] = f.mul(scs[d], scs[d - 1]);
  if (P)
    v.c ^= all([&](int c) {
      F *a = B.U + (size_t)c * B.C * 5120, *o = &g[c * B.C * ST], s = 0;
      if (B.ht) {
        for (int u = 0; u < B.nu && c * B.nu + u < B.N; u++)
          s ^= f.mul(uw[u], lanesum(B.tgs[c * B.nu + u], a + 1280) >> f.SH);
        memcpy(a + 1280, a + ST, 5120);
        memcpy(a + ST, B.Ain(c * B.nu), 20480);
        memcpy(a + ST + 1280, B.Aout(c * B.nu), 5120);
      }
      for (int i = 0; i < B.C; i++, a += 5120)
        for (int b = 0; b < ST; b += 4, o += 4) STO(o, LD(a + b) ^ LD(a + ST + b));
      return s;
    });
  return g;
}
vector<F> gG0(const GF &f, const GF &K, const UV<F> &gm) {
  auto &B = *kg;
  int pl = B.pl, g = B.up, nh = B.nu / g, kap = K.s, m = 24 / nh + 1;
  vector<F> G(kap * kap, 0);
  _Pragma("omp parallel for collapse(2) schedule(dynamic)")
  for (int ih = 0; ih < nh; ih++)
    for (int c0 = 0; c0 < m; c0++) {
      UV<F> S(128 * 132);
      memset(&S[0], 0, 128 * 132 * 16);
      for (size_t n = B.so[ih + 1] - B.so[ih], j = n * c0 / m; j < n * (c0 + 1) / m; j++) {
        F Y = gbits(&B.wc[0], (B.so[ih] + j) * kap, K);
        alignas(64) F q[132];
        for (int b = 0; b < pl; b++)
          q[b] = (j / 8 * pl + b) / (200 * B.C) * B.nu + ih * g < B.N ? gm[8 * (j / 8 * pl + b) + j % 8] : 0;
        for (int h = 0; h < 2; h++)
          for (u64 l = Y >> 64 * h; l; l &= l - 1) {
            F *o = &S[132 * (64 * h + __builtin_ctzll(l))];
            for (int b = 0; b < pl; b += 4) STO(o + b, LD(o + b) ^ LD(q + b));
          }
      }
      vector<F> t(kap * kap + 8, 0);
      for (int h = 0; h < kap; h++)
        for (int i = 0; i < g; i++) {
          alignas(64) F w[136];
          f.tabm(uw[ih * g + i], &S[132 * h], w, pl);
          memcpy(&t[h * kap + i * pl], w, 16 * pl);
        }
      _Pragma("omp critical")
      for (int i = 0; i < kap * kap; i++) G[i] ^= t[i];
    }
  return G;
}
// symbol weights; V pulls here and returns the constants of all layers
F gsym(const GF &f, const GF &K, const Map &ph, const UV<F> &gm, vector<F> &Us) {
  vector<F> k(20 + kg->nu, 0);
  auto go = [&](auto n) {
    if ((f.s + 7) / 8 == n) make_unique<VP<n>>(*kg, Es, K, ph, uw, P)->run(P ? &gm[0] : 0, Us, k);
  };
  go(integral_constant<int, 13>());
  go(integral_constant<int, 14>());
  go(integral_constant<int, 15>());
  go(integral_constant<int, 16>());
  F c = 0;
  for (int i = 0; i < kg->nu; i++) c ^= f.mul(k[20 + i], uw[i]);
  for (int i = 0; i < 2 * C.J + 2; i++) c ^= f.mul(k[i], f.mul(scs[i / 2], ws[i / 2 + 1][i & 1]));
  tick("gkr.weights");
  return c;
}
