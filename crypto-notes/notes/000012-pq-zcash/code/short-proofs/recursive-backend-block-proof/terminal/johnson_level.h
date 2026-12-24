// inside Layer: john() runs the commitment, pin and folding steps on the table of H0 and the table G of the deep level;
// jq() runs the query step, as the front of the deep level
struct JX {
  unique_ptr<JS> s;
  KTree kt;
  UV<Z> co;
  vector<F> xi, u;
  vector<Val> al;
  Val v;
  vector<u64> pos;
};
shared_ptr<JX> jx;
F val(const Val &v) {
  F s = v.c;
  for (auto &t : v.t) {
    F y;
    memcpy(&y, &jobs[t.job].data[t.bit / 8], 16);
    s ^= v.f->mul(t.co, v.f->frob(y, t.fr));
  }
  return s;
}
unique_ptr<Circ> john() {
  H0 &h = dynamic_cast<H0 &>(C);
  const GF &k = field(128);
  Pre &q = h.q;
  jx = make_shared<JX>();
  JX &x = *jx;
  x.s = make_unique<JS>(p, q.kc, q.nw, q.nb, h.io->ny);
  JS &s = *x.s;
  size_t nb = q.nb, m = q.nw, W = 4 * s.E, kp = max<size_t>(256, JF::nh(s.k) * 256);
  int np = s.np, nr = s.ar.size();
  mh = s.zk ? &h : 0;
  h.jm = 1;
  memset(ch.liv[ly], 0, 200);
  memcpy(ch.liv[ly], K0, 32);
  auto &kt = x.kt;
  kt.F_.init(AR, p.V("jdep"));
  kt.iv = p.I("jsid", 1) ? ch.liv[ly] : 0;
  kt.R = R;
  kt.ly = ly;
  kt.jo = 256;
  kt.colB = 16 * s.rp;
  F *D = 0;
  size_t fc = 0, fr = 0;
  if (P) {
    x.co.resize(kp * s.E + 8);
    D = (F *)&x.co[0];
    memset(D, 0, 16 * W * s.b0);
    pzr(D + W * s.k, 16 * W * (kp - s.k) + 512);
    _Pragma("omp parallel for")
    for (size_t i = 0; i < nb; i++)
      for (int c = 0; c < s.jc; c++) {
        F *o = D + W * (s.b0 + c * nb + i);
        memset(o, 0, 16 * W);
        for (int y = 0; y < s.kc; y++)
          for (int j = 0; j < s.r1 && c * s.r1 + j < m; j++)
            o[s.at[y + s.kc * s.rho[j]]] = h.wd(y * nb + i, c * s.r1 + j);
      }
    if (s.zk) {
      Xof &g = *h.io->rng;
      for (int i = 0; i < s.T + 2; i++)
        for (int j = 0; j < s.rp; j++)
          D[W * i + j] = MOFF == 1 && i == s.T - 1 || MOFF == 2 && i == s.T + 1 && j < s.rp - 1 ? 0 : g.get<F>();
      u64 g0 = g.skip(s.k / 64 + 1);
      _Pragma("omp parallel for")
      for (size_t i = 0; i < s.k; i += 64) {
        alignas(64) F t[64];
        g.group(g0 + i / 64, t);
        for (size_t j = max<size_t>(i, s.T + 2); j < min(s.k, i + 64); j++) D[W * j + s.rR] = MOFF == 3 ? 0 : t[j - i];
      }
      F de = D[W * (s.T + 1) + s.rp - 1] ^ (ct.mode == 12);
      size_t y = 0;
      VI ar = p.V("jra");
      for (int T = 128, i = 0, e; T > 1; i++, T = e) {
        int a = ar[min<int>(i, ar.size() - 1)];
        e = (T + a - 1) / a;
        for (int j = 1; j * e < T; j++, y++) de ^= k.frob(D[W * (s.T + 2 + y)] = h.yv.at(y), j * e);
      }
      D[W * s.T] = de;
    } // del = 0
    if (ct.mode == 10) fc = s.b0 + ct.r64() % (s.k - s.b0), fr = ct.r64() % s.rp;
    size_t fl = W * fc + fr;
    D[fl] ^= !!fl;
    tick("j.rows");
    jf().tree(kt, &x.co[0], s.k, s.E, s.rp);
    if (ct.dl & 1) D[fl] ^= !!fl;
  }
  root(kt);
  tick("j.tree");
  vector<vector<F>> eta(np), pv(np);
  {
    Xof c = ch.chal(n + "nonce", n + "jpin", pp.je[0], p.U("thrjp"));
    for (auto &e : eta) {
      F y = c.get<F>();
      if (k.frob(y, 32) == y || count(x.xi.begin(), x.xi.end(), y)) throw Reject{"pin point"};
      x.xi.push_back(y);
      e = {0};
      for (int i = 1; i < nr; i++) e.push_back(c.get<F>());
    }
  }
  if (P) {
    auto o = jf().eval(&x.co[0], s.k, s.E, x.xi);
    for (int i = 0; i < np; i++)
      for (int t : s.at) pv[i].push_back(~t ? o[W * i + t] : 0);
  }
  auto parts = [&](int i, vector<F> &o) {
    for (int e = 0; e < np; e++) {
      vector<F> y = pv[e];
      if (P)
        for (int j = nr - 1, z = y.size(); j > i; j--) {
          z /= s.ar[j];
          for (int u = s.ar[j] - 1; u--;)
            for (int a = 0; a < z; a++) y[u * z + a] ^= k.mul(eta[e][j], y[u * z + z + a]);
        }
      y.resize(s.ar[i]);
      o.insert(o.end(), y.begin() + !!i, y.end());
    }
  };
  vector<F> c;
  parts(0, c);
  Msg m0 = post("jal", k, c);
  ch.chal("", n + "lag", -999, 0);
  tick("j.pin");
  h.front(*this);
  Val &v = x.v;
  v.f = &k;
  F om = h.T[0];
  v.c = k.mul(om, h.v);
  for (auto &t : h.terms) v.t.push_back({(int)t.job, t.bit, k.mul(om, t.co), 0});
  vector<F> G0;
  if (P)
    for (int i = 0; i < 128 * 128; i++) G0.push_back(k.mul(om, h.g0[i / 128 * 132 + i % 128]));
  auto im = frobenius("ring", k, p.V("jra"), 0, 0, 0, v, P ? &G0[0] : 0);
  Map ph;
  ph.build(&im[0], 128, 0);
  ph.gfni();
  tick("j.ring");
  UV<F> ps, A, B;
  if (P) {
    Map id;
    F t[128];
    for (int i = 0; i < 128; i++) t[i] = (F)1 << i;
    id.build(t, 128, 0);
    ps = h.psi(k, ph, id);
    tick("j.psi");
  }
  auto fill = [&](size_t i, F *d, F *a) {
    for (int t = 0; t < s.R; t++) d[t] = ~s.at[t] ? D[W * i + s.at[t]] : 0, a[t] = 0;
    if (i < s.b0) {
      if (i >= s.T) a[i == s.T + 1 ? s.R - 1 : 0] = i < s.T + 2 ? 1 : h.yw[i - s.T - 2];
    } else
      for (size_t y = 0, e = (i - s.b0) / nb * s.r1, b = (i - s.b0) % nb; y < s.kc; y++)
        for (int j = 0; j < s.r1 && e + j < m; j++) a[y + s.kc * s.rho[j]] = ps[(y * m + e + j) * nb + b];
  };
  if (fc) {
    F d[512], a[512];
    fill(fc, d, a);
    JW0 = !a[find(&s.at[0], &s.at[s.R], fr) - &s.at[0]];
  } // tests: the changed cell has weight 0
  x.u = {1};
  vector<F> ua{1};
  x.al.assign(np, Val{&k});
  for (int i = 0, z = s.R; i < nr; i++) {
    int w = s.ar[i], a4 = (w + 3) / 4;
    z /= w;
    c.assign(2 * w - 1, 0);
    auto over = [&](auto f, auto end) {
      _Pragma("omp parallel")
      {
        Z *g = amalloc<Z>(192 + 8 * s.R + 8);
        memset(g, 0, 64 * (200 + 8 * s.R));
        F *d = (F *)(g + 192), *a = d + 16 * s.R + 8;
        _Pragma("omp for")
        for (size_t j = 0; j < s.k; j += 16) {
          size_t e = min<size_t>(16, s.k - j);
          if (!i) {
            for (int l = 0; l < e; l++) fill(j + l, d + l * s.R, a + l * s.R);
            f(g, d, a, j * z, e * z);
          } else
            f(g, &B[j * z * w], &A[j * z * w], j * z, e * z);
        }
        _Pragma("omp critical")
        end(g);
        free(g);
      }
    };
    if (P)
      over(
          [&](Z *g, const F *d, const F *a, size_t, size_t e) {
            for (; e--; d += w, a += w)
              for (int l = 0; l < a4; l++) {
                Z y = LD(a + 4 * l), *o = g + 3 * w * l;
                for (int u = 0; u < w; u++, o += 3) {
                  Z b = BC(d[u]);
                  o[0] ^= CZ(b, y, 0);
                  o[1] = X3(o[1], CZ(b, y, 1), CZ(b, y, 16));
                  o[2] ^= CZ(b, y, 17);
                }
              }
          },
          [&](Z *g) {
            for (int l = 0; l < a4 * w; l++) {
              alignas(64) F t[4];
              STO(t, k.red(g[3 * l], g[3 * l + 1], g[3 * l + 2]));
              for (int e = 0; e < 4 && l / w * 4 + e < w; e++) c[l % w + w - 1 - l / w * 4 - e] ^= t[e];
            }
          });
    if (P && getenv("CHK")) printf("fold %d claim ok %d\n", i, c[w - 1] == val(v));
    c.erase(c.begin() + w - 1);
    if (i) parts(i, c);
    if (ct.mode == 15 && i == 1 + ct.dl % (nr - 1)) c.back() ^= 1;
    if (ct.mode == 16 && i == ct.dl % nr) c[0] ^= 1;
    Msg g = post("jfold", k, c);
    F r = ch.chal(n + "nonce", n + "jfold", pp.je[2 + i], p.U("thrjf")).get<F>();
    if (!r) throw Reject{"zero challenge"};
    vector<F> pw(2 * w + 4, 1), pr(w + 4);
    for (int j = 1; j < 2 * w - 1; j++) pw[j] = k.mul(pw[j - 1], r);
    reverse_copy(&pw[0], &pw[w], &pr[0]);
    v.scale(pw[w - 1]);
    for (int j = 0; j < 2 * w - 2; j++) v.add(g, j, pw[j + (j >= w - 1)]);
    for (int e = 0; e < np; e++) {
      F y = 1;
      for (int u = !!i; u < w; u++)
        if (i)
          x.al[e].add(g, 2 * w - 3 + e * (w - 1) + u, pw[u] ^ (y = k.mul(y, eta[e][i])));
        else
          x.al[e].add(m0, e * w + u, pw[u]);
      if (P) {
        for (int a = 0; a < z; a++) pv[e][a] = k.dot(&pv[e][a * w], &pw[0], w);
        pv[e].resize(z);
      }
    }
    for (auto y : {&x.u, &ua}) {
      size_t l = y->size();
      y->resize(l * w);
      for (int u = w; u--;)
        for (size_t a = 0; a < l; a++) (*y)[u * l + a] = k.mul((*y)[a], (y == &ua ? pr : pw)[u]);
    }
    if (P) {
      UV<F> a2(kp * z + 300), b2(kp * z + 300);
      over(
          [&](Z *, const F *d, const F *a, size_t o, size_t e) {
            for (; e--; d += w, a += w, o++) b2[o] = k.dot(d, &pw[0], w), a2[o] = k.dot(a, &pr[0], w);
          },
          [](Z *) {});
      A.swap(a2);
      B.swap(b2);
    }
  }
  tick("j.fold");
  if (!P || getenv("CHK")) {
    bool e = h.io->P;
    h.io->P = 0;
    auto y = h.jfold(*this, s, ph, ua, kp + 300);
    h.io->P = e;
    if (P) printf("V's weights agree %d\n", !memcmp(&y[0], &A[0], 16 * s.k));
    A.swap(y);
  }
  if (ct.mode == 11 || ct.mode == 16) {
    size_t i = ct.r64() % s.k;
    while (!A[i]) i = (i + 1) % s.k;
    B[i] ^= k.mul(val(v) ^ k.dot(&A[0], &B[0], s.k), k.inv(A[i]));
  }
  if (ct.mode == 14) {
    vector<array<F, 256>> M(np);
    F y;
    for (int e = 0; e < np; e++) jf().ten(x.xi[e], 1, 1, &M[e][0], &y);
    for (int e = 0; e < np; e++)
      for (int a = 0; a < np; a++)
        if (a != e) H0::axp(k.mul(M[a][e], k.inv(M[e][e])), &M[e][0], &M[a][0], 64);
    B[np] ^= 1;
    for (int e = 0; e < np; e++) B[e] ^= k.mul(M[e][np], k.inv(M[e][e]));
  }
  if (ct.mode == 13) B[ct.r64() % s.T] ^= 5; // G adjusted to meet a false claim; G moved on a tail
  memset(&A[s.k], 0, 16 * (kp + 300 - s.k));
  if (P) memset(&B[s.k], 0, 16 * (kp + 300 - s.k));
  return make_unique<H0>(h.io, p.I("s"), p.I("jw"), s.k, A, B);
}
void jq(H0 &h) {
  JX &x = *jx;
  JS &s = *x.s;
  const GF &k = field(128), &K = field(h.kap);
  auto &fo = x.kt.F_;
  int q = s.q, TN = p.I("jnodes");
  auto draw = [&](Xof &c) {
    auto &ps = x.pos;
    for (ps.clear(); ps.size() < q;)
      if (u64 a = c.below(fo.n); !count(ps.begin(), ps.end(), a)) ps.push_back(a);
    sort(ps.begin(), ps.end());
    int e = 0;
    u64 z = AR;
    for (int l = 1; l <= fo.dep[0]; l++, z *= AR)
      for (int i = 0; i < q; i++) e += !i || ps[i] / z != ps[i - 1] / z;
    return e <= TN;
  };
  Xof c = ch.chal(n + "nonce", n + "jquery", pp.je[1], p.U("thrjq"), [&](Xof c) { return draw(c); }, p.I("jgx"));
  if (!draw(c)) throw Reject{"too many nodes"};
  vector<F> pt, be;
  for (u64 y : x.pos) pt.push_back(jf().om(y));
  if (FIXC) pt.push_back(jf().om(x.pos[0] + 1));
  UV<F> cv;
  if (P) cv = jf().eval(&x.co[0], s.k, s.E, pt), x.co = UV<Z>();
  pt.resize(q);
  pt.insert(pt.end(), x.xi.begin(), x.xi.end());
  for (size_t i = 0; i < pt.size(); i++) be.push_back(c.get<F>() * !(JDEL >> (i >= q) & 1));
  for (int i = 0; i < 128; i++) h.T.push_back(K.rnd(c));
  vector<vector<u8>> col(q);
  if (P && !FIXC)
    for (F &y : cv) y = jf().crd(y);
  if (P)
    for (int i = 0; i < q; i++) col[i].assign((u8 *)&cv[4 * s.E * i], (u8 *)&cv[4 * s.E * i + s.rp]);
  VI jl = opens(x.kt, x.pos, col, 128 * s.rp, "col", TN);
  auto tm = [&](const Val &v, F a) {
    h.v ^= k.mul(a, v.c);
    for (auto &t : v.t) h.terms.push_back({t.job | (u64)(t.fr & 127) << 32, t.bit, k.mul(a, t.co)});
  };
  tm(x.v, 1);
  for (int i = 0; i < s.np; i++) tm(x.al[i], be[q + i]);
  for (int i = 0; i < q; i++)
    for (int t = 0; t < s.R; t++)
      if (~s.at[t]) h.terms.push_back({jl[i] | 128ULL << 32, 128u * s.at[t], k.mul(be[i], x.u[t])});
  if (FIXC) {
    Job j;
    j.kind = "shut";
    cv[4 * s.E * q + s.rR] = 0;
    j.data.assign((u8 *)&cv[4 * s.E * q], (u8 *)&cv[4 * s.E * q + s.rp]);
    j.data.insert(j.data.end(), (u8 *)&h.gw[0], (u8 *)&h.gw[s.k]);
    jobs.push_back(j);
    throw jobs;
  }
  tick("j.open");
  jf().add(&h.Aw[0], s.k, pt, be);
  tick("j.add");
  if (P) h.gz(*this, 0);
}
VI opens(KTree &kt, const vector<u64> &pos, const vector<vector<u8>> &col, size_t bits, const char *kd, int TN) {
  auto &fo = kt.F_;
  int jc;
  {
    Job cap;
    cap.bits = 256 * fo.dep.size();
    cap.tg = ktag(ly, 5, kt.jo, 0);
    (hn ? cap.nc : cap.tg) ^= kt.cn;
    (hn ? cap.pn : cap.fz) = cz ? 24 : 0;
    cap.dig = kt.root;
    cap.data = kt.cap;
    cap.kind = "cap";
    jc = jobs.size();
    jobs.push_back(cap);
  }
  int q = pos.size();
  VI jl(q);
  map<pair<int, u64>, int> nd;
  for (int i = 0; i < q; i++) {
    int ti = pos[i] / fo.sz[0], par = jc, off = 32 * ti;
    u64 s = fo.sz[ti];
    for (int h = fo.dep[ti]; h >= 0; h--) {
      Job j;
      j.par = par;
      j.off = off;
      u64 ix = pos[i] / s;
      if (h) {
        j.bits = 256 * AR;
        j.tg = ktag(ly, 3, kt.jo + h, ix);
        j.kind = "node";
        if (P) j.data.assign((u8 *)&kt.lv[h - 1][AR * ix], (u8 *)&kt.lv[h - 1][AR * ix + AR]);
        s /= AR;
        off = 32 * (pos[i] / s % AR);
        if (int o = nd[{h, ix}]) {
          par = o;
          continue;
        }
        nd[{h, ix}] = jobs.size();
      } else {
        j.bits = bits;
        j.tg = ktag(ly, 2, kt.jo, ix);
        j.kind = kd;
        j.iv = kt.iv;
        j.data = col[i];
      }
      jl[i] = par = jobs.size();
      jobs.push_back(j);
    }
  }
  for (int i = nd.size(); i < TN; i++) {
    Job j;
    j.bits = j.ob = 0;
    j.tg = ktag(ly, 6, 0, 0);
    j.kind = "dummy";
    jobs.push_back(j);
  }
  return jl;
}
