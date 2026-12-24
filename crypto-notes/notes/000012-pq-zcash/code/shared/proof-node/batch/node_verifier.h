// the verifier of one of these proofs, as constraints (the check outside a circuit evaluates the same constraints)
static u128 XE[64], TFc[32];
static u32 mLO, mHI;
// For control tests, the environment variable DEL=n leaves out check n (see CK) in a compiler built with -DHOOKS.
static int DEL = -1;
static u64 km(u64 a, u64 b) {
  F p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
  u64 h = p[1];
  h ^= h >> 61 ^ h >> 60;
  return p[0] ^ h ^ h << 1 ^ h << 3 ^ h << 4;
}
struct LS {
  vector<pair<u128, u128>> v;
  u128 solve(u128 &t, u128 a) {
    for (auto &x : v)
      if ((t ^ x.first) < t) t ^= x.first, a ^= x.second;
    return a;
  }
  void add(u128 x, u128 p) {
    p = solve(x, p);
    if (x) v.push_back({x, p}), sort(v.rbegin(), v.rend());
  }
  u128 root(u128 t) {
    u128 r = solve(t, 0);
    if (t) abort();
    return r;
  }
};
static u128 emb(u64 x) {
  u128 r = 0;
  R(i, 64)
    if (x >> i & 1) r ^= XE[i];
  return r;
}
static u128 omc(u32 x) {
  u128 r = 0;
  R(i, 32)
    if (x >> i & 1) r ^= fu(CB[i]);
  return r;
}
static void vf_init() {
  LS a, b, c;
  for (int i = 1; i < 128; i++) {
    u128 e = (u128)1 << i;
    a.add(fr(e, 1) ^ e, e);
    if (i < 64) b.add(km(e, e) ^ (u64)e, e);
  }
  u64 A[64] = {1};
  u128 p[64] = {1};
  R(i, 6) {
    u64 s = b.root(A[(1 << i) - 1]);
    u128 g = a.root(p[(1 << i) - 1]);
    R(j, 1 << i) A[(1 << i) + j] = km(A[j], s), p[(1 << i) + j] = mu(p[j], g);
  }
  R(i, 64) c.add(A[i], p[i]);
  R(i, 64) XE[i] = c.root((u128)1 << i);
  R(i, 32) TFc[i] = mu(mu(fu(CB[i & 7]), i & 8 ? fu(CB[8]) : 1), i & 16 ? fu(CB[16]) : 1);
  mLO = mid([&](int i) { return i < 64 ? XE[i] : 0; });
  mHI = mid([&](int i) { return i < 64 ? 0 : XE[i - 64]; });
#ifdef HOOKS
  if (getenv("DEL")) DEL = atoi(getenv("DEL"));
#endif
}
#define CK(n, ...) \
  if (DEL != n) az(__VA_ARGS__)
static array<L, 2> dig(LV w, u32 rank) {
  u32 h[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
              0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19 ^ (u32)w.size()};
  L a[6] = {L(*(__m128i_u *)h), L(*(__m128i_u *)(h + 4))};
  w.resize(w.size() + 3 & -4);
  R(i, w.size() / 4) {
    copy(&w[4 * i], &w[4 * i] + 4, a + 2);
    auto o = call(KD_K | rank << 16, a);
    a[0] = o[0];
    a[1] = o[1];
  }
  return {a[0], a[1]};
}
static L quad(const L &v, const L *m, const L &r) { return dot({{r, v + m[1]}, {frob(r, 1), m[1]}}, m[0]); }
static L cub(const L &v, const L *m, const L &p) {
  return dot({{p, v + m[1] + m[2]}, {frob(p, 1), dot({{p, m[2]}}, m[1])}}, m[0]);
}
static const int GO[8] = {2, 1, 0, 5, 4, 3, 7, 6};
struct Vf {
  Fm &f;
  L st[2], k0, k1;
  LV pe, S;
  array<L, 2> D;
  u32 rd = 0;
  int g, NE;
  const int *h;
  Vf(Fm &f) : f(f) {
    st[0] = k0 = L(*(__m128i_u *)f.fd);
    st[1] = k1 = L(*(__m128i_u *)(f.fd + 4));
    g = f.g;
    NE = f.nh + 4;
    h = f.h;
  }
  u32 ct(int k, int s = 0) { return k | s << 8 | f.rank << 16; }
  int pl = 0;
  LV rcv(long n, int c = 0) {
    LV o;
    R(i, n) {
      o.push_back(in()), pe.push_back(o[i]);
      if (pl && !c) o[i] += nd({pl > 1 ? 3u : 0u, NP_[pl]++});
    }
    return o;
  }
  L rpd(const L &x) {
    L u = rcv(1)[0];
    az(u + x);
    return u;
  }
  L res(L v) {
    LV b = pw(ch(lg(RES.size())), RES.size() + 1);
    v = dot(&b[1], &RES[0], RES.size(), v);
    RES.clear();
    return v;
  }
  LV raw(int G, long n) {
    size_t p = 0;
    L a[6];
    auto s = sec;
    sec = "tr";
    for (;; p += 4) {
      a[0] = st[0];
      a[1] = st[1];
      R(i, 4) a[2 + i] = p + i < pe.size() ? pe[p + i] : L();
      if (pe.size() - p < 4) break;
      auto o = call(ct(KA_K, !rd && !p), a);
      st[0] = o[0];
      st[1] = o[1];
    }
    pe.clear();
    u128 tg = (u128)rd << 32 | (u128)G << 64;
    a[5] = tg;
    if (G) {
      int nz = G <= 10 ? 2 : G <= 18 ? 3 : 4;
      a[5] = in(nz, tg);
      az(ap(a[5], mid([&](int i) { return (u128)(i >= 8 * nz) << i; })) + tg);
    }
    auto o = call(ct(KB_K, !rd && !p), a);
    st[0] = o[0];
    st[1] = o[1];
    LV c{cm(o[2])};
    if (G) {
      CK(1, ap(o[3], mid([&](int i) { return (u128)(i < G) << i; })));
    } else if (n > 1)
      c.push_back(cm(o[3]));
    for (u32 j = 0; c.size() < n; j++) {
      L b[6] = {k0, k1 + L((u128)rd << 64 | (u128)j << 96), st[0], st[1]};
      o = call(ct(KS_K), b);
      R(i, 4)
        if (c.size() < n) c.push_back(cm(o[i]));
    }
    rd++;
    sec = s;
    return c;
  }
  LV coins(int G, long n) { return raw(G + f.gx, n); }
  L ch(int G) { return coins(G, 1)[0]; }
  L rounds(int n, L v, LV &r) {
    R(i, n) {
      LV m = rcv(2);
      r.push_back(ch(1));
      v = quad(v, &m[0], r.back());
    }
    return v;
  }
  // hash layers
  LV LO[4], EU[4], RL[6], LS_[4], IC[2], TP_[2], PB[2];
  vector<u32> TU[2];
  L CLM[6], PW[2], RSL[2], NK[6];
  array<u32, 8> FL[6];
  LV APT[8], OPT[8]; // by index group, top bit first: the point of the accumulated claims, and that of the program's own table
  virtual LV cfv(int l, const LV &oo) {
    LV cf;
    PV p;
    map<vector<u64>, L> mm;
    R(y, 128) {
      vector<u64> key;
      R(n, f.nl)
        R(t, f.P[n]->C) {
          u64 w = 0;
          R(k, 64)
            w |= (u64)(f.P[n]->ct[8 * (128 * t + 2 * k + (y >> 5 & 1)) + (y >> 6) * 4 + (y & 3)] >> (y & 28) + l & 1)
                 << k;
          key.push_back(w);
        }
      if (!mm.count(key)) {
        p.clear();
        int e = 0;
        R(n, f.nl)
          R(t, f.P[n]->C) {
            u64 w = key[e++];
            LV a, u;
            if (__builtin_popcountl(w) > 32) w = ~w, u.push_back(1);
            R(k, 64)
              if (w >> k & 1) u.push_back(oo[k]);
            R(k, f.a[n]) a.push_back(EU[l][n * f.P[0]->C * f.a[0] + k * f.P[n]->C + t]);
            p.push_back({sum(&a[0], a.size()), sum(u.data(), u.size())});
          }
        mm[key] = dot(p);
      }
      cf.push_back(mm[key]);
    }
    return cf;
  }
  void plain() {
    sec = "layers";
    int NT = lg(f.neu) + g, NI = 9 + NT;
    if (f.nl > 1 || f.a[0] > 1 || NI > 19) abort();
    LV c = coins(5, NI + 13);
    L v;
    for (int l = 3; l >= 0; l--) {
      LV rho, q;
      R(i, NI + 13) {
        LV m = rcv(2);
        L x = ch(1);
        rho.push_back(x);
        v = dot({{c[i], m[0] + m[1]}, {x, m[0]}, {frob(x, 1), m[1]}}, v);
      }
      LV m = rcv(3);
      CK(2, {{m[0], m[1]}}, m[2] + v);
      L al = ch(2), vw, wv;
      v = dot({{al, m[0]}, {frob(al, 1), m[1]}}, m[2]);
      auto &F_ = FL[2 + l];
      F_ = {fac(0, eqt(&rho[NI + 7], 6)), FREE, fac(2, eqt(&rho[NI], 7)), FREE, FREE, fac(5, pw(al, 4)), FREE, FREE};
      NOT_TOP(EU[l] = eqt(&rho[3], NT - g, f.neu); RL[2 + l] = LV(&rho[3 + NT - g], &rho[3 + NT]);
              LO[l] = LV(&rho[3 + NT], &rho[NI]);)
      IF_TOP(EU[l] = eqt(&rho[9], NT - g, f.neu); RL[2 + l] = LV(&rho[NI - g], &rho[NI]); LO[l] = LV(&rho[0], &rho[6]);)
          F_[4] = fac(4, cfv(l, eqt(&LO[l][0], 6)));
      LO[l].insert(LO[l].end(), NOT_TOP(&rho[0], &rho[3]) IF_TOP(&rho[6], &rho[9]));
      v += defer(TNC + l, F_);
      if (l) {
        vw = rcv(1)[0];
        L x = rounds(13, vw, q);
        wv = rcv(1)[0];
        F_[3] = fac(3, eqt(&q[7], 6));
        F_[4] = fac(4, eqt(&q[0], 7));
        L t = defer(TNW + l, F_);
        CK(3, {{t, wv}}, x);
      }
      CLM[2 + l] = rounds(l % 3 ? 0 : 2, v + vw, LS_[l]);
      LS_[l].resize(2);
      c = LV(&rho[0], &rho[NI]);
      c.insert(c.end(), q.begin(), q.end());
      v = wv;
    }
  }
  void layers() {
    sec = "layers";
    LV c = coins(8, 17 + NE), tau = eqt(&c[0], 2), o = eqt(&c[2], 7), q(&c[9], &c[16]), r(&c[17], &c[17] + NE);
    L t_ = c[16], sx = frob(t_, 6), v;
    for (int l = 3; l >= 0; l--) {
      if (pl && l < 3) v = rpd(v);
      LV y = rcv(7), c3, gt, Dj, rho, lg_;
      L x = frob(v, 7);
      R(j, 7) x += frob(y[j], 7 - j);
      y.push_back(x);
      LV gp = pw(ch(3), 8);
      v = rounds(3, dot(&gp[0], &y[0], 8), c3);
      LV b = rcv(254), gj = eqt(&c3[0], 3);
      PV p;
      R(j, 8) {
        x = 0;
        R(i, 4) x += sc(frob(tau[i], j), fu(IO[th[i]]));
        gt.push_back(gj[j] * (gp[j] * x));
        Dj.push_back(dot(&o[1], &b[0], 127, 0, j));
        p.push_back({gt[j], frob(o[0], j)});
      }
      b.insert(b.begin(), dot(&gt[0], &Dj[0], 8, v) * inv(dot(p)));
      b.push_back(sum(&b[0], 255));
      L z = ch(8), s = z;
      R(i, 7) s += frob(s, 1);
      s = cm(s);
      inv(frob(s, 1) + s);
      R(d, 256) lg_.push_back(dv(s, z + L(WF[d])));
      v = (s + 1) * dot(&lg_[0], &b[0], 256);
      R(i, NE + 13) {
        LV m = rcv(3);
        L u = ch(2);
        rho.push_back(u);
        v = cub(v, &m[0], u);
        int k = i - NE - 6;
        x = i < NE ? r[i] : k < 0 ? q[i - NE] : k ? frob(t_, 6 - k) : sx;
        R(j, 8) gj[j] = gj[j] * (k < 0 ? frob(x, j) + u + 1 : u * frob(x, j) + u + 1);
      }
      LV m = rcv(3);
      CK(2, {{sum(&gj[0], 8), dot({{m[0], m[1]}}, m[2])}}, v);
      L al = ch(2), vw;
      v = dot({{al, m[0]}, {frob(al, 1), m[1]}}, m[2]);
      auto &F_ = FL[2 + l];
      F_ = {fac(0, eqt(&rho[NE + 7], 6)), FREE, fac(2, eqt(&rho[NE], 7)), FREE, FREE, fac(5, pw(al, 4)), FREE, FREE};
      LO[l] = o = LV(&lg_[0], &lg_[128]);
      R(i, 4) tau[i] = IO[rv[i]];
      r = LV(&rho[0], &rho[NE]);
      LV re(&rho[NE - 4], &rho[NE]);
      re.insert(re.end(), &rho[0], &rho[NE - 4]);
      EU[l] = eqt(&re[0], NE - g, f.neu);
      RL[2 + l] = LV(re.end() - g, re.end());
      LV oo;
      R(k, 64) oo.push_back(o[2 * k] + o[2 * k + 1]);
      LV cf = cfv(l, oo);
      F_[4] = fac(4, cf);
      v += defer(TNC + l, F_);
      if (l) {
        vw = rcv(1)[0];
        q.clear();
        x = rounds(7, vw, q);
        b = rcv(64);
        LV u = b;
        p.clear();
        for (auto &y : u) p.push_back({0, cutd(y)});
        F_[3] = fac(3, u);
        F_[4] = fac(4, eqt(&q[0], 7));
        x += defer(TNW + l, F_);
        if (pl) DF_[l] = F_, x += nd({5, (u32)l, 0, 0, p});
        CK(3, x);
      }
      CLM[2 + l] = rounds(l % 3 ? 0 : 2, v + vw, LS_[l]);
      LS_[l].resize(2);
      if (l) {
        x = inv(q[6] + 1);
        sx = q[6] * x;
        t_ = ch(6);
        LV tp = pw(t_, 8), u;
        R(i, 8) u.push_back(dot(&tp[0], &b[8 * i], 8));
        v = x * dot(&tp[0], &u[0], 8, 0, 3);
      }
    }
  }
  virtual L omega(Pg *P, const L *nu, const L *rho) {
    int n = P->sp;
    LV t1, E, o;
    R(k, n) t1.push_back(nu[n - 1 - k] * rho[n - 1 - k]), E.push_back(nu[n - 1 - k] + rho[n - 1 - k] + 1);
    R(s, 13) {
      u32 b[2] = {P->cls[s], s ? P->cls[s - 1] : P->ns};
      if (b[0] == b[1]) continue;
      L a = 1, q[2];
      for (int k = s; k < n; k++) {
        R(j, 2) q[j] = b[j] >> k & 1 ? dot({{E[k] + t1[k], a}, {t1[k], q[j]}}) : (E[k] + t1[k]) * q[j];
        if (b[1] >> k + 1) a = a * E[k];
      }
      o.insert(o.end(), {q[0], b[1] >> n ? a : q[1]});
    }
    return sum(&o[0], o.size());
  }
  template <class T> void tail(int l, L v, const L *nu, const LV &rp, T kap) {
    sec = "slots";
    Pg *P = f.P[l];
    int n = P->sp, ib = P->inb, ub = lg(P->nu);
    LV rho, rc;
    R(i, n) {
      LV m = rcv(3);
      rho.push_back(ch(2));
      v = cub(v, &m[0], rho[i]);
    }
    LV m = rcv(2, 1);
    for (auto &x : rcv(2)) m.push_back(x);
    L kv = kap(rho);
    if (pl) {
      sec = "dual";
      if (NLF > 2048) abort();
      kv = dot({{eqt(&rho[0], n - 11, P->pad[1] / 2048 + 1).back(), ev(RT_[1], 1, eqt(&rho[n - 11], 11, NLF))}}, kv);
    }
    CK(4, {{omega(P, nu, &rho[0]), dot({{m[0], m[1]}}, m[2])}, {kv, m[3]}}, v);
    sec = "slots";
    LV s = OPT[5] = coins(1, 2);
    s = eqt(&s[0], 2);
    CLM[l] = rounds(ib + ub + 1, dot(&s[0], &m[0], 4), rc);
    LV eu = eqt(&rc[ib], ub, P->nu), e6 = eqt(&rc[0], 6), e7;
    L rs = RSL[l] = rc.back();
    IC[l] = LV(&rc[0], &rc[ib]);
    RL[l] = rp;
    OPT[0] = LV(&rho[n - 6], &rho[0] + n), OPT[1] = LV(&rho[n - 12], &rho[n - 6]), OPT[2] = LV(&rho[0], &rho[n - 12]);
    OPT[6] = LV(&rc[0], &rc[6]), OPT[7] = LV(&rc[ib], &rc[0] + ib + ub);
    OPT[7].insert(OPT[7].end(), &rc[6], &rc[9]);
    {
      LV e = eqt(&rc[6], 3);
      R(i, 8 * P->nu - 7) e7.push_back(eu[i / 8] * e[i & 7]);
    }
    FL[l] = {fac(0, eqt(&rho[n - 6], 6)),
             fac(1, eqt(&rho[n - 12], 6)),
             fac(2, eqt(&rho[0], n - 12, P->ns + 4095 >> 12)),
             FREE,
             FREE,
             fac(5, s),
             fac(6, e6),
             fac(7, e7)};
    PW[l] = e7.back() * e6[0] * (rs + 1);
    R(u, 2 * P->C + P->H) {
      L x = eu[u / 2] * (rs + !(u & 1));
      R(a, f.a[l])
        TP_[l].push_back(x),
            TU[l].push_back(u < 2 * P->C ? 4 * (l * f.P[0]->C * f.a[0] + a * P->C + u / 2) + (u & 1)
                                         : 4 * f.neu + l * f.P[0]->H * f.a[0] + a * P->H + u - 2 * P->C);
    }
  }
  template <class T> void pubs(int l, const LV &rp, int n, T w) {
    sec = "stmt";
    int ln = rp.size(), lo = (ln + 1) / 2;
    LV a = eqt(rp.data(), ln - lo), b = eqt(rp.data() + ln - lo, lo);
    R(k, n) {
      LV u;
      R(i, a.size()) {
        PV p;
        R(j, b.size()) p.push_back({b[j], w(i << lo | j, k)});
        u.push_back(dot(p));
      }
      PB[l].push_back(dot(&a[0], &u[0], a.size()));
    }
  }
  array<u32, 8> ptf(L &v, LV *pt) {
    array<u32, 8> o;
    for (int i : GO) v = rounds(f.gb[i], v, pt[i]);
    R(i, 8) o[i] = fac(i, eqt(pt[i].data(), f.gb[i]));
    return o;
  }
  // A verifier of several formats overrides these: the value of claim i's table, of the program's own table, and
  // claims made first so that all formats list them in one order (tv is empty if the program has no claims).
  typedef function<L(int)> TV;
  virtual L look(int i, TV tv) { return tv(f.P[0]->clm[i].tab); }
  virtual L own(int k) { return defer(f.tab[k], FL[k]); }
  virtual void first(TV tv, array<u32, 8> &F_) {}
  void klane(const L *sl) {
    sec = "acc";
    Pg *P = f.P[0];
    int nc = P->nclm, nf = P->nfac, kv = lg(nc), dg = nc ? 8 : 2, n = P->sp;
    LV r0, c, pt[9], Z[9], rp, bp;
    L v, kp = 1;
    array<u32, 8> F_;
    if (nc) {
      r0 = coins(4, g + kv);
      pt[8] = LV(&r0[g], &r0[g] + kv);
      L V0 = v = rcv(1)[0];
      F_ = ptf(v, pt);
      R(i, 8) APT[i] = pt[i];
      c = coins(5, n + 1);
      kp = c[n];
      v = dot({{kp, V0}}, v);
    } else
      c = coins(5, n + g), r0 = LV(&c[0] + n, &c[0] + n + g);
    R(i, g) {
      LV q = rcv(dg);
      L x = ch(nc ? 3 : 1);
      rp.push_back(x);
      LV xp = pw(x, dg + 1);
      PV p{{r0[i], sum(&q[0], dg)}};
      R(j, dg) p.push_back({xp[j + 1], q[j]});
      v = dot(p, v);
    }
    if (nc) {
      LV fm = rcv(nf + 2), wc = eqt(&pt[8][0], kv, nc);
      R(i, 9) {
        Z[i] = {1};
        for (auto &x : pt[i]) Z[i].insert(Z[i].begin(), Z[i][0] * (x + 1));
      }
      map<int, L> T;
      map<array<u32, 8>, PV> gr;
      auto tv = [&](int t) {
        if (!T.count(t)) T[t] = defer(t, F_);
        return T[t];
      };
      first(tv, F_);
      R(i, nc) {
        auto &q = P->clm[i];
        L y = look(i, tv);
        array<u32, 8> k;
        memcpy(&k, q.fac, 32);
        gr[k].push_back({wc[i], y});
      }
      PV p{{kp, fm[nf]}, {frob(kp, 1), fm[nf + 1]}};
      map<vector<u32>, L> mm;
      for (auto &q : gr) {
        L x = dot(q.second), y;
        vector<u32> k, s;
        for (int i : {0, 2, 5, 1, 3, 4, 6, 7})
          if (~q.first[i])
            k.push_back(q.first[i]);
          else
            x = x * Z[i][0];
        if (k.empty()) abort();
        for (u32 i : k) {
          s.push_back(i);
          if (!mm.count(s)) {
            L z = s.size() > 1 ? y * fm[i] : fm[i];
            if (pl && s.size() > 1 && s.size() < k.size()) {
              L a = y, b = fm[i];
              RPD.insert(RPD.end(), {lf(cutd(a)), lf(cutd(b))});
              z = rpd(z);
            }
            mm[s] = z;
          }
          y = mm[s];
        }
        p.push_back({x, y});
      }
      CK(5, p, v);
      bp = pw(ch(lg(nf + 1)), nf + 2);
      v = dot(&bp[1], &fm[0], nf + 1, fm[nf + 1]);
    } else
      first(0, F_);
    if (pl) {
      pl = 2;
      R(i, 4) CLM[2 + i] = rpd(CLM[2 + i]);
      RT_[1] = v = res(v);
      RT_[1] = cutd(RT_[1]);
    }
    tail(0, v, &c[0], rp, [&](LV &rho) {
      if (!nc) return L();
      sec = "kappa";
      LV Q[9];
      R(i, 9) {
        Q[i] = {1};
        R(k, pt[i].size()) Q[i].push_back(Q[i][k] * (rho[n - 1 - k] + pt[i][pt[i].size() - 1 - k] + 1));
      }
      map<u32, L> pr{{1, 1}};
      PV p;
      R(m, nf + 1) {
        Fac q = m < nf ? P->fac[m] : Fac{8, P->voff, (u32)nc};
        int k = lg(q.len);
        u32 y = 1u << n | q.off;
        for (int j = n - 1; j >= k; j--)
          if (!pr.count(y >> j)) pr[y >> j] = pr[y >> j + 1] * (rho[n - 1 - j] + !(y >> j & 1));
        p.push_back({bp[m + 1] * pr[y >> k], Q[q.grp][k] * Z[q.grp][k]});
      }
      return dot(p);
    });
    int nm = P->pad[0], np = P->npub - 1 - nm;
    PB[0] = {1};
    PB[0].insert(PB[0].end(), sl, sl + nm);
    pubs(0, rp, np, [&](long i, int k) { return sl[nm + i * np + k]; });
  }
  LV XI, S32;
  void batch() {
    sec = "batch";
    vector<int> K{0, 1, 2, 3, 4, 5};
    if (f.nl < 2 && !pl) K.erase(K.begin() + 1);
    int n = K.size();
    LV p = pw(ch(3), n), r;
    PV q;
    R(i, n) q.push_back({p[i], CLM[K[i]]});
    L v = rounds(11, dot(q), r);
    LV a = rcv(n), e5 = eqt(&r[0], 5), e6 = eqt(&r[5], 6);
    OPT[3] = LV(&r[5], &r[0] + 11), OPT[4] = {RSL[0], r[0], r[1], r[2], r[3], r[4]};
    q.clear();
    R(i, n) {
      int k = K[i];
      if (k == 1 && pl) continue;
      LV s = k < 2 ? eqt(&RSL[k], 1) : k % 3 == 2 ? eqt(&LS_[k - 2][0], 2) : LV{1}, e;
      for (auto &x : s)
        for (auto &y : e5) e.push_back(x * y);
      FL[k][3] = fac(3, e6);
      FL[k][4] = fac(4, e);
      L x = a[i];
      if (k < 2) {
        PV z;
        for (long j = 0; j < PB[k].size(); j += 64)
          z.push_back({e5[j / 64], dot(&PB[k][j], &e6[0], min(64UL, PB[k].size() - j))});
        x = dot({{PW[k], dot(z)}}, x);
      }
      L t = k < 2 ? own(k) : defer(TNU + k - 2, FL[k]);
      q.push_back({p[i] * t, x});
    }
    CK(6, q, v);
    p = pw(ch(3), n);
    R(i, n) NK[K[i]] = p[i];
    R(i, 6) XI.push_back(r[i < 3 ? 7 - i : 5 - i]);
    L c[5] = {r[3], r[4], r[8], r[9], r[10]};
    e5 = eqt(c, 5);
    S32 = rcv(32, 1);
    CK(7, dot(&e5[0], &S32[0], 32) + dot(&p[0], &a[0], n));
  }
  L Zm;
  LV KY, RT[7], AL[7], PD[7], PC
  [7], QB[7], GV;
  vector<LV> ETA[7], QO[7];
  int G0[8];
  LV SY, SG_;
  vector<LV> SA;
  void pins(int l) {
    const int *q = h + 8 + 8 * l;
    int n = h[3] + 16 - G0[l] + (!l && f.mask);
    RT[l] = rcv(2 * (q[1] >> __builtin_ctz(q[1])));
    if (q[7]) {
      SY = coins(q[5], 2 * q[7]);
      sec = "spin";
      R(j, q[7]) SA.push_back(pw(SY[q[7] + j], 1 << q[0]));
      SG_ = rcv(h[5] + q[7] - 1);
      sec = "pcs";
    }
    if (!q[6]) return;
    LV o = coins(q[5], q[6] * n);
    R(p, q[6]) {
      LV e(G0[l]);
      e.insert(e.end(), &o[p * n], &o[p * n] + n);
      if (!l) e[15] = omc(p), e[16] = omc(p >> 1);
      ETA[l].push_back(e);
    }
    AL[l] = rcv(q[6]);
    PD[l] = rcv(q[6]);
  }
  void pcs() {
    sec = "pcs";
    int nl = h[4], kf = h[10 + 8 * (nl - 1)], mf = h[5], r0[7], NT = h[3] + 16;
    LV sg = coins(0, 32), DF, A;
    PV p;
    R(j, 32) {
      LV u;
      R(i, 32) u.push_back(sc(frob(S32[i], j), TFc[i]));
      p.push_back({sg[j], sum(&u[0], 32)});
    }
    L v = dot(p);
    u32 ms[16], mp[16];
    R(k, 16)
      ms[k] = mid([&](int i) { return i / 8 % 8 == k % 8 ? TFc[k / 8 * 16 + i / 64 * 8 + i % 8] : 0; }),
      mp[k] = mid([&](int i) { return i / 32 == k % 4 ? mu(TFc[k / 4 * 8 + i % 8], 1 << i / 8 % 4) : 0; });
    R(l, nl) {
      sec = "pcs";
      const int *q = h + 8 + 8 * l;
      int fb = q[0] + (l ? 0 : 6), n = q[3], np = q[6], mo = q[1] >> __builtin_ctz(q[1]),
          dp = q[2] + __builtin_ctz(q[1]), nw_ = l ? 1 << fb : 32, c0 = lg(n / mo + 1) - 1;
      R(i, fb) {
        LV c = rcv(2);
        if (i) PD[l] = rcv(np, 1);
        L r = ch(q[5]);
        R(j, np) AL[l][j] = dot({{r + ETA[l][j][GV.size()], PD[l][j]}}, AL[l][j]);
        v = quad(v, &c[0], r);
        GV.push_back(r);
      }
      if (pl) {
        v = res(v);
        RT_[2] = cutd(v);
        pl = 0;
        LV c = rcv(2), d = rcv(np);
        Zm = ch(q[5]);
        R(j, np) AL[0][j] = dot({{Zm + ETA[0][j][NT], d[j]}}, AL[0][j]);
        v = quad(v, &c[0], Zm);
      }
      r0[l] = GV.size();
      if (l + 1 < nl)
        pins(l + 1);
      else
        DF = rcv(mf);
      LV o = raw(q[4], n + (n + 3) / 4 + np), e = eql(&GV[r0[l] - fb], fb), xs;
      QB[l] = LV(&o[0], &o[n]);
      PC
      [l] = LV(o.end() - np, o.end());
      vector<array<L, 2>> hp(2 * mo << c0);
      for (int gi = 10, i = 0; gi >= 0; gi--)
        if (n / mo >> gi & 1)
          for (int j = 0; j < mo << gi; j++, i++) {
            sec = "cols";
            L w = o[n + i / 4], a[6];
            int b0 = 32 * (i & 3), nb = dp - gi;
            u32 top = j << nb;
            auto key = [&](int s) {
              a[0] = k0;
              a[1] = k1 + L((u128)(l | s << 8) << 64 | (u128)(top >> s) << 96) +
                     ap(w, mid([&](int t) {
                          t -= b0;
                          return t >= s && t < nb ? (u128)1 << 96 + t - s : 0;
                        }));
            };
            LV c, y;
            int mk = !l && f.mask;
            R(k, nw_ + mk + 5 * mk * f.cs) c.push_back(in());
            c.resize(c.size() + 3 & -4);
            key(0);
            R(k, c.size() / 4) {
              copy(&c[4 * k], &c[4 * k] + 4, a + 2);
              auto u = call(ct(KL_K, k), a);
              a[0] = u[0];
              a[1] = u[1];
            }
            if (!l && f.cs && DEL != 11)
              R(k, 33) c[k] = dot(&KY[k], &c[33], 5, c[k]);
            if (!l)
              R(k, 128) y.push_back(ap(c[k / 8 * 2], ms[k % 8]) + ap(c[k / 8 * 2 + 1], ms[8 + k % 8]));
            else if (fb == 4)
              R(k, 16) {
                L x;
                R(t, 4) x += ap(c[4 * t + k / 4], mp[4 * t + k % 4]);
                y.push_back(x);
              }
            else
              y = c;
            xs.push_back(dot(&y[0], &e[0], y.size()));
            if (mk) xs[i] = dot({{Zm, xs[i] + c[32]}}, xs[i]);
            sec = "paths";
            R(k, nb) {
              mux(bit(w, b0 + k), a, a + 2);
              key(k + 1);
              auto u = call(ct(KN_K), a);
              a[0] = u[0];
              a[1] = u[1];
            }
            auto &t = hp[(mo << gi) + j];
            if (gi == c0)
              t = {a[0], a[1]};
            else
              R(k, 2) CK(8, a[k] + t[k]);
            if (i == (mo << c0) - 1) {
              for (int k = i; k >= mo; k--) {
                int z = lg(k / mo + 1) - 1;
                L b[6] = {k0,
                          k1 + L((u128)(l | dp - z << 8) << 64 | (u128)(k - (mo << z)) << 96),
                          hp[2 * k][0],
                          hp[2 * k][1],
                          hp[2 * k + 1][0],
                          hp[2 * k + 1][1]};
                auto u = call(ct(KN_K), b);
                hp[k] = {u[0], u[1]};
              }
              R(k, 2 * mo) CK(9, hp[mo + k / 2][k & 1] + RT[l][k]);
            }
            LV yc = y;
            y.clear();
            R(s, NT - r0[l])
              y.push_back(L(omc(top >> s) ^ 1) + ap(w, mid([&](int t) {
                                                      t -= b0;
                                                      return t >= s && t < nb ? fu(CB[t - s]) : 0;
                                                    })));
            QO[l].push_back(y);
            if (q[7]) {
              sec = "spin";
              LV X[2] = {{1}, {1}};
              R(s, lg(SG_.size()))
                R(u, 1 << (s < 4 ? s : s - 4))
                  if (s < 4 || 16 * X[1].size() < SG_.size()) X[s > 3].push_back(X[s > 3][u] * (y[s] + 1));
              PV z;
              R(u, q[7]) z.push_back({SY[u] * (X[0][u & 15] * X[1][u >> 4]), dot(&SA[u][0], &yc[0], nw_)});
              R(u, X[1].size())
                z.push_back({X[1][u], dot(&SG_[16 * u], &X[0][0], min(16L, (long)SG_.size() - 16 * u))});
              CK(12, z, 0);
            }
          }
      sec = "pcs";
      v = dot(&xs[0], &o[0], n, dot(PC[l].data(), AL[l].data(), np, v));
    }
    v = rounds(kf + 4, v, GV);
    if (GV.size() != NT) abort();
    sec = "qw";
    p.clear();
    R(l, nl) {
      R(i, QB[l].size()) {
        L x = 1;
        for (int j = NT; j-- > r0[l];) x = x * (GV[j] * QO[l][i][j - r0[l]] + 1);
        p.push_back({x, QB[l][i]});
      }
      R(i, PC[l].size()) {
        L x = 1;
        for (int j = r0[l]; j < NT; j++) x = x * (GV[j] + ETA[l][i][j] + 1);
        p.push_back({
          x, PC
          [l][i]
        });
      }
    }
    sec = "conj";
    L *RS = &GV[6], ic[9];
    R(i, 9) ic[i] = RS[i < 3 ? i + 1 : i < 4 ? 0 : i];
    LV wl = f.pl ? LV(4) : eql(ic, 2), e = f.pl ? LV() : eql(ic + 2, 7), es = eql(RS + 9 + g, 2),
       T0 = eql(RS + 11 + g, h[3] - 1 - g, (f.nU + 3) / 4), ET[2];
    R(l, f.nl)
      for (u32 u : TU[l]) ET[l].push_back(T0[u / 4 + !!f.mask] * es[u & 3]);
    PV pc;
    L em, mw, mc;
    if (f.mask) em = T0[f.nU - 1 >> 2] * es[f.nU - 1 & 3], mw = NK[1] * IC[0][0] * IC[0][1], mc = em * ic[7] * ic[8];
    R(j, 32) {
      PV s, t;
      L x;
      auto cl = [&](int k) {
        x = frob(NK[k], j);
        R(i, g) x = x * (frob(RL[k][g - 1 - i], j) + RS[9 + i] + 1);
      };
      R(l, f.nl) {
        cl(l);
        R(i, 9) {
          if (i == 7) s.push_back({x, frob(mw, j) * mc});
          x = x * (frob(IC[l][8 - i], j) + ic[i] + 1);
        }
        s.push_back({x, dot(&TP_[l][0], &ET[l][0], ET[l].size(), 0, j)});
      }
      if (TP_[1].size() && f.nl < 2)
        cl(2), t.push_back({x * dot(&TP_[1][0], &ET[0][0], TP_[1].size(), 0, j), dot(&LO[0][0], &e[0], 128, 0, j)});
      else
        R(l, 4) {
          cl(2 + l);
          R(i, 2) x = x * (frob(LS_[l][1 - i], j) + RS[9 + g + i] + 1);
          if (f.pl) {
            R(i, 9) x = x * (frob(LO[l][8 - i], j) + ic[i] + 1);
            s.push_back({x, dot(&EU[l][0], &T0[!!f.mask], f.neu, 0, j)});
          } else
            t.push_back({x * dot(&EU[l][0], &T0[!!f.mask], f.neu, 0, j), dot(&LO[l][0], &e[0], 128, 0, j)});
        }
      x = 0;
      R(i, 4) x += sc(wl[i], fr(fu(IO[rv[i]]), j));
      s.push_back({dot(t), x});
      x = sg[j];
      R(k, 6) x = x * (frob(XI[k], j) + GV[k] + 1);
      pc.push_back({x, dot(s)});
    }
    p.push_back({Zm + 1, dot(pc)});
    if (f.mask) {
      sec = "dual";
      if (NP_[2] > 192 || g || f.nl > 1) abort();
      p.push_back({Zm * em, ev(RT_[2], 2, eql(&GV[7], 8, NP_[2]))});
    }
    sec = "pcs";
    int lo = min(kf + 4, 5);
    e = eql(&GV[NT - kf - 4], lo);
    es = eql(&GV[NT - kf - 4 + lo], kf + 4 - lo, mf + 31 >> lo);
    DF.resize(es.size() << lo);
    wl.clear();
    R(i, es.size()) wl.push_back(dot(&DF[i << lo], &e[0], 1 << lo));
    CK(10, {{dot(p), dot(&es[0], &wl[0], es.size())}}, v);
  }
  // reads (statement, proof); s: statement words already known
  virtual void run(LV s = {}) {
    IF_RANKED(DG.clear(); RPD.clear(); NP_[1] = NP_[2] = NLF = 0;) sec = "stmt";
    S = s;
    while (S.size() < f.ns) S.push_back(in());
    D = dig(S, f.rank);
    R(l, h[4]) G0[l] = l ? G0[l - 1] + h[8 * l] + (l > 1 ? 0 : 6) : 0;
    sec = "pcs";
    if (f.cs) {
      KY = rcv(37);
      pe.insert(pe.end(), {L(1), L(2), L(3)});
    }
    pins(0);
    R(i, 16) pe.push_back(i < 2 ? D[i] : L((int)i));
    R(l, f.nl)
      if (f.ln[l] + f.P[l]->sp > 30 || f.P[l]->nclm > 64 || g > 10 || NE > 24) abort();
    R(l, h[4])
      if (h[11 + 8 * l] % (h[9 + 8 * l] >> __builtin_ctz(h[9 + 8 * l]))) abort();
    pl = !!f.mask;
    if (f.pl)
      plain();
    else
      layers();
    klane(&S[0]);
    batch();
    pcs();
  }
};
