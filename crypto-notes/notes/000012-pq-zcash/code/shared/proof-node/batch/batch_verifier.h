// the batch verifier as rows, with regrouped terms (include after builder.h, node_verifier.h)
#include "../../flat-proof/program.h"
#include <set>
struct Vk : Vf {
  Prog G;
  vector<u32> ord, pl[34], cu[34], t0[34], tv[34], tw[34];
  int DM, LC, NRB;
  vector<LV> oa;
  vector<PV> op;
  Vk(Fm &f, const char *p) : Vf(f) {
    R(l, h[4])
      if (h[9 + 8 * l] & h[9 + 8 * l] - 1) abort();
    G.file(p, 0);
    FILE *h = fopen((string(p) + ".cov").c_str(), "rb");
    u32 x;
    fread(&DM, 12, 1, h);
    if ((u32)DM > 32 || NRB != lg(G.az.size() + G.fx.size()) || LC != lg(f.nU) || (u32)f.g > 10 || (u32)f.nU > 64 ||
        (u32)f.neu > f.nU) {
      puts("cover header");
      exit(6);
    }
    auto rd = [&](vector<u32> &v) {
      fread(&x, 4, 1, h);
      v.resize(x);
      fread(v.data(), 4, x, h);
    };
    rd(ord);
    R(l, DM + 1) rd(pl[l]), rd(cu[l]), rd(t0[l]), rd(tv[l]), rd(tw[l]);
    NE = g + LC;
    sched();
    struct {
      char n[32];
      u64 net, br;
      int h[80], q[16];
      u8 d[64];
    } b = {"pq/proof/node/fmt-k", reg1("net"), reg1("branch")};
    memcpy(b.h, f.h, 320);
    memcpy(b.q, &f, 64);
    R(i, 2) {
      h = fopen((string(p) + (i ? ".cov" : "")).c_str(), "rb");
      vector<u8> z(1 << 26);
      b3(b.d + 32 * i, 32, &z[0], fread(&z[0], 1, 1 << 26, h));
      fclose(h);
    }
    u8 d[32];
    b3(d, 32, &b, sizeof b);
    if (memcmp(d, f.fd, 32) || f.gx != 4 || f.h[0] != 4 || f.rank != 1 || f.nh || f.ns != 4L * G.npub << g) {
      puts("FD does not match the files");
      exit(6);
    }
  }
  // load test: the .cov file is a full schedule of the program
  void sched() {
    size_t n = G.w.size();
    vector<char> wt(n), dn(n), in(n);
    vector<array<u32, 3>> a, b;
    int bad = cu[0].size() || G.az.size() + G.fx.size() > 1ul << NRB || g + 3 + NRB > 32 || G.ncall > 64 * f.neu ||
              f.nU > 1 << LC || G.npub != 4 && G.npub != 8;
    auto add = [&](u32 w) {
      bad |= dn[w];
      wt[w] = 1;
    };
    auto ln = [&](u32 q) { bad |= q != NOL && q / 50 >= (q & 1 ? G.ncall : 64 * f.nU); };
    for (u32 i : G.az) wt[i] = 1;
    for (int l = DM; l >= 0; l--) {
      for (u32 i : pl[l]) {
        auto &w = G.w[i];
        bad |= w.t != 1 || dn[i];
        dn[i] = 1;
        R(j, w.nx) add(G.X[w.x0 + j]);
        R(j, w.nl) add(G.L[w.l0 + j].w);
        R(j, w.np) {
          auto p = G.P[w.p0 + j];
          a.push_back({i, min(p.u, p.v), max(p.u, p.v)});
        }
      }
      R(e, cu[l].size()) {
        u32 u = cu[l][e];
        add(u);
        for (u32 j = t0[l][e]; j < t0[l][e + 1]; j++)
          add(tv[l][j]), bad |= !dn[tw[l][j]], b.push_back({tw[l][j], min(u, tv[l][j]), max(u, tv[l][j])});
      }
    }
    sort(a.begin(), a.end());
    sort(b.begin(), b.end());
    for (u32 i : ord) bad |= in[i]++;
    R(i, n)
      if (wt[i]) {
        auto &w = G.w[i];
        bad |= w.t == 1 ? !dn[i] : !in[i] || w.t == 2 && w.k >= G.npub;
        if (w.t % 3 == 0)
          for (u32 q : w.ln) ln(q);
      }
    for (auto &x : G.fx)
      for (u32 q : x.ln) ln(q);
    if (bad || a != b) {
      puts("cover file is not a schedule of the program");
      exit(6);
    }
  }
  vector<vector<array<u32, 2>>> ot;
  vector<PV> lz;
  LV BE;
  const L &fin(u32 w, int m = 6) {
    op[w].insert(op[w].end(), lz[w].begin(), lz[w].end());
    lz[w].clear();
    L x = cm(dot(op[w], sum(oa[w].data(), oa[w].size())), m);
    PV().swap(op[w]);
    oa[w] = {x};
    return oa[w][0];
  }
  L pull(int l, L v) {
    LV c{v};
    for (u32 i : pl[l]) {
      auto &w = G.w[i];
      L o = fin(i);
      if (w.k) c.push_back(sc(o, G.kc[w.k]));
      R(j, w.nx) oa[G.X[w.x0 + j]].push_back(o);
      R(j, w.nl) oa[G.L[w.l0 + j].w].push_back(sc(o, G.kc[G.L[w.l0 + j].c]));
    }
    return cm(sum(&c[0], c.size()));
  }
  static L poly(const L *h, int n, const L &x) {
    LV a = pw(x, 16), u;
    for (int i = 0; i < n; i += 16) u.push_back(dot(&a[0], h + i, min(16, n - i)));
    return dot(&a[0], &u[0], u.size(), 0, 4);
  }
  L th, ti;
  L laur(L v) {
    LV h = rcv(254);
    th = ch(8);
    ti = inv(th);
    reverse(h.begin(), h.begin() + 127);
    return dot({{th, poly(&h[127], 127, th)}, {ti, poly(&h[0], 127, ti)}}, v);
  }
  LV kaps(const LV &q) {
    LV k;
    R(p, 15) {
      int l = 5 * (p / 3) + 2 * (p % 3);
      k.push_back(p % 3 < 2 ? dot({{frob(ti, 6), q[l + 1]}}, q[l]) : cm(q[l]));
    }
    return k;
  }
  LV PS; // a public list: the 64-bit halves of the statement words; D is then set by the caller
  void run(LV s = {}) {
    sec = "stmt";
    if (PS.empty()) {
      S = s;
      while (S.size() < f.ns) S.push_back(in());
      D = dig(S, f.rank);
    }
    R(l, h[4]) G0[l] = l ? G0[l - 1] + h[8 * l] + (l > 1 ? 0 : 6) : 0;
    sec = "pcs";
    pins(0);
    pe.push_back(D[0]);
    pe.push_back(D[1]);
    R(i, 128) pe.push_back(L((int)i + 2));
    int LN = g + 3, na = G.az.size();
    sec = "stage";
    LV rc = coins(5, LN + NRB), nu{1};
    LV nh{1};
    for (long i = 1; i < min(512, 1 << NRB); i++) {
      int b = 31 - __builtin_clz(i);
      nu.push_back(nu[i ^ 1 << b] * rc[LN + b]);
    }
    for (long i = 1; i << 9 < na + G.fx.size(); i++) {
      int b = 31 - __builtin_clz(i);
      nh.push_back(nh[i ^ 1 << b] * rc[LN + 9 + b]);
    }
    rc.resize(LN);
    oa.resize(G.w.size());
    op.resize(G.w.size());
    ot.resize(G.w.size());
    lz.resize(G.w.size());
    R(i, na) lz[G.az[i]].push_back({nh[i >> 9], nu[i & 511]});
    L v;
    for (int l = DM; l; l--) {
      sec = "pull";
      v = pull(l, v);
      sec = "stage";
      if (cu[l].empty()) continue;
      R(i, LN) {
        int q = i < g ? g - 1 - i : i;
        LV m = rcv(2);
        L r = ch(1);
        v = dot({{rc[q], m[0] + m[1]}, {r, m[0]}, {frob(r, 1), m[1]}}, v);
        rc[q] = r;
      }
      LV x;
      vector<int> z;
      L s = 1;
      for (int e = cu[l].size(); e > 1; e = (e + 1) / 2) {
        z.push_back(e);
        LV m = rcv(2);
        L r = ch(1);
        x.push_back(r);
        v = dot({{r, v}, {frob(r, 1), m[1]}}, m[0]);
        s = s * r;
      }
      L a = rcv(1)[0], r = ch(1);
      s = inv(s);
      v = s * dot({{r, a}}, v);
      LV al{r * s}, be{a * s};
      int k0 = z.size() / 2;
      LV mo{1};
      for (int i = 1; i < 1 << k0; i++) mo.push_back(mo[i & i - 1] * x[__builtin_ctz(i)]);
      vector<int> bt(1);
      for (int k = z.size(); k--;) {
        int e = z[k], hh = (e + 1) / 2;
        al.resize(e);
        be.resize(e);
        bt.resize(e);
        R(i, hh) {
          if (hh + i < e)
            al[hh + i] = k < k0 ? al[i] : al[i] * x[k], bt[hh + i] = bt[i] | (k < k0) << k, be[hh + i] = be[i];
          be[i] = be[i] * x[k];
        }
      }
      R(e, cu[l].size()) {
        lz[cu[l][e]].push_back({al[e], mo[bt[e]]});
        for (u32 j = t0[l][e]; j < t0[l][e + 1]; j++)
          op[tv[l][j]].push_back({be[e], oa[tw[l][j]][0]}), ot[tv[l][j]].push_back({(u32)BE.size(), tw[l][j]});
        BE.push_back(be[e]);
      }
    }
    sec = "pull";
    v = pull(0, v);
    {
      u32 lo = mid([&](int i) { return i < 64 ? (u128)1 << i : 0; }),
          hi = mid([&](int i) { return i < 64 ? 0 : (u128)1 << i - 64; });
      pubs(0, rc, G.npub, [&](long i, int k) {
        return PS.size() ? PS[G.npub * i + k] : ap(S[G.npub / 2 * i + k / 2], k & 1 ? hi : lo);
      });
      LV c{v};
      PV p;
      vector<LV> y(nh.size());
      R(i, G.fx.size()) y[na + i >> 9].push_back(sc(nu[na + i & 511], G.fx[i].c));
      R(i, y.size()) p.push_back({nh[i], sum(y[i].data(), y[i].size())});
      for (u32 i : ord)
        if (G.w[i].t == 2) p.push_back({fin(i), PB[0][G.w[i].k]});
      v = dot(p, sum(&c[0], c.size()));
    }
    sec = "views";
    LV rb;
    v = rounds(LC + 6, v, rb);
    reverse(rb.begin(), rb.end());
    LV e = eqt(&rb[0], LC + 6, 64 * f.nU);
    map<array<u32, 5>, PV> gr;
    map<array<u32, 2>, map<u32, LV>> lw;
    R(i, G.fx.size())
      R(j, 6)
        if (u32 l = G.fx[i].ln[j]; l != NOL)
          lw[{l % 50, u32(na + i >> 9)}][l / 50].push_back(
              sc(nu[na + i & 511], (u128)1 << 64 * (j < 4 ? j / 2 : j & 1)));
    auto ks = [&](u32 i, auto f) {
      auto &w = G.w[i];
      R(j, 4) {
        u32 sl = w.ln[j] / 50, first = w.ln[j] != NOL;
        array<u32, 5> k{w.map};
        R(u, 4) {
          int y = w.ln[u] != NOL && w.ln[u] / 50 == sl;
          k[1 + u] = y ? w.ln[u] % 50 : NOL;
          if (y && u < j) first = 0;
        }
        if (first) f(k, sl);
      }
    };
    // terms be x om x e[slot] of views are regrouped as be x (sum om e) or om x (sum be e) when equal inner sums repeat (same value, fewer hints)
    R(z, 2) {
      typedef vector<array<u32, 2>> A2;
      set<u32> c;
      for (u32 i : ord)
        if (G.w[i].t % 3 == 0 && ot[i].size()) c.insert(i);
      map<pair<array<u32, 5>, u32>, A2> ls;
      map<A2, pair<long, L>> mm;
      for (long n = -1; n != c.size();) {
        n = c.size();
        ls.clear();
        mm.clear();
        for (u32 i : c)
          ks(i, [&](auto k, u32 sl) {
            for (auto t : ot[i]) ls[{k, t[z]}].push_back({t[!z], sl});
          });
        for (auto &q : ls) mm[q.second].first += q.second.size();
        for (u32 i : set<u32>(c)) {
          double y = 0;
          ks(i, [&](auto k, u32 sl) {
            for (auto t : ot[i]) y += 1. / mm[ls[{k, t[z]}]].first;
          });
          if (y >= .9) c.erase(i);
        }
      }
      for (auto &q : mm) {
        PV p;
        for (auto t : q.first) p.push_back({z ? BE[t[0]] : oa[t[0]][0], e[t[1]]});
        q.second.second = dot(p);
      }
      for (auto &q : ls)
        gr[q.first.first].push_back({z ? oa[q.first.second][0] : BE[q.first.second], mm[q.second].second});
      for (u32 i : c) ot[i].clear(), op[i].clear();
    }
    for (u32 i : ord)
      if (G.w[i].t % 3 == 0) {
        L o = fin(i);
        ks(i, [&](auto k, u32 sl) { gr[k].push_back({o, e[sl]}); });
      }
    for (auto &q : lw) {
      PV p;
      for (auto &y : q.second) p.push_back({sum(&y.second[0], y.second.size()), e[y.first]});
      gr[{0, q.first[0], NOL, NOL, NOL}].push_back({nh[q.first[1]], dot(p)});
    }
    map<array<u32, 2>, LV> A[50];
    for (auto &q : gr) {
      L x = dot(q.second);
      R(u, 4)
        if (q.first[1 + u] != NOL) A[q.first[1 + u]][{q.first[0], (u32)u / 2}].push_back(x);
    }
    auto lanes = [&](int io, const LV &wz) {
      map<array<u32, 2>, L> ph;
      LV o;
      R(l, 25) {
        PV p;
        for (auto &q : A[2 * l + io]) {
          if (!ph.count(q.first)) {
            LV t;
            R(z, 64) t.push_back(sc(wz[z], G.mp[128 * q.first[0] + 64 * q.first[1] + z]));
            ph[q.first] = cm(sum(&t[0], 64), 8);
          }
          p.push_back({sum(&q.second[0], q.second.size()), ph[q.first]});
        }
        o.push_back(dot(p));
      }
      return o;
    };
    L v1 = rcv(1)[0];
    v = laur(v + v1);
    LV kap = kaps(lanes(1, pw(ti, 64))), r(&rc[0], &rc[g]), q(&rb[LC], &rb[LC] + 6), tau = eqt(&rc[g + 1], 2), apw, E;
    r.insert(r.end(), &rb[0], &rb[LC]);
    q.push_back(rc[g]);
    LV om = eqt(&q[0], 7);
    RL[0] = LV(&rc[0], &rc[g]);
    IC[0] = q;
    IC[0].push_back(rc[g + 1]);
    IC[0].push_back(rc[g + 2]);
    TP_[0] = eqt(&rb[0], LC, f.nU);
    R(u, f.nU) TU[0].push_back(u);
    TP_[1] = LV(&TP_[0][0], &TP_[0][0] + f.neu);
    auto lt = [&](const LV &cr) {
      LV w, c0(5), c1, o;
      R(i, 25) w.push_back(apw[PIx(i % 5, i / 5)] * cr[RHO[i]]), c0[i % 5] += w[i];
      R(x, 5) {
        PV p;
        R(y, 5) p.push_back({apw[PIx(x, y)], cr[RHO[x + 5 * y] + 1 & 63]});
        c1.push_back(dot(p, c0[(x + 2) % 5]));
      }
      R(i, 25) o.push_back(w[i] + c1[(i + 4) % 5]);
      return o;
    };
    sec = "klayers";
    for (int l = 23; l >= 0; l--) {
      L x = 1, a;
      R(j, 7) {
        if (RC[l] >> (1 << j) - 1 & 1) a += x;
        if (j < 6) x = x * frob(th, j);
      }
      v = dot({{kap[0] * a, sum(&TP_[1][0], f.neu)}}, v);
      LV y = rcv(7), gj, rho, lg_;
      x = frob(v, 7);
      R(j, 7) x += frob(y[j], 7 - j);
      y.push_back(x);
      LV gp = pw(ch(3), 8), hh = rcv(381);
      hh.insert(hh.begin() + 127, dot(&gp[0], &y[0], 8));
      L z = ch(9);
      LV sk_{z}, xl{1}, xh{1}, u;
      R(i, 8) sk_.push_back(cm(sk_[i] + frob(sk_[i], 1)));
      inv(sk_[7]);
      R(i, 15) xl.push_back(xl[i + 1 & i] * sk_[__builtin_ctz(i + 1)]);
      R(i, 23) xh.push_back(xh[i + 1 & i] * sk_[4 + __builtin_ctz(i + 1)]);
      R(i, 24) u.push_back(dot(&xl[0], &hh[16 * i], i < 23 ? 16 : 14));
      v = dot(&xh[0], &u[0], 24);
      R(d, 128) lg_.push_back(dv(sk_[7], z + L(WF[d])));
      R(j, 8) {
        x = 0;
        R(i, 4) x += sc(frob(tau[i], j), fu(IO[::th[i]]));
        gj.push_back(dot(&om[0], &lg_[0], 128, 0, j) * (gp[j] * x));
      }
      R(i, NE + 6) {
        LV m = rcv(3);
        L p = ch(2);
        rho.push_back(p);
        v = cub(v, &m[0], p);
        R(j, 8) gj[j] = gj[j] * (i < NE ? frob(r[i], j) + p + 1 : p * frob(th, 5 - (i - NE) + j) + p + 1);
      }
      LV b = rcv(25);
      PV p;
      R(i, 25) {
        int xx = i % 5, yy = i / 5;
        x = kap[3 * yy + xx / 2];
        if (xx & 1) x = x * frob(th, 6);
        PV o;
        R(j, 8) o.push_back({gj[j], frob(x, j)});
        p.push_back({dot(o), dot({{b[5 * yy + (xx + 1) % 5] + 1, b[5 * yy + (xx + 2) % 5]}}, b[i])});
      }
      CK(21, p, v);
      apw = pw(ch(5), 25);
      v = dot(&apw[0], &b[0], 25);
      E = eqt(&rho[NE], 6);
      om = lg_;
      R(i, 4) tau[i] = IO[rv[i]];
      r = LV(&rho[0], &rho[NE]);
      TP_[1] = eqt(&r[g], LC, f.neu);
      if (l) {
        v = laur(v);
        x = 1;
        R(i, 6) x = x * (rho[NE + i] * frob(ti, 5 - i) + rho[NE + i] + 1);
        LV cr{x};
        a = th * (frob(ti, 6) + 1);
        R(k, 63) cr.push_back(dot({{th, cr[k]}, {E[k], a}}));
        kap = kaps(lt(cr));
      }
    }
    sec = "batch";
    L m_ = ch(0);
    LV xi;
    v = rounds(11, dot({{m_, v}}, v1), xi);
    LV a = rcv(2), e5 = eqt(&xi[0], 5, 25), e6 = eqt(&xi[5], 6), cr(64);
    R(i, 50) {
      int k = RHO[i / 2] + i % 2 & 63;
      if (cr[k].empty()) {
        PV p;
        R(z, 64) p.push_back({E[z + k & 63], e6[z]});
        cr[k] = dot(p);
      }
    }
    sec = "views";
    LV ui = lanes(0, e6), uo = lt(cr);
    CK(22, {{dot(&e5[0], &ui[0], 25), a[0]}, {m_ * dot(&e5[0], &uo[0], 25), a[1]}}, v);
    NK[0] = 1;
    NK[2] = ch(0);
    RL[2] = LV(&r[0], &r[g]);
    LO[0] = om;
    R(i, 6) XI.push_back(xi[i < 3 ? 7 - i : 5 - i]);
    L c[5] = {xi[3], xi[4], xi[8], xi[9], xi[10]};
    e5 = eqt(c, 5);
    S32 = rcv(32);
    CK(23, {{NK[2], a[1]}}, dot(&e5[0], &S32[0], 32) + a[0]);
    pcs();
  }
};
