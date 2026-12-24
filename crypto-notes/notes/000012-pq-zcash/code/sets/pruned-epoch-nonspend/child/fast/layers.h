// layers.h: prover of the uncommitted Keccak layers. In[s][(lam*u[s]+i)*25+lane], rho[s][i] (0 = none); point order lam0 lam1 i0..i(LR-1)
// lam2.. s0..
#pragma once
#include <algorithm>
#include "arena.h"
#include "layer_units.h"
struct LayIn {
  int J, LJ, LL, LR, NC, u[4];
  const u64 *In[4];
  const E *rho[4];
  int NI() const { return LL + LR + LJ; }
};
struct LayOut {
  E Uin[1600], c[5], ey[5], zl[8], zh[8], rho;
  vector<E> Sin;
}; // Uin = pull-back of c(x) ey(y) zh zl; Sin[lam*1600+64*lane+z], lam<NC; rho = folded rider
static const E EY(0, 1), IA0(0, 1, 1), IA1(1, 0, 1); // 1/(1+Y), 1/Y
static const E L3[3][3] = {{E(1), E(0, 0, 1), E(1, 0, 1)}, {E(), E(1, 1, 1), E(0, 1, 1)}, {E(), E(1, 1), E(1, 1)}},
               P3[7] = {E(1), E(1, 1), E(1, 0, 1), E(0, 1), E(1, 1, 1), E(0, 1, 1), E(0, 0, 1)}; // Lagrange on 0,1,Y; P3[i] = 1+Y^i
static void pull(const E *c, const E *ey, const E *zl, const E *zh, E *U) {
  E ez[64], S[5][64];
  for (int z = 0; z < 64; z++) ez[z] = zl[z & 7] * zh[z >> 3];
  for (int l = 0; l < 25; l++) {
    int x = l % 5, y = l / 5;
    E w = c[y] * ey[(2 * x + 3 * y) % 5];
    for (int z = 0; z < 64; z++) S[x][z] += U[64 * l + z] = w * ez[z + RHO[l] & 63];
  }
  for (int l = 0; l < 25; l++)
    for (int z = 0; z < 64; z++) U[64 * l + z] += S[(l + 1) % 5][z] + S[(l + 4) % 5][z + 1 & 63];
}
static E snd(Tr &t, E *h, int d, const E *cp, int st, E &v) {
  E x = t.send(h, d), y = x;
  for (int i = 0; i < d; i++, y = y * x) v += (cp[i * st] + y) * h[i];
  return x;
}
static void lay_prove(Tr &tr, const LayIn &P, E *r, const E *wl, E &v, LayOut &O) {
  int NI = P.NI(), LH = P.LL - 2, LR = P.LR;
  struct Nd {
    EV *D;
    E k, q, val;
    int hq;
    u32 id;
    int nw;
  };
  struct Gp {
    int s, lh, ih;
  };
  vector<Gp> gp;
  int nu[4];
  int fa = lf::setup(P.J, LR, P.NC, nu, P.u, P.In);
  int M = 7, nt = omp_get_max_threads();
  {
    long n = 0;
    int m = 0;
    for (int s = 0; s < P.J; s++)
      if (P.u[s] > nu[s]) n += P.NC * (P.u[s] - nu[s]), m |= P.u[s];
    if (n < (fa && lf::NT > 1 ? 1024 : VW < 8 ? 2048 : 4096)) nt = 1;
    while (M > 5 && (m & (1 << M - 2) - 1 || M > 2 + LR ||
                     (VW > 2 || nt > 1) && (n + (8l * nt << M) - 1) / (8l * nt << M) * (8l * nt << M) * 8 > 9 * n))
      M--;
  } // units of 2^M instances, eight side by side
  int N = 1 << M, SG = N / 32, BS = N + 1;
  for (int s = 0; s < P.J; s++)
    for (int h = 0; h < P.NC / 4; h++)
      for (int i = nu[s] >> M - 2; i < P.u[s] >> M - 2; i++) gp.push_back({s, h, i});
  long ng = gp.size(), no = (ng + 7) / 8;
  static long cp[3];
  static V8 *Bt;
  static EV *GA, *DT, *UV;
  static lf::WS2 ws;
  static lf::FD2 fd;
  struct TL {
    V8 X[27 * 50], G[VW > 2 ? 75 : 243 * 25];
    EV D[8 * 5 * LV];
    AC ga[243];
  };
  static TL *tl;
  static int ct;
  auto al = [&](auto &p, long &c, long n) {
    if (n > c) free(p), p = (std::remove_reference_t<decltype(p)>)big(c = n);
  };
  if (!UV) UV = (EV *)big(38400), ws.need(25);
  if (nt > ct) tl = (TL *)big(sizeof(TL) * (ct = nt));
  al(Bt, cp[0], no * 25 * BS * 64);
  al(GA, cp[1], no * SG * 243 * 192);
  al(DT, cp[2], no * 8 * 38400);
  vector<E> vl(8 * no * SG), nf(8 * no * SG);
  static E U[1920], a[1920], G[729], wg[729];
  vector<E> rh[4], eh(1 << LH + P.LJ), el(1 << LR);
  int um = 16, lu = 4;
  for (int s = 0; s < P.J; s++)
    while (um < P.u[s]) um *= 2, lu++;
  for (int p = 0; p < 1600; p++) U[p] = ek(wl[p / 64], 1ull << p % 64);
  auto tail = [&](int b) {
    E s(1);
    for (int j = std::max(b, 2 + lu); j < 2 + LR; j++) s = s * (r[j] + E(1));
    return s;
  }; // idle i bits from b on
  for (int ly = NRD; ly--;) {
    u64 A0[25] = {}, B0[25], C0[25];
    kp(A0, ly);
    klin(A0, B0);
    kchi(B0, C0);
    V8 CZ[25], BZ[25];
    for (int l = 0; l < 25; l++) CZ[l] = PB(V8{} + C0[l]), BZ[l] = PB(V8{} + B0[l]);
    int nk = 0, ym = 0, ln[25];
    for (int l = 0; l < 25; l++) {
      int z = 0;
      for (int j = 0; j < 64; j++) z |= !U[64 * l + j].z(), put(UV, 64 * l + j, U[64 * l + j]);
      ln[l] = -1;
      if (z) {
        ym |= 1 << l / 5;
        if (ng) ws.mk(ln[l] = nk++, U + 64 * l);
      }
    }
    for (int s = 0; s < 4; s++)
      if (s < P.J && P.rho[s]) rh[s].assign(P.rho[s], P.rho[s] + P.u[s]);
      else rh[s].clear();
    eql(r + 2 + LR, LH + P.LJ, eh.data());
    eql(r + 5, lu - 3, el.data(), tail(0));
    if (ng)
      for (int i = 0; i < nt; i++) memset(tl[i].ga, 0, sizeof tl->ga);
    if (fa || ng) lf::mu6(UV);
    if (fa) lf::layer(ly, ym, LH, LR, NI, r, UV, B0, C0);
    _Pragma("omp parallel for schedule(dynamic) if(no>1&&nt>1)") for (long o = 0; o < no; o++) {
      int ne = std::min(8l, ng - 8 * o);
      V8 *B = Bt + o * 25 * BS;
      const u64 *p[8];
      static const u64 zz[25] = {};
      TL &L = tl[omp_get_thread_num()];
      for (int i = 0; i < N; i++) {
        V8 A[25], T[25];
        for (int e = 0; e < 8; e++) {
          Gp &g = gp[8 * o + (e < ne ? e : 0)];
          p[e] = e < ne ? P.In[g.s] + ((4l * g.lh + i % 4) * P.u[g.s] + N / 4 * g.ih + i / 4) * 25 : zz;
        }
#ifdef PORT
        for (int l = 0; l < 25; l++)
          for (int e = 0; e < 8; e++) A[l][e] = p[e][l];
        for (int h = 0; h < ne; h += 4) {
          V4 X[25], Y[25];
          for (int l = 0; l < 25; l++) X[l] = *(V4 *)((u64 *)(A + l) + h);
          kp(X, ly);
          klin(X, Y);
          for (int l = 0; l < 25; l++) *(V4 *)((u64 *)(T + l) + h) = Y[l];
        }
#else
        for (int l = 0; l < 24; l += 8) {
          for (int e = 0; e < 8; e++) A[l + e] = (V8)_mm512_loadu_si512(p[e] + l);
          t8(A + l);
        }
        for (int e = 0; e < 8; e++) A[24][e] = p[e][24];
        kp(A, ly);
        klin(A, T);
#endif
        for (int l = 0; l < 25; l++) B[BS * l + i] = PB(T[l]);
      }
      for (int sg = 0; sg < SG; sg++) {
        EV eg[GV] = {}, *q = GA + (o * SG + sg) * 243 * GV;
        for (int e = 0; e < ne; e++) {
          Gp &g = gp[8 * o + e];
          put(eg, e, el[g.ih * SG + sg] * eh[g.lh + (g.s << LH)]);
        }
        for (int t = 0; t < 3; t++) {
          for (int l = 0; l < 25; l++)
            if (ym >> l / 5 & 1)
              for (int u = 0; u < 2; u++) {
                V8 *s = B + BS * l + 32 * sg + u, w[8], x[27];
                U_ for (int i = 0; i < 8; i++) w[i] = t < 2 ? s[2 * i + 16 * t] : s[2 * i] ^ s[2 * i + 16];
                ext<3>(x, w);
                U_ for (int i = 0; i < 27; i++) L.X[50 * i + 2 * l + u] = x[i];
              }
          for (int j = 0; j < 27; j++) {
            V8 *g = L.G + (VW > 2 ? 0 : (81 * t + 3 * j) * nk);
            int bo = t < 2 && j % 3 < 2 && j / 3 % 3 < 2 && j < 18;
            for (int y = 0; y < 5; y++)
              if (ym >> y & 1) {
                V8 *x = L.X + 50 * j + 10 * y;
                U_ for (int u = 0; u < 5; u++) {
                  int k = ln[5 * y + u];
                  if (k < 0) continue;
                  V8 *b = x + 2 * ((u + 1) % 5), *c = x + 2 * ((u + 2) % 5), p0 = b[0] & c[0], p1 = b[1] & c[1];
                  if (bo) p0 ^= x[2 * u] ^ c[0] ^ CZ[5 * y + u], p1 ^= x[2 * u + 1] ^ c[1] ^ CZ[5 * y + u];
                  g[k] = p0;
                  g[nk + k] = p1;
                  g[2 * nk + k] = (b[0] ^ b[1]) & (c[0] ^ c[1]);
                }
              }
            if (VW > 2) ws.run(q + 81 * t + 3 * j, g, 3, nk, ne);
          }
        }
        if (VW < 8) ws.run(q, L.G, 243, nk, ne);
        for (int i = 0; i < 243; i++)
          for (int j = 0; j < GV; j++) macs(L.ga[i], q[i * GV + j], eg[j]);
      }
    }
    if (ng) for (int i = 0; i < 243; i++) {
      for (int t = 1; t < nt; t++)
        for (int c = 0; c < 3; c++) tl->ga[i].e[c] ^= tl[t].ga[i].e[c];
      G[i] = hs(tl->ga[i]);
    }
    wg[0] = E(1);
    vector<Nd> nd;
    E es[4];
    eql(r + 2 + LR + LH, P.LJ, es);
    E rs[4];
    auto lk2 = [&](int i, int p) {
      Nd &y = nd[i];
      if (!p) {
        if (!y.hq) y.hq = 1, lf::ops.push_back({3, y.D, 0, E(), &y.q});
        return;
      }
      Nd &x = nd[i - 1];
      if (!(x.k == y.k))
        for (Nd *z : {&x, &y})
          if (!(z->k == E(1))) lf::ops.push_back({1, z->D, 0, z->k}), z->k = E(1);
      lf::ops.push_back({3, x.D, y.D, E(), &x.q});
    };
    auto look = [&](size_t i) {
      if (!i || nd[i].id >> 1 != nd[i - 1].id >> 1) return;
      Nd &x = nd[i - 1], &y = nd[i];
      if (!(x.k == y.k)) {
        for (Nd *z : {&x, &y})
          if (!(z->k == E(1))) vscale(z->D, z->k), z->k = E(1);
      }
      x.q = lf::qq(x.D, y.D, ym);
    };
    for (int b = 0, n = 243, nw = 1; b < NI; b++) {
      E h[2];
      vector<E> inf;
      if (b >= 5 && b <= M && ng) {
        E w[128];
        eql(r, b, w);
        fd.mk(w, 1 << b);
        if (b == M) nd.resize(ng);
        _Pragma("omp parallel for schedule(dynamic) if(no>1&&nt>1)") for (long o = 0; o < no; o++) {
          int ne = std::min(8l, ng - 8 * o);
          V8 *B = Bt + o * 25 * BS;
          EV *d[8];
          TL &L = tl[omp_get_thread_num()];
          if (b == 5)
            for (int sg = 0; sg < SG; sg++)
              for (int j = 0; j < GV; j++) {
                AC s = {};
                for (int i = 0; i < 243; i++) mac(s, GA[((o * SG + sg) * 243 + i) * GV + j], bc(wg[i]));
                EV t = red(s);
                for (int e = 0; e < VW; e++) vl[(8 * o + j * VW + e) * SG + sg] = get(&t, e);
              }
          if (b < M)
            for (int k = 0; k < N >> b + 1; k++) {
              E f[8];
              for (int y = 0; y < 5; y++)
                if (ym >> y & 1) {
                  for (int e = 0; e < 8; e++) d[e] = L.D + 5 * LV * (e - y);
                  for (int l = 5 * y; l < 5 * y + 5; l++) fd.run(d, l, B + BS * l + (2 * k << b), B + BS * l + (2 * k + 1 << b), 1, ne);
                  for (int e = 0; e < ne; e++) f[e] += lf::qq(d[e], 0, 1 << y);
                }
              for (int e = 0; e < ne; e++) nf[(8 * o + e) * SG + k] = f[e];
            }
          else {
            for (int e = 0; e < 8; e++) d[e] = DT + (8 * o + e) * NV;
            for (int l = 0; l < 25; l++) fd.run(d, l, B + BS * l, BZ + l, 0, ne);
            for (int e = 0; e < ne; e++) {
              Gp &g = gp[8 * o + e];
              nd[8 * o + e] = {d[e], E(1), E(), vl[(8 * o + e) * SG], 0, u32(g.ih | (g.lh | g.s << LH) << LR + 2 - M)};
              if (e) look(8 * o + e);
            }
          }
        }
        if (b == M)
          for (long o = 1; o < no; o++) look(8 * o);
      }
      if (b < 5 && ng) {
        E m[16], o[3];
        eql(r + b + 1, 4 - b, m);
        for (int i = 0; i < 16 >> b; i++) {
          int g = 0;
          for (int u = 4; u--;) g = 3 * g + (i >> u & 1);
          for (int j = 0; j < 3; j++) o[j] += m[i] * G[3 * g + j];
        }
        h[0] = o[0] + o[1] + o[2];
        h[1] = o[2];
      }
      if (fa && b < 9) {
        lf::round(b, ym, r, h);
        if (b == 8 - lf::KS / 3) {
          int c = lf::NN_;
          for (int j = 0; j < 8 * c * lf::NG; j++) {
            auto &g = lf::gr[j / 8 / c];
            int s = lf::sl(g, j / c % 8, j % c * 8 / c), i = lf::un(g, j / c % 8, j % c * 8 / c);
            if (g.m >> j / c % 8 & 1 && 32 * i < nu[s])
              nd.push_back({lf::ND + (long)j * NV, E(1), lf::NQ[j], lf::KS > 1 ? lf::NQ[j] : E(), 0,
                            u32(i >> b - 7 | (j / c % 4 | g.lh << 2 | s << LH) << LR + 2 - b), lf::KS < 2});
          }
          std::sort(nd.begin(), nd.end(), [](auto &x, auto &y) { return x.id < y.id; });
          if (lf::KS > 1) {
            for (int i = 0; i < nd.size(); i++)
              if (i + 1 == nd.size() || nd[i + 1].id >> 1 != nd[i].id >> 1)
                lk2(i, i && nd[i - 1].id >> 1 == nd[i].id >> 1), lf::job.push_back(lf::ops.size());
            lf::run(ym, lf::NT);
          }
        }
      }
      int nl = std::max(0, LR + 1 - b);
      if (b >= 2 && b < 2 + LR) eql(r + b + 1, std::max(0, 1 + lu - b), el.data(), tail(b + 1));
      if (b >= 2 + LR) eql(r + b + 1, NI - b - 1, eh.data()), el[0] = E(1);
      if (b >= 5 && b < M)
        for (long i = 0; i < ng; i++)
          for (int k = 0, m = N >> b + 1; k < m; k++) {
            Gp &g = gp[i];
            E w = el[g.ih * m + k] * eh[g.lh + (g.s << LH)], f = nf[i * SG + k];
            h[0] += w * (vl[i * SG + 2 * k] + vl[i * SG + 2 * k + 1] + f);
            h[1] += w * f;
          }
      if (b >= M)
        for (size_t i = 0; i < nd.size(); i++) {
          Nd &x = nd[i];
          u32 q = x.id >> 1;
          E w = el[q & (1 << nl) - 1] * eh[q >> nl], f, s = x.val;
          if (i + 1 < nd.size() && nd[i + 1].id >> 1 == q) f = x.q, s += nd[++i].val;
          else {
            if (!x.hq) x.q = lf::qq(x.D, 0, ym), x.hq = 1;
            f = x.q;
          }
          f = f * x.k * x.k;
          inf.push_back(f);
          h[0] += w * (s + f);
          h[1] += w * f;
        }
      if (b >= 2 && b < 2 + LR)
        for (int s = 0; s < 4; s++) {
          E z;
          auto &q = rh[s];
          if (q.size() & 1) q.push_back(E());
          for (size_t i = 0; i < q.size(); i += 2) z += el[i / 2] * (q[i] + q[i + 1]);
          if (q.size()) h[0] += z * es[s];
        }
      if (b == 2 + LR + LH)
        for (int s = 0; s < 4; s++) rs[s] = rh[s].size() ? rh[s][0] : E();
      if (b >= 2 + LR + LH)
        for (int i = 0; i < 1 << NI - b - 1; i++) h[0] += eh[i] * (rs[2 * i] + rs[2 * i + 1]);
      E x = snd(tr, h, 2, r + b, 0, v), x1 = x + E(1), xx = x * x1;
      r[b] = x;
      if (fa && b < 8) lf::bind(b, x);
      if (b < 5 && ng) {
        n /= 3;
        for (int g = 0; g < n; g++) G[g] = x1 * G[3 * g] + x * G[3 * g + 1] + xx * G[3 * g + 2];
        for (int i = 0; i < nw; i++) wg[nw + i] = wg[i] * x, wg[2 * nw + i] = wg[i] * xx, wg[i] += wg[nw + i];
        nw *= 3;
      } else if (b < M) {
        for (long i = 0; i < ng; i++)
          for (int k = 0; k < N >> b + 1; k++) vl[i * SG + k] = x1 * vl[i * SG + 2 * k] + x * vl[i * SG + 2 * k + 1] + xx * nf[i * SG + k];
      } else {
        size_t m = 0;
        vector<EV *> pr;
        vector<int> jb;
        for (size_t i = 0; i < nd.size(); i++, m++) {
          Nd z = nd[i];
          pr.push_back(0);
          if (i + 1 < nd.size() && nd[i + 1].id >> 1 == z.id >> 1) {
            Nd &y = nd[++i];
            pr[m] = y.D;
            z.hq = 0;
            z.val = z.val * x1 + y.val * x;
          } else {
            E f = z.id & 1 ? x : x1;
            z.k = z.k * f;
            z.val = z.val * f;
          }
          z.val += xx * inf[m];
          z.id >>= 1;
          nd[m] = z;
          if (!m || nd[m - 1].id >> 1 != z.id >> 1) jb.push_back(m);
        }
        nd.resize(m);
        jb.push_back(m);
        for (int j = 1; j < jb.size(); j++) {
          int i = jb[j - 1];
          for (; i < jb[j]; i++)
            if (pr[i]) {
              lf::ops.push_back({0, nd[i].D, pr[i], x});
              if (nd[i].nw) nd[i].nw = 0, lf::ops.push_back({2, nd[i].D, 0, x, &nd[i].val});
            }
          if (b + 1 < NI) lk2(i - 1, i - 1 > jb[j - 1]);
          lf::job.push_back(lf::ops.size());
        }
        lf::run(ym, fa ? lf::NT : nt);
      }
      if (b >= 2 && b < 2 + LR)
        for (auto &q : rh) {
          for (size_t i = 0; i < q.size(); i += 2) q[i / 2] = q[i] + x * (q[i] + q[i + 1]);
          q.resize(q.size() / 2);
        }
      if (b >= 2 + LR + LH)
        for (int i = 0; i < 1 << NI - b - 1; i++) rs[i] = rs[2 * i] + x * (rs[2 * i] + rs[2 * i + 1]);
    }
    O.rho = P.LJ ? rs[0] : rh[0].size() ? rh[0][0] : E();
    // positions: index (5y+x)*n+z
    E rc[8], zc[6];
    static EV av[NV], rv[LV];
    if (nd.size()) vscale(nd[0].D, nd[0].k), memcpy(av, nd[0].D, 38400);
    else memset(av, 0, 38400);
    for (int p = 0; p < 1600; p++) av[p / VW].a[0][p % VW] ^= B0[p / 64] >> p % 64 & 1;
    for (int z = 0; z < 64; z++) put(rv, z, E(RC[24 - NRD + ly] >> z & 1));
    for (int b = 5; b > 2; b--) {
      int m = (1 << b) / VW;
      AC g[3] = {};
      for (int l = 0; l < 25; l++)
        if (ym >> l / 5 & 1)
          for (int j = 0; j < m; j++) {
            EV *p = av + l * LV + j, *q = av + (l / 5 * 5 + (l + 1) % 5) * LV + j, *s = av + (l / 5 * 5 + (l + 2) % 5) * LV + j,
               *u = UV + l * LV + j, t0 = vmul(q[0], s[0]) ^ p[0] ^ s[0], t2 = vmul(q[0] ^ q[m], s[0] ^ s[m]),
               t1 = vmul(q[m], s[m]) ^ p[m] ^ s[m];
            if (!l) t0 = t0 ^ rv[j], t1 = t1 ^ rv[j + m];
            t1 = t1 ^ t0 ^ t2;
            u[0] = ia0(u[0]);
            u[m] = ia1(u[m]) ^ u[0];
            macs(g[0], u[0], t1);
            macs(g[0], u[m], t0);
            macs(g[1], u[0], t2);
            macs(g[1], u[m], t1);
            macs(g[2], u[m], t2);
          }
      E h[3] = {hs(g[0]), hs(g[1]), hs(g[2])};
      EV X = bc(zc[b] = snd(tr, h, 3, &EY, 0, v));
      for (int l = 0; l < 26; l++)
        for (int j = 0; j < m; j++) {
          EV *p = l < 25 ? av + l * LV + j : rv + j, *u = UV + l * LV + j;
          *p = *p ^ vmul(X, *p ^ p[m]);
          if (ym >> l / 5 & 1) *u = *u ^ vmul(X, u[m]);
        }
    }
    for (int i = 0; i < 200; i++) a[i] = get(av, i / 8 * 64 + i % 8), U[i] = get(UV, i / 8 * 64 + i % 8), rc[i % 8] = get(rv, i % 8);
    auto cub = [&](E *h, E u0, E u1, E a0, E a1, E b0, E b1, E c0, E c1) {
      u0 = u0 * IA0;
      u1 = u1 * IA1 + u0;
      E t0 = a0 * b0 + c0, t2 = (a0 + a1) * (b0 + b1), t1 = a1 * b1 + c1 + t0 + t2;
      h[0] += u0 * t1 + u1 * t0;
      h[1] += u0 * t2 + u1 * t1;
      h[2] += u1 * t2;
    };
    for (int b = 3, n = 8; b < 7; b++, n /= 2) {
      E h[3];
      int m = b < 6 ? n / 2 : 1, nl = b < 6 ? 25 : 15, d = b < 6 ? 1 : 15;
      if (b == 6)
        for (int l = 25; l < 30; l++) a[l] = U[l] = E();
      for (int l = 0; l < nl; l++)
        if (b == 6 || ym >> l / 5 & 1)
          for (int j = 0; j < m; j++) {
            E *p = a + l * n + 2 * j, *q = a + (l / 5 * 5 + (l + 1) % 5) * n + 2 * j, *s = a + (l / 5 * 5 + (l + 2) % 5) * n + 2 * j,
              c0 = p[0] + s[0], c1 = p[d] + s[d];
            if (!l) c0 += rc[2 * j], c1 += b < 6 ? rc[2 * j + 1] : E();
            cub(h, U[l * n + 2 * j], U[l * n + 2 * j + d], q[0], q[d], s[0], s[d], c0, c1);
          }
      E x = snd(tr, h, 3, &EY, 0, v), x1 = x + E(1), f0 = x1 * IA0, f1 = x * IA1;
      for (int i = 0; i < nl * m; i++) {
        int p = b < 6 ? 2 * i : i;
        a[i] = a[p] + x * (a[p] + a[p + d]);
        U[i] = f0 * U[p] + f1 * U[p + d];
      }
      if (b < 6) {
        zc[b - 3] = x;
        for (int j = 0; j < m; j++) rc[j] = rc[2 * j] + x * (rc[2 * j] + rc[2 * j + 1]);
      } else rc[0] = rc[0] * x1, O.ey[0] = O.ey[1] = O.ey[2] = x1, O.ey[3] = O.ey[4] = x;
    }
    {
      E pa[5][3], pu[5][3], h[7];
      for (int x = 0; x < 5; x++)
        for (int d = 0; d < 3; d++)
          for (int i = 0; i < 3; i++) pa[x][i] += L3[d][i] * a[5 * d + x], pu[x][i] += L3[d][i] * U[5 * d + x];
      for (int x = 0; x < 5; x++) {
        E t[5];
        for (int i = 0; i < 3; i++) {
          t[i] += pa[x][i] + pa[(x + 2) % 5][i] + (x ? E() : L3[0][i] * rc[0]);
          for (int j = 0; j < 3; j++) t[i + j] += pa[(x + 1) % 5][i] * pa[(x + 2) % 5][j];
        }
        for (int i = 0; i < 3; i++)
          for (int j = 0; j < 5; j++) h[i + j] += pu[x][i] * t[j];
      }
      E x = snd(tr, h + 1, 6, P3 + 1, 1, v), xx = x * x;
      for (int y = 0; y < 5; y++) {
        const E *l = L3[y % 3];
        E w = l[0] + l[1] * x + l[2] * xx;
        O.ey[y] = O.ey[y] * w;
        if (!y) rc[0] = rc[0] * w;
        a[y] = pa[y][0] + pa[y][1] * x + pa[y][2] * xx;
        U[y] = pu[y][0] + pu[y][1] * x + pu[y][2] * xx;
      }
    }
    auto val = [&] {
      E s = U[0] * rc[0];
      for (int x = 0; x < 5; x++) s += U[x] * (a[x] + a[(x + 2) % 5] + a[(x + 1) % 5] * a[(x + 2) % 5]);
      return s;
    };
    E c = tr.send(a, 5), y = c;
    v += val();
    for (int x = 0; x < 5; x++, y = y * c) v += (O.c[x] = y) * a[x];
    eql(zc, 3, O.zl);
    eql(zc + 3, 3, O.zh);
    pull(O.c, O.ey, O.zl, O.zh, U);
  }
  if (fa) lf::done();
  memcpy(O.Uin, U, sizeof O.Uin);
  O.Sin.assign(1600 * P.NC, E());
  E es[4];
  eql(r + 2 + LR + LH, P.LJ, es);
  vector<E> wr;
  for (int s = 0; s < P.J; s++)
    if (P.u[s]) {
      eql(r + 2, lu, el.data(), tail(0) * es[s]);
      wr.insert(wr.end(), el.begin(), el.begin() + P.u[s]);
    }
  if (wr.size()) lf::sin(P.J, P.NC, P.u, P.In, wr.data(), wr.size(), O.Sin.data());
}
