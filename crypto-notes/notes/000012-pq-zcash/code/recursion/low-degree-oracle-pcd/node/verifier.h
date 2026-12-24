// verifier.h: the verifier as an op list; the top program (the node program is in statement.h)
#pragma once
#include "machine.h"
typedef vector<K> Pol;
static Pol pmul(const Pol &a, const Pol &b) {
  Pol r(a.size() + b.size() - 1, 0);
  for (size_t i = 0; i < a.size(); i++)
    if (a[i])
      for (size_t j = 0; j < b.size(); j++) r[i + j] ^= mul(a[i], b[j]);
  return r;
}
static Pol spol(int b, K c) {
  Pol r((1 << b) + 1, 0);
  for (int j = 0; j <= b; j++)
    if ((j & b) == j) r[1 << j] = 1;
  r[0] = c;
  return r;
}
static vector<Pol> lagmono(int n) {
  vector<Pol> L(n);
  for (int a = 0; a < n; a++) {
    Pol p = {1};
    K d = 1;
    for (int b = 0; b < n; b++)
      if (b != a) p = pmul(p, {om(b), 1}), d = mul(d, om(a ^ b));
    d = inv(d);
    for (auto &x : p) x = mul(x, d);
    L[a] = p;
  }
  return L;
}
static vector<Pol> tonovel(vector<Pol> L) {
  int n = L.size();
  vector<Pol> X(n);
  X[0] = {1};
  for (int i = 1; i < n; i++) {
    int b = 31 - __builtin_clz(i);
    X[i] = pmul(X[i ^ 1 << b], spol(b, 0));
  }
  for (auto &p : L)
    for (int i = n - 1; i >= 0; i--) {
      K c = p[i];
      for (int j = 0; j < i; j++)
        if (X[i][j]) p[j] ^= c;
    }
  return L;
}
struct Cst {
  vector<Pol> cs[8], ch[8], c2[8], c32, n1h, n2, n5;
  Pol zh;
  K bf[128][128];
  void init() {
    cs[0].resize(P.n1);
    for (int a = 0; a < P.n1; a++) {
      Pol p = {1};
      for (int b = 0; b < 4; b++) p = pmul(p, spol(b, om(a >> b) ^ 1));
      cs[0][a] = p;
    }
    ch[0] = lagmono(P.nh);
    auto byrow = [](const vector<Pol> &L, int d) {
      vector<Pol> o(P.R2);
      for (int r = 0; r < P.R2; r++) {
        o[r] = L[P.node(r)];
        if (d && P.dbl(r))
          for (int i = 0; i < P.RN; i++) o[r][i] ^= L[P.node(r) + 1][i];
      }
      return o;
    };
    c32 = lagmono(P.RN);
    c2[0] = byrow(c32, 1);
    n2 = byrow(tonovel(c32), 1);
    c32 = byrow(lagmono(1 << P.lb), 0);
    for (int k = 1; k < 8; k++)
      for (auto t : {cs, ch, c2}) {
        t[k] = t[k - 1];
        for (auto &p : t[k])
          for (auto &x : p) x = sqr(x);
      }
    zh = {1};
    for (int h = 0; h < P.nh; h++) zh = pmul(zh, {om(h), 1});
    n1h = tonovel(ch[0]);
    n5 = tonovel(lagmono(P.NN));
    for (int u = 0; u < 128; u++) {
      K x = BAS[u];
      for (int k = 0; k < 128; k++) bf[u][k] = x, x = sqr(x);
    }
  }
};
static Cst C;
static inline int top(int i) { return 31 - __builtin_clz(i); }
// App tag = chain id (15 bits) 2^16 + net (2 bits) 2^14 + name; a name has one length
enum : u32 {
  TCH = 0x80000000,
  TPL = 0x90000000,
  TPN = 0x90000080,
  TRT = 0x90001000,
  TIV = 0x98000000,
  TTM = 0x04000000,
  TA_DUM = 0,
  CN_ = 1 << 16 | 1 << 14,
  TA_LIST = CN_ | 1,
  TA_COIN = CN_ | 2,
  TA_ANN = CN_ | 8,
  TA_DIG = CN_ | 16,
  TA_SEED = CN_ | 32
};
// X_r(w_n)
static K xnode(int r, int n) {
  K a = 1;
  for (int b = 0; b < 3; b++)
    if (r >> b & 1) a = mul(a, om(n >> b));
  return a;
}
static struct {
  vector<u32> tp[4], D2;
  u32 zr[6], zc[16], last, psi[2];
} XV; // places the extractor reads (last program compiled)
static void zerobits(Prog &p, u32 v, int g) {
  for (int i = 0; i < g; i++) {
    u32 a = p.var();
    p.op({QS, 0, a, (u32)i, 0, v});
    p.chk(Qf().m(a, a).l(a, GRC[i]).l(v), F_GR);
    v = a;
  }
}
struct EV {
  Prog &p;
  int s, c;
  u32 st[2], num = 0, x[8];
  vector<u32> pend;
  typedef vector<u32> VU;
  u32 tm;
  EV(Prog &p, int c, int term = 0, u32 iv = 1) : p(p), s(c), c(c), tm(term ? TTM : 0), iv(iv) {
    st[0] = iv;
    st[1] = iv + 1;
  }
  u32 iv;
  u32 rd() {
    u32 v = p.in(s);
    pend.push_back(v);
    return v;
  }
  VU rd(int n) {
    VU r(n);
    for (auto &v : r) v = rd();
    return r;
  }
  u32 step(size_t i, size_t n, int last) {
    u32 x[10];
    for (size_t j = 0; j < 8; j++) x[j] = j < n ? pend[i + j] : NO;
    if (last) x[7] = p.in(s), p.ops.back().fam = 1;
    x[8] = st[0];
    x[9] = st[1];
    u32 y = p.call(x, TCH | tm | num++, last ? 8 : 2, last ? -2 : -4);
    st[0] = y;
    st[1] = y + 1;
    return y;
  }
  // the next n words go in one last call
  void room(size_t n) {
    size_t i = 0;
    for (; pend.size() - i >= 8; i += 8) step(i, 8, 0);
    if (pend.size() - i + n > 7 && pend.size() > i) step(i, pend.size() - i, 0), i = pend.size();
    pend.erase(pend.begin(), pend.begin() + i);
  }
  u32 draw(int g, int m) {
    room(0);
    u32 y = step(0, pend.size(), 1);
    pend.clear();
    zerobits(p, y + 7, g);
    return raw = y + 2;
  }
  u32 raw;
  // a reserved word equal to v
  u32 keep(u32 v) {
    if (p.placed[v] && !p.res[v]) {
      u32 w = p.cvar();
      p.put(DEF, F_COPY, w, Qf().l(v));
      return w;
    }
    p.res[v] = 1;
    return v;
  }
  u32 cp(u32 v) {
    if (SB == 1) return v;
    u32 w = p.cvar();
    p.put(DEF, F_COPY, w, Qf().l(v));
    return w;
  }
  VU sch(u32 e, int n) {
    VU r(n);
    r[0] = e;
    for (int i = 1; i < n; i++) r[i] = p.def(Qf().m(r[i - 1], r[i - 1]).l(r[i - 1]));
    return r;
  }
  VU sq128(u32 a) {
    VU r(128);
    r[0] = a;
    for (int k = 1; k < 128; k++) r[k] = p.mu(r[k - 1], r[k - 1]);
    return r;
  }
  vector<VU> conj(const VU &a, int n) {
    vector<VU> m(n, VU(128, 0));
    for (int i = 1; i < n; i++)
      for (int k = 0; k < 128; k++) {
        int b = top(i);
        m[i][k] = i == 1 ? a[k] : i & 1 ? p.mu(m[i ^ 1 << b][k], a[(k + b) & 127]) : m[i / 2][(k + 1) & 127];
      }
    return m;
  }
  VU svar(const VU &a, int n) {
    VU r(n);
    r[0] = a[0];
    for (int b = 1; b < n; b++) {
      Qf q;
      for (int j = 0; j <= b; j++)
        if ((j & b) == j) q.l(a[j]);
      r[b] = p.def(q);
    }
    return r;
  }
  VU pw(u32 a, int n) {
    VU r(n, 0);
    for (int i = 1; i < n; i++) {
      int b = top(i);
      r[i] = i == 1 ? a : i == 1 << b ? p.mu(r[i / 2], r[i / 2]) : p.mu(r[i ^ 1 << b], r[1 << b]);
    }
    return r;
  }
  struct Mono {
    Prog &p;
    VU z, m;
    Mono(Prog &p, const u32 *a, int n) : p(p), z(a, a + n), m(1 << n, NO) { m[0] = 0; }
    u32 operator()(int i) {
      if (m[i] == NO) {
        int b = top(i);
        m[i] = p.mu((*this)(i ^ 1 << b), z[b]);
      }
      return m[i];
    }
    u32 co(int i) { return (*this)(~i & (int)(m.size() - 1)); }
  };
  u32 prod(u32 a, const vector<Fm> &f) {
    size_t i = 0;
    if (!a && f.size() > 1) a = p.def(Qf().m(f[0], f[1])), i = 2;
    for (; i < f.size(); i++) a = p.mu(a, f[i]);
    return a;
  }
  struct Pos {
    VU b;
    u32 o[6][5];
    int ds;
  };
  void digits(const u32 *b, int nb, int nd, u32 (*o)[5], int low = 0) {
    u32 v = p.cvar(4 * nd);
    p.op({OH, low, v, (u32)nb, (u32)nd, p.lst(VU(b, b + nb))});
    vector<Fm> L, Rr;
    for (int l = 0; l < nd; l++) {
      Qf z;
      z.l(0);
      Fm f;
      for (int d = 1; d < 5; d++) {
        u32 a = o[l][d] = v + 4 * l + d - 1;
        Qf q;
        q.m(a, p.unit[p.sec]);
        for (int e = 1; e <= d; e++) q.m(a, o[l][e]);
        p.chkc(q, F_OH);
        z.l(a);
      }
      o[l][0] = p.def(z);
      for (int d = 0; d < 5; d++) f = f + fv(o[l][d], (K)1 << (P5[l] * d));
      Rr.push_back(f);
    }
    for (int i = 0; i < nb; i++) L.push_back(fc(1) + fv(b[i], (K)1 << (1 << i) | 1));
    if (nd == 1) Rr.push_back(fc(1));
    for (auto *w : {&L, &Rr})
      while (w->size() > 2) {
        u32 h = p.def(Qf().m((*w)[0], (*w)[1]));
        w->erase(w->begin(), w->begin() + 2);
        w->push_back(fv(h));
      }
    p.chk(Qf().m(L[0], L[1]).m(Rr[0], Rr[1]), F_EXP);
  }
  vector<Pos> positions(u32 y, const Shape &h) {
    int ib = h.ib(), nw = (h.t * ib + 127) / 128;
    VU b;
    for (int w = 0; w < nw; w++) {
      u32 v = p.var(128);
      p.op({BITS, 0, v, 0, 0, y + w});
      Qf q;
      q.l(y + w);
      for (int i = 0; i < 128; i++) {
        if (h.tb && (128 * w + i) % ib == ib - 1 && 128 * w + i < h.t * ib)
          p.res[v + i] = 1, p.chkc(Qf().m(v + i, v + i).m(v + i, p.unit[p.sec]), F_BOOL);
        else
          p.chk(Qf().m(v + i, v + i).l(v + i), F_BOOL);
        q.l(v + i, BAS[i]);
        b.push_back(v + i);
      }
      p.chk(q, F_REC);
    }
    vector<Pos> r(h.t);
    for (int q = 0; q < h.t; q++) {
      r[q].b.assign(b.begin() + q * ib, b.begin() + (q + 1) * ib);
      if (tm) continue;
      digits(&r[q].b[0], 7, 3, r[q].o, 1);
      if (h.d1) digits(&r[q].b[7], VB[h.d1], h.d1, r[q].o + 3);
      Dset d;
      memcpy(d.o, r[q].o, 120);
      d.nl = h.nlev();
      d.top = h.tb ? r[q].b[ib - 1] : NO;
      r[q].ds = p.dset.size();
      p.dset.push_back(d);
    }
    return r;
  }
  Fm sx(const Shape &h, int q, const Pos &a, int b) {
    int ib = h.ib();
    Fm f = fc(om(((q + h.off) << ib) >> b));
    for (int j = b; j < ib; j++) f = f + fv(a.b[j], CAN[j - b]);
    return f;
  }
  VU got[4];
  VU open(const Shape &h, int q, const Pos &a, const VU &tops) {
    VU col(h.nrow);
    for (auto &v : col) v = p.in(s);
    if (tm) {
      VU l = a.b, &g = got[h.code];
      l.insert(l.end(), col.begin(), col.end());
      u32 d = p.var(2), y = NO;
      p.op({PATH, 0, d, 4u + h.code, (u32)q, p.lst(l)});
      g.push_back(d);
      g.push_back(d + 1);
      if (q == h.t - 1) {
        g.resize((g.size() + 7) & ~7, NO);
        for (size_t i = 0; i < g.size(); i += 8) {
          u32 x[10];
          memcpy(x, &g[i], 32);
          x[8] = y;
          x[9] = i ? y + 1 : NO;
          y = p.call(x, TRT | tm | h.code << 8 | i / 8, 2, -1);
        }
        for (int k = 0; k < 2; k++) p.chk(Qf().l(y + k).l(tops[k]), F_TOP);
      }
      return col;
    }
    int nb = h.nblk(), nl = h.nlev(), tb0 = 7 + VB[h.d1];
    u32 d = NO, x[10];
    for (int k = 0; k < nb; k++) {
      for (int j = 0; j < 10; j++) {
        int r = h.rowof(k, j);
        x[j] = r >= 0 ? col[r] : r == -1 ? NO : d + j - 8;
      }
      d = p.call(x, h.tag(k, q), 2, -1, a.ds, 0);
    }
    for (int l = 0; l < nl; l++) {
      const u32 *o = a.o[l];
      u32 v = p.var(10);
      p.op({PLACE, 0, v, (u32)s, 0, p.lst({d, d + 1, o[0], o[1], o[2], o[3], o[4]})});
      for (int k = 0; k < 2; k++) {
        Qf f;
        f.l(d + k);
        for (int i = 0; i < 5; i++) f.m(v + 2 * i + k, o[i]);
        p.chk(f, F_MUX);
      }
      for (int j = 0; j < 10; j++) x[j] = v + j;
      d = p.call(x, h.tag(nb + l, q), 2, -1, a.ds, l + 1);
    }
    for (int k = 0; k < 2; k++) {
      const u32 *t = &tops[2 * (q << h.tb) + k];
      Qf f;
      f.l(d + k).l(t[0]);
      if (h.tb) f.m(t[0], a.b[tb0]).m(t[2], a.b[tb0]);
      p.chk(f, F_TOP);
    }
    return col;
  }
  struct Pin {
    VU s;
    u32 al;
  };
  // folds on bits nb-1..0 of the row index; returns v; z[b] filled
  u32 folds(u32 v, vector<Pin> &pn, int nb, int cb, u32 *z) {
    for (int b = nb - 1; b >= 0; b--) {
      u32 h0 = rd(), h2 = rd();
      if (pn.back().al == NO) pn.back().al = rd();
      VU d = rd(pn.size());
      u32 y = draw(P.gf, b ? 3 : 1);
      z[b] = y;
      v = p.def(Qf().l(h0).m(v, y).m(h2, p.mu(y, y)));
      for (size_t i = 0; i < pn.size(); i++) pn[i].al = p.def(Qf().l(pn[i].al).m(d[i], y).m(d[i], pn[i].s[cb + b]));
      if (b) pn.push_back({sch(y + 1, cb + b), NO});
    }
    return v;
  }
  // sum over c<bound of prod_b (bit? s_b : z_b); full[b] = prod_(i<b)(z_i+s_i)
  u32 trunc(const u32 *z, const u32 *sv, int bound, int need, VU &full) {
    int tb = std::max(top(bound), need);
    full.assign(tb + 1, 0);
    for (int b = 0; b < tb; b++) full[b + 1] = p.mu(full[b], fv(z[b]) + fv(sv[b]));
    u32 a = NO;
    for (int b = 0; b < P.cb; b++)
      if (bound >> b & 1) {
        Qf q;
        q.m(full[b], z[b]);
        if (a != NO) q.m(a, sv[b]);
        a = p.def(q);
      } else if (a != NO)
        a = p.mu(a, z[b]);
    return a;
  }
  void emit() {
    const Shape *h = P.sh + (tm ? 4 : 0);
    const int cb = P.cb, G = P.G, t = h[0].t, t1 = h[3].t, nh = P.nh, R2 = P.RN, l1 = P.l1, lb = P.lb, fb = P.fb;
    if (P.tb > 1 || P.tb1 > 1 || nh > 7) DIE("tops");
    for (int i = 0; i < 8; i++) x[i] = rd();
    VU tp0 = rd(tm ? 2 : 2 * h[0].ntop());
    room(2);
    rd(2);
    u32 nu[P.NR];
    for (int r = 0; r < 3; r++) {
      u32 y = draw(P.gnu, 31);
      for (int i = 0; i < 5; i++) nu[5 * r + i] = p.mu(y + i, y + i);
    }
    for (int i = 0; i < SB; i++) nu[15 + i] = p.mu(nu[i], nu[i]);
    VU tp1 = rd(tm ? 2 : 2 * h[1].ntop());
    u32 y = draw(0, 3);
    VU xi[2] = {sch(y, cb + 6), sch(y + 1, cb + 6)}, alp = rd(2);
    room(8);
    y = draw(P.gr1, 1);
    VU c1 = sq128(p.mu(y, y));
    VU tp2 = rd(tm ? 2 : 2 * h[2].ntop());
    y = draw(P.gp, 31);
    vector<Pin> pn, pm;
    for (int i = 0; i < 5; i++) pn.push_back({sch(y + i, cb + 6), rd()});
    y = draw(P.gr2, 1);
    VU c2 = sq128(p.mu(y, y));
    p.pl[c].resize(1280);
    u32 dp[128];
    for (int u = 0; u < 128; u++) {
      u32 *w = &p.pl[c][10 * u];
      for (int j = 0; j < 10; j++) w[j] = p.in(s);
      dp[u] = p.call(w, TPL | tm | u, 2, 128 * c + u);
    }
    for (int i = 0; i < 26; i++) {
      u32 w[10];
      for (int j = 0; j < 10; j++) w[j] = 5 * i + j / 2 < 128 ? dp[5 * i + j / 2] + j % 2 : NO;
      u32 d = p.call(w, TPN | tm | i, 2, -1);
      pend.push_back(d);
      pend.push_back(d + 1);
    }
    for (int i = 0; i < 32; i++) p.Zt[c][i] = rd();
    for (int i = 0; i < 8; i++) p.Y[c][i] = p.cvar(), p.put(DEF, F_COPY, p.Y[c][i], Qf().l(rd()));
    for (int i = 0; i < P.NT; i++) p.T[2 * c][i] = cp(rd());
    u32 vT = p.val[2 * c] = cp(rd()), a = rd(), b = rd();
    VU al = rd(4 * NS);
    y = draw(P.gb, 7);
    p.op({ASKF, 0, 0, 0, 0, (u32)c});
    VU mu = pw(y, 15), th = pw(y + 1, P.IV + 2 * NS), sg = pw(y + 2, 128);
    auto m1 = conj(c1, 16), m2 = conj(c2, 8);
    VU s1 = svar(c1, l1 + cb), s2 = svar(c2, 3 + cb);
    Qf q3;
    for (int i = 0; i < 32; i++) q3.m(p.Zt[c][i], th[i]);
    for (int i = 0; i < P.NT; i++) q3.m(p.T[2 * c][i], th[P.IT + i]);
    for (int i = 0; i < 11; i++) q3.m(th[P.IP + i], i < 3 ? (i ? iv + i - 1 : 0) : x[i - 3]);
    Qf q4;
    for (int u = 0; u < 128; u++) {
      Qf q;
      for (int j = 0; j < 10; j++) q.m(p.pl[c][10 * u + j], th[j]);
      u32 z = p.def(q);
      for (int k = 0; k < 128; k++) q4.m(z, sg[k], C.bf[u][k]);
    }
    VU mr(1 << lb);
    for (int i = 0; i < 1 << lb; i++) mr[i] = p.mu(m2[i & 7][0], m2[i >> 3][3]);
    Mono nj(p, nu + 5, 3), nb(p, nu + 8, lb);
    Qf sn, sw, yn, yw;
    for (int g = 0; g < G + NS; g++)
      for (int i = 0; i < 1 << lb; i++) (P.wide(g) ? sw : sn).m(mr[i], nb(g), C.c32[g][i]);
    for (int j = 0; j < 8; j++) (j < 2 ? yn : yw).m(p.Y[c][j], nj(j));
    u32 Sn = p.def(sn), Sw = p.def(sw), Yn = p.def(yn), Yw = p.def(yw), cy = p.def(Qf().m(Sn, Yn).m(Sw, Yn).m(Sw, Yw));
    Qf qa;
    for (int i = 0; i < 4 * NS; i++) qa.m(al[i], th[P.cfi(i / 4, i % 4 + 1)]);
    u32 v = p.def(qa.l(a)
                      .m(b, mu[1])
                      .m(p.def(q3), mu[3])
                      .m(p.def(q4), mu[4])
                      .m(cy, mu[5])
                      .m(p.mu(a, mu[8]), b)
                      .m(vT, mu[9])
                      .m(alp[0], mu[10])
                      .m(alp[1], mu[11]));
    u32 zr[6], zc[16] = {};
    v = folds(v, pn, 6, cb, zr);
    VU tp3 = rd(tm ? 2 : 2 * h[3].ntop());
    y = draw(P.gp, 31);
    for (int i = 0; i < 5; i++) pm.push_back({sch(y + i, cb), rd()});
    y = draw(tm ? P.tz : P.z0, 16);
    auto ps = positions(raw, h[0]);
    VU be = pw(t * h[0].ib() > 512 ? draw(P.gbe, 1) : y + 4, t + pn.size() + 1);
    {
      Mono zm(p, zr, 6);
      Qf q;
      q.l(v);
      VU *tp[3] = {&tp0, &tp1, &tp2};
      for (int i = 0; i < t; i++) {
        Qf f;
        for (int k = 0; k < 3; k++) {
          VU col = open(h[k], i, ps[i], *tp[k]);
          for (int r = 0; r < h[k].nrow; r++) f.m(col[r], zm(P.row0(k) + r));
        }
        q.m(p.def(f), be[1 + i]);
      }
      for (size_t i = 0; i < pn.size(); i++) q.m(pn[i].al, be[1 + t + i]);
      v = p.def(q);
    }
    v = folds(v, pm, fb, P.cb1, zc);
    VU D2 = rd(P.k1);
    y = draw(tm ? P.tz1 : P.z1, 16);
    auto pt = positions(raw, h[3]);
    VU bf = pw(y + 4, t1 + pm.size() + 1);
    Mono zj(p, zc, 4), z5(p, zc, fb), &zf = SB > 1 ? z5 : zj;
    {
      Qf q;
      q.l(v);
      for (int i = 0; i < t1; i++) {
        Qf f;
        VU col = open(h[3], i, pt[i], tp3);
        for (int r = 0; r < 1 << fb; r++) f.m(col[r], zf(r));
        q.m(p.def(f), bf[1 + i]);
      }
      for (size_t i = 0; i < pm.size(); i++) q.m(pm[i].al, bf[1 + t1 + i]);
      v = p.def(q);
    }
    for (int k = cb - 1; k >= fb; k -= 2) {
      int n = k > fb ? 3 : 1;
      VU g = rd(2 * n);
      y = draw(P.gt, 1);
      VU z = pw(y, 2 * n + 1);
      Qf q;
      q.m(v, z[n]);
      for (int i = 0; i < n; i++) q.m(g[i], z[i]).m(g[n + i], z[n + 1 + i]);
      v = p.def(q);
      if (k > fb)
        zc[k] = z[2], zc[k - 1] = y;
      else
        zc[k] = y;
    }
    Mono za(p, zc + 4, 4), zb(p, zc + 8, lb), zw(p, zr, P.lw);
    Qf qd;
    const int dl = 256 >> fb;
    for (int i = 0; dl * i < P.k1; i++) {
      Qf q;
      for (int l = 0; l < dl && dl * i + l < P.k1; l++) q.m(D2[dl * i + l], za(l << (fb - 4)));
      qd.m2({p.def(q), zb(i)});
    }
    u32 Df = p.def(qd);
    auto sel = [&](int col, int from) {
      int m = ~col & ((1 << cb) - 1) & ~((1 << from) - 1);
      return p.mu2({zj(m & 15), p.mu2({za(m >> 4 & 15), zb(m >> 8)})});
    };
    auto zs = [&](const u32 *z, const u32 *sv, int n) {
      vector<Fm> f;
      for (int i = 0; i < n; i++) f.push_back(fv(z[i]) + fv(sv[i]));
      return f;
    };
    auto rf = [&](int k, int nb) {
      u32 a = 0;
      for (; nb < 6; nb++)
        if (!(P.row0(k) >> nb & 1)) a = p.mu(a, zr[nb]);
      return a;
    };
    const u32 f0 = rf(0, 4), f1 = rf(1, l1), f2 = rf(2, 3); // the fixed row bits of tree k
    Qf A;                                                   // weight at the last point
    for (int i = 0; i < t + (int)pn.size(); i++) {
      vector<Fm> f;
      for (int k = 0; k < cb; k++) f.push_back(fv(zc[k]) + (i < t ? sx(h[0], i, ps[i], k) : fv(pn[i - t].s[k])));
      Fm l = f.back();
      f.pop_back();
      A.m(fv(prod(be[1 + i], f)), l);
    }
    for (int i = 0; i < t1 + (int)pm.size(); i++) {
      vector<Fm> f;
      for (int k = 0; k < P.cb1; k++)
        f.push_back(fv(zc[fb + k]) + (i < t1 ? sx(h[3], i, pt[i], k) : fv(pm[i - t1].s[k])));
      Fm l = f.back();
      f.pop_back();
      A.m(fv(prod(bf[1 + i], f)), l);
    }
    for (int i = 0; i < 2; i++) {
      u32 u = prod(prod(mu[10 + i], zs(zc, &xi[i][0], cb)), zs(zr, &xi[i][cb], 4));
      A.m(u, p.def(Qf().m(zr[5], zr[4]).m(zr[5], xi[i][cb + 4]).m(zr[4], xi[i][cb + 5], SB == 1)));
    }
    for (int e = 1; e < 4; e++) {
      vector<Fm> f;
      for (int k = 0; k < 6; k++) f.push_back(fv(zr[k]) + fc(om(e)));
      A.m2({prod(mu[11 + e], f), sel(P.k0 - e, 0)});
    }
    VU yk(128);
    for (int k = 0; k < 128; k++) yk[k] = k ? p.def(Qf().l(c1[k]).l(c1[(k + 4) & 127])) : s1[4];
    auto my = conj(yk, nh);
    {
      VU f;
      u32 tr = trunc(zc, &s1[l1], P.kq1, 9 - l1, f), sp = sel(P.cP1, 9 - l1);
      Qf z;
      z.m(my[nh - 1][0], yk[0]);
      for (int i = 0; i < nh; i++) z.l(my[i][0], C.zh[i]);
      u32 u = p.def(Qf().m(p.mu(mu[2], p.def(z)), tr).m(p.mu(mu[7], f[9 - l1]), sp));
      A.m(f1, p.def(Qf().m(prod(0, zs(zr, &s1[0], l1)), u).m(p.mu(mu[6], zc[8 - l1]), sp)));
    }
    {
      VU f;
      u32 tr = trunc(zc, &s2[3], P.kq2, lb, f), u = p.def(Qf().m(mu[8], sel(P.cP2, lb)).m(mu[9], sel(P.cT, lb)));
      u = p.def(Qf().m(mu[5], tr).m(f[lb], u));
      Qf n;
      for (int i = 0; i < 2 * NS; i++)
        for (int r = 0; r < 2 * NS; r++) n.m(zw(~r & 7), th[P.IV + i], xnode(r, i));
      A.m(f2, p.def(Qf().m(prod(0, zs(zr, &s2[0], 3)), u)
                        .m(mu[2], sel(2 * NS - 1, 0))
                        .m(mu[7], sel(P.cP2 + 8 * NS - 1, 0))
                        .m2({p.mu(mu[3], p.def(n)), sel(P.cT, 0)})));
    }
    Qf Om;
    {
      vector<VU> g1(8, VU(16 * nh)), g2(8, VU(R2));
      VU lam[NS + 1];
      u32 ce[NS + 1];
      for (int e = 0; e <= NS; e++) ce[e] = p.mu2({zw.co(e < NS ? 0 : nh), zb(8 * NS | (~e & (NS - 1)))});
      for (int k = 0; k < 8; k++) {
        for (int i = 0; i < 16 * nh; i++) {
          Qf q;
          for (int l = 0; l < 16; l++) q.m2({za.co(l), zw.co(i >> 4)}, C.cs[k][(i & ~15) + l][i & 15]);
          g1[k][i] = p.def(q);
        }
        for (int i = 0; i < R2; i++) {
          Qf q;
          for (int g = 0; g < G; g++) q.l(zb.co(g), C.c2[k][g][i]);
          g2[k][i] = p.def(q);
        }
      }
      for (int e = 0; e <= NS; e++) {
        Qf q;
        for (int i = 0; i < R2; i++) q.l(mr[i], C.c2[0][G + e][i]);
        lam[e] = sq128(p.def(q));
      }
      for (int k = 0; k < 128; k++) {
        Qf e1, e2, ak;
        for (int i = 0; i < nh; i++) {
          Qf q;
          for (int l = 0; l < 16; l++) q.m(g1[k & 7][16 * i + l], m1[l][k]);
          u32 u = p.def(q);
          for (int l = 0; l < nh; l++) e1.m(my[l][k], u, C.ch[k & 7][i][l]);
        }
        for (int i = 0; 8 * i < R2; i++) {
          Qf q, &w = i ? q : e2;
          for (int l = 0; l < 8 && 8 * i + l < R2; l++) w.m(g2[k & 7][8 * i + l], m2[l][k]);
          if (i) e2.m(p.def(q), m2[i][(k + 3) & 127]);
        }
        Om.m2({p.mu(p.def(e1), sg[k]), p.def(e2)});
        for (int e = 0; e <= NS; e++) ak.m(lam[e][k], ce[e]);
        Fm fl, fh;
        for (int l = 0; l < 16; l++) fl.push_back({za.co(l), C.bf[l][k]});
        for (int l = 0; l < 8; l++) fh.push_back({zb((7 - l) << SB), C.bf[16 * l][k]});
        Om.m(fv(p.mu(p.mu(p.def(ak), sg[k]), fl)), fh);
      }
    }
    Qf tj;
    for (int j = 0; j < 10; j++) tj.m(zj.co(j), th[j]);
    u32 *T = p.T[2 * c + 1];
    *T++ = mu[1];
    for (int i = 0; i < P.NR; i++) *T++ = nu[i];
    for (int i = 0; i < P.S1; i++) *T++ = s1[i];
    for (int i = 0; i < P.S2; i++) *T++ = s2[i];
    for (int i = 0; i < 7; i++) *T++ = th[1 << i];
    for (int i = 0; i < P.lw; i++) *T++ = zr[i];
    for (int i = 0; i < cb; i++) *T++ = zc[i];
    for (int i = 0; i < P.NT; i++) p.T[2 * c + 1][i] = keep(p.T[2 * c + 1][i]);
    Qf qf;
    Mono nc(p, nu + 15, SB);
    for (int e = 0; e < NS; e++) {
      Qf q;
      for (int k = 0; k < 4; k++) q.m(al[4 * e + k], zw.co(k));
      qf.m2({p.mu2({p.def(q), nc(e)}), sel(P.flagp(e, 0) >> P.lw, 0)});
    }
    u32 psi = p.val[2 * c + 1] = p.cvar();
    p.op({ASKP, 0, psi, 0, 0, (u32)(2 * c + 1)});
    A.m(f0, p.def(qf.l(psi).m2({p.mu(mu[4], p.def(tj)), p.def(Om)})));
    XV.tp[0] = tp0;
    XV.tp[1] = tp1;
    XV.tp[2] = tp2;
    XV.tp[3] = tp3;
    XV.D2 = D2;
    memcpy(XV.zr, zr, 24);
    memcpy(XV.zc, zc, 64);
    XV.last = st[0];
    p.chk(Qf().l(v).m(p.def(A), Df), F_FIN);
  }
};
static u32 TOPX[8];
static void mktop(Prog &p, int term) {
  EV a(p, 0, term);
  p.sec = 2;
  a.emit();
  memcpy(TOPX, a.x, 32);
}
