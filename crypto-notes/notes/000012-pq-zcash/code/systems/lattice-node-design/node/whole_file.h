// whole-file mode: whole-file acceptance test and local sync. Include after driver.h; mock and -DREAL.
#pragma once
static int WPD = std::min(PD1, PD2);
static i64 WCAP = 6000;
const int HOLE = INT32_MIN;
struct WFile {
  F hdr[16], seed;
  int seeded = 0;
  By tree;
  std::vector<std::array<int, 4>> nd;
  std::vector<VF> q, U;  // sent: nodes in post-order, root last (k>=0 node, ~k bucket); coefficients (<=4,096); handles
                         // (256 words each, or none)
  bool ok = 0;
  VF bn;
  std::vector<std::array<F, 4>> c;
  SPx top, pr;  // filled by waccept (cache named by T_j and vk); pr = Pair with the previous index
  size_t bytes() const {
    size_t n = 545 + tree.size() + 16 * nd.size();
    for (auto& x : q) n += 2 + 32 * x.size();
    return n + 8192 * U.size();
  }
};
static F wR0(const F& T, int sd, const F& s) { return sd ? Hn(G_X2, {s, F1}) : Hn(G_X2, {T, F0}); }
static F nmU(const F* U) {
  F u[512], t[128];
  memcpy(u, U, 8192);
  NMFIX(u, 256);
  prehash(u, 256, 0, t);
  Sp<F> h(F0, tagF(TAGS[G_NAME]));
  h.abT(t);
  return h.sq();
}
static void whand(const VF& q, F* U) {
  static F s[4096];
  static int8_t* c = al<int8_t>(NC);
  memset(s, 0, sizeof s);
  memcpy(s, q.data(), 32 * q.size());
  cells(c, s, 4096);
  Col k = c;
  commit(&k, 1, U);
}
static WFile wfile(SNet& n, bool ship = 1, int sd = 0, F seed = F0) {
  WFile f;
  Sw d = bindw();
  d.id = S_DROP;
  SPx t = spv(0, d, n.top.o, SPx());
  memcpy(f.hdr, HD(*t), 512);
  f.tree = wire(*t);
  f.seed = seed;
  f.seeded = sd;
  for (auto& x : n.nq) {
    std::array<int, 4> k;
    for (int i = 0; i < 4; i++) k[i] = x.c[i] == zemp(0) ? HOLE : x.k[i];
    f.nd.push_back(k);
  }
  for (auto& x : n.bq) {
    f.q.emplace_back(x.begin(), x.begin() + pdeg(x.data(), 4096) + 1);
#ifndef MOCKNAME
    if (ship) {
      f.U.emplace_back(256);
      whand(f.q.back(), f.U.back().data());
    }
#endif
  }
  return f;
}
static WFile wfile(const Led& L, u64 j, bool ship = 1) { return wfile(*snet(L, j), ship); }
// hidden point of index j and the product a scan keeps over the values it files
static F wpoint(const Id& hk, u64 j) {
  By b;
  pb(b, &hk, 32);
  pb(b, &BRANCH, 8);
  pb(b, &j, 8);
  return id2f(b2("PQnode-WPoint", b.data(), b.size()));
}
static F wprod(const Led& L, u64 j, const F& z) {
  F a[4] = {F1, F1, F1, F1};
  int i = 0;
  for (auto& t : L.tk)
    if (!t.k && t.e == j)
      for (auto& x : t.tg) a[i++ & 3] *= z - x;
  return a[0] * a[1] * a[2] * a[3];
}
static const char* waccept(const Led& L, u64 j, WFile& f, const Id& hk) {
  f.ok = 0;
  f.pr = 0;
  if (j >= L.Tj.size()) return "open index";
  int nb = f.q.size(), nn = f.nd.size();
  bool ship = f.U.size();
  if (!nn || !nb || nb > 4 * nn || (ship && (int)f.U.size() != nb) || !canon(f.hdr, 16) || !canon(&f.seed, 1))
    return "format";
  for (int i = 0; i < nb; i++)
    if (f.q[i].empty() || f.q[i].size() > 4096 || (ship && f.U[i].size() != 256)) return "format";
  F h[16] = {fu(T_TREE), fu(j), L.T((i64)j - 1), L.T(j)};
  for (int i = 0; i < 16; i++)
    if (i != TR_R0 && i != TR_X && i != TR_FULL && f.hdr[i] != h[i]) return "header";
  if (f.hdr[TR_R0] != wR0(h[3], f.seeded, f.seed)) return "R0";
  if (f.hdr[TR_FULL] != F1) return "not full";
  std::vector<int> dep(nn, 0), un(nn, 0), ub(nb, 0);
  dep[nn - 1] = un[nn - 1] = 1;
  for (int i = nn - 1; i >= 0; i--) {
    if (dep[i] > WPD) return "too deep";
    auto& k = f.nd[i];
    for (int s = 0; s < 4; s++) {
      int x = k[s];
      if (x == HOLE) return "prefix without a bucket";
      else if (x >= 0) {
        if (x >= i) return "format";
        un[x]++;
        dep[x] = std::max(dep[x], dep[i] + 1);
      } else {
        if (~x >= nb) return "format";
        bool all = k[0] == x && k[1] == x && k[2] == x && k[3] == x;
        ub[~x] += all ? !s : !(s & 1 && k[s - 1] == x);
      }
    }
  }  // a bucket fills one aligned block
  for (int x : un)
    if (x != 1) return "shape";
  for (int x : ub)
    if (x != 1) return "shape";
  static F one_[8192] = {F1};
  const char* e = 0;
  ADM = 1;
  e = chk_(f.tree, f.hdr, one_);
  ADM = 0;
  if (e) return "tree object";
  {
    static auto& fr = *new std::vector<O*>;
    O* o;
    if (fr.size()) o = fr.back(), fr.pop_back();
    else o = al<O>(1);
    memcpy(o, LAST, sizeof(O));
#ifndef REAL
    memcpy(o->h, f.hdr, 512);
    memcpy(o->s, one_, sizeof one_);
#endif
    f.top = SPx(o, [](O* x) { fr.push_back(x); });
  }
  F z = wpoint(hk, j), pr = F1;
  static F zp[4096], s[4096], u[16 * 256];
  static int8_t* cl = al<int8_t>(16 * NC);
  vpow(zp, z, 4096);
  f.bn.assign(nb, F0);
  for (int o = 0; o < nb; o += 16) {
    int m = std::min(16, nb - o);
    Col k[16];
    F y[16];
    for (int i = 0; i < m; i++) {
      auto& q = f.q[o + i];
      if (!canon(q.data(), q.size())) return "word";
      if (q.back() != F1) return "monic";
      memset(s, 0, sizeof s);
      memcpy(s, q.data(), 32 * q.size());
      cells(cl + i * NC, s, 4096);
      k[i] = cl + i * NC;
      if (sq8(k[i], NC) > WCAP * NC || !admc(s)) return "cap";
#ifdef MOCKNAME
      f.bn[o + i] = nameof(s, 0);
#endif
      pr *= vdot(s, zp, (q.size() + 7) & ~7);
    }
#ifndef MOCKNAME
    if (ship) {
      chkcols(k, m, y);
      for (int i = 0; i < m; i++) {
        memcpy(u + 256 * i, f.U[o + i].data(), 8192);
        if (!canon(u + 256 * i, 256) || y[i] != chkU(u + 256 * i)) return "handle";
      }
    } else commit(k, m, u);
    for (int i = 0; i < m; i++) f.bn[o + i] = nmU(u + 256 * i);
#endif
  }
  f.c.resize(nn);
  VF hv(nn);
  for (int i = 0; i < nn; i++) {
    for (int s = 0; s < 4; s++) {
      int x = f.nd[i][s];
      f.c[i][s] = x == HOLE ? zemp(0) : x < 0 ? f.bn[~x] : hv[x];
    }
    hv[i] = Hn(G_NODE, f.c[i].data(), 4);
  }
  if (hv[nn - 1] != f.hdr[TR_X]) return "root";
  if (pr != wprod(L, j, z)) return "partition";
  f.ok = 1;
  return 0;
}
// the row a wallet keeps for value x: path, bucket, name
static void wrow(const WFile& f, const F& x, Sw& p, int h, F* s3) {
  if (!f.ok) throw Err{"sync: file not accepted"};
  auto& w = wv<WSeg>(p).p[h];
  wv<WSeg>(p).x[h] = x;
  F y[32], t = F1, u[32];
  char b[32];
  memset(&w, 0, sizeof w);
  for (int i = 0; i < 32; i++) y[i] = x + f.hdr[TR_R0] + fu(i);
  vsqrt(y, 32, w.s, b);
  for (int i = 0; i < 32; i++) u[i] = t, t *= y[i];
  t = inv(t);
  for (int i = 31; i >= 0; i--) w.s[i] *= u[i] * t, t *= y[i], w.b[i] = fu(b[i]);
  int k = f.nd.size() - 1;
  for (int l = 0; k >= 0; l++) {
    if (l >= WPD) throw Err{"sync: no path"};
    w.a[l] = F1;
    memcpy(w.c[l], &f.c[k], 128);
    k = f.nd[k][2 * b[2 * l] + b[2 * l + 1]];
    if (k == HOLE) throw Err{"sync: no path"};
  }
  memcpy(s3 + 4096 * h, f.q[~k].data(), 32 * f.q[~k].size());
  (h ? p.nm2 : p.nm) = f.bn[~k];
  p.hn = 1;
  p.s3 = s3;
}
typedef std::map<u64, WFile> WFs;
static SPx segW(const char* l, F mk, u64 a, u64 b, WFs& fs) {
  static F s3[8192];
  SPx s;
  for (u64 e = a; e < b; e++) {
    if (!fs.count(e)) throw Err{"sync: no file"};
    auto& f = fs[e];
    Sw p = bindw();
    memset(s3, 0, sizeof s3);
    wrow(f, nfat(mk, e), p, 0, s3);
    if (e % 2 == 0 && e + 1 < b && fs.count(e + 1)) {
      auto& g = fs[e + 1];
      wrow(g, nfat(mk, e + 1), p, 1, s3);
      if (!g.pr) {
        Sw d = bindw();
        d.id = S_PAIR;
        g.pr = spv(l ? "W: pair (once, all notes)" : 0, d, f.top, g.top);
      }
      p.id = S_SEG2;
      s = spv(l ? "W: local Seg, 2 indices" : 0, p, s, g.pr);
      e++;
    } else p.id = S_SEG1, s = spv(l ? "W: local Seg, 1 index" : 0, p, s, f.top);
  }
  return s;
}
static O* wfin(const char* l, O* o) {
  while (HD(*o)[NO_OK] != F1) {
    Sw q = bindw();
    o = go(l ? "W: Bind" : 0, q, o, 0);
  }
  return o;
}
// NOTE excluded for e0<=j<e; every node is private mode P, nothing is sent or released
static O* syncW(const Led& L, F cm, F mk, u64 e0, u64 e, WFs& fs, const char* l = 0) {
  if (e <= e0 || e > L.Tj.size()) throw Err{"sync: range"};
  SPx s = segW(l, mk, e0, e, fs);
  static F s3[8192];
  size_t i = 0;
  const Tick* c = 0;
  for (auto& t : L.tk)
    if (!c && !t.k && t.e == e0) {
      if (std::find(t.tg.begin(), t.tg.end(), cm) != t.tg.end()) c = &t;
      else i++;
    }
  if (!c) throw Err{"sync: absent"};
  Sw p = ninit(cm, mk, L.nm.at(e0), i, c->tg, L.sc[e0], L.bk(e0), s3);
  return wfin(l, go(l ? "W: NoteInit" : 0, p, s.get(), 0));
}
