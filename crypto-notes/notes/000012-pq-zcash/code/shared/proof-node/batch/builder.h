// builder of slot-form programs
#include <immintrin.h>
#include <pthread.h>
#include <vector>
#include <map>
#include <array>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <functional>
extern "C" {
#include "interface.h"
#include "programs.h"
#include "formats.h"
}
using namespace std;
#define R(i, n) for (long i = 0; i < (long)(n); i++)
static u128 mu(u128 a, u128 b) { return a == 1 ? b : b == 1 ? a : fu(fm(uf(a), uf(b))); }
static u128 fr(u128 a, int j) { return fu(fsn(uf(a), j)); }
struct Tm {
  u32 w, v;
  u128 c;
};
typedef array<u128, 128> Im;
struct L : vector<Tm> {
  L() {}
  L(u128 c) {
    if (c) push_back({0, 0, c});
  }
  L(int c) : L((u128)c) {}
  L(F c) : L(fu(c)) {}
  bool k() const { return empty() || size() == 1 && !(*this)[0].w; }
  u128 kv() const { return empty() ? 0 : (*this)[0].c; }
};
typedef vector<L> LV;
typedef vector<pair<L, L>> PV;
static L operator+(const L &a, const L &b) {
  L o;
  o.reserve(a.size() + b.size());
  size_t i = 0, j = 0;
  while (i < a.size() || j < b.size()) {
    u64 x = i < a.size() ? (u64)a[i].w << 32 | a[i].v : -1, y = j < b.size() ? (u64)b[j].w << 32 | b[j].v : -1;
    if (x < y)
      o.push_back(a[i++]);
    else if (y < x)
      o.push_back(b[j++]);
    else {
      Tm t = a[i++];
      t.c ^= b[j++].c;
      if (t.c) o.push_back(t);
    }
  }
  return o;
}
static L &operator+=(L &a, const L &b) { return a = a + b; }
static L sc(L a, u128 c) {
  if (!c) return L();
  for (auto &t : a) t.c = mu(t.c, c);
  return a;
}
static L sum(const L *a, long n) {
  vector<Tm> t;
  R(i, n) t.insert(t.end(), a[i].begin(), a[i].end());
  sort(t.begin(), t.end(), [](auto &x, auto &y) { return tie(x.w, x.v) < tie(y.w, y.v); });
  L o;
  for (auto &x : t)
    if (o.size() && o.back().w == x.w && o.back().v == x.v) {
      if (!(o.back().c ^= x.c)) o.pop_back();
    } else
      o.push_back(x);
  return o;
}
static vector<Im> VW, MP;
static map<Im, u32> VI, MI;
static map<tuple<u32, u32, u128>, pair<u32, u128>> MC;
static u128 apl(const Im &m, u128 x) {
  u128 r = 0;
  R(i, 128)
    if (x >> i & 1) r ^= m[i];
  return r;
}
static pair<u32, u128> vid(Im m) {
  u128 c = 0;
  for (auto x : m)
    if (x) {
      c = x;
      break;
    }
  if (!c) return {0, 0};
  u128 d = fu(finv(uf(c)));
  for (auto &x : m) x = mu(x, d);
  auto r = VI.emplace(m, VW.size());
  if (r.second) VW.push_back(m);
  return {r.first->second, c};
}
template <class T> static u32 mid(T f) {
  Im m;
  R(i, 128) m[i] = f(i);
  auto r = MI.emplace(m, MP.size());
  if (r.second) MP.push_back(m);
  return r.first->second;
}
static L ap(const L &a, u32 m, int j = 0) {
  vector<L> o;
  for (auto &t : a) {
    L x;
    if (!t.w) {
      o.push_back(L(apl(MP[m], t.c)));
      continue;
    }
    u128 c = j ? 1 : t.c;
    auto k = make_tuple(t.v, m, c);
    auto it = MC.find(k);
    if (it == MC.end()) {
      Im n;
      R(i, 128) n[i] = apl(MP[m], mu(c, VW[t.v][i]));
      it = MC.emplace(k, vid(n)).first;
    }
    if (it->second.second)
      x.push_back({t.w, it->second.first, j ? mu(it->second.second, fr(t.c, j)) : it->second.second});
    o.push_back(x);
  }
  return sum(o.data(), o.size());
}
static u32 FM_[128], BM_[128];
// masks: a value is public part + dual part (terms on nodes DU+i); true value = public + dual(pads)
enum { DU = 0xf0000000u };
struct DN {
  u32 ty, i, j, x;
  PV t;
  L ev[3];
  int dn[3];
};
static vector<DN> DG;
static u32 NP_[3], NLF;
static vector<u32> RPD;
static LV RES;
static L RT_[3]; // DN.ty of the DG nodes: 0 pad, 1 its power 2^j, 2 product of pads i, j (all x-slot x), 3 pad of the row P, 4 sum, 5 table
static int hd(const L &a) { return a.size() && a.back().w >= DU; }
static L cutd(L &a) {
  L d;
  while (hd(a)) d.insert(d.begin(), a.back()), a.pop_back();
  return d;
}
static L nd(DN n) {
  if (n.ty < 3) n.x = NLF++;
  DG.push_back(n);
  L x;
  x.push_back({DU + (u32)DG.size() - 1, 0, 1});
  return x;
}
static u32 lf(const L &d) {
  if (d.size() != 1 || d[0].c != 1 || DG[d[0].w - DU].ty) abort();
  return DG[d[0].w - DU].i;
}
static L frob(L a, int j) {
  if (!(j &= 127)) return a;
  L d = cutd(a);
  a = ap(a, FM_[j], j);
  return d.size() ? a + nd({1, lf(d), (u32)j}) : a;
}
static L bit(const L &a, int i) { return ap(a, BM_[i]); }
struct Row {
  vector<u32> a, b;
  u32 c;
};
struct Call {
  array<u32, 4> ct;
  u32 w[6], s;
};
static vector<u32> LOC, OPS, XF, RP;
static vector<L> FO;
static unordered_map<string, u32> FI;
static vector<Row> RW;
static vector<Call> CA;
static vector<Fac> FA;
static vector<vector<u32>> FF;
static map<pair<u32, vector<u32>>, u32> FX;
static vector<Clm> CL_;
static vector<u32> CV;
static u32 NPUB = 1, NCOM, NIN;
static map<string, array<long, 3>> ST;
static string sec = "-";
static vector<u128> CO;
static map<u128, u32> CI;
enum { FREE = 0xffffffffu, PUB = 0x40000000u, CAL = 0x80000000u };
static u32 cid(u128 c) {
  auto r = CI.emplace(c, CO.size());
  if (r.second) CO.push_back(c);
  return r.first->second;
}
static vector<string> WS_;
static u32 nw(u32 l = FREE) {
  WS_.push_back(sec);
  LOC.push_back(l);
  return LOC.size() - 1;
}
static L Wd(u32 w) {
  L x;
  x.push_back({w, 0, 1});
  return x;
}
static void dsl_init() {
  f_init();
  Im m;
  R(i, 128) m[i] = (u128)1 << i;
  vid(m);
  R(j, 128)
    FM_[j] = mid([&](int i) { return fr((u128)1 << i, j); }), BM_[j] = mid([&](int i) { return (u128)(i == j); });
  nw(PUB);
  FO.push_back(L());
  FI[""] = 0;
  cid(1);
}
static u32 fid(const L &a) {
  string s;
  for (auto &t : a) s.append((char *)&t, 8), s.append((char *)&t.c, 16);
  auto r = FI.emplace(s, FO.size());
  if (r.second) FO.push_back(a);
  return r.first->second;
}
static int nosplit, SPL = 8;
static L dot(PV p, L c = L());
static int lg(long n) {
  int k = 0;
  while (1L << k < n) k++;
  return k;
}
static void strip(PV &p, L &c) {
  PV q;
  LV s{c};
  for (auto &x : p)
    if (x.first.k())
      s.push_back(sc(x.second, x.first.kv()));
    else if (x.second.k())
      s.push_back(sc(x.first, x.second.kv()));
    else
      q.push_back(x);
  p.swap(q);
  if (s.size() > 1) c = sum(s.data(), s.size());
}
static u32 row(PV p, L c, u32 out) {
  strip(p, c);
  for (long n; !nosplit && (n = p.size()) > 3 && ((1L << lg(n)) - n > max(1L, n / SPL) || n > 1024);) {
    long h = min(1024L, 1L << lg(n) - 1);
    c += dot(PV(p.end() - h, p.end()));
    p.resize(n - h);
  }
  if (out != FREE)
    c += Wd(out);
  else if (p.empty() && c.empty())
    return -1;
  Row r;
  for (auto &x : p) r.a.push_back(fid(x.first)), r.b.push_back(fid(x.second));
  r.c = fid(c);
  OPS.insert(OPS.end(), {2, (u32)RW.size(), (u32)p.size(), out, (u32)FO.size()});
  RW.push_back(r);
  ST[sec][1] += 1 << lg(p.size());
  return RW.size() - 1;
}
static L dot(PV p, L c) {
  strip(p, c);
  if (p.empty()) return c;
  L d = cutd(c);
  PV t;
  for (auto &x : p) {
    L a = cutd(x.first), b = cutd(x.second);
    if (a.size()) t.push_back({x.second, a});
    if (b.size()) t.push_back({x.first, b});
    if (a.size() && b.size()) d += nd({2, lf(a), lf(b)});
  }
  if (t.size()) {
    if (d.size()) t.push_back({1, d});
    for (auto &x : t) fid(x.first);
    d = nd({4, 0, 0, 0, t});
  }
  u32 w = nw();
  row(p, c, w);
  return Wd(w) + d;
}
static L operator*(const L &a, const L &b) { return dot({{a, b}}); }
static void az(PV p, L c) {
  int d = hd(c);
  for (auto &x : p) d |= hd(x.first) | hd(x.second);
  if (d)
    RES.push_back(dot(p, c));
  else
    row(p, c, FREE);
}
static void az(L c) { az({}, c); }
static L cm(const L &a, size_t m = 1) {
  if (a.k() || a.size() <= m) return a;
  u32 w = nw();
  row({}, a, w);
  return Wd(w);
}
static L dot(const L *a, const L *b, long n, L c = L(), int j = 0) {
  PV p;
  R(i, n) p.push_back({frob(a[i], j), b[i]});
  return dot(p, c);
}
static L in(int nb = 16, u128 x = 0, u32 w = FREE) {
  if (w == FREE) w = nw();
  OPS.insert(OPS.end(), {1, w, (u32)nb, x ? cid(x) : FREE});
  NIN += nb;
  return Wd(w);
}
static L dv(const L &n, const L &d) {
  u32 w = nw();
  OPS.insert(OPS.end(), {4, w, fid(n), fid(d), (u32)FO.size()});
  az({{Wd(w), d}}, n);
  return Wd(w);
}
static L inv(const L &d) { return dv(1, d); }
static void out(const L &a) { row({}, a, nw(PUB | NPUB++)); }
static array<L, 4> call(u32 ctr, const L *i, u32 hi = GHI, u32 len = 64, u32 fl = GFL) {
  Call c{{ctr, hi, len, fl}};
  u32 n = CA.size();
  R(g, 6) {
    const L &a = i[g];
    if (a.size() == 1 && a[0].w && !a[0].v && a[0].c == 1 && LOC[a[0].w] == FREE)
      LOC[c.w[g] = a[0].w] = CAL | n << 4 | g;
    else
      row({}, a, c.w[g] = nw(CAL | n << 4 | g));
  }
  R(g, 4) c.s = nw(CAL | n << 4 | 6 + g) - 3;
  CA.push_back(c);
  OPS.insert(OPS.end(), {6, n, c.w[0], c.w[1], c.w[2], c.w[3], c.w[4], c.w[5], c.s});
  ST[sec][0]++;
  return {Wd(c.s) + Wd(c.s + 2), Wd(c.s + 1) + Wd(c.s + 3), Wd(c.s + 2) + Wd(c.w[0]), Wd(c.s + 3) + Wd(c.w[1])};
}
static void mux(const L &b, const L *c, L *o) {
  u32 w;
  R(i, 4) o[i] = Wd(w = nw());
  OPS.insert(OPS.end(), {5, w - 3, fid(b), fid(c[0]), fid(c[1]), (u32)FO.size()});
  NIN += 32;
  R(j, 2) az({{b, o[j] + o[2 + j]}}, c[j] + o[j]);
}
static u32 fac(int g, const LV &x) {
  if (x.size() == 1 && x[0].k() && x[0].kv() == 1) return FREE;
  vector<u32> f;
  for (auto &a : x) f.push_back(fid(a));
  auto r = FX.emplace(make_pair(g, f), FA.size());
  if (r.second) FA.push_back({(u32)g, 0, (u32)f.size()}), FF.push_back(f);
  return r.first->second;
}
static L defer(int tab, array<u32, 8> f) {
  Clm c{(u32)tab, (u32)CL_.size()};
  memcpy(c.fac, f.data(), 32);
  u32 w = nw();
  OPS.insert(OPS.end(), {7, c.val, w, (u32)FO.size()});
  CL_.push_back(c);
  CV.push_back(fid(Wd(w)));
  return Wd(w);
}
static array<u32, 8> DF_[4];
static L ev(const L &d, int pl, const LV &u) {
  LV s;
  for (auto &t : d) {
    u32 k = t.w - DU;
    if (!DG[k].dn[pl]++) {
      DN n = DG[k];
      L x;
      PV p;
      LV y;
      if (n.ty < 3 && pl == 1) x = u[n.x];
      if (n.ty == 3 && pl == 2) x = u[n.i];
      for (auto &q : n.t) y.push_back(ev(q.second, pl, u)), p.push_back({q.first, y.back()});
      if (n.ty == 4) x = dot(p);
      if (n.ty == 5 && pl == 1) DF_[n.i][3] = fac(3, y), x = defer(TNW + n.i, DF_[n.i]);
      DG[k].ev[pl] = x;
    }
    s.push_back(sc(DG[k].ev[pl], t.c));
  }
  return sum(s.data(), s.size());
}
static void dump(const char *fn) {
  vector<u32> o{NP_[1], NP_[2], NLF, (u32)RPD.size() / 2, (u32)DG.size()};
  o.insert(o.end(), RPD.begin(), RPD.end());
  auto w = [&](const L &d) {
    o.push_back(d.size());
    for (auto &t : d) o.push_back(t.w - DU), o.insert(o.end(), (u32 *)&t.c, (u32 *)&t.c + 4);
  };
  w(RT_[1]);
  w(RT_[2]);
  for (long k = DG.size(); k--;) {
    auto &n = DG[k];
    o.insert(o.end(), {n.ty, n.i, n.j, n.x, (u32)n.t.size()});
    for (auto &q : n.t) o.push_back(fid(q.first)), w(q.second);
  }
  FILE *f = fopen(fn, "wb");
  fwrite(&o[0], 4, o.size(), f);
  fclose(f);
}
static Ty TY;
static Pg *LOW[TMAX];
static u32 CFD[8];
static vector<u32> XP_;
static vector<pair<u32, u32>> SP_;
static u32 RR_, HMIN; // HMIN: least number of hint units
static int SPMIN = 13; // least number of slot bits
static LV eqt(const L *r, int n, long c = -1) {
  if (c < 0 || c > 1L << n) c = 1L << n;
  if (n < 2) {
    LV o{n ? r[0] + 1 : L(1)};
    if (n && c > 1) o.push_back(r[0]);
    return o;
  }
  int lo = n / 2;
  LV a = eqt(r, n - lo, c + (1 << lo) - 1 >> lo), b = eqt(r + n - lo, lo, c), o;
  R(i, c) o.push_back(a[i >> lo] * b[i & (1 << lo) - 1]);
  return o;
} // first coin = top bit
static LV eql(const L *r, int n, long c = -1) {
  LV q(r, r + n);
  reverse(q.begin(), q.end());
  return eqt(q.data(), n, c);
}
static LV pw(const L &x, long n) {
  LV o{1};
  for (int k = 0; o.size() < n; k++) {
    L y = frob(x, k);
    for (long i = 0; i < 1 << k && o.size() < n; i++) o.push_back(o[i] * y);
  }
  return o;
}
static u32 PADC, PADH, PADS[14]; // least numbers of call units, hint units and slots of each row size
static void finish(const char *fn, int inb, int rank) {
  Pg P_ = {}, *P = &P_;
  u32 C, H;
  vector<u32> ct, cp(CA.size()), loc(LOC.size());
  P->inb = inb;
  P->rank = rank;
  {
    map<array<u32, 4>, vector<u32>> cl;
    R(i, CA.size()) cl[CA[i].ct].push_back(i);
    u32 q = 0;
    for (auto &k : cl) {
      R(i, k.second.size()) cp[k.second[i]] = 8 * q + i;
      R(i, (k.second.size() + 7) / 8) {
        ct.insert(ct.end(), {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A});
        ct.insert(ct.end(), k.first.begin(), k.first.end());
        q++;
      }
    }
    C = max(PADC, (q + 127) / 128);
  }
  ct.resize(1024 * C);
  vector<vector<u32>> vs(LOC.size());
  for (auto &f : FO)
    for (auto &t : f)
      if (t.v) vs[t.w].push_back(t.v);
  vector<u32> hw;
  R(w, LOC.size())
    if (LOC[w] == FREE) {
      auto &v = vs[w];
      sort(v.begin(), v.end());
      v.erase(unique(v.begin(), v.end()), v.end());
      hw.push_back(w);
    }
  stable_sort(hw.begin(), hw.end(),
              [&](u32 a, u32 b) { return make_pair(vs[a].size(), vs[a]) > make_pair(vs[b].size(), vs[b]); });
  H = max<u32>(max<u32>(PADH, HMIN), (hw.size() + 8191) / 8192);
  P->C = C;
  P->H = H;
  P->nu = C + (H + 1) / 2 + 1;
  R(k, hw.size()) loc[hw[k]] = (((C + k / 16384) << 3 | k & 7) << 6 | k >> 3 & 63) << 12 | 20 + k / 512 % 32;
  R(w, LOC.size()) {
    u32 l = LOC[w];
    if (l == FREE) continue;
    if (l & CAL) {
      u32 p = cp[(l ^ CAL) >> 4], q = p >> 3;
      loc[w] = ((q >> 7 << 3 | p & 7) << 6 | q >> 1 & 63) << 12 | 2 * (l & 15) + (q & 1);
    } else
      loc[w] = P->nu - 1 << inb + 12 | 52 + (l ^ PUB);
  }
  vector<u32> S[4], ro(RW.size());
  RP.resize(RW.size());
  R(i, ro.size()) ro[i] = i;
  stable_sort(ro.begin(), ro.end(), [&](u32 a, u32 b) { return lg(RW[a].a.size()) > lg(RW[b].a.size()); });
  for (auto &x : SP_) S[0].push_back(x.first), S[1].push_back(x.second);
  P->cls[13] = SP_.size();
  R(i, 3) S[i].resize(SP_.size() + 4095 & -4096);
  int s = 13;
  auto fill = [&]() {
    if (s < 13 && S[0].size() < P->cls[s] + PADS[s]) R(i, 3) S[i].resize(P->cls[s] + PADS[s]);
  };
  for (u32 i : ro) {
    auto &r = RW[i];
    int k = lg(r.a.size());
    if (k > 12) abort();
    while (s > k) fill(), P->cls[--s] = S[0].size();
    RP[i] = S[0].size();
    r.a.resize(1 << k);
    r.b.resize(1 << k);
    S[0].insert(S[0].end(), r.a.begin(), r.a.end());
    S[1].insert(S[1].end(), r.b.begin(), r.b.end());
    S[2].push_back(r.c);
    S[2].resize(S[0].size());
  }
  while (s > 0) fill(), P->cls[--s] = S[0].size();
  fill();
  R(i, 3) S[i].push_back(0); // one empty row
  P->ns = S[0].size();
  if (CL_.size()) {
    vector<u32> o(FA.size() + 1);
    R(i, o.size()) o[i] = i;
    FF.push_back(CV);
    stable_sort(o.begin(), o.end(), [&](u32 a, u32 b) { return lg(FF[a].size()) > lg(FF[b].size()); });
    for (u32 i : o) {
      (i < FA.size() ? FA[i].off : P->voff) = XF.size();
      if (i < FA.size()) P->gb[FA[i].grp] = max((int)P->gb[FA[i].grp], lg(FA[i].len));
      FF[i].resize(1 << lg(FF[i].size()));
      XF.insert(XF.end(), FF[i].begin(), FF[i].end());
    }
    for (auto &c : CL_) c.val += P->voff;
  }
  if (XP_.size()) {
    XF.resize(P->pad[1] = XF.size() + 2047 & -2048);
    XF.insert(XF.end(), XP_.begin(), XP_.end());
    P->pad[2] = XP_.size();
    P->pad[3] = RP[RR_];
  }
  S[3] = XF;
  P->nx = XF.size();
  P->sp = max(SPMIN, lg(max(P->ns, P->nx)));
  vector<u32> phi, atom, fo{0}, ent, uv{0};
  map<pair<u32, u32>, u32> pi, ai;
  map<u32, u32> vi{{0, 0}};
  for (auto &f : FO) {
    for (auto &t : f) {
      auto a = ai.emplace(make_pair(t.w, t.v), atom.size() / 3);
      if (a.second) {
        if (t.v && (LOC[t.w] & 0xc0000000) == PUB) abort();
        auto v = vi.emplace(t.v, uv.size());
        if (v.second) uv.push_back(t.v);
        auto p = pi.emplace(make_pair(loc[t.w] & 4095, v.first->second), phi.size() / 2);
        if (p.second) phi.insert(phi.end(), {p.first->first.first, p.first->first.second});
        atom.insert(atom.end(), {loc[t.w] >> 12, p.first->second, t.w});
      }
      ent.insert(ent.end(), {a.first->second, cid(t.c)});
    }
    fo.push_back(ent.size() / 2);
  }
  for (size_t i = 0; i < OPS.size();) {
    u32 *p = &OPS[i];
    if (*p == 2) p[1] = RP[p[1]];
    if (*p == 6) p[1] = cp[p[1]];
    i += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5;
  }
  OPS.push_back(0);
  vector<Im> vw;
  for (u32 v : uv) vw.push_back(VW[v]);
  P->nview = uv.size();
  P->nphi = phi.size() / 2;
  P->natom = atom.size() / 3;
  P->nform = FO.size();
  P->nent = ent.size() / 2;
  P->ncoef = CO.size();
  P->npub = NPUB;
  P->nword = LOC.size();
  P->nop = OPS.size();
  P->nin = NIN;
  P->ncall = CA.size();
  P->nclm = CL_.size();
  P->nfac = FA.size();
  P->pad[0] = NCOM;
  P->view = (F *)vw.data();
  P->coef = (F *)CO.data();
  P->phi = phi.data();
  P->atom = atom.data();
  P->fo = fo.data();
  P->ent = ent.data();
  R(i, 4) P->S[i] = S[i].data();
  P->op = OPS.data();
  P->loc = loc.data();
  P->ct = ct.data();
  P->clm = CL_.data();
  P->fac = FA.data();
  P->ty = &TY;
  if (!TY.k) TY.par = NCOM;
  memcpy(P->pad + 4, CFD, 32);
  tabdg(P, LOW, P->pad + 12);
  FILE *f = fopen(fn, "wb");
  fwrite(P, 1, 256, f);
  char z[64] = {};
#define Y_(m, n) \
  fwrite(P->m, 1, n, f); \
  fwrite(z, 1, -(n) & 63, f);
  PGSEC(Y_) fclose(f);
  printf(
      "%s: calls %d (C %d) hints %ld (H %d) rows %ld slots %d (sp %d) nx %d forms %d ent %d atoms %d phi %d views %d in %d B pub %d claims %d factors %d gb",
      fn, P->ncall, C, hw.size(), H, RW.size(), P->ns, P->sp, P->nx, P->nform, P->nent, P->natom, P->nphi, P->nview,
      NIN, NPUB, P->nclm, P->nfac);
  R(i, 8) printf(" %d", P->gb[i]);
  puts("");
  for (u32 w : hw) ST[WS_[w]][2]++;
  for (auto &x : ST)
    printf("  %s: calls %ld slots %ld hints %ld\n", x.first.c_str(), x.second[0], x.second[1], x.second[2]);
}
