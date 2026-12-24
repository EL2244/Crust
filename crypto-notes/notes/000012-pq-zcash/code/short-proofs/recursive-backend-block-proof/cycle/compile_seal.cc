// Compiles the cycle's seal circuit (constraints over F = K64[y]/(y^3+y+1)) into a program for the program layer,
// followed by a salted suffix that moves the accumulator's claim to a public point.
//
// Usage: compile-seal dumpdir out tag keyhex id rank ib G
//
// With G = 0 the accumulator acc is public.
//
// With ib = 0, three more arguments follow: the number of variables, the number of values, and the group sizes as
// digits. This is for an accumulator that holds a point and several values, which are combined by powers of one
// challenge. The values at the end point are then public words, the calls of the suffix are numbered, and no tables are
// written. For the recursive design (34 variables, one value), master-table writes the tables that follow the program.
// public words: 1 | root (2) | p_1..p_7 | T[id][slot], three embedded parts each. out.map: where the prover finds each
// input word
#include "builder.h"
#include "node_verifier.h"
#include <unistd.h>
#include <set>
extern "C" {
#include "blake3.h"
}
#define abort() (printf("abort %d %d\n", __LINE__, __COUNTER__), exit(7))
static vector<u8> O;
static void vi(u64 x) {
  for (; x > 127; x >>= 7) O.push_back(x | 128);
  O.push_back(x);
}
static void zz(long x) { vi(x < 0 ? -2 * x - 1 : 2 * x); }
static void raw(const void *p, long n) { O.insert(O.end(), (u8 *)p, (u8 *)p + n); }
typedef vector<u64> VU;
static VU rdf(string n) {
  FILE *f = fopen(n.c_str(), "rb");
  if (!f) abort();
  fseek(f, 0, 2);
  VU v(ftell(f) / 8);
  rewind(f);
  fread(&v[0], 8, v.size(), f);
  fclose(f);
  return v;
}
typedef map<u32, u64> Eq;
typedef array<u64, 4> En;
typedef vector<vector<En>>
    Mx; // variable 48 b + (word - 166); 42..45 = output words 8-15; variable 2 (block 0, word 168) is 1
static array<Mx, 32> load(string n) {
  VU c = rdf(n);
  array<Mx, 32> M;
  u64 *p = &c[8];
  u64 kb = c[4], tb = c[5];
  R(q, 64) {
    u64 r = p[0], z = p[1], *t = p + 2, j = 0, K = q < 32 ? 1 << kb : 1, b = M[q % 32].size();
    p = t + r;
    M[q % 32].resize(b + r * K);
    R(y, r)
      for (; j < t[y]; j++, p += 4)
        R(k, K) M[q % 32][b + y * K + k].push_back({p[0] + (p[0] >> 8 >= tb ? 256 * k : 0), p[1], p[2], p[3]});
    if (j != z) abort();
  }
  if (p != &c[0] + c.size()) abort();
  return M;
}
static map<u32, Eq> sub;
static void add(Eq &a, u32 v, u64 c) {
  if (auto i = sub.find(v); i != sub.end()) {
    for (auto &t : i->second) add(a, t.first, km(c, t.second));
  } else if (c && !(a[v] ^= c))
    a.erase(v);
}
static Eq nf(const Eq &a) {
  Eq o;
  for (auto &t : a) add(o, t.first, t.second);
  return o;
}
static u64 ki(u64 a) {
  u64 r = 1;
  R(i, 63) a = km(a, a), r = km(r, a);
  return r;
}
static Eq part(const vector<En> &r, int j) {
  Eq o;
  for (auto &e : r) {
    if ((e[0] & 255) < 166 || (e[0] & 255) > 207) abort();
    add(o, 48 * (e[0] >> 8) + (e[0] & 255) - 166, e[1 + j]);
  }
  return o;
}
static map<u32, L> var;
static L lin(const Eq &a) {
  LV s;
  for (auto &t : nf(a)) s.push_back(sc(var.at(t.first), emb(t.second)));
  return sum(s.data(), s.size());
}
static u32 uL, uH, c0_, c1_;
static pair<u32, u128> vL, vH;
static L rawp(const L &a, const L &b) {
  L s = ap(a, uL) + ap(b, uH), o;
  R(i, s.size())
    if (i + 1 < s.size() && s[i].w && s[i].w == s[i + 1].w &&
        (s[i].v == vL.first && s[i].c == 1 && s[i + 1].v == vH.first && s[i + 1].c == vH.second))
      o.push_back({s[i++].w, 0, 1});
    else
      o.push_back(s[i]);
  return sum(&o, 1);
} // two embedded halves as one raw word
typedef array<L, 3> FE;
typedef vector<pair<FE, FE>> PF;
static void pf(const PF &p, PV &u, PV &v) {
  for (auto &[a, b] : p)
    u.insert(u.end(),
             {{a[0], b[0] + sc(b[1], 2)}, {a[1], b[2] + sc(b[0] + b[2], 2)}, {a[2], b[1] + sc(b[1] + b[2], 2)}}),
        v.insert(v.end(), {{a[0], b[2]}, {a[1], b[1]}, {a[2], b[0] + b[2]}});
} // parts 0 + X part 1 in one row
static void fz_(const PF &p, const FE &c) {
  PV u, v;
  pf(p, u, v);
  az(u, c[0] + sc(c[1], 2));
  az(v, c[2]);
}
static FE fdot_(const PF &p, FE c = {}) {
  PV u, v;
  pf(p, u, v);
  L x = dot(u, c[0] + sc(c[1], 2));
  return {ap(x, c0_), ap(x, c1_), dot(v, c[2])};
}
static vector<FE> mono(const FE *x, int n, int eq = 0) {
  vector<FE> o{{1, 0, 0}};
  R(i, n)
    R(j, 1 << i) {
      o.push_back(fdot_({{o[j], x[i]}}));
      if (eq)
        R(e, 3) o[j][e] += o.back()[e];
    }
  return o;
}
static FE evm(const vector<FE> &t, const FE *x, int k) {
  auto a = mono(x, 3), b = mono(x + 3, k - 3);
  PF s;
  R(h, b.size()) {
    PF q;
    R(j, 8) q.push_back({t[8 * h + j], a[j]});
    s.push_back({fdot_(q), b[h]});
  }
  return fdot_(s);
}
static array<u64, 3> fsq(array<u64, 3> a) {
  u64 c = km(a[2], a[2]);
  return {km(a[0], a[0]), c, km(a[1], a[1]) ^ c};
}
int main(int c, char **v) {
  dsl_init();
  vf_init();
  nosplit = 1;
#ifndef HOOKS
  DEL = -1;
#endif
  string d = v[1], out = v[2];
  int G = atoi(v[8]);
  u32 ID = atoi(v[5]), RK = atoi(v[6]), ib = atoi(v[7]), PT = ib ? 34 : atoi(v[9]), NV = ib ? 1 : atoi(v[10]),
      NG = ib ? 7 : strlen(v[11]), NA = ib ? 120 + 3 * ib : 3 * (PT + NV), NW_ = (NA + 1) / 2,
      p0 = G ? 3 + NG : 3 + NW_;
  if (ib && ib - 3 > 2 || NA > 246 || ID >> ib == 0) abort();
  auto M = load(d + "/c." + to_string(ID));
  {
    LS s;
    R(i, 64) s.add(XE[i], (u128)1 << i), s.add(mu(XE[i], 2), (u128)1 << 64 + i);
    auto r = [&](int i) { return s.root((u128)1 << i); };
    uL = mid([&](int i) { return (u128)(u64)r(i); });
    uH = mid([&](int i) { return r(i) << 64; });
    c0_ = mid([&](int i) { return emb(r(i)); });
    c1_ = mid([&](int i) { return emb(r(i) >> 64); });
    Im a, b;
    R(i, 128) a[i] = (u128)(i < 64) << i, b[i] = (u128)(i > 63) << i;
    vL = vid(a);
    vH = vid(b);
  }
  // tables of the accumulator: rows of ids 1..2^ib - 1, equal rows once (kind 0-2 unit y^k, 3 the triple 1 y y^2, 4 a
  // coefficient)
  map<pair<u32, u32>, vector<pair<u32, const vector<En> *>>> gr;
  map<tuple<u32, u32, vector<En>>, u32> un;
  map<array<u64, 3>, u32> cf;
  u32 um[32] = {63}, nt = 0;
  for (int id = 1; id < 1 << ib; id++)
    if (!access((d + "/c." + to_string(id)).c_str(), 0)) {
      auto A = load(d + "/c." + to_string(id));
      R(q, 32)
        R(y, A[q].size())
          if (A[q][y].size()) un[{q, y, A[q][y]}] |= 1u << id, um[id] |= 1u << q;
    }
  for (auto &x : un) gr[{get<0>(x.first), x.second}].push_back({get<1>(x.first), &get<2>(x.first)});
  R(i, 32) nt += __builtin_popcount(um[i]);
  if (!ib) nt = NV;
  R(i, p0 - 1 + 3 * nt * !!G) nw(PUB | NPUB++);
  // booleans, constants, aliases
  set<u32> bo, us;
  R(q, 32)
    for (auto &r : M[q])
      for (auto &e : r) us.insert(48 * (e[0] >> 8) + (e[0] & 255) - 166);
  u32 nb = 1, na = *us.rbegin() / 48 + 1;
  for (u32 x : us)
    if (x % 48 < 22) nb = x / 48 + 1;
  for (u32 x : us)
    if (x % 48 == 24 || x % 48 == 26) abort();
  sub[7] = {{2, ID}};
  sub[8] = {{2, RK}};
  sub[9] = {};
  if (*us.begin() < 2 || *us.lower_bound(10) < 22 || us.count(24) || us.count(26)) abort();
  vector<char> dn(M[0].size());
  R(y, M[0].size()) {
    auto &a = M[0][y];
    if (a.size() == 1 && a == M[1][y] && a == M[2][y] && a[0][1] == 1 && !a[0][2] && !a[0][3] &&
        ((a[0][0] & 255) > 192 || (a[0][0] & 252) == 180))
      bo.insert(part(a, 0).begin()->first), dn[y] = 1;
  }
  // a dot row may hold three products over K64, one in each part: part j of the row says x x = x for a boolean
  vector<char> dd(M[8].size());
  R(y, M[8].size()) {
    int n[3] = {}, w[3] = {}, plain = 1, left = 0;
    R(i, 8) {
      auto &a = M[16 + i][y], &b = M[24 + i][y];
      if (a.empty() || b.empty()) continue;
      int m = 0;
      for (auto &e : a) m |= !!e[1] | !!e[2] << 1 | !!e[3] << 2;
      for (auto &e : b) plain &= !e[2] && !e[3];
      plain &= !(m & m - 1);
      n[m / 2 % 3]++, w[m / 2 % 3] = i;
    }
    R(j, 3 * plain) {
      Eq c = part(M[8][y], j);
      u32 x = c.size() ? c.begin()->first : 0, k = x % 48;
      if (n[j] == 1 && c.size() == 1 && c[x] == 1 && (k > 26 || k > 13 && k < 18) && c == part(M[16 + w[j]][y], j) &&
          c == part(M[24 + w[j]][y], 0))
        bo.insert(x);
      else
        left += n[j] || c.size();
    }
    dd[y] = plain && !left;
  }
  vector<Eq> E;
  for (auto &r : M[3])
    R(j, 3) E.push_back(part(r, j));
  auto fre = [&](u32 x) {
    u32 k = x % 48;
    return bo.count(x) ? 0 : x < 48 ? x > 2 && x < 10 || x > 26 : k < 2 ? 3 : k > 13 && k < 18 ? 2 : k > 26 && k < 42;
  };
  auto elim = [&](int lv, size_t mx) {
    for (auto &e : E) {
      e = nf(e);
      u32 b = 0;
      for (auto &t : e)
        if (fre(t.first) >= lv && (!b || fre(t.first) >= fre(b))) b = t.first;
      if (b && e.size() <= mx) {
        u64 k = ki(e[b]);
        e.erase(b);
        for (auto &t : e) t.second = km(t.second, k);
        sub[b] = e;
        e.clear();
      }
    }
  };
  elim(3, 9);
  vector<u64> lf(nb), vm_(nb);
  for (u32 b = 1; b < nb; b++) {
    Eq t = nf({{48 * b, 1}}), l = nf({{48 * b + 1, 1}});
    if (t.size() > t.count(2)) abort();
    lf[b] = l[2];
    l.erase(2);
    for (auto &x : l) {
      if (!bo.count(x.first)) abort();
      vm_[b] |= x.second;
    }
    if (vm_[b] << 7 || ~lf[b] >> 56 & 1 || us.count(48 * b + 24) || us.count(48 * b + 26)) abort();
    R(i, 7)
      if ((lf[b] & ~vm_[b]) >> 57 + i & 1)
        R(j, i < 6 ? 2 : 4)
          E.push_back({{48 * b + 14 + i % 2 * 2 + j, 1},
                       {48 * b +
                            (i > 5   ? 42
                             : i < 2 ? 10 + 2 * i
                                     : 2 * i - 2) +
                            j,
                        1}});
  }
  elim(2, 2);
  elim(1, 2);
  elim(1, 4);
  // words
  vector<u32> mp;
  VU ce;
  auto two = [&](u32 x, u32 y) {
    mp.insert(mp.end(), {0, x, y});
    L w = in();
    ce.insert(ce.end(), {x, w[0].w, 0, y, w[0].w, 1});
    var[x] = ap(w, mLO);
    var[y] = ap(w, mHI);
    return w;
  };
  var[2] = 1;
  vector<array<L, 10>> cw(nb);
  for (u32 b = 1; b < nb; b++) {
    R(i, 6) cw[b][i] = two(48 * b + (i < 2 ? 10 + 2 * i : 2 * i - 2), 48 * b + (i < 2 ? 11 + 2 * i : 2 * i - 1));
    u64 t = nf({{48 * b, 1}})[2];
    auto o = call(t, &cw[b][0], t >> 32, lf[b] & 255, lf[b] >> 32 & 255);
    R(i, 8) cw[b][6 + i / 2] = o[i / 2], var[48 * b + (i < 4 ? 18 : 38) + i] = ap(o[i / 2], i & 1 ? mHI : mLO);
  }
  vector<u32> fv, ad;
  vm_.resize(na);
  for (u32 b = 0; b < na; b++) {
    if (us.count(48 * b + 22) + us.count(48 * b + 23) + us.count(48 * b + 25)) {
      ad.push_back(b);
      R(i, 4) us.insert(48 * b + 22 + i);
    }
    if (vm_[b])
      R(i, 4) us.insert(48 * b + 14 + i);
  }
  for (u32 x : us)
    if (!var.count(x) && !sub.count(x) && !bo.count(x)) fv.push_back(x);
  long nfv = fv.size();
  if (nfv & 1) fv.push_back(47);
  for (size_t i = 0; i < fv.size(); i += 2) two(fv[i], fv[i + 1]);
  {
    L w;
    int n = 0;
    for (u32 x : bo) {
      if (n % 128 == 0) w = in(), mp.push_back(1);
      mp.push_back(x);
      ce.insert(ce.end(), {x, w[0].w, 2u + n % 128});
      var[x] = bit(w, n++ % 128);
    }
    for (; n % 128; n++) mp.push_back(47);
  }
  // rows
  sec = "lin";
  map<vector<u32>, array<vector<Eq *>, 2>> pr;
  LV re;
  for (auto &e : E)
    if ((e = nf(e)).size()) {
      vector<u32> k;
      int h = 0, n = 0;
      for (auto &t : e)
        if (t.first != 2) {
          auto &x = var.at(t.first);
          n += t.second != 1 || bo.count(t.first);
          h |= 1 << (x[0].v != var[50][0].v);
          for (auto &y : x) k.push_back(y.w);
        }
      if (n || h == 3 || !h)
        re.push_back(lin(e));
      else
        pr[k][h - 1].push_back(&e);
    }
  for (auto &x : pr) {
    auto &[a, b] = x.second;
    for (; a.size() && b.size(); a.pop_back(), b.pop_back()) CK(60, rawp(lin(*a.back()), lin(*b.back())));
    for (auto e : a) re.push_back(lin(*e));
    for (auto e : b) re.push_back(lin(*e));
  }
  long nre = re.size();
  re.push_back(0);
  for (size_t i = 0; i + 1 < re.size(); i += 2) az(re[i] + sc(re[i + 1], 2));
  sec = "sel";
  auto V = [&](u32 x) { return lin({{x, 1}}); };
  for (u32 b = 1; b < nb; b++)
    R(i, 8)
      if (vm_[b] >> 57 + min(i, 6L) & 1) {
        L s = (int)(lf[b] >> 57 + min(i, 6L) & 1);
        for (auto &x : nf({{48 * b + 1, 1}}))
          if (x.first != 2 && x.second >> 57 + min(i, 6L) & 1) s += var[x.first];
        CK(61, {{s, rawp(V(48 * b + 14 + i % 2 * 2), V(48 * b + 15 + i % 2 * 2)) + cw[b][i < 6 ? i : i + 2]}}, 0);
      }
  for (u32 b : ad) {
    L x = ap(V(48 * b + 22), uL), y = ap(V(48 * b + 23), uL), k = ap(V(48 * b + 24), uL), o = ap(V(48 * b + 25), uL);
    PV p;
    R(i, 64) p.push_back({bit(x + k, i), sc(bit(y + k, i), (u128)1 << i)});
    az(p, k + ap(k, mid([&](int i) { return (u128)1 << i >> 1; })) + sc(bit(o, 0), (u128)1 << 63));
    az(o + bit(o, 0) + sc(bit(k, 0), 2));
  }
  sec = "mul";
  auto fe = [&](const vector<En> &r) { return FE{lin(part(r, 0)), lin(part(r, 1)), lin(part(r, 2))}; };
  R(y, M[0].size())
    if (!dn[y]) fz_({{fe(M[0][y]), fe(M[1][y])}}, fe(M[2][y]));
  R(y, M[8].size()) {
    if (dd[y]) continue;
    PF p;
    R(i, 8) p.push_back({fe(M[16 + i][y]), fe(M[24 + i][y])});
    fz_(p, fe(M[8][y]));
  }
  R(q, 32)
    if (q != 3 && M[q].size() != (q < 3 ? M[0].size() : q == 8 || q > 15 ? M[8].size() : 0)) abort();
  {
    VU t = rdf(d + "/c." + v[5]);
    if (t[0] != ID || t[1] || t[2] != 1984 || t[3] != 42 || t[4]) abort();
  }
  // the last (NA + 25)/8 calls hash (id, rank, key, root, acc) to h (check-seal-import tests it): key fixed, root
  // public
  sec = "star";
  u8 pre[96];
  R(i, 32) sscanf(v[4] + 2 * i, "%2hhx", pre + i);
  if (fread(pre + 32, 1, 64, fopen(v[3], "rb")) != 64) abort();
  u32 hb[33];
  R(i, 33) hb[i] = nb - (NA + 25) / 8 + i;
  L st[2];
  az(cw[hb[0]][2] + L(ID | (u128)RK << 64));
  R(j, 2) {
    st[j] = *(__m128i_u *)(pre + 16 * j);
    CK(64, cw[hb[0]][3 + j] + st[j]);
    CK(62, cw[hb[j]][j ? 2 : 5] + Wd(1 + j));
  }
  LV pe;
  u32 rd = 0, calls = 0;
  auto draw = [&] {
    L a[6];
    size_t p = 0;
    for (;; p += 4) {
      a[0] = st[0];
      a[1] = st[1];
      R(i, 4) a[2 + i] = p + i < pe.size() ? pe[p + i] : L();
      if (pe.size() - p < 4) break;
      auto o = call(1 | (ib ? !rd && !p : calls++) << 8 | 40 << 16, a);
      st[0] = o[0];
      st[1] = o[1];
    }
    pe.clear();
    u128 tg = (u128)rd++ << 32 | (u128)G << 64;
    a[5] = in(3, tg);
    az(ap(a[5], mid([&](int i) { return (u128)(i > 23) << i; })) + tg);
    auto o = call(2 | (ib ? 0 : calls++) << 8 | 40 << 16, a);
    if (calls > 256) abort();
    st[0] = o[0];
    st[1] = o[1];
    CK(1, ap(o[3], mid([&](int i) { return (u128)(i < G) << i; })));
    return cm(o[2]);
  }; // the tower's chain, rank 40
  u32 g0 = RW.size();
  LV aw;
  R(i, NW_) aw.push_back(cw[hb[(5 + i) / 4]][2 + (5 + i) % 4]);
  if (!G)
    R(i, NW_) CK(63, aw[i] + Wd(3 + i));
  vector<FE> a(NA / 3);
  R(i, NA) a[i / 3][i % 3] = var[48 * hb[(10 + i) / 8] + 2 + (10 + i) % 8];
  if (ib) rotate(&a[14], &a[26], &a[34]);
  if (G) pe = {L((u128)0x6c637963 | (u128)G << 32), in(), in()};
  for (auto &x : aw) pe.push_back(DEL == 51 ? L() : x);
  FE val = a.back(), ga;
  long c0 = CA.size();
  auto hor = [&](FE *x) {
    FE s = x[NV - 1];
    for (int j = NV - 1; j--;) s = fdot_({{s, ga}}, x[j]);
    return s;
  };
  if (G && NV > 1) {
    L z = draw();
    ga = {ap(z, mLO), ap(z, mHI), 0};
    val = hor(&a[PT]);
  }
  for (int g = 0, o = 0, k; g < NG * !!G; g++, o += k) {
    k = ib ? 5 - (g == 2) : v[11][g] - 48;
    int sg = 132 + k - G;
    if (sg > 128) abort();
    LV t;
    R(i, (3 << k - 1) - 1) t.push_back(in()), pe.push_back(t[i]);
    az(ap(t.back(), mHI));
    vector<FE> m(1 << k), x(k);
    R(i, (3 << k) - 3) m[1 + i / 3][i % 3] = ap(t[i / 2], i & 1 ? mHI : mLO);
    FE y = evm(m, &a[o], k);
    R(e, 3) m[0][e] = y[e] + val[e];
    L z = draw();
    CK(52, ap(z, mid([&](int b) { return (u128)(b < sg) << b; })) + Wd(3 + g));
    R(j, k)
      R(e, 3)
        x[j][e] = ap(z, mid([&](int b) {
                       array<u64, 3> s = {};
                       s[b / 64] = (u64)(b < sg) << b % 64;
                       R(u, j) s = fsq(s);
                       return emb(s[e]);
                     }));
    val = evm(m, &x[0], k);
  } // t in monomials: at (p, p^2, p^4, ..) it is sum t_i p^i
  if (G && !ib) {
    vector<FE> t;
    R(i, NV) t.push_back({Wd(p0 + 3 * i), Wd(p0 + 3 * i + 1), Wd(p0 + 3 * i + 2)});
    FE y = hor(&t[0]);
    R(e, 3) y[e] += val[e];
    if (DEL != 50) fz_({}, y);
  }
  if (G && ib) {
    auto es = mono(&a[34], 5, 1), ei = mono(&a[39], ib, 1);
    PF s;
    u32 n = 10;
    R(i, 1 << ib) {
      PF q;
      R(j, 32)
        if (um[i] >> j & 1) q.push_back({es[j], {Wd(n), Wd(n + 1), Wd(n + 2)}}), n += 3;
      s.push_back({ei[i], fdot_(q)});
    }
    if (DEL != 50) fz_(s, val);
  }
  map<u32, u32> vm{{0, 0}};
  vector<u32> uv{0};
  map<array<u32, 4>, u32> cm_;
  vector<array<u32, 4>> ct;
  for (auto &x : FO)
    for (auto &t : x) {
      cid(t.c);
      if (vm.emplace(t.v, uv.size()).second) uv.push_back(t.v);
    }
  for (auto &x : CA)
    if (cm_.emplace(x.ct, ct.size()).second) ct.push_back(x.ct);
  long np = 0, ne = 0, nh = 0;
  for (auto &r : RW) np += r.a.size();
  for (auto &x : FO) ne += x.size();
  u32 h[16] = {0x3442504b,
               (u32)LOC.size(),
               NPUB,
               (u32)CA.size(),
               (u32)FO.size(),
               (u32)ne,
               (u32)RW.size(),
               (u32)np,
               (u32)uv.size(),
               (u32)CO.size(),
               (u32)ct.size(),
               NIN,
               14,
               8,
               0,
               1};
  raw(h, 64);
  raw(pre, 96);
  raw(&ct[0], 16 * ct.size());
  raw(&CO[0], 16 * CO.size());
  for (u32 x : uv) {
    u128 m = 0;
    R(i, 128) m |= (u128)(VW[x][i] != 0) << i;
    raw(&m, 16);
    R(i, 128)
      if (VW[x][i]) raw(&VW[x][i], 16);
  }
  long w = 0;
  for (size_t i = 1; i < FO.size(); i++) {
    vi(FO[i].size());
    long p = w;
    int fst = 1;
    for (long j = FO[i].size(); j--;) {
      auto &t = FO[i][j];
      long d = (long)t.w - p;
      vi((d < 0 ? -2 * d - 1 : 2 * d) << 2 | !!t.v << 1 | t.c != 1);
      if (t.v) vi(vm[t.v]);
      if (t.c != 1) vi(cid(t.c));
      p = t.w;
      if (fst) w = p, fst = 0;
    }
  }
  long pa = 0, pb = 0, pc = 0;
  for (auto &r : RW) {
    vi(r.a.size());
    zz(r.c - pc);
    pc = r.c;
    R(i, r.a.size()) zz(r.a[i] - pa), zz(r.b[i] - pb), pa = r.a[i], pb = r.b[i];
  }
  w = 0;
  for (auto &x : CA) {
    vi(cm_[x.ct]);
    zz(x.s - w);
    w = x.s;
    R(g, 6) zz(x.w[g] - w);
  }
  long s0 = O.size(), nr = 0, nz = 0;
  vi(G);
  vi(ib);
  if (!ib) {
    um[0] = PT;
    um[1] = NV;
    strncpy((char *)(um + 10), v[11], 20);
  }
  raw(um, 128);
  raw(XE + 1, 16);
  map<VU, u32> fm;
  vector<map<u32, vector<pair<u32, u32 *>>>> tl;
  for (auto &x : gr) {
    tl.emplace_back();
    for (auto &[y, r] : x.second) {
      vector<array<u64, 3>> q;
      auto &e = *r;
      auto un_ = [&](size_t i, int k) {
        return i < e.size() && e[i][1 + k] == 1 && !e[i][1 + (k + 1) % 3] && !e[i][1 + (k + 2) % 3];
      };
      for (size_t i = 0; i < e.size(); i++)
        if (un_(i, 0) && un_(i + 1, 1) && un_(i + 2, 2) && e[i + 1][0] == e[i][0] + 1 && e[i + 2][0] == e[i][0] + 2)
          q.push_back({e[i][0], 3}), i += 2;
        else
          q.push_back({e[i][0],
                       un_(i, 0)   ? 0
                       : un_(i, 1) ? 1
                       : un_(i, 2) ? 2
                                   : 4u,
                       un_(i, 0) || un_(i, 1) || un_(i, 2)
                           ? 0
                           : cf.emplace(array<u64, 3>{e[i][1], e[i][2], e[i][3]}, cf.size()).first->second});
      map<u32, VU> t;
      nr++;
      for (auto &z : q) {
        if ((z[0] & 255) - 166 > 41 || z[0] >> 20 || y >> 14) abort();
        t[z[0] >> 10].push_back((z[1] + z[2]) * 168 + (z[0] >> 8 & 3) * 42 + (z[0] & 255) - 166);
      }
      for (auto &z : t) nz++, tl.back()[z.first].push_back({y, &++fm[z.second]});
    }
  }
  vi(cf.size());
  {
    vector<array<u64, 3>> q(cf.size());
    for (auto &x : cf) q[x.second] = x.first;
    raw(&q[0], 24 * q.size());
  }
  vector<pair<const VU, u32> *> so;
  for (auto &x : fm) so.push_back(&x);
  stable_sort(so.begin(), so.end(), [](auto a, auto b) { return a->second > b->second; });
  vi(so.size());
  R(i, so.size()) {
    vi(so[i]->first.size());
    for (u64 x : so[i]->first) vi(x);
    so[i]->second = i;
  }
  vi(gr.size());
  {
    auto t = tl.begin();
    for (auto &x : gr) {
      vi(x.first.first);
      vi(x.first.second);
      vi(t->size());
      long py = 0, pt = 0;
      for (auto &z : *t++) {
        vi(z.first - pt);
        pt = z.first;
        vi(z.second.size());
        for (auto &[y, f] : z.second) zz(y - py), vi(*f), py = y;
      }
    }
  } // rows cut by tiles of 4 blocks; equal pieces are one form
  OPS.push_back(0);
  auto wr = [&](const char *e, void *p, long n) {
    FILE *g = fopen((out + e).c_str(), "wb");
    fwrite(p, 1, n, g);
    fclose(g);
  };
  wr("", &O[0], O.size());
  wr(".ops", &OPS[0], 4 * OPS.size());
  wr(".map", &mp[0], 4 * mp.size());
  {
    VU t{ID, RK, g0, (u64)c0};
    t.resize(23);
    t.push_back(ce.size() / 3);
    t.insert(t.end(), ce.begin(), ce.end());
    for (auto &x : sub) {
      Eq e = nf({{x.first, 1}});
      t.insert(t.end(), {x.first, e.size()});
      for (auto &y : e) t.insert(t.end(), {y.first, y.second});
    }
    wr(".cert", &t[0], 8 * t.size());
  }
  for (u32 x : LOC) nh += x == FREE;
  printf(
      "calls %ld hints %ld rows %ld products %ld forms %ld entries %ld views %ld coefs %ld in %d | bytes %ld + tables %ld (%d values, %ld groups, %ld rows, %ld pieces, %ld coefficients); seal's calls %ld, bits %ld, free halves %ld, odd linear rows %ld, adders %ld, tags %ld\n",
      CA.size(), nh, RW.size(), np, FO.size(), ne, uv.size(), CO.size(), NIN, s0, O.size() - s0, nt, gr.size(), nr, nz,
      cf.size(), c0, bo.size(), nfv, nre, ad.size(), ct.size());
}
