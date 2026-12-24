// program of the node layer over the top of the tower on slice 2 (no mask, no cosets; the node's transcript and trees),
// with the suffix.  compile-top top.pg fmt out net branch G
#define tabdg tabdg_top
#include "builder.h"
#include "node_verifier.h"
extern "C" {
#include "blake3.h"
#include "top_formats.h"
#include "top_census.h"
void tabdg(const Pg *, Pg **, u32 *o) {}
}
struct Vt : Vf {
  using Vf::Vf;
  LV ro, cc, cs, nu, rp, ga;
  L va, wa, b1, b3_;
  int lb = lg(f.P[0]->cls[13] / 4);
  static L eqp(const L *a, const L *b, int n, L x = 1) {
    R(i, n) x = x * (a[i] + b[i] + 1);
    return x;
  }
  static L eq0(const L *a, int n, L x) {
    R(i, n) x = x * (a[i] + 1);
    return x;
  }
  L layer(L v, LV &r, int id) {
    for (auto &c : r) {
      LV m = rcv(2);
      L x = ch(1);
      v = dot({{c, m[0] + m[1]}, {x, m[0]}, {frob(x, 1), m[1]}}, v);
      c = x;
    }
    LV m = rcv(2);
    if (r.size()) {
      CK(id, {{m[0], m[1]}}, v);
    } else if (DEL != 54)
      row({{m[0], m[1]}}, 0, 15);
    r.push_back(ch(0));
    return dot({{r.back(), m[0] + m[1]}}, m[0]);
  }
  L omega(Pg *P, const L *n, const L *rho) {
    int sp = P->sp;
    L x = eqp(&cc[g], rho + sp - lb - 2, lb, eq0(rho, sp - lb - 2, eqp(&cc[0], rp.data(), g, b1)));
    return dot({{eqp(n + sp, rp.data(), g), Vf::omega(P, n, rho)},
                {x * (rho[sp - 1] * (ga[1] + 1) + 1), rho[sp - 2] * (n[sp + g] + 1) + 1}});
  }
  void run(LV = {}) {
    Pg *P = f.P[0];
    int sp = P->sp, lN = g + lb;
    sec = "stmt";
    R(i, 2) pe.push_back(in(16, 0, 13 + i));
    R(i, 2) pe.push_back(in());
    R(l, h[4]) {
      G0[l] = l ? G0[l - 1] + h[8 * l] + (l > 1 ? 0 : 6) : 0;
      if (h[9 + 8 * l] & h[9 + 8 * l] - 1 || h[15 + 8 * l] || !h[14 + 8 * l]) abort();
    }
    sec = "pcs";
    pins(0);
    R(i, 16) pe.push_back(L((int)i));
    plain();
    sec = "list";
    ga = coins(lN, 3);
    R(i, 3) row({}, ga[i], 25 + i);
    L v;
    R(j, lN) v = layer(v, cc, 30);
    L c6 = dot({{cc[lN - 1], ga[0] + ga[2]}}, v + ga[0]), c7 = rcv(1)[0];
    va = rounds(13, c7, ro);
    v = wa = rcv(1)[0];
    cs = cc;
    R(j, 4) v = layer(v, cs, 33);
    LV e = eqt(&cs[lN], 4);
    v = dot(&e[0], &ro[0], 13, v + e[15] + 1);
    ro.push_back(ga[1]);
    nu = coins(lg(g + sp), sp + g + 1);
    L be = nu[sp + g];
    b1 = DEL == 31 ? L() : be;
    b3_ = DEL == 34 ? L() : b1 * frob(be, 1);
    v = dot({{b1, dot({{be, c7}}, c6)}, {b3_, v}});
    R(i, g) {
      LV m = rcv(3);
      rp.push_back(ch(2));
      v = cub(v, &m[0], rp[i]);
    }
    tail(0, v, &nu[0], rp, [&](LV &rho) {
      return eqp(&cs[g], &rho[sp - lb - 4], lb + 4, eq0(&rho[0], sp - lb - 4, eqp(&cs[0], rp.data(), g, b3_)));
    });
    PB[0] = {1};
    batch();
    pcs();
  }
};
static vector<u8> O;
static void vi(u64 x) {
  for (; x > 127; x >>= 7) O.push_back(x | 128);
  O.push_back(x);
}
static void zz(long x) { vi(x < 0 ? -2 * x - 1 : 2 * x); }
static void raw(const void *p, long n) { O.insert(O.end(), (u8 *)p, (u8 *)p + n); }
static vector<u32> inf, aux;
// the suffix, salted: folds the deferred claims to one public point on the child's chain
static void star(Vt &a, int G) {
  sec = "star";
  int lam = 132, nc = CL_.size(), kv = lg(nc), gb[8] = {}, tl[8];
  u32 f0 = fid(a.st[0]), f1 = fid(a.st[1]), rd0 = a.rd;
  for (auto &q : FA) gb[q.grp] = max(gb[q.grp], lg(q.len));
  R(i, 8) tl[i] = 0;
  for (auto &q : FA) {
    int z = 1 << gb[q.grp] / 2;
    tl[q.grp] = max(tl[q.grp], (int)q.len + z - 1 & -z);
  }
  if (a.pl || a.pe.size() || nc > 64 || a.f.gx < 4) abort();
  u128 c1 = 0;
  R(i, 8) c1 |= (u128)tl[i] << 12 * i;
  a.pe = {L((u128)0x72617473 | (u128)G << 32 | (u128)lam << 48 | (u128)nc << 64), L(c1)};
  R(i, 2) a.pe.push_back(in());
  LV val, pt[8], E[8], fm_;
  R(c, nc) val.push_back(FO[CV[c]]), a.pe.push_back(val[c]);
  LV eta = a.coins(3, kv), wc = eqt(&eta[0], kv, nc);
  L v = dot(&wc[0], &val[0], nc);
  for (int i : GO) v = a.rounds(gb[i], v, pt[i]);
  R(i, 8) E[i] = eqt(pt[i].data(), gb[i]);
  sec = "star.f";
  R(m, FA.size()) {
    PV p;
    R(j, FA[m].len) p.push_back({FO[FF[m][j]], E[FA[m].grp][j]});
    fm_.push_back(dot(p));
  }
  map<vector<u32>, L> mm;
  map<int, PV> wt;
  R(c, nc) {
    L y = 1;
    vector<u32> s;
    for (int i : {0, 2, 5, 1, 6, 7, 3, 4}) {
      u32 k = CL_[c].fac[i];
      s.push_back(k);
      if (!mm.count(s)) mm[s] = y * (~k ? fm_[k] : E[i][0]);
      y = mm[s];
    }
    wt[CL_[c].tab].push_back({wc[c], y});
  }
  PV fin;
  inf = {f0, f1, rd0};
  R(i, 8) inf.push_back(tl[i]);
  for (auto &x : a.ro) inf.push_back(fid(x));
  aux = {(u32)G};
  R(i, 8) aux.push_back(gb[i]);
  if (wt.size() != 12 || gb[0] != 6 || gb[1] != 6) abort();
  for (auto &x : wt) fin.push_back({dot(x.second), Wd(1 + fin.size())});
  sec = "star.t";
  int n = 0;
  L av;
  for (int i : GO) {
    int k = gb[i], sg = lam + k - G, lo = k / 2;
    if (sg > 128 || tl[i] > 1 << k || tl[i] % (1 << lo)) abort();
    LV t = a.rcv(tl[i]), x, u;
    if (DEL != 50) az(dot(&t[0], &E[i][0], tl[i], v));
    LV at;
    int m = n < 3 ? 6 : 1;
    if (n - 1u < 3) {
      at = a.rcv(1 << m);
      LV e = eqt(&a.ro[6 * n - 6], m);
      if (n > 1) {
        CK(52, dot(&at[0], &e[0], 1 << m, av));
      } else
        CK(32, {{dot(&at[0], &e[0], 64), a.wa}}, a.va);
    }
    L p = ap(a.raw(G, 1)[0], mid([&](int b) { return (u128)(b < sg) << b; }));
    row({}, p, 17 + n++);
    R(j, k) x.push_back(frob(p, j));
    LV hi = eqt(&x[0], k - lo, tl[i] >> lo), lw = eqt(&x[k - lo], lo);
    R(j, hi.size()) u.push_back(dot(&t[j << lo], &lw[0], 1 << lo));
    v = dot(&hi[0], &u[0], u.size());
    if (at.size() > 2) {
      u.clear();
      R(j, 8) u.push_back(dot(&at[8 * j], &lw[0], 8));
      av = dot(&hi[0], &u[0], 8);
    }
    if (at.size() == 2 && DEL != 53) row({{p, at[0] + at[1]}}, at[0], 16);
  }
  R(i, fin.size()) in(16, 0, 1 + i);
  if (DEL != 51) az(fin, v);
  inf.insert(inf.end(), aux.begin(), aux.end());
}
int main(int c, char **v) {
  dsl_init();
  vf_init();
  nosplit = 1;
#ifndef HOOKS
  DEL = -1;
#endif
  static Fm f;
  Tf t;
  if (fread(&t, 1, sizeof t, fopen(v[2], "rb")) != sizeof t) abort();
  Pg *P = f.P[0] = pg_load(v[1]);
  f.rank = 2;
  f.g = f.ln[0] = t.g;
  f.gx = 4;
  f.nl = f.a[0] = f.pl = 1;
  f.tab[0] = TP;
  f.neu = P->C;
  f.nU = 4 * P->C + P->H;
  memcpy(f.h, t.h, 320);
  if (t.g > 6 || LA(P) != 13 || L2(P) != 1 || P->pad[13] || P->cls[13] & P->cls[13] - 1 || P->nclm || P->npub != 1 ||
      P->pad[1] != 4 * P->cls[13])
    abort();
  R(i, 128 * P->C)
    if (P->ct[8 * i + 5] == GHI && P->ct[8 * i + 4] >> 16 > 1) abort(); // its rows call slice 1 only
  // The four constants are NDG, the digest of the expanded gate tables (tb_ndg in shared/proof-node/batch/tables.c).
  struct {
    char n[32];
    u64 net, br;
    int h[80], q[16];
    u8 d[3][32];
    u64 nd[4], t[8];
  } b = {"pq/proof/top/fmt",
         (u64)atol(v[4]),
         (u64)atol(v[5]),
         {},
         {},
         {},
         {0x4e9a99508b5ae9bc, 0xce99f76e99d14ec9, 0xd7badb76ca82da5, 0x17e44517881f827c}};
  memcpy(b.h, f.h, 320);
  memcpy(b.q, &f, 60);
  b.q[15] = lg(P->cls[13] / 8);
  memcpy(b.d, P->dg, 32);
  b3(f.fd, 32, &b, 560);
  R(i, 27) nw(PUB | NPUB++);
  NCOM = 14;
  Vt a(f);
  a.run();
  long c0 = CA.size();
  star(a, atoi(v[6]));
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
  u32 h[16] = {0x3642504b,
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
               (u32)a.lb - 1,
               8,
               0,
               1u << t.g};
  raw(h, 64);
  raw(f.fd, 32);
  raw(&b, 624);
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
      vi((!t.w ? 0 : d < 0 ? -2 * d : 2 * d + 1) << 2 | !!t.v << 1 | t.c != 1);
      if (t.v) vi(vm[t.v]);
      if (t.c != 1) vi(cid(t.c));
      if (t.w) p = t.w;
      if (fst) w = p, fst = 0;
    }
  }
  long pa = 0, pb = 0, pc = 0;
  for (auto &r : RW) {
    vi(r.a.size());
    auto z0 = [&](long x, long &p) {
      long d = x - p;
      vi(!x ? 0 : d < 0 ? -2 * d : 2 * d + 1);
      if (x) p = x;
    };
    z0(r.c, pc);
    R(i, r.a.size()) z0(r.a[i], pa), z0(r.b[i], pb);
  }
  w = 0;
  for (auto &x : CA) {
    vi(cm_[x.ct]);
    zz(x.s - w);
    w = x.s;
    R(g, 6) zz(x.w[g] - w);
  }
  {
    vector<u8> a(O.begin() + 720, O.end());
    O.resize(720);
    long n = a.size(), l0 = 0;
    vi(n);
    a.resize(n + 8);
    vector<int> hd(1 << 22, -1), nx(n);
    auto hs = [&](long i) { return (*(u64 *)&a[i] << 16) * 0x9E3779B97F4A7C15ul >> 42; };
    for (long i = 0; i <= n;) {
      long bl = 0, bd = 0;
      if (i < n)
        for (long j = hd[hs(i)], k = 0; j >= 0 && k < 24; j = nx[j], k++) {
          long l = 0;
          while (i + l < n && a[j + l] == a[i + l]) l++;
          if (l > bl) bl = l, bd = i - j;
        }
      if (bl < 7 && i < n)
        bl = 1;
      else {
        vi(i - l0);
        raw(&a[l0], i - l0);
        if (i == n) break;
        vi(bl);
        vi(bd);
        l0 = i + bl;
      }
      for (; bl--; i++) nx[i] = hd[hs(i)], hd[hs(i)] = i;
    }
  } // literals and copies
  raw(&aux[0], 36);
  string o = v[3];
  FILE *g = fopen(v[3], "wb");
  fwrite(&O[0], 1, O.size(), g);
  fclose(g);
  g = fopen((o + ".inf").c_str(), "wb");
  fwrite(&inf[0], 4, 34, g);
  fwrite(&t, 1, sizeof t, g);
  fclose(g);
  for (u32 x : LOC) nh += x == FREE;
  printf(
      "calls %ld hints %ld rows %ld products %ld forms %ld entries %ld views %ld coefs %ld in %d | bytes %ld, top's calls %ld\n",
      CA.size(), nh, RW.size(), np, FO.size(), ne, uv.size(), CO.size(), NIN, O.size(), c0);
  memcpy(CFD, f.fd, 32);
  finish((o + ".pg").c_str(), 9, 3);
  if (DEL < 0) pg_load((o + ".pg").c_str());
} // the census on the same rows
