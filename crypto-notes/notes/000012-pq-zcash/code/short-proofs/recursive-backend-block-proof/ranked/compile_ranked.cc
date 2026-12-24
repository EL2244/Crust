// compile-ranked: program A of the node layer over a node with deferred claims.  compile-ranked child.fm out tag lgroom
// wrap [lg runs [table supports [calls]]] (calls: idle calls on zeros end the program, up to that number) | compile-ranked B|M|m child out.pg tag (the programs of ranked_programs.h) |
// compile-ranked file (BLAKE3). The first form writes out (bytes, then nt G lam wrap gb[8] tables), out.pg and out.inf
// (prover only). wrap = 3 takes a statement of any length and exports its digest. public words: 1 | 32 table values (nt used) | statement (2) | p_1..p_8 | statements of runs 1... Input:
// (statement, proof) a run, salt (32 B), suffix, table values
#include "builder.h"
#include "node_verifier.h"
#include "leaf_batch_verifier.h"
extern "C" {
#include "blake3.h"
extern const u64 NDG[4];
}
#include "ranked_programs.h"
static vector<u8> O;
static void vi(u64 x) {
  for (; x > 127; x >>= 7) O.push_back(x | 128);
  O.push_back(x);
}
static void zz(long x) { vi(x < 0 ? -2 * x - 1 : 2 * x); }
static void raw(const void *p, long n) { O.insert(O.end(), (u8 *)p, (u8 *)p + n); }
static vector<u32> inf, aux;
static char *TLN;
// the suffix, salted: folds the deferred claims to one public point on the child's chain
static void star(vector<Vf *> &u_, int wr) {
  Vf &a = *u_.back();
  sec = "star";
  int G = 18, lam = 132, nc = CL_.size(), K = u_.size(), n1 = nc / K, kv = lg(n1), kg = lg(K), gb[8] = {}, tl[8];
  u32 f0 = fid(a.st[0]), f1 = fid(a.st[1]), rd0 = a.rd;
  for (auto &q : FA) gb[q.grp] = max(gb[q.grp], lg(q.len));
  R(i, 8) tl[i] = 1 << gb[i];
  if (char *s = TLN) sscanf(s, "%d,%d,%d,%d,%d,%d,%d,%d", tl, tl + 1, tl + 2, tl + 3, tl + 4, tl + 5, tl + 6, tl + 7);
  if (a.pl || a.pe.size() || nc > 128 || nc % K || kg + kv > 7 || a.f.gx < 4) abort();
  u128 c1 = 0;
  R(i, 8) c1 |= (u128)tl[i] << 12 * i;
  a.pe = {L((u128)0x72617473 | (u128)G << 32 | (u128)lam << 48 | (u128)nc << 64 | (u128)(K - 1) << 80), L(c1)};
  R(i, 2) a.pe.push_back(in());
  vector<u32> fs;
  R(i, 2 * K - 2) {
    if (u_[i / 2]->pe.size()) abort();
    fs.push_back(fid(u_[i / 2]->st[i % 2]));
    if (DEL != 52) a.pe.push_back(u_[i / 2]->st[i % 2]);
  } // the last chain values of the other runs
  LV val, pt[8], E[8], fm_;
  R(c, nc) val.push_back(FO[CV[c]]), a.pe.push_back(val[c]);
  u32 ce = CA.size() + a.pe.size() / 4;
  LV eta = a.coins(3, kg + kv), w1 = eqt(&eta[kg], kv, n1), wk = eqt(&eta[0], kg), wc;
  R(c, nc) wc.push_back(wk[c / n1] * w1[c % n1]);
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
  aux = {(u32)wt.size(), (u32)G, (u32)lam, (u32)wr};
  R(i, 8) aux.push_back(gb[i]);
  if (wt.size() > 32) abort();
  for (auto &x : wt) aux.push_back(x.first), fin.push_back({dot(x.second), Wd(1 + fin.size())});
  sec = "star.t";
  int n = 0;
  for (int i : GO) {
    int k = gb[i], sg = lam + k - G, lo = k / 2;
    if (sg > 128 || tl[i] > 1 << k || tl[i] % (1 << lo)) abort();
    LV t = a.rcv(tl[i]), x, u;
    if (DEL != 50) az(dot(&t[0], &E[i][0], tl[i], v));
    L p = ap(a.raw(G, 1)[0], mid([&](int b) { return (u128)(b < sg) << b; }));
    row({}, p, 35 + n++);
    R(j, k) x.push_back(frob(p, j));
    LV hi = eqt(&x[0], k - lo, tl[i] >> lo), lw = eqt(&x[k - lo], lo);
    R(j, hi.size()) u.push_back(dot(&t[j << lo], &lw[0], 1 << lo));
    v = dot(&hi[0], &u[0], u.size());
  }
  R(i, fin.size()) in(16, 0, 1 + i);
  if (DEL != 51) az(fin, v);
  inf.insert(inf.end(), aux.begin(), aux.end());
  inf.resize(60);
  inf[59] = ce;
  inf.push_back(K);
  inf.push_back(DEL == 52);
  inf.insert(inf.end(), fs.begin(), fs.end());
}
int main(int c, char **v) {
  dsl_init();
  vf_init();
  if (c == 2) {
    FILE *g = fopen(v[1], "rb");
    vector<u8> x(1 << 28);
    u8 d[32];
    b3(d, 32, &x[0], fread(&x[0], 1, 1 << 28, g));
    R(i, 32) printf("%02x", d[i]);
    return 0;
  }
#ifndef HOOKS
  DEL = -1;
#endif
  if (c == 5) return ranked(v), 0;
  static Fm f;
  fm_load(&f, v[1]);
  struct {
    char n[32];
    u64 net, br;
    int h[80], q[16];
    u8 d[4][32], t[64];
  } b = {"pq/proof/node/fmt", reg1("net"), reg1("branch")};
  memcpy(b.h, f.h, 320);
  memcpy(b.q, &f, 60);
  b.q[15] = f.xw | f.pl << 16 | f.cs << 17;
  memcpy(b.d, f.P[0]->dg, 32);
  memcpy(b.d[3], NDG, 32);
  u8 d[32];
  b3(d, 32, &b, 560);
  if (memcmp(d, f.fd, 32) || f.nl != 1 || f.ns != 2 && atoi(v[5]) != 3) abort();
  u32 tg[49];
  int mg = atoi(v[5]) == 2;
  if (fread(tg, 4, 49, fopen(v[3], "rb")) < (mg ? 49 : 16)) abort();
  memcpy(b.t, tg, 64);
  TLN = c > 7 ? v[7] : 0;
  int K = c > 6 ? 1 << atoi(v[6]) : 1;
  R(i, 40 + 2 * K) nw(PUB | NPUB++);
  vector<Vf *> a;
  if (mg) {
    kh_init(tg);
    if (K > 1) abort();
    L2 o, s[2];
    L z, f_ = 1;
    AN = kh_an(SP);
    // wrap = 2: text M of ranked_programs.h with 2^lgroom steps; tag = three tag blocks, depth
    if (DEL == 30)
      AN = {in(), in()};
    R(j, 2) {
      L x[4];
      R(i, 4) x[i] = in();
      z = in();
      near(x + 2, z, 0);
      L2 y = kh_it(x, x + 2);
      a.push_back(new Vf(f));
      long c0 = CL_.size();
      a[j]->run({y[0], y[1]});
      for (long m = CL_.size() - c0; m & m - 1; m++) defer(0, a[j]->FL[2]);
      s[j] = {x[0], x[1]};
    }
    R(i, 1 << atoi(v[4])) {
      if (i % 32 == 0) z = in();
      L x[4], u = bit(z, 4 * (i % 32)), w = bit(z, 4 * (i % 32) + 1), t = bit(z, 4 * (i % 32) + 2), e = u + w;
      R(j, 4) x[j] = in();
      L2 h = kh_it(x, x + 2);
      R(j, 2) CK(36, {{u, h[j] + s[0][j]}}, 0);
      R(j, 2) CK(37, {{w, h[j] + s[1][j]}}, 0);
      if (i) CK(38, {{e, f_ + 1}}, 0);
      CK(39, {{t, e + 1}}, 0);
      R(j, 2) s[1][j] = cm(s[0][j] + s[1][j] + h[j]);
      s[0] = {x[0], x[1]};
      f_ = e;
      push(o, t, x + 2);
    }
    o = kh_it(&o[0], &AN[0]);
    R(i, 2)
      if (DEL != 53)
        row({}, o[i], 33 + i);
      else
        in(0, 0, 33 + i);
  } else
    R(k, K) {
      a.push_back(new Vf(f));
      a[k]->run();
      R(i, 2)
        if (DEL != 53 || k < K - 1)
          row({}, atoi(v[5]) == 3 ? a[k]->D[i] : a[k]->S[i], (k ? 41 + 2 * k : 33) + i);
        else
          in(0, 0, (k ? 41 + 2 * k : 33) + i);
    }
  long c0 = CA.size();
  nosplit = 1;
  star(a, atoi(v[5]));
  while (c > 8 && CA.size() < atol(v[8])) {
    L zero[6];
    call(KD_K | f.rank << 16, zero);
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
  u32 h[16] = {0x3542504b,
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
               (u32)atoi(v[4]),
               8,
               0,
               (u32)K};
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
  raw(&aux[0], 4 * aux.size());
  FILE *g = fopen(v[2], "wb");
  fwrite(&O[0], 1, O.size(), g);
  fclose(g);
  g = fopen((string(v[2]) + ".inf").c_str(), "wb");
  fwrite(&inf[0], 4, inf.size(), g);
  fclose(g);
  for (u32 x : LOC) nh += x == FREE;
  printf(
      "calls %ld hints %ld rows %ld products %ld forms %ld entries %ld views %ld coefs %ld in %d | bytes %ld, child's calls %ld, claims %ld, tables %d\n",
      CA.size(), nh, RW.size(), np, FO.size(), ne, uv.size(), CO.size(), NIN, O.size(), c0, CL_.size(), aux[0]);
  NCOM = 32;
  R(i, TMAX) LOW[i] = f.low[i];
  memcpy(CFD, f.fd, 32);
  finish((string(v[2]) + ".pg").c_str(), 9, f.rank + 1);
}
