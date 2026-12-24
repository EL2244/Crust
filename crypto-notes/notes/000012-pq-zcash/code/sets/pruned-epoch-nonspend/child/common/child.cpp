// child J LR shape C mode ...   (J columns of 2^LR rows, C actions; r = reads of a run)
// t reps r0 r1 .. : prove, verify, time | u reps J n : the same on paths of depth 13 | e out n r0 .. : verifier circuit and n witnesses
// n [out] : false statements and witnesses | m part parts : constraint census | c r0 .. : cheating commitments | G n r0 .. : unground folds
// r : list of terms | x mode r0 .. : extractor (-DEXTRACT; 0 honest log junked to the agreement, 1 bad fold coin, 2 agreement under k)
// Environment: SHV prints the round errors of the shape, RULE=2 takes the two-word rule, SEED=n changes the toy data,
// OPS=file lists the steps of the verifier (mode e)
#include "chain.h"
#include "verifier.h"
#include "circuit.h"
#include "format_digest.h"
#include <sys/resource.h>
static Fmt f;
static Shape *sh;
static u64 FD[4];
static int CA;
struct In {
  u64 ka[4], b, act;
  int j;
}; // what V holds of an action; j = run picked, -1 none
static vector<u64> prove(Ch &c) {
  size_t R = f.J << f.LR;
  for (size_t i = R; i < c.r.size(); i++)
    for (u64 y : c.r[i].w)
      if (y) return {};
  if (c.r.size() > R) c.r.resize(R); // empty: no room
  for (;; c.st.z[0]++) {
    Tr t;
    memcpy(t.st, FD, 32);
    if (child_prove(t, f, *sh, c.st, c.r)) return t.pf;
  }
}
static long own_calls; // hash calls of the verifier alone
static VF pub; // gadget: port words (hr, lo0; an action: ka, b, act), child statement, pick rows, child verifier; pub = toy public digest
static int gadget(const u64 *hr, u64 lo0, vector<In> &in, const St &st, vector<u64> &pf, int rec, const char *skip = 0, int dig = 0) {
  cx = Cx();
  alu_n = tpp = 0;
  if (!fast) tape.clear();
  cx.rec = rec;
  cx.skip = skip;
  cx.pf = pf.data();
  cx.pl = pf.size();
  VF sw, pw;
  for (int i = 0; i < 5; i++) pw.push_back(hintk(i < 4 ? hr[i] : lo0));
  for (int i = 0; i < NST; i++) sw.push_back(hintk(((u64 *)&st)[i]));
  for (int j = 0; j < MR; j++) azm(sw[11 + 6 * j], sw[11 + 6 * j], sw[11 + 6 * j], "be");
  for (auto &a : in) {
    VF h;
    for (int i = 0; i < 6; i++) h.push_back(hintk(((u64 *)&a)[i]));
    F nd, lo = hintk(a.j < 0 ? 0 : st.r[a.j].lo);
    for (int j = 0; j < MR; j++) {
      F p = hintk(j == a.j), *c = &sw[6 + 6 * j];
      nd += p;
      azm(p, pk3(c[0] + h[0], c[1] + h[1], c[2] + h[2]), F(), "pick");
      azm(p, pk3(c[3] + h[3], c[4] + lo, c[5] + F(1)), F(), "pick");
    }
    nd = mat(nd, 1);
    azm(h[5], h[5], h[5], "act");
    azm(nd, pk3(sw[0] + pw[0], sw[1] + pw[1], sw[2] + pw[2]), F(), "hr");
    azm(nd, pk3(sw[3] + pw[3], nd + F(1), F()), F(), "hr");
    F l = mulk(h[5], mulk(nd, lo + pw[4], pw[4]));
    Alu u = alu2(l, a.b - l.v.a[0]);
    az(pk3(u.sum + h[4], u.co, F()), "owed");
    pw.insert(pw.end(), h.begin(), h.end());
  }
  if (dig) {
    VT d;
    d.n = 3000;
    d.absorb(pw);
    pub.assign(d.st, d.st + 4);
  }
  VT v;
  for (int i = 0; i < 4; i++) v.st[i] = F(FD[i]);
  own_calls = -cx.calls;
  child_verify(v, f, *sh, sw);
  own_calls += cx.calls;
  if (cx.pp != cx.pl) cx.fail("length");
  return cx.bad;
}
static In act(const Wd &k, u64 b, int j, int a = 1) { return {{k[0], k[1], k[2], k[3]}, b, (u64)a, j}; }
#ifdef EXTRACT
#include "extractor.h"
#endif
int main(int c, char **a) {
  setbuf(stdout, 0);
  hc_init();
  pcs_init();
  f = {atoi(a[1]), 0, NSL, atoi(a[2])};
  f.LJ = lgc(f.J);
  sh = new Shape(f, a[3]);
  CA = atoi(a[4]);
  a++;
  c--;
  format_digest(f, *sh, a[2], FD);
  int md = a[4][0], o = md == 'e' ? 7 : md == 'c' ? 5 : 6;
  World w;
  if (getenv("RULE")) w.rule = atoi(getenv("RULE"));
  if (getenv("SEED")) rs_ += atoi(getenv("SEED"));
  Ch ch;
  vector<In> in;
  auto mk = [&] {
    int mx = 0;
    for (int s = o; s < c; s++) mx = std::max(mx, atoi(a[s]));
    if (w.fl.empty()) w.make(w.rule * (mx + 5), 40);
    ch = Ch();
    in.clear();
    for (int s = 0; s < std::max(CA, c - o); s++) {
      int n = s < c - o ? atoi(a[o + s]) : 0;
      Wd k = rw4();
      ch.add(s, w.hr, k, w.rows(k, n));
      if (s < CA) in.push_back(act(k, n ? ch.st.r[s].lo : w.x, n ? s : -1, s < c - o));
    }
  };
  if (md == 'r') {
    puts("table lam q ka co word view j rowfactor");
    for (auto &e : terms()) printf("%c %d %d %d %lx %d %d %d %d\n", 65 + e.t, e.lam, e.q, e.ka, e.co, e.w, e.vw, e.j, e.rf);
    for (int x = 0; x < 16; x++) {
      printf("in %d:", x);
      for (int l = 0; l < 21; l++) printf(" %d", in_src(x, l));
      puts("");
    }
    for (int i = 0; i < 228; i++) printf("node %d %d %d %d\n", 2 * NAX + i, blake.n[i].x, blake.n[i].y, blake.n[i].r);
    for (int i = 0; i < 240; i++) printf("add %d %d %d\n", H0 + i, blake.a[i].p, blake.a[i].q);
  }

#ifdef EXTRACT
  if (md == 'x') {
    mk();
    int nt = omp_get_max_threads();
    omp_set_num_threads(1);
    lg_on = 1;
    auto pf = prove(ch);
    lg_on = 0;
    int bad = gadget(w.hr, w.lo0, in, ch.st, pf, 0);
    size_t n0 = LG_.size();
    for (size_t i = n0; i > 1; i--) std::swap(LG_[i - 1], LG_[rn() % i]);
    {
      size_t k = 0;
      for (auto &e : LG_)
        if ((e.T >> 32 & 15) == 5 && (e.T >> 40 & 255) > 3 || rn() % 40) LG_[k++] = e;
      LG_.resize(k);
    }
    printf("rows %d verifier bad %d mask %lx log %zu of %zu calls\n", ch.n, bad, EX_.mk, LG_.size(), n0);
    omp_set_num_threads(nt);
    vector<Rw> q;
    double t0 = now();
    int r = extract(*sh, f, q, atoi(a[5]));
    fprintf(stderr, "extraction %.1f s on %d threads\n", (now() - t0) / 1e3, nt);
    long df = 0;
    if (!r)
      for (size_t i = 0; i < q.size(); i++)
        for (int k = 0; k < NSL * 16; k++) df += q[i].w[k] != (i < ch.r.size() ? ch.r[i].w[k] : 0);
    printf("mode %s: extractor %s, words that differ %ld of %zu\n", a[5], r ? "FAILS" : "returns", df, q.size() * NSL * 16);
  }
#endif
  if (md == 't') {
    mk();
    int n = atoi(a[5]);
    vector<double> t;
    double b[8], mn = 1e9, f0;
    vector<u64> pf;
    for (int i = 0; i < n; i++) {
      memset(tmf, 0, 64);
      ch.st.z[1]++;
      double q = now();
      pf = prove(ch);
      q = now() - q;
      if (!i) f0 = q;
      t.push_back(q);
      if (q < mn) mn = q, memcpy(b, tmf, 64);
    }
    std::sort(t.begin(), t.end());
    int bad = gadget(w.hr, w.lo0, in, ch.st, pf, 0);
    fast = 1;
    bad += gadget(w.hr, w.lo0, in, ch.st, pf, 0);
    double q = now();
    bad += gadget(w.hr, w.lo0, in, ch.st, pf, 0);
    {
      u64 h = 0;
      for (auto x : pf) h = h * 31 + x;
      printf("checksum %08x", (u32)(h >> 32 ^ h));
    }
    printf(
        " rows %d: ms (with grinding) cold %.1f min %.1f med %.1f (wit %.1f commit %.1f ties %.1f layers %.1f lin %.1f open %.1f) pf %zu B bits %.2f bad %d check %.1f ms\n",
        ch.n, f0, mn, t[n / 2], b[0], b[1], b[2], b[3], b[4], b[5], 8 * pf.size(), sh->bits, bad, now() - q);
  }
  if (md == 'e')
    for (int i = 0; i < atoi(a[6]); i++) {
      mk();
      auto pf = prove(ch);
      if (!i && getenv("OPS")) ops = fopen(getenv("OPS"), "w");
      gadget(w.hr, w.lo0, in, ch.st, pf, 1, 0, 1);
      if (ops) fclose(ops), ops = 0;
      if (!i) stats("gadget"), printf("verifier: calls %ld\n", own_calls);
      emit(a[5], i, pub);
    }
#include "negatives.h"
#include "census.h"
  return 0;
}
