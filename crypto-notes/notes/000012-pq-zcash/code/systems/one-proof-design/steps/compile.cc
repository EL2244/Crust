// Compiles the programs of the steps above a batch.
//   compile m|v|c|p|b out.pg child          merge, check outside circuits (the same text), cut, product, block proof
//   compile l out.pg merge batch            list step over the lists under a merge of batches
//   compile j out.pg merge list             join
//   compile t out.pg child low [a.pg ...]   product at the top of a class, with room for low tables of lower programs;
//                                           padded to the common shape of the listed first drafts
//   compile u out.pg class ...              universal step over up to four classes
//   compile s|k|h ...                       the programs of history.h
// A child is a format file. A run reads gamma first where the program has it, then its hidden words and the children in
// the order of the code below. DUMP and PADS carry the pads of the block proof (child_pads.h).
#include "builder.h"
#ifdef HOOKS // tests: SCALE=c multiplies the checks by c, keeping their terms if c is 0; ZERO=k drops residual k of a masked child
static void scaled(PV p, L c) {
  if (getenv("SCALE") && sec != "tr") {
    u128 s = atoi(getenv("SCALE"));
    for (auto &t : c) t.c = mu(t.c, s);
    for (auto &x : p)
      for (auto &t : x.first) t.c = mu(t.c, s);
  }
  static long k;
  size_t n = RES.size();
  az(p, c);
  if (RES.size() > n && getenv("ZERO") && k++ == atoi(getenv("ZERO"))) RES.back() = L();
}
static void scaled(L c) { scaled({}, c); }
#define az scaled
#endif
#include "node_verifier.h"
#include "batch_verifier.h"
#include "child_pads.h"
#include "tags.h"
static Fm f2, cl[4];
static L2 GA;
static void gamma_in(int n = 2) {
  NCOM = n;
  R(i, n) nw(PUB | NPUB++);
  R(i, n) in(16, 0, 1 + i);
  GA = {Wd(1), Wd(2)};
}
static L2 mul(const L2 &a, const L2 &b) {
  return {dot({{a[0], b[0]}, {sc(a[1], OMEGA), b[1]}}), dot({{a[0], b[1]}, {a[1], b[0] + b[1]}})};
}
// x if the bit is set, else 1
static L2 under(const L &b, const L2 &x) { return {dot({{b, x[0] + 1}}, 1), b * x[1]}; }
static LV bits(long n) {
  LV w;
  R(i, (n + 127) / 128) w.push_back(in());
  return w;
}
static L2 times(L2 pi, const LV &w, long i, const L2 &x) {
  L b = DEL == 60 ? in() : bit(w[i / 128], i % 128);
  return mul(pi, under(b, x));
}
static L2 cutlist(L2 pi, const LV &w, long o, const L *s, long n) {
  R(i, n) pi = times(pi, w, o + i, {GA[0] + s[2 * i], GA[1] + s[2 * i + 1]});
  return pi;
}
static L2 hashed(LV w, const LV &x, int tag) {
  if (DEL == 61) w.clear();
  w.insert(w.end(), x.begin(), x.end());
  return dig(w, tag);
}
static void child(Fm &f, const char *s) {
  fm_load(&f, s);
  ty_of(TY.c + TY.n++, &f);
  R(i, TMAX)
    if (f.low[i]) {
      if (LOW[i] && memcmp(LOW[i]->dg, f.low[i]->dg, 32)) puts("type: table id names two programs"), exit(10);
      LOW[i] = f.low[i];
    }
}
// multiplies n fingerprints under bits and hashes the bits with the values cd; run k's are at s[st k], s[st k + 2]
static void product(const L *s, long n, int st, int tag) {
  sec = "product";
  LV w = bits(n), c;
  L2 pi = {1, 0};
  R(k, n) c.insert(c.end(), s + st * k, s + st * k + 2), pi = times(pi, w, k, {s[st * k + 2], s[st * k + 3]});
  out2(hashed(w, c, tag));
  out2(pi);
}
// the top of a class lists its claims in one order: gate tables, then nl tables of lower programs (or stand-ins)
struct Vt : Vf {
  int nl;
  Vt(Fm &f, int nl) : Vf(f), nl(nl) {}
  void first(TV tv, array<u32, 8> &F_) {
    int n = 0;
    if (!tv) {
      array<u32, 8> z;
      R(i, 8) z[i] = fac(i, {0});
      R(i, TP + nl) defer(0, z);
      return;
    }
    set<int> s;
    R(i, f.P[0]->nclm) s.insert(f.P[0]->clm[i].tab);
    R(t, TP) tv(t);
    for (int t : s)
      if (t >= TP) tv(t), n++;
    if (n > nl) abort();
    for (; n < nl; n++) defer(0, F_);
  }
};
// pads this program to the least shape that holds all drafts: two claims share a factor only if they do in every draft
static void unify(int n, char **v) {
  vector<Pg *> q;
  R(i, n) q.push_back(pg_load(v[i]));
  map<vector<u32>, u32> id;
  vector<Fac> fa;
  vector<vector<u32>> ff;
  R(c, CL_.size())
    R(g, 8) {
      vector<u32> k{(u32)g};
      u32 len = 0;
      for (auto P : q) {
        if (P->nclm != CL_.size()) puts("the drafts do not hold this program"), exit(10);
        u32 x = P->clm[c].fac[g];
        k.push_back(x);
        if (~x) len = max(len, P->fac[x].len);
      }
      u32 &x = CL_[c].fac[g];
      vector<u32> y = ~x ? FF[x] : vector<u32>{fid(1)};
      if (len ? y.size() > len : ~x) puts("the drafts do not hold this program"), exit(10);
      if (!len) continue;
      y.resize(len);
      auto r = id.emplace(k, fa.size());
      if (r.second) fa.push_back({(u32)g, 0, len}), ff.push_back(y);
      if (ff[x = r.first->second] != y) puts("the drafts do not hold this program"), exit(10);
    }
  FA = fa;
  FF = ff;
  for (auto P : q) {
    PADC = max(PADC, P->C);
    HMIN = max(HMIN, P->H);
    R(s, 13) PADS[s] = max(PADS[s], (s ? P->cls[s - 1] : P->ns - 1) - P->cls[s]);
  }
}
// Lemma B10: one verifier for formats of one shape, under selectors eta
struct Vu : Vf {
  int n;
  LV et;
  Vu(int n, LV e, LV last = {}) : Vf(cl[0]), n(n), et(e) { // last: the digest of the last format, if it is an input
    k0 = k1 = 0;
    if (last.size()) k0 = et[n - 1] * last[0], k1 = et[n - 1] * last[1];
    R(i, n - !!last.size()) k0 += sc(et[i], fu(*(__m128i_u *)cl[i].fd)), k1 += sc(et[i], fu(*(__m128i_u *)(cl[i].fd + 4)));
    st[0] = k0 = cm(k0);
    st[1] = k1 = cm(k1);
    Pg *P = f.P[0];
    R(i, n) {
      Pg *Q = cl[i].P[0];
      if (Q->C != P->C || Q->H != P->H || Q->sp != P->sp || Q->ns != P->ns || Q->nx != P->nx || Q->npub != P->npub ||
          Q->nclm != P->nclm || Q->nfac != P->nfac || Q->voff != P->voff || memcmp(Q->cls, P->cls, 88 + 4) ||
          memcmp(Q->fac, P->fac, 12 * P->nfac) || cl[i].pl != f.pl)
        puts("classes differ in shape"), exit(10);
      R(c, P->nclm)
        if (memcmp(Q->clm[c].fac, P->clm[c].fac, 32)) puts("classes differ in claims"), exit(10);
    }
  }
  L mix(function<int(int)> t, TV tv) {
    map<int, L> w;
    R(i, n) w[t(i)] += et[i];
    if (w.size() == 1) return tv(t(0));
    PV p;
    for (auto &x : w) p.push_back({x.second, tv(x.first)});
    return dot(p);
  }
  L look(int c, TV tv) {
    return mix([&](int i) { return DEL == 62 ? f.P[0]->clm[c].tab : cl[i].P[0]->clm[c].tab; }, tv);
  }
  L own(int k) {
    return mix([&](int i) { return cl[i].tab[0]; }, [&](int t) { return defer(t, FL[0]); });
  }
  LV cfv(int l, const LV &oo) {
    vector<LV> c;
    LV o;
    Pg *P = f.P[0];
    R(i, n) f.P[0] = cl[i].P[0], c.push_back(Vf::cfv(l, oo)), f.P[0] = P;
    map<vector<u32>, L> mm;
    R(y, 128) {
      vector<u32> k;
      PV p;
      R(i, n) k.push_back(fid(c[i][y])), p.push_back({et[i], c[i][y]});
      if (!mm.count(k)) mm[k] = count(k.begin(), k.end(), k[0]) == n ? c[0][y] : dot(p);
      o.push_back(mm[k]);
    }
    return o;
  }
};
#include "history.h"
int main(int c, char **v) {
  dsl_init();
  vf_init();
  fid(1);
  int k = *v[1];
  TY.k = k == 't' ? 'p' : k == 's' ? 'v' : k;
#ifdef HOOKS // tests: HIDE keeps a deleted check out of the record, XOFF=n moves the claims' forms up by n slots
  TY.z[0] = getenv("HIDE") ? 0 : getenv("ZERO") ? 99 : DEL + 1;
  if (getenv("XOFF")) XF.resize(atoi(getenv("XOFF")));
#endif
  if (k == 'u')
    R(i, c - 3) child(cl[i], v[3 + i]);
  else
    child(f1, v[3]);
  if (k == 'j') child(f2, v[4]);
  if (!strchr("skh", k)) ty_set(&TY);
  Fm &f = k == 'u' ? *cl : f1;
  if (k == 'm' || k == 'v') {
    Vf &a = f.P[0] ? *new Vf(f) : *new Vk(f, f.sh);
    a.run();
    out2(a.D);
  }
  if (k == 'c') {
    gamma_in();
    long n = f.ns / 2;
    LV w = bits(n);
    Vf &a = f.P[0] ? *new Vf(f) : *new Vk(f, f.sh); // a batch, in a well-typed registry
    a.run();
    sec = "cut";
    out2(hashed(w, {a.D[0], a.D[1]}, TAG_CUT));
    out2(cutlist({1, 0}, w, 0, &a.S[0], n));
  }
  if (k == 'p' || k == 't') {
    gamma_in();
    Vf &a = k == 't' ? *new Vt(f, atoi(v[4])) : *new Vf(f);
    a.run(DEL == 63 ? LV{} : LV{GA[0], GA[1]});
    product(&a.S[2], 1 << f.g, 4, TAG_PRODUCT);
    if (c > 5) unify(c - 5, v + 5);
  }
  if (k == 'l') {
    fm_load(&f2, v[4]);
    if (memcmp(f.P[0]->ty->c->fd, f2.fd, 32)) puts("type: the merge reads another batch"), exit(10);
    gamma_in();
    long n = f2.ns / 2, m = 1 << f.g;
    LV w = bits(n * m), d;
    L2 pi = {1, 0};
    R(j, m) {
      LV s;
      sec = "lists";
      R(i, 2 * n) s.push_back(in());
      for (auto &x : dig(s, f2.rank)) d.push_back(x);
      sec = "cut";
      pi = cutlist(pi, w, n * j, &s[0], n);
    }
    L2 D = dig(d, f.rank);
    out2(hashed(w, {D[0], D[1]}, TAG_LIST));
    out2(pi);
    out2(D);
    memset(LOW, 0, sizeof LOW);
  }
  if (k == 'j') {
    gamma_in();
    Vf a(f1);
    a.run();
    LV s{GA[0], GA[1]};
    R(i, 1 << f.g) {
      R(j, 4) s.push_back(in());
      R(j, 2) s.push_back(DEL == 64 ? in() : a.S[2 * i + j]);
    }
    Vf b(f2);
    b.run(s);
    product(&s[2], 1 << f.g, 6, TAG_PRODUCT);
  }
  if (k == 'u') {
    gamma_in();
    int n = c - 3;
    LV e;
    L s;
    R(i, n) {
      e.push_back(in());
      if (i) CK(65, {{e[i], s}}, 0);
      s += e[i];
    }
    CK(68, s + 1);
    Vu a(n, e);
    a.run({GA[0], GA[1]});
    product(&a.S[2], 1, 4, TAG_PART);
  }
  if (k == 'b') {
    gamma_in(B_WORDS);
    LV s, x, cd;
    R(i, SALT_WORDS) s.push_back(in());
    Vf a(f);
    a.run({GA[0], GA[1]});
    sec = "close";
    L2 pi = {a.S[4], a.S[5]};
    R(i, 1 << f.g) {
      cd.insert(cd.end(), &a.S[2 + 4 * i], &a.S[4 + 4 * i]);
      if (i) pi = mul(pi, {a.S[4 + 4 * i], a.S[5 + 4 * i]});
    }
    L2 d = dig(cd, TAG_TOP);
    x = s;
    R(i, 2) {
      PV p;
      R(j, SALT_WORDS) p.push_back({Wd(1 + B_KEY + i + j), s[j]});
      x.push_back(dot(p, d[i] + Wd(1 + B_SHIFT + i)));
    }
    d = dig(x, TAG_COMMIT);
    R(i, 2) {
      CK(66, d[i] + Wd(1 + B_CM + i));
      CK(67, pi[i] + Wd(1 + B_PI + i));
    }
  }
  if (strchr("skh", k)) history(k, c, v);
  ty_set(&TY);
  if (RES.size()) abort(); // every residual of a masked child has been merged
  pads();
  memcpy(CFD, f.fd, 32);
  Pg q = {};
  q.ty = &TY;
  memcpy(q.pad + 4, CFD, 32);
  ty_walk(&q, LOW);
  finish(v[2], 9, f.rank + 1);
}
