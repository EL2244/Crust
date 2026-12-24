// The circuits that spare the wallet the circuit tables (U and W), the probe with which the server reads the tables'
// values, and the levels of an epoch's tie (D, G and Y). Included by levels.h.
enum { S_RANK = 6 };
static const TLayout &list_layout() { return getenv("SMALL_LIST") ? SMALL_LIST : LIST; }
static map<int, int> numbering(Fm &f) { // program tables on which a step passes claims upward, in rising order
  map<int, int> n;
  R(i, f.P[0]->nclm) if (f.P[0]->clm[i].tab >= TP) n[f.P[0]->clm[i].tab];
  int k = 0;
  for (auto &x : n) x.second = k++;
  if (k > NT - 2) abort();
  return n;
}
struct Probe : Vf {
  map<int, int> number;
  LV val;
  Probe(Fm &f) : Vf(f), number(numbering(f)), val(NT - 1) {}
  L look(int i, TV tv) { int t = f.P[0]->clm[i].tab; return t < TP ? tv(t) : val[number[t]] = tv(t); }
  L own(int k) { return val[NT - 2] = Vf::own(k); }
};
static void probe() { // 15 values, the last on the program's own table, then the two points
  Probe a(ch[0]);
  a.run();
  put(a.val), put(flat_point(a.APT)), put(flat_point(a.OPT));
}
// pads this program to the least shape that holds all drafts, as the one-proof design does for its classes, and also
// gives each kind of hash call the same number of places
static void pad_to(int n, char **v) {
  vector<Pg *> q;
  R(i, n) q.push_back(pg_load(v[i]));
  map<vector<u32>, u32> id;
  vector<Fac> fa;
  vector<vector<u32>> ff;
  R(c, CL_.size()) R(g, 8) {
    vector<u32> k{(u32)g};
    u32 len = 0, &x = CL_[c].fac[g];
    for (auto P : q) {
      if (P->nclm != CL_.size() || P->clm[c].tab != CL_[c].tab) puts("drafts differ in claims"), exit(10);
      k.push_back(P->clm[c].fac[g]);
      if (~k.back()) len = max(len, P->fac[k.back()].len);
    }
    if (!len) continue;
    auto r = id.emplace(k, fa.size());
    if (r.second) fa.push_back({(u32)g, 0, len}), ff.push_back(~x ? FF[x] : vector<u32>{fid(1)}), ff.back().resize(len);
    x = r.first->second;
  }
  FA = fa, FF = ff;
  map<array<u32, 4>, long> want, have;
  for (auto &c : CA) have[c.ct]++;
  for (auto P : q) {
    map<array<u32, 4>, long> m;
    R(i, 128 * P->C) if (P->ct[8 * i]) m[*(array<u32, 4> *)(P->ct + 8 * i + 4)] += 8;
    for (auto &x : m) want[x.first] = max(want[x.first], x.second);
  }
  long most = 0;
  for (auto &x : want) {
    L a[6];
    for (long i = have[x.first]; i < x.second; i++) call(x.first[0], a, x.first[1], x.first[2], x.first[3]);
    most += x.second;
  }
  for (auto P : q) {
    PADH = max(PADH, P->H);
    R(s, 13) PADS[s] = max(PADS[s], (s ? P->cls[s - 1] : P->ns - 1 + 6 * u32(most - P->ncall)) - P->cls[s]);
  }
}
static void U(int n, char **drafts) { // reads 15 values, then V1 with its statement
  LV val;
  R(i, NT - 1) val.push_back(in());
  Trusting a(ch[0], numbering(ch[0]), NT - 2, val);
  a.run();
  if (a.S.size() != 2) abort();
  sec = "export";
  for (auto p : {a.APT, a.OPT}) for (auto &x : flat_point(p)) val.push_back(x);
  put(a.S), out2(chain(cFOLD, val));
  printf("numbering");
  for (auto &x : a.number) printf(" %d", x.first);
  puts("");
  if (n) pad_to(n, drafts);
}
// reads pub, the entry (4 words), what U hashed, the value of U's table, V2 and S. file is the format of any padded U
static void W_(const char *file) {
  static Fm f, s = tables_format(list_layout(), S_RANK);
  fm_load(&f, file);
  LV p, x;
  R(i, 6) p.push_back(in());
  R(i, NT + 2 * PB_) x.push_back(in());
  L2 h = DELETED(70) ? L2{in(), in()} : chain(cFOLD, LV(&x[0], &x.back()));
  LV val(&x[0], &x[NT - 1]);
  val.push_back(x.back());
  Trusting a(f, {}, NT - 1, val);
  a.st[0] = a.k0 = p[2], a.st[1] = a.k1 = p[3];
  a.run({p[0], p[1], h[0], h[1]});
  Vf t(s);
  tables_verify(t, list_layout(), {p[4], p[5]}, {LV(&x[NT - 1], &x[NT - 1 + PB_]), LV(&x[NT - 1 + PB_], &x.back()), flat_point(a.OPT)}, val);
  sec = "export";
  out2(chain(cFOLD, p));
}
static const EShape *ES;
static void D() { // verifies one link of Files
  static Fm f;
  files_fd(*ES, f.fd), f.rank = 1;
  L d0 = in(), d1 = in(), rw = in();
  LinkVerifier v(Layout(files_slice(*ES, 0)), f);
  v.run({d0, d1}, rw);
  sec = "export";
  LV w = v.points;
  w.insert(w.end(), v.values.begin(), v.values.end());
  put({d0, d1, rw, v.value}), out2(chain(cFOLD, w)), put(v.r);
}
static int kwords(const EShape &s) { return 3 + (2 << (s.m0() & 1)); } // digest, floor(size / 3), top
static void G_() { // verifies K; exports its statement, the shares, and the challenge and value for the prefixes
  const EShape &s = *ES;
  static Fm f = epoch_format(s);
  int n = kwords(s), np = 5 + s.lgR;
  LV x, top(8);
  R(i, n + np * s.slices()) x.push_back(in());
  copy(&x[3], &x[n], &top[n - 3]);
  vector<LV> pt;
  R(j, s.slices()) pt.push_back(LV(&x[n + np * j], &x[0] + n + np * j + np));
  Vf t(f);
  EpochV k(t, s, CHAINID, {x[0], x[1]}, x[2], top, pt);
  put(x), put(k.share), put({k.th, k.value});
}
// Y's public input hashes K's digest, size and top, the challenge and value for the prefixes, and for each slice the
// digest of its statement, the row count and the digest of the wallet's words
static void Y() {
  const EShape &s = *ES;
  int n = kwords(s), np = 5 + s.lgR, sl = s.slices();
  LV d = verify(0), k = verify(1), p(&k[0], &k[n]);
  add(p, &k[n + np * sl + sl], 2);
  R(j, sl) {
    const L *y = &d[j * (6 + np)];
    add(p, y, 3), add(p, y + 4, 2);
    MUST(71, y[3] + k[n + np * sl + j]);
    same(72, y + 6, &k[n + np * j], np);
  }
  out2(chain(cFOLD, p));
}
