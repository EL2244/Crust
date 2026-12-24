// single-word mutation test of sampled calls of steps 0-15 and Sig in the scenario (mock, -DMUT): which checks are the
// only one to fail for some edit, which edits pass
static std::set<int> sole[S_N], anyf[S_N], fr1[S_N], fr0[S_N], rd[S_N];
static int nc[S_N], ln[S_N][2048], cnt_[S_N];
static long nmc_;
static void mut(Sw& p0, O* a, O* b) {
  int id = p0.id;
  if ((id > 15 && id != S_SIG) || cnt_[id]++ % (id == S_SIG ? 4 : 1) || cnt_[id] > (id == S_SIG ? 30 : 9)) return;
  static Sw p;
  static Mo o0, o, c[2];
  p = p0;
  if (mk::run(p, a, b, o0)) return;
  nc[id] = mk::C.nck;
  memcpy(ln[id], mk::LN2, 8192);
  if (a) c[0] = *a;
  if (b) c[1] = *b;
  auto T = [&](int k, Mo* x, Mo* y) {
    nmc_++;
    int e = mk::run(p, x, y, o);
    for (int i : mk::FS_) anyf[id].insert(i);
    if (mk::FS_.size() == 1) sole[id].insert(mk::FS_[0]);
    bool ch = memcmp(&o, &o0, sizeof o);
    if (e || ch) rd[id].insert(k);
    if (!e) (ch ? fr1 : fr0)[id].insert(k);
  };
  Mo *x = a ? c : 0, *y = b ? c + 1 : 0;
  for (int k = 0; k < NWIT + 32; k++) {
    F* w = k < NWIT ? p.w + k : (k - NWIT < 16 ? x : y) ? c[(k - NWIT) / 16].h + (k - NWIT) % 16 : 0;
    if (!w) continue;
    F s = *w;
    for (F v : {s + F1, s - F1, F0, F1 - s, hashF("mut", k), s + fu(1ULL << 62), s + fu(4 * EL)})
      if (v != s) {
        *w = v;
        T(k, x, y);
        if (k < NWIT && !rd[id].count(k) && v == s - F1) break;
      }
    *w = s;
  }
  for (int J = 0; J < 2; J++) {
    if (J ? y : x) {
      c[J].s[0] += F1;
      T(600 + J, x, y);
      c[J].s[0] -= F1;
    }
    Mo *z = J ? y : x, *u = z ? 0 : x ? x : y ? y : &o0;
    T(610 + J, J ? x : u, J ? u : y);
  }
  static F s[8192];
  memcpy(s, o0.s, sizeof s);
  p.s3 = s;
  p.hn = 0;
  s[0] += F1;
  T(602, x, y);
  s[0] -= F1;
  s[4096] += F1;
  T(603, x, y);
}
static void mutrep() {
  auto P = [](const char* t, std::set<int>& s, int lo, int hi) {
    printf(" %s", t);
    int q = -9, r = 0;
    for (int k : s)
      if (k >= lo && k < hi) {
        if (k == q + 1) r = 1;
        else {
          if (r) printf("-%d", q - lo);
          printf(" %d", k - lo);
          r = 0;
        }
        q = k;
      }
    if (r) printf("-%d", q - lo);
    printf(";");
  };
  printf("%ld edits\n", nmc_);
  for (int id = 0; id < S_N; id++)
    if (nc[id]) {
      std::map<int, int> ns, nv;
      for (int i = 0; i < nc[id]; i++)
        if (!anyf[id].count(i)) nv[ln[id][i]]++;
        else if (!sole[id].count(i)) ns[ln[id][i]]++;
      printf("step %d: %d checks, %zu sole; only with others:", id, nc[id], sole[id].size());
      for (auto& x : ns) printf(" L%dx%d", x.first, x.second);
      printf("; never:");
      for (auto& x : nv) printf(" L%dx%d", x.first, x.second);
      printf("\n  pass+change");
      P("wit", fr1[id], 0, NWIT);
      P("h0", fr1[id], NWIT, NWIT + 16);
      P("h1", fr1[id], NWIT + 16, NWIT + 32);
      P("set/arity", fr1[id], 600, 620);
      std::set<int> u;
      for (int k : fr0[id])
        if (!rd[id].count(k)) u.insert(k);
      printf("\n  never read");
      P("h0", u, NWIT, NWIT + 16);
      P("h1", u, NWIT + 16, NWIT + 32);
      P("set/arity", u, 600, 620);
      puts("");
    }
}
