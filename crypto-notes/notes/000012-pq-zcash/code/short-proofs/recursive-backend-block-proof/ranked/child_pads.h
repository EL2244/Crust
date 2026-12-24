// pads of masked nodes: env DUMP writes the pad graph of the child's verifier, env PADS adds the pad rows of such a
// file
static Fm f1;
typedef array<L, 2> L2;
static void out2(L2 a) {
  out(a[0]);
  out(a[1]);
}
// premise of the merge, tested on the masked child's file: each leaf slot is the pad, power or product row the verifier
// means; mask words are free hints used nowhere else
#define PK(x)                                                                                                          \
  if (!(x)) {                                                                                                          \
    printf("pads of the child differ (%d)\n", __LINE__);                                                               \
    exit(7);                                                                                                           \
  }
static void padck(Pg *P) {
  if (!P->pad[2] && getenv("DUMP")) exit(0);
  PK(P->pad[2] == NLF && P->nx == P->pad[1] + NLF)
  auto w1 = [&](u32 f, int j) {
    PK(P->fo[f + 1] == P->fo[f] + 1) u32 *e = P->ent + 2 * P->fo[f], *a = P->atom + 3 * *e;
    R(i, 128) PK(fu(fm(P->coef[e[1]], P->view[128 * P->phi[2 * a[1] + 1] + i])) == fr((u128)1 << i, j)) return a[2];
  };
  map<u32, u32> df, pw;
  vector<char> fre(P->nword), mk(P->nword), ok(P->ns), mf(P->nform);
  for (u32 *p = P->op; *p; p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5) {
    if (*p == 1 && p[2] == 16 && !~p[3]) fre[p[1]] = 1;
    if (*p == 2 && p[2] == 1 && ~p[3]) df[p[3]] = p[1];
  }
  u32 *X = P->S[3] + P->pad[1];
  auto own = [&](u32 w) {
    u32 l = P->loc[w] & 4095;
    PK(!mk[w] && l >= 20 && l < 52) mk[w] = 1;
    return w;
  };
  for (auto &n : DG)
    if (!n.ty) PK(fre[pw[n.i] = own(w1(X[n.x], 0))]) PK(pw.size() == NP_[1]) for (auto &n : DG) {
        if (n.ty == 1) PK(w1(X[n.x], n.j) == pw[n.i]) if (n.ty == 2) {
            u32 w = own(w1(X[n.x], 0));
            PK(df.count(w)) u32 p = df[w];
            ok[p] = 1;
            PK(p >= P->cls[0] && w1(P->S[0][p], 0) == pw[n.i] && w1(P->S[1][p], 0) == pw[n.j] && w1(P->S[2][p], 0) == w)
          }
      }
  u32 p = P->pad[3];
  ok[p] = 1;
  PK(p >= P->cls[0] && fre[own(w1(P->S[0][p], 0))] && fre[own(w1(P->S[1][p], 0))] && df[own(w1(P->S[2][p], 0))] == p)
  R(f, P->nform)
    for (u32 e = P->fo[f]; e < P->fo[f + 1]; e++) mf[f] |= mk[P->atom[3 * P->ent[2 * e] + 2]];
  R(j, 3)
    R(q, P->ns) PK(ok[q] || !mf[P->S[j][q]]) R(x, P->pad[1]) PK(!mf[P->S[3][x]])
}
static void pads() {
  if (getenv("DUMP")) dump(getenv("DUMP"));
  if (f1.mask && DEL < 0) padck(f1.P[0]);
  if (!getenv("PADS")) return;
  sec = "pads";
  vector<u32> b(1 << 24);
  FILE *g = fopen(getenv("PADS"), "rb");
  if (!g || fread(&b[0], 4, 1 << 24, g) < 5) abort();
  fclose(g);
  long n;
  u32 *d = &b[0], *p = d + 5 + 2 * d[3];
  LV w;
  R(i, d[0] + 2) w.push_back(in());
  w[d[0]] * w[d[0] + 1];
  RR_ = RW.size() - 1;
  if (DEL == 96) az(in());           // control: a word that is no pad is forced to 0
  if (DEL == 97) az(w[0]);           // control: a pad is forced to 0
  if (DEL == 98) az(w[0] + w[d[0]]); // control: a pad equals a factor of the masking product
  XP_.resize(d[2]);
  R(i, 2) p += 1 + 5 * *p;
  R(k, d[4]) {
    if (*p < 3) XP_[p[3]] = fid(*p == 2 ? w[p[1]] * w[p[2]] : frob(w[p[1]], p[2]));
    n = p[4];
    for (p += 5; n--;) p += 2 + 5 * p[1];
  }
}
