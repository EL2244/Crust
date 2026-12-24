// layout.cpp: places, rows and tables of the four-child node against its op list; rank of the view.  layout layers
#include <array>
#include <string>
#include <set>
#include "extractor.h"
static int kindof(int s) { return s == 0 ? -1 : (s - 1) % 5; }
static int slotof(int s) { return s == 0 ? -1 : (s - 1) / 5; }
static int rankK(vector<VK> &m) {
  int r = 0, nc = m[0].size();
  for (int c = 0; c < nc && r < (int)m.size(); c++) {
    int p = r;
    while (p < (int)m.size() && !m[p][c]) p++;
    if (p == (int)m.size()) continue;
    std::swap(m[p], m[r]);
    K iv = inv(m[r][c]);
    pool.run(pool.n, [&](int id, int) {
      for (int i = r + 1 + id; i < (int)m.size(); i += pool.n)
        if (m[i][c]) axpy(&m[i][c & ~3], mul(m[i][c], iv), &m[r][c & ~3], nc - (c & ~3));
    });
    r++;
  }
  return r;
}
int main(int c, char **v) {
  if (c != 2) DIE("layout layers");
  P.nl = atoi(v[1]);
  setup(2, 0);
  shape();
  auto &p = PN;
  auto &t = TB;
  std::map<u32, vector<u32>> at;
  for (u32 i = 0; i < p.nv; i++) at[t.pos[i]].push_back(i);
  int shared = 0, bad = 0;
  std::set<u32> sh;
  for (auto &e : at) {
    if ((e.first & 15) >= 10 || (e.first >> 4) >= (u32)P.kd) bad++;
    if (e.second.size() > 1) {
      shared++;
      sh.insert(e.first);
      std::set<int> ks;
      for (u32 x : e.second) {
        int s = p.own[x];
        if (kindof(s) < 1 || slotof(s) != slotof(p.own[e.second[0]]) || !ks.insert(s).second || p.res[x]) bad++;
      }
    }
  }
  printf("1 vars %u places %zu shared %d bad %d\n", p.nv, at.size(), shared, bad);
  {
    int b = 0;
    for (int u = 0; u < 1280; u++) b += at.count(P.plane(NS, u / 10, u % 10));
    printf("mask plane places with a var %d\n", b);
  }
  int b2 = 0;
  std::map<std::pair<int, int>, int> cross;
  for (auto &o : p.ops)
    if (o.t == DEF || o.t == CHK) {
      vector<u32> r;
      for (u32 e = o.e0; e < o.e1; e++) r.push_back(p.en[e].a), r.push_back(p.en[e].b);
      if (o.t == DEF) r.push_back(o.v);
      for (u32 x : r) {
        if (p.own[x] != o.sec) cross[{o.sec, p.own[x]}]++;
        if (kindof(o.sec) < 1 && sh.count(t.pos[x])) b2++;
      }
    }
  printf("2 class-0 reads of shared places %d; cross:", b2);
  for (auto &e : cross) printf(" (%d,%d)x%d", e.first.first, e.first.second, e.second);
  puts("");
  std::map<u32, int> ci, co;
  {
    int b = 0, two = 0;
    for (int i = 0; i < P.n1 * P.G; i++) {
      for (int j = 0; j < 10; j++) ci[P.cell(i % P.n1, i / P.n1, j)] = i;
      int J = P.wide(i / P.n1) ? 8 : 2;
      for (int j = 0; j < J; j++) {
        if (t.ce[i].y[j] == NO) b++;
        if (!co.insert({t.ce[i].y[j], i}).second) two += !j;
      }
    }
    std::set<u32> in, ou;
    for (auto &a : p.calls) {
      for (int j = 0; j < 10; j++) {
        if (!in.insert(a.x[j]).second) b++;
        if (t.pos[a.x[j]] != P.cell(a.cell % P.n1, a.cell / P.n1, j)) b++;
      }
      for (int j = 0; j < a.J; j++) {
        ou.insert(a.y[j]);
        if (t.pos[a.y[j]] != t.ce[a.cell].y[j]) b++;
      }
      int k = kindof(a.sec);
      if (t.ce[a.cell].tag[k < 0 ? 0 : k] != a.tag || t.ce[a.cell].c != slotof(a.sec)) b++;
      if (a.J != (P.wide(a.cell / P.n1) ? 8 : 2)) b++;
    }
    for (u32 i = 0; i < p.nv; i++) {
      if (ci.count(t.pos[i]) && !in.count(i)) b++;
      if (co.count(t.pos[i]) && !ou.count(i)) b++;
    }
    printf("3 cell faults %d, cells sharing an output place %d (free %d)\n", b, two, t.nfree);
    std::map<int, std::map<u32, int>> g;
    for (int i = 0; i < P.n1 * P.G; i++)
      if (t.ce[i].c < 0) g[i / P.n1][t.ce[i].tag[0]]++;
    for (auto &e : g) {
      printf(" group %d:", e.first);
      for (auto &f : e.second) printf(" %x*%d", f.first, f.second);
      puts("");
    }
  }
  {
    int b = 0, n = 0, tc = 0;
    std::set<u32> al;
    auto ck = [&](u32 q) {
      n++;
      b += sh.count(q);
      al.insert(q);
    };
    for (int c = 0; c < NS; c++) {
      for (int j = 0; j < 8; j++) ck(t.Y[c][j]);
      for (int k = 0; k < 4; k++) ck(t.mk[c][k]), ck(P.flagp(c, k));
      ck(t.pp[c]);
    }
    for (int c = 0; c <= NS; c++)
      for (int j = 0; j < 32; j++) ck(t.Zt[c][j]);
    for (int c = 0; c < P.NN; c++)
      for (int j = 0; j < P.NT; j++) ck(t.T[c][j]), tc += ci.count(t.T[c][j]) + co.count(t.T[c][j]);
    for (int c = 0; c < 2 * NS; c++) ck(t.val[c]), tc += ci.count(t.val[c]) + co.count(t.val[c]);
    for (int i = 0; i < 11; i++) ck(t.pub[i]);
    for (auto &d : t.dset) {
      if (d.top != NO) ck(d.top);
      for (int l = 0; l < d.nl; l++)
        for (int i = 1; i < 5; i++) ck(d.o[l][i]);
    }
    printf("4 claim places %d distinct %zu shared %d; T, v on cells %d\n", n, al.size(), b, tc);
  }
  {
    std::map<u32, std::string> m;
    for (int c = 0; c < NS; c++)
      for (int k = 0; k < 4; k++) m[t.mk[c][k]] = "m";
    m[t.pos[p.ub]] = "ub";
    for (int i = 0; i < 32; i++) m[t.Zt[NS][i]] = "Ztmask";
    for (int i = 0; i < P.NT; i++) m[t.T[2 * NS][i]] = "Tmask";
    for (int n = 0; n < 2 * NS; n++) {
      for (int i = 0; i < P.NT; i++) m[t.T[n][i]] = "T";
      m[t.val[n]] = "v";
    }
    for (auto &a : p.calls)
      if (a.cls == -5 || a.cls == -3) {
        for (int j = 0; j < a.J; j++) m[t.pos[a.y[j]]] = "dummyY";
        for (u32 x : a.x) m[t.pos[x]] = "dummyX";
      }
    std::map<std::string, int> n;
    for (u32 s = 0; s < NS * t.HS; s++)
      if (t.spos[s] != NO && m.count(t.spos[s])) n["slot:" + m[t.spos[s]]]++;
    for (u32 r = 0; r < t.nrows; r++)
      for (int c = 0; c < (t.rc[r] < 5 ? NS : 1); c++)
        for (u32 g = t.rp[r]; g < t.rp[r + 1]; g++) {
          u32 q = t.spos[t.gs[g] + c * t.HS];
          auto cl = std::to_string(t.rc[r]);
          if (m.count(q)) n["B:" + m[q] + cl]++;
          for (u32 i = t.g1[g]; i < t.g1[g + 1]; i++)
            if (m.count(t.p1[i] ^ c * P.flip())) n["A:" + m[t.p1[i] ^ c * P.flip()] + cl]++;
          for (u32 i = t.gk[g]; i < t.gk[g + 1]; i++)
            if (m.count(t.pk[i] ^ c * P.flip())) n["A:" + m[t.pk[i] ^ c * P.flip()] + cl]++;
        }
    printf("5 uses:");
    for (auto &e : n) printf(" %s x%d;", e.first.c_str(), e.second);
    puts("");
  }
  {
    std::set<u32> z, k;
    int b = 0;
    u32 mx[6] = {};
    for (u32 r = 0; r < t.nrows; r++) {
      int cl = t.rc[r];
      mx[cl] = std::max(mx[cl], (u32)t.ri[r]);
      for (int c = 0; c < (cl < 5 ? NS : 1); c++) {
        u32 i = t.ri[r] + c * t.HR;
        if (cl == 0 || cl == 5) {
          if (!z.insert(i).second) b++;
        } else
          k.insert(i);
      }
    }
    for (u32 i : z) b += k.count(i) || i % t.HR == 0 || i >= 1u << 17;
    printf("6 row clashes %d; max row %u %u %u %u %u %u\n", b, mx[0], mx[1], mx[2], mx[3], mx[4], mx[5]);
  }
  {
    int diff = 0, n = 0;
    for (int it = 0; it < 25; it++) {
      VK W((size_t)P.kd << 4), x(p.nv);
      for (auto &w : W) w = rk();
      int kk[4] = {it % 5, it / 5, (it % 5 + it / 5) % 5, (it % 5 + 2 * (it / 5)) % 5};
      for (int c = 0; c < NS; c++) {
        for (int k = 1; k < 5; k++) W[P.flagp(c, k - 1)] = k == kk[c];
        W[t.pos[p.unit[1 + 5 * c]]] = 1;
      }
      W[t.pub[0]] = 1;
      for (u32 i = 0; i < p.nv; i++) x[i] = W[t.pos[i]];
      std::multiset<K> A, B;
      for (auto &o : p.ops)
        if ((o.t == DEF || o.t == CHK) && p.on(o.sec, x.data()))
          A.insert(p.ev(o, x.data()) ^ (o.t == DEF ? x[o.v] : 0));
      for (u32 r = 0; r < t.nrows; r++)
        for (int c = 0; c < (t.rc[r] < 5 ? NS : 1); c++)
          if (t.fl(c, t.rc[r], W.data())) {
            Acc s;
            for (u32 g = t.rp[r]; g < t.rp[r + 1]; g++)
              s.mac(t.in(t, g, c * P.flip(), W.data()), W[t.spos[t.gs[g] + c * t.HS]]);
            B.insert(s.get());
          }
      diff += A != B;
      n += A.size();
    }
    printf("7 table vs ops: %d of 25 kind 4-tuples (all pairs) differ (%d rows)\n", diff, n);
  }
  {
    vector<u8> u(p.nv, 0);
    for (auto &o : p.ops)
      if (o.t == DEF || o.t == CHK)
        for (u32 e = o.e0; e < o.e1; e++) u[p.en[e].a] = u[p.en[e].b] = 1;
    for (auto &a : p.calls)
      for (u32 x : a.x) u[x] |= 2;
    std::map<std::pair<int, int>, int> n;
    for (auto &o : p.ops)
      if (o.sec < 6) {
        int w = o.t == IN || o.t == FREE || o.t == QS || o.t == DEF ? 1
                : o.t == INB                                        ? o.e0
                : o.t == BITS                                       ? 128
                : o.t == PLACE                                      ? 10
                : o.t == CALL                                       ? 2
                                                                    : 0;
        for (int i = 0; i < w; i++)
          if (!u[o.v + i]) {
            n[{o.sec, o.t}]++;
            if (o.t == CALL && i == 0) printf("unused call %x sec %d; ", p.calls[o.x].tag, o.sec);
          }
      }
    for (auto &e : n) printf("unread sec %d op %d x%d; ", e.first.first, e.first.second, e.second);
    puts("");
  }
  {
    vector<u8> pad(p.nv, 0);
    for (auto &o : p.ops)
      if (o.t == DEF && o.fam == F_PAD) pad[o.v] = 1;
    std::map<u32, std::map<std::string, int>> m;
    for (auto &a : p.calls)
      if (a.tag < 0x80000000u && a.sec < 6) {
        std::string s;
        for (u32 x : a.x) s += pad[x] ? '0' : 'x';
        m[a.tag][s]++;
      }
    for (auto &e : m)
      if (e.second.size() > 1 || (e.first & 0x3fff) < 64 || (e.first >= H_VS && e.first < S_F)) {
        printf("%x", e.first);
        for (auto &f : e.second) printf(" %s*%d", f.first.c_str(), f.second);
        printf("; ");
      }
    puts("");
    std::map<u32, int> tg;
    int dup = 0;
    u32 lo = ~0u, hi = 0;
    for (auto &a : p.calls)
      if (a.sec == 2) {
        dup += tg[a.tag]++ > 0;
        lo = std::min(lo, a.tag);
        hi = std::max(hi, a.tag);
      }
    printf("8 verifier types %zu repeated %d range %x %x; chain calls %d\n", tg.size(), dup, lo, hi,
           (int)std::count_if(tg.begin(), tg.end(), [](auto &e) { return e.first >> 28 == 8; }));
  }
  // DIG: what each word is
  {
    std::map<u32, const Op *> df;
    for (auto &o : p.ops)
      if (o.t == DEF || o.t == FREE || o.t == CALL) df[o.v] = &o;
    for (auto &a : p.calls)
      if (a.tag >= TA_DIG && a.tag < TA_SEED || a.tag == TA_COIN) {
        printf("DIG %x:", a.tag);
        for (u32 x : a.x) {
          u32 y = x;
          const Op *o = df.count(y) ? df[y] : 0;
          while (o && o->t == DEF && o->fam == F_COPY) y = p.en[o->e0].a, o = df.count(y) ? df[y] : 0;
          if (!o)
            printf(" w%u", y);
          else if (o->t == FREE)
            printf(" salt");
          else if (o->t == CALL)
            printf(" out(%x)", p.calls[o->x].tag);
          else if (o->fam == F_PAD)
            printf(" 0");
          else if (o->fam == F_REC)
            printf(" bits%u", o->e1 - o->e0);
          else {
            u32 e = p.en[o->e0].a, f = p.en[o->e0].b;
            int c = slotof(p.own[e]);
            u32 X = p.v0[c] + 12;
            if (e < X) std::swap(e, f);
            printf(" %s%d.%u", o->e1 - o->e0 == 1 ? "name" : "item", c, e - X);
          }
        }
        puts("");
      }
  }
  {
    K a[64], b[64], q[64];
    for (int i = 0; i < P.NT; i++) a[i] = rk(), b[i] = rk();
    K val[64];
    for (int i = 0; i < 64; i++) {
      for (int j = 0; j < P.NT; j++) q[j] = a[j] ^ mul(om(i), b[j]);
      val[i] = psi1(q);
    }
    ifft(val, 1, 6, 0);
    int d = 63;
    while (d && !val[d]) d--;
    printf("9 deg Psi %d\n", d);
  }
  {
    K T_[64];
    for (int i = 0; i < P.NT; i++) T_[i] = rk();
    static Ctx<K> cx;
    cx.set(T_);
    VK S(1 << 16, 0), A((size_t)P.kd << 4, 0);
    for (u32 s = 0; s < 1 << 16; s++)
      if (t.spos[s] != NO) S[s] = cx.la(s);
    wvec(t, cx, S.data(), A.data());
    const K *z = T_ + P.NT - 18;
    VK e(1 << 18);
    mono(e.data(), z, 18);
    Acc s;
    for (size_t q = 0; q < A.size(); q++) s.mac(A[q], e[~q & 0x3ffff]);
    printf("10 Psi = <A,z>: %d\n", s.get() == psi1(T_));
    int ok = 1;
    for (int n = 0; n < P.RN; n++) {
      K sv[20];
      svals(om(n), 20, sv);
      cx.ax2(sv);
      for (int r = 0; r < P.R2; r++) ok &= cx.Lb[r] == (K)(n == P.node(r) || (P.dbl(r) && n == P.node(r) + 1));
    }
    K rat[2][2];
    for (int k = 0; k < 2; k++) {
      K r = rk(), sv[20];
      svals(r, 20, sv);
      cx.ax2(sv);
      for (int h = 0; h < 2; h++) {
        int b = h ? P.R2 - 1 : P.G - 1;
        K pr = 1;
        for (int n = 0; n < P.RN; n++)
          if (n / 2 != P.node(b) / 2) pr = mul(pr, r ^ om(n));
        rat[h][k] = mul(cx.Lb[b], inv(pr));
      }
    }
    printf("11 L' is the indicator on nodes %d; doubled rows = const x product %d %d\n", ok,
           rat[0][0] == rat[0][1] && rat[0][0], rat[1][0] == rat[1][1] && rat[1][0]);
    std::set<int> pw = {0};
    int mxb = 0;
    for (int c = 0; c < NS; c++)
      for (int k = 1; k < 5; k++)
        pw.insert(P.cfi(c, k)), mxb = std::max(mxb, __builtin_popcount(P.cfi(c, k)) + (k == 3 ? 15 : 14));
    printf("12 powers of th %zu distinct, degree with rows %d; IP %d IV %d\n", pw.size(), mxb, (int)P.IP, (int)P.IV);
  }
  // Rank of the view in the last 64 columns, which hold the masks. Runs 0 and 1 should find only the verifier's
  // relations. Run 2 is a control: it leaves the last three columns of rows 16 to 31 unmasked, and should find more.
  for (int ctl = 0; ctl < 3; ctl++) {
    vector<int> R;
    for (int r = 0; r < 64; r++)
      if (r < P.row0(0) + P.wW || (r >= P.row0(2) && r < P.row0(2) + 9)) R.push_back(r);
    int np = ctl == 1 ? 62 : 47, nr = R.size(), no = (nr * np + 64 + 12 + 3) & ~3;
    vector<VK> X(np, VK(64));
    K sx[2][20];
    for (int i = 0; i < np; i++) {
      K e = i < 2 || i >= 37 ? rk() : om((i - 1) << 15 | (r64() % 2 << 14) | (r64() % 125 << 7) | r64() % 125), s[20];
      svals(e, 20, s);
      if (i < 2) memcpy(sx[i], s, 320);
      for (int c = 0; c < 64; c++) {
        K a = 1;
        for (int b = 0; b < 14; b++)
          if ((P.kd + c) >> b & 1) a = mul(a, s[b]);
        X[i][c] = a;
      }
    }
    K z[6], mu[15];
    for (auto &e : z) e = rk();
    for (auto &e : mu) e = rk();
    auto kw = [&](int e, int r) {
      K a = 1;
      for (int b = 0; b < 6; b++)
        if (r >> b & 1) a = mul(a, om(e));
      return a;
    };
    vector<VK> m;
    for (int c = 0; c < 64; c++) {
      K A0[64];
      for (int r = 0; r < 64; r++) {
        K a = 0;
        if (r < 32)
          for (int i = 0; i < 2; i++) {
            K u = mul(mu[10 + i], X[i][c]);
            for (int b = 0; b < 6; b++)
              if (r >> b & 1) u = mul(u, sx[i][14 + b]);
            a ^= u;
          }
        if (c > 60) a ^= mul(mu[11 + 64 - c], kw(64 - c, r));
        A0[r] = a;
      }
      for (int r : R) {
        if (c > 60 && r == 32) continue;
        if (ctl == 2 && c > 60 && r >= 16 && r < 32) continue;
        K M[64] = {}, A[64];
        memcpy(A, A0, 1024);
        M[r] = 1;
        if (c > 60) M[32] = mul(kw(64 - c, r), inv(kw(64 - c, 32)));
        VK o(no, 0);
        for (int j = 0; j < nr; j++)
          if (M[R[j]])
            for (int i = 0; i < np; i++) o[76 + j * np + i] = mul(M[R[j]], X[i][c]);
        for (int b = 5; b >= 0; b--) {
          int n = 1 << b;
          K h0 = 0, h2 = 0;
          for (int k = 0; k < n; k++) h0 ^= mul(A[k + n], M[k]), h2 ^= mul(A[k], M[k + n]);
          o[2 * b] = h0;
          o[2 * b + 1] = h2;
          for (int k = 0; k < n; k++) M[k] ^= mul(z[b], M[k + n]), A[k] = mul(z[b], A[k]) ^ A[k + n];
        }
        o[12 + c] = M[0];
        m.push_back(o);
      }
    }
    int tot = nr * np + 76, rk_ = rankK(m);
    printf("13 rank test %d: %d points, %d values, rank %d, relations %d (V's: %d)%s\n", ctl, np, tot, rk_, tot - rk_,
           np + 1, ctl == 2 ? "; control with masks removed" : "");
    fflush(stdout);
  }
}
