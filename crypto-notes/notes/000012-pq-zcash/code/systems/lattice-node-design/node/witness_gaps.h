// native rank-sorted gap files (witnesses, builder)
#pragma once
#include <algorithm>
#ifndef LAG
#define LAG (LGE > 4 ? EL / 4 : 2)  // T_j is filed at the end of block cl(j)+LAG
#endif
static const char TG_GAP[17] = "pqn/gap/4\0\0\0\0\0\0\0", TG_FIL[17] = "pqn/filed/4\0\0\0\0\0";
enum { S_EXT3 = S_INGEST, S_EXT2 = S_ROUTE, S_SEG3 = S_SEG1 };
#ifndef DA
#define DA ((NPERM - 2) / 3 - 2)
#endif
const int DB = 18;
struct WRd {
  F v[4], s[2], a[DB], b[2 * DB], c[DB][4], lh, g, x, hk[2];
};
struct WExt {
  F cm, mk, e, T, hb[2];
  WRd r[3];
};  // hk, hb = 0 for an honest prover
static F Ht(const char* t, const F* x) {
  Sp<F> s(F0, tagF(t));
  s.ab(x, 4);
  return s.s[0];
}
static F filed(F t, u64 j, F s, F l) {
  F x[4] = {t, fu(j), s, l};
  return Ht(TG_FIL, x);
}
static F unfiled() {
  static F z = Hn(G_X3, {F1});
  return z;
}
static bool lt4(const F& x, const F& y) {
  for (int i = 3; i >= 0; i--)
    if (x.l[i] != y.l[i]) return x.l[i] < y.l[i];
  return 0;
}
// V = distinct values of Base_j and 0, 2^253, 2^254, p-1, ascending; leaf i = H_gap(V[3i..3i+3]), p-1 repeated at the
// end; quaternary tree of least depth, short nodes filled with the empty word
struct File {
  VF k;
  std::vector<VF> lv;
  F rt, lf, lh;  // lh = H_leaf(lf, r_j); k canonical integers
  void sort(const VF& b) {
    k.resize(b.size());
    for (size_t i = 0; i < b.size(); i++) k[i] = can(b[i]);
    for (F x : {F0, fpow(fu(2), 253), fpow(fu(2), 254), -F1}) k.push_back(can(x));
    std::sort(k.begin(), k.end(), lt4);
    k.erase(std::unique(k.begin(), k.end()), k.end());
  }
  void leaf(size_t i, F* v) const {
    for (int t = 0; t < 4; t++) v[t] = k[std::min(3 * i + t, k.size() - 1)] * R2;
  }
  void tree() {
    lv.assign(1, VF((k.size() + 1) / 3));
    F v[4];
    for (size_t i = 0; i < lv[0].size(); i++) leaf(i, v), lv[0][i] = Ht(TG_GAP, v);
    while (lv.back().size() > 1) {
      auto& a = lv.back();
      a.resize((a.size() + 3) & ~3, zemp(0));
      VF b(a.size() / 4);
      for (size_t i = 0; i < b.size(); i++) b[i] = Hn(G_NODE, &a[4 * i], 4);
      lv.push_back(std::move(b));
    }
    rt = lv.back()[0];
  }
  int dep() const { return lv.size() - 1; }
  size_t rank(const F& x) const { return std::upper_bound(k.begin(), k.end(), can(x), lt4) - k.begin() - 1; }
  bool has(const F& x) const { return k[rank(x)] == can(x); }
  void at(size_t g, WRd& w) const {
    memset(&w, 0, sizeof w);
    g = std::min(g, k.size() - 2);
    size_t i = g / 3;
    leaf(i, w.v);
    if (g % 3) w.s[g % 3 - 1] = F1;
    for (int l = 0; l < DB; l++)
      if (l < dep()) {
        w.a[l] = F1;
        memcpy(w.c[l], &lv[l][i & ~3], 128);
        w.b[2 * l] = fu(i >> 1 & 1);
        w.b[2 * l + 1] = fu(i & 1);
        i /= 4;
      } else w.c[l][0] = fu(l) + rt; /* idle calls differ */
    w.lh = lh;
    w.g = F1;
  }
  void read(const F& x, WRd& w) const {
    at(rank(x), w);
    w.x = x;
  }
};
static void idle(WRd& w, int i) {
  memset(&w, 0, sizeof w);
  w.v[0] = w.lh = fu(i);
  for (int l = 0; l < DB; l++) w.c[l][0] = fu(32 * i + l);
}
