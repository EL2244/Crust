// chain.h: toy chain of files; pooled runs
#pragma once
#include "prover.h"
static u64 rs_ = 88172645463325252ull;
static u64 rn() {
  rs_ ^= rs_ << 13;
  rs_ ^= rs_ >> 7;
  rs_ ^= rs_ << 17;
  return rs_ * 0x2545F4914F6CDD1Dull;
}
static Wd rw4() { return {rn(), rn(), rn(), rn()}; }
struct Ch {
  St st = {};
  vector<Rw> r;
  int n = 0; // child input. add(j, ka, rows): rows made by row_tag + row_fin, newest file first
  void add(int j, const u64 *hr, const Wd &ka, const vector<Rw> &q) {
    if (q.empty()) return;
    memcpy(st.hr, hr, 32);
    memcpy(st.r[j].ka, ka.data(), 32);
    st.r[j].be = 1;
    st.r[j].lo = q.back().w[wPC] >> 24 & 0xffffff;
    r.resize(n + q.size() + 16 & ~15);
    for (size_t i = 0; i < q.size(); i++, n++) {
      r[n] = q[i];
      u64 *x = r[n].w;
      x[wRID] = 1 << j;
      if (n) memcpy(x + wO, r[n - 1].w + wPV, 32);
      if (!i) x[wST] = 1 << j, x[wS2] ^= 3ull << bCT;
      if (i + 1 == q.size()) x[wEN] = 1 << j;
    }
    memcpy(r[n].w + wO, r[n - 1].w + wPV, 32);
  }
};
struct World {
  vector<File> fl;
  u64 x, lo0, hr[4];
  int rule = 1; // rule 1 = one-word: files w < x; 2 = two-word: slot i holds w = min(2i+1, x-2). lo0 = least birth that owes nothing
  void make(u64 x_, int keys, vector<std::pair<Wd, u64>> spent = {}) {
    x = x_;
    fl.assign(x / rule, {});
    Wd c = {};
    for (u64 i = 0; i < fl.size(); i++) {
      u64 w = rule < 2 ? i : std::min(2 * i + 1, x - 2);
      vector<Wd> s;
      for (int j = 0; j < (i % 5 ? keys : i % 3 * keys * 9); j++) s.push_back(rw4());
      for (auto &p : spent)
        if (p.second == w) s.push_back(nf(p.first, w));
      fl[i].build(w, rule * i, s, c);
      c = fl[i].c;
    }
    memcpy(hr, c.data(), 32);
    lo0 = x + 1 - rule;
  }
  vector<Rw> rows(const Wd &ka, int n) {
    vector<Rw> q(n, Rw{});
    for (int i = 0; i < n; i++) row_read(q[i], ka, fl[fl.size() - 1 - i]);
    return q;
  }
};
