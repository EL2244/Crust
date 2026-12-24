// undo records and window pruning for ledger.h. Include after driver.h.
// xnote() notes every key of the X state that a transaction erases, inserts or overwrites (ledgers with delivery
// slots).
#pragma once
#include <deque>
#include <optional>
#ifndef FIN
#define FIN 128
#endif
template <class M>
struct KU {
  std::vector<std::pair<typename M::key_type, std::optional<typename M::value_type>>> v;
  void note(const M& m, const typename M::key_type& k) {
    auto i = m.find(k);
    if (i == m.end()) v.emplace_back(k, std::nullopt);
    else v.emplace_back(k, *i);
  }
  void undo(M& m) const {
    for (auto& x : v) m.erase(x.first);
    for (auto& x : v)
      if (x.second) m.insert(*x.second);
  }
};
typedef KU<decltype(Led::ut)> XU;
static void xnote(XU& x, const Led& L, const Bu& u) {
  for (auto& i : u.X.i) x.note(L.ut, i.prev);
  Id t = u.txid();
  for (size_t k = 0; k < u.X.o.size(); k++) x.note(L.ut, opt(t, k));
}
struct Undo {
  F anc, sc[2];
  i64 pool;
  Id bh;
  size_t ntk, nT, nsc, nn[2];
  KU<std::map<Id, u64>> fwd, bas;
  XU x;
  std::vector<Bu> tx;
  std::vector<Led::Mint> mints;
  VF extra;
};  // tx, mints, extra: what goes back to the mempool
struct UChain {
  Led L;
  std::deque<Undo> u;
  u64 floor() const { return L.h - u.size(); }
  const char* push(const std::vector<Bu>& v) {
    Undo r;
    u64 k = L.Tj.size();
    r.anc = L.anc;
    r.pool = L.pool;
    r.bh = L.bh;
    r.ntk = L.tk.size();
    r.nT = k;
    r.nsc = L.sc.size();
    for (int i = 0; i < 2; i++)
      r.sc[i] = L.side(k + i), r.nn[i] = L.nm[k + i].size();  // only indices k, k+1 are recorded
    for (auto& b : v) {
      for (size_t i = 0; i + 1 < b.tg.size(); i += 2)
        r.bas.note(L.bas, f2id(b.tg[i])), r.fwd.note(L.fwd, f2id(b.tg[i + 1]));
      r.fwd.note(L.fwd, f2id(b.cmF));
      xnote(r.x, L, b);
    }
    for (size_t i = 0; i < L.mints.size(); i++) r.fwd.note(L.fwd, f2id(cmof(L.minted(L.mints[i], i))));
    for (size_t k = 0; k < L.cbo.size(); k++) r.x.note(L.ut, L.cbpt(k));
    r.mints = L.mints;
    r.extra = L.extra;
    if (auto e = blk(L, v)) return e;
    r.tx = v;
    u.push_back(std::move(r));
    if (u.size() > FIN) u.pop_front();
    prune();
    return 0;
  }
  const char* pop(Undo* out = 0) {
    if (u.empty()) return "deeper than FIN";
    Undo& r = u.back();
    L.eob.erase(f2id(L.anc));
    L.h--;
    L.anc = r.anc;
    L.pool = r.pool;
    L.bh = r.bh;
    L.tk.resize(r.ntk);
    L.Tj.resize(r.nT);
    L.bks.resize(r.nT);
    L.sc.resize(r.nsc);
    for (int i = 0; i < 2; i++) {
      L.sc[r.nT + i] = r.sc[i];
      auto& n = L.nm[r.nT + i];
      if (n.size() != r.nn[i]) n.resize(r.nn[i]), L.rc.erase(r.nT + i);
    }
    r.fwd.undo(L.fwd);
    r.bas.undo(L.bas);
    r.x.undo(L.ut);
    L.mints.clear();
    L.cbo.clear();
    L.extra.clear();
    if (out) *out = std::move(r);
    u.pop_back();
    return 0;
  }
  const char* rewind(u64 d, std::vector<Bu>* back = 0) {
    if (d > u.size()) return "deeper than FIN";
    while (d--) {
      Undo r;
      pop(&r);
      if (back) back->insert(back->begin(), r.tx.begin(), r.tx.end());
    }
    return 0;
  }
  void to(u64 t) {
    while (L.h < t) push({});
  }
  u64 pf_ = 0;
  void prune() {
    u64 f = floor();
    if (f >> LGE <= pf_) return;
    pf_ = f >> LGE;
    for (auto* m : {&L.fwd, &L.bas})
      for (auto i = m->begin(); i != m->end();) i = i->second < pf_ ? m->erase(i) : ++i;
    for (auto i = L.eob.begin(); i != L.eob.end();)
      i = i->second && i->second + 2 * EL + GAP <= f ? L.eob.erase(i) : ++i;
  }
};
