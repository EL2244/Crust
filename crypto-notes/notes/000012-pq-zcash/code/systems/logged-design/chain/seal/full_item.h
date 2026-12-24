// full_item.h: full items of a block proof: a group proof, alone or with its approval proof.
#pragma once
#include <mutex>
#include "approval.h"
namespace seal {
/// The records of closed epochs under one digest nr, with their tops folded once.
struct EpochTable { Records R; FoldedTops tops; Digest nr; EpochTable(const GroupConstants& K, Records r, const u8* name) : R(std::move(r)), tops(K, R) { memcpy(nr.data(), name, 32); } };

/// One capacity of one branch.
struct GroupKit {
  Tables T; GroupConstants G; ApprovalConstants A; GroupLayout at; u32 fa; Digest pid{}, type{}, approvalType{};
  explicit GroupKit(const Bytes& tables) : T(tables), G(T), A(T.hm), at(T), fa(program(false).rows.size()) {}
  Program program(bool pair) const {
    Program P; Rows R(P); groupProgram(R, T); u32 base = 40 * columnStride(T);
    if (pair) approvalProgram(R, P.ncall, at.roots, base);
    return P;
  }
  /// The statement has the right form, and is of this chain, type and capacity.
  bool admits(const Head& h) const { return h.fits() && h.K() == T.K && !memcmp(h.b + Head::PID, pid.data(), 32) && !memcmp(h.b + Head::TY, type.data(), 32); }
  /// The table for the digest in h; rows is the form that the group proof's library reads. The last eight tables are kept.
  std::shared_ptr<const EpochTable> table(const Head& h, const u8* rows) const {
    std::lock_guard<std::mutex> lock(guard);
    for (auto& t : kept) if (!memcmp(t->nr.data(), h.b + Head::NR, 32) && t->R.e() == h.e()) return t;
    if (kept.size() == 8) kept.erase(kept.begin());
    kept.push_back(std::make_shared<EpochTable>(G, Records::fromRows(rows, h.e(), T.TN), h.b + Head::NR)); return kept.back();
  }
 private:
  mutable std::mutex guard; mutable std::vector<std::shared_ptr<const EpochTable>> kept;
};

struct FullItem : Item {
  const GroupKit& K; Head h; u8 stub[420], approvalStub[180]; bool pair; std::shared_ptr<const EpochTable> tab; Bytes co, ac;
  const u8 *body = nullptr, *approval = nullptr; size_t nb = 0, na = 0;   // the wires, for the prover
  std::unique_ptr<ColumnWords> columns;                                   // kept by the prover
  FullItem(const GroupKit& K, const u8* head, std::shared_ptr<const EpochTable> tab, const u8* stub_, const u8* as) : K(K), pair(as), tab(tab) {
    memcpy(h.b, head, 784); memcpy(stub, stub_, 420); if (as) memcpy(approvalStub, as, 180);
  }
  /// Derive. It is false if the statement or a challenge is refused. The last test of challenges, on the modulus, is left to words() and the folds.
  bool derive() {
    if (!h.fits() || pair != (h.g() < h.R())) return false;
    co = groupCoins(K.T, h, stub); if (pair) ac = approvalCoins(K.approvalType.data(), h.b + Head::M, h.g(), approvalStub);
    return !co.empty();
  }
  /// Takes the wires and prepares the columns' words; false if a length is wrong or a challenge is refused.
  bool hold(const u8* b, size_t n, const u8* a, size_t m) {
    body = b, nb = n, approval = a, na = m; GroupBody x;
    columns = std::make_unique<ColumnWords>(GroupCoins(K.G, co.data()));
    return columns->ok && x.read(K.T, h, b, n) && (!pair || m == A_WIRE);
  }
  void words(const F* nu, Words& w) const override {
    const Tables& T = K.T; GroupCoins n(K.G, co.data()); std::unique_ptr<ColumnWords> own; const ColumnWords* c = columns.get();
    if (!c) own = std::make_unique<ColumnWords>(n), c = own.get();
    need(c->ok);
    w[0].assign(T.PC() + 2560 * T.NB, F()); rawWords(h, stub, n.place, w[0].data()); sumWords(K.G, n, h, tab->tops, w[0].data()); c->write(&w[0][T.PC()]);
    w[1].assign(7648, F()); lateWords(n.y, c->mb, nu, w[1].data()); w[2].clear(); w[3].clear();
    if (!pair) return;
    auto a = std::make_unique<ApprovalCoins>(K.A, ac.data());
    w[2].assign(V_WORDS, F()); a->words(approvalStub, h.b + Head::M, h.g(), w[2].data()); w[3].assign(V_LATE, F()); a->late(nu + K.fa, w[3].data());
  }
  void calls(State* In) const override {
    const Tables& T = K.T; GroupBody b; b.read(T, h, body, nb); u32 place[40]; memcpy(place, &co[T.n6()], 160); b.calls(T, h, place, In);
    // hint q is the value of column q's test, of which the rows ask that the low symbol is 0
    Vec z(7008), g(640), W(2560 * T.NB), s(T.ns()); u64 hints[100] = {}; columns->write(W.data());
    for (u32 k = 0; k < 7008; k++) z[k] = symbols(le16(b.message[6] + 2 * k));
    phiMany(b.message[1], g.data(), 640);
    for (u32 q = 0; q < 40; q++) {
      F y = WT[place[q]]; for (u32 j = 0; j < T.ns(); j++) s[j] = symbols(le16(&b.columns[q][32 + 2 * j]));
      phiInv(dot(s.data(), &W[64 * T.NB * q + 8], T.ns()) + valueAt(z.data(), 7008, y) + columns->mb[q] * valueAt(g.data(), 640, y)).store(hints + 2 * q);
    }
    memcpy(In + K.at.hints, hints, 800);
    if (pair) std::make_unique<ApprovalCoins>(K.A, ac.data())->calls(approval, b.rk, h.b + Head::M, h.g(), In + K.at.ncall);
  }
  const Bytes* table(Digest& name) const override { name = tab->nr; return &tab->R.flat; }
  Digest digest(u64 table) const override {
    Bytes s(h.b, h.b + 784); s.insert(s.end(), stub, stub + 420); s.insert(s.end(), co.begin(), co.end()); Digest a = bytesDigest(38, s), b{}, c{};
    if (pair) {
      u32 g = h.g(); s.assign(K.approvalType.begin(), K.approvalType.end()); s.insert(s.end(), h.b + Head::M, h.b + Head::M + 32); s.insert(s.end(), (u8*)&g, (u8*)&g + 4);
      s.insert(s.end(), approvalStub, approvalStub + 180); s.insert(s.end(), ac.begin(), ac.end()); b = bytesDigest(70, s);
    }
    memcpy(c.data(), &table, 8); return call3(102, 0, !pair, 0, a, b, c);
  }
};
}
