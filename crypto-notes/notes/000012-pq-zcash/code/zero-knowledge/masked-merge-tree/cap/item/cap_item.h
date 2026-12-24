// cap_item.h: a cap as a thin item. Its rows are the tests of verify() in ../cap.h that read the body.
// Calls: 44 columns with their paths, the subroots, the first message, and then each message with the call that chains it.
#pragma once
#include "gates.h"
#include "rows.h"
#include "items.h"
namespace seal {
struct CapType {
  const CapForm f; Program P; u32 symbols, blocks, roots, message[16], chain[16];
  u32 statementAt, digestAt, bitAt, pickAt, targetAt, productAt, sentAt, portAt, x1At, x2At, x3At, gateAt, entryAt, psiAt, thetaAt, xiAt, columnAt, words;
  u32 rSums, rRead, rColumns, rEnd;   // the first rows of the four sums, of the test on theta and of the columns' tests
  static constexpr u32 T = 44, DEPTH = 10, SHUT = 64 - T, BITS = RESPONSE / 4;
  u32 column(u32 q) const { return (blocks + DEPTH) * q; }
  u32 portLanes() const { return (f.bytes[0] - 32 + 7) / 8; }
  u32 sent() const { u32 n = 0; for (int i = 2; i <= 10; i++) n += f.bytes[i] / 16; return n; }

  explicit CapType(const CapForm& form) : f(form) {
    using Ps = std::vector<std::pair<u32, u32>>; Rows R(P);
    symbols = 56 + (f.groups + 3) / 4 * 4; blocks = (4 + symbols / 4) / 17 + 1; roots = column(T); u32 c = roots + 31;
    for (int i = 0; i < 16; i++) { message[i] = c; c += (i ? 4 + f.bytes[i] / 8 : 16 + portLanes()) / 17 + 1; chain[i] = i ? c++ : c - 1; }
    P.ncall = c; u32 n = 0; auto take = [&](u32 k) { n += k; return n - k; };
    statementAt = take(2), digestAt = take(64), bitAt = take(T * DEPTH), pickAt = take(T * (SHUT + 1)), targetAt = take(1), productAt = take(2), sentAt = take(sent()), portAt = take(9 * (portLanes() / 17 + 1));
    x1At = take(316), x2At = take(156), x3At = take(f.np3), gateAt = take(242), entryAt = take(1664), psiAt = take(f.delta), thetaAt = take(BITS), xiAt = take(f.delta), columnAt = take(T * symbols);
    words = P.npub = P.recl = n;
    auto element = [&](u32 i, u32 j) { return R.data(R.tower, message[i], 2 + j); };
    auto dots = [&](Ps& ps, u32 i, u32 at, u32 k, u32 w) { for (u32 j = 0; j < k; j++) ps.push_back({element(i, at + j), R.word(w + j)}); };
    auto first = [&](u32 i, u32 k) { std::vector<u32> v; for (u32 j = 0; j < k; j++) v.push_back(element(i, j)); return v; };
    auto zeroFrom = [&](u32 s, u32 lane, int bit) { P.row(R.view(R.mask([&](int b) { return b >= bit && b < 64; }), laneOf(s, lane), {})); };

    for (u32 q = 0; q < T; q++) {           // columns, paths, and the subroot of the stratum
      R.framed(column(q), 4 + symbols / 4, 28, 0); zeroFrom(column(q), 17, 48); if (f.groups % 4) zeroFrom(column(q), 3 + symbols / 4, 16 * (f.groups % 4));
      for (u32 l = 0; l < DEPTH; l++) { R.framed(column(q) + blocks + l, 16, 29, l + 1); R.step(column(q) + blocks + l - 1, bitAt + DEPTH * q + l); }
      for (u32 i = 0; i < 4; i++) { Ps ps; for (u32 j = 0; j <= SHUT; j++) ps.push_back({R.data(R.identity, roots, 4 * (q + j) + i), R.word(pickAt + (SHUT + 1) * q + j)}); P.row(P.sum(0, {R.out(R.identity, column(q + 1) - 1, i)}, {}, ps)); }
    }
    R.framed(roots, 512, 31, ROOTS); R.framed(message[0], 16 + portLanes(), 30, 1ULL << 32); R.chained(message[0], 8 + portLanes(), roots + 30);
    if (f.bytes[0] % 8) zeroFrom(message[0], 7 + portLanes(), 8 * (f.bytes[0] % 8));
    for (u32 i = 0; i < 16; i++) {          // key | x | tg | ce | root, and then x | message
      for (u32 k = 0; k < 2; k++) R.equal({R.data(R.identity, message[i], k + 2 * !i), R.word(statementAt + k)});
      for (u32 k = 0; k < 4; k++) R.equal({R.out(R.identity, chain[i], k), R.word(digestAt + 4 * i + k)});
      if (!i) continue;
      R.framed(message[i], 4 + f.bytes[i] / 8, 31, MESSAGE + i + 1); R.framed(chain[i], 16, 30, u64(i + 1) << 32); R.chained(chain[i], 8, chain[i] - 1);
      for (u32 k = 0; k < 4; k++) R.equal({R.data(R.identity, chain[i], k), R.word(digestAt + 4 * i - 4 + k)});
    }
    rSums = P.rows.size();
    { Ps ps; u32 w = sentAt; for (u32 i = 2; i <= 10; i++) dots(ps, i, 0, f.bytes[i] / 16, w), w += f.bytes[i] / 16;
      for (u32 l = 0; l < portLanes(); l += l % 17 < 16 ? 2 : 1) {   // a block of the stream has eight words and a half
        bool whole = l % 17 < 16 && l + 1 < portLanes();
        ps.push_back({R.view(R.tower, laneOf(message[0], 8 + l), whole ? laneOf(message[0], 9 + l) : LaneList{}), R.word(portAt + 9 * (l / 17) + l % 17 / 2)});
      }
      u32 e = f.bytes[4] / 16 - 2; ps.push_back({P.product(element(4, e), element(4, e + 1)), R.word(productAt)}); ps.push_back({P.product(element(10, 0), element(10, 1)), R.word(productAt + 1)});
      auto xs = first(11, 64); xs.push_back(R.word(targetAt)); P.row(P.sum(0, xs, {}, ps)); }
    { Ps ps; dots(ps, 11, 0, 316, x1At); P.row(P.sum(0, first(12, 32), {}, ps)); }
    { Ps ps; dots(ps, 12, 0, 156, x2At); P.row(P.sum(0, first(13, f.m3), {}, ps)); }
    { Ps ps; std::vector<u32> x(1664, P.sum(0, {}));
      for (u32 i = 0; i < 1664; i++) if (f.entry[i] >= 0) x[i] = element(14, f.entry[i]), ps.push_back({x[i], R.word(entryAt + i)});
      dots(ps, 13, 0, f.np3, x3At); dots(ps, 14, ROW, f.delta, psiAt); Gates gates(P, x.data());
      for (u32 i = 0; i < 242; i++) ps.push_back({R.word(gateAt + i), gates.value[i]});
      P.row(P.sum(0, {}, {}, ps)); }
    rRead = P.rows.size();
    { Ps ps; u32 bit = R.map([](int b) { return F(u64(b == 48)); });
      for (u32 i = 0; i < BITS; i++) ps.push_back({R.word(thetaAt + i), R.view(bit, laneOf(message[15], 4 + i), {})});
      dots(ps, 14, 0, ROW, thetaAt); dots(ps, 14, ROW, f.delta, xiAt); P.row(P.sum(0, {}, {}, ps)); }
    rColumns = P.rows.size();               // the response and the residue enter all 44 tests, through one row of late words
    for (u32 q = 0; q < T; q++) { Ps ps; for (u32 j = 0; j < symbols; j++) ps.push_back({R.word(columnAt + symbols * q + j), R.sym(column(q), j)}); P.row(P.sum(0, {}, {}, ps)); }
    { Ps ps; for (u32 i = 0; i < RESPONSE; i++) ps.push_back({R.word(i, LATE), R.sym(message[15], i)});
      for (u32 i = 0; i < 8 * RESIDUE; i++) ps.push_back({R.word(RESPONSE + i, LATE), R.sym(message[1], i)});
      rEnd = P.rows.size(); P.row(P.sum(0, {}, {}, ps)); }
  }
};

struct CapItem : Item {
  const CapType& T; const CapRecord& r; const u8* body;
  CapItem(const CapType& T, const CapRecord& r, const u8* body) : T(T), r(r), body(body) {}
  static size_t length(const CapType& T) { size_t n = T.T * (126 + 2 * T.f.groups + 16 + 640) + 64 * T.SHUT; for (u32 b : T.f.bytes) n += b; return n; }
  /// The 44 points rise through distinct strata, as calls() and the rows assume.
  static bool placed(const CapRecord& r) { for (u32 q = 0; q < CapType::T; q++) { u32 s = r.table.point[q] / 1024; if (s > q + CapType::SHUT || (q && s <= r.table.point[q - 1] / 1024)) return false; } return true; }
  Digest digest(u64) const override { return call3(102, 0, 4, 0, bytesDigest(198, (const u8*)&r, sizeof r), {}, {}); }
  void words(const F* nu, Words& w) const override {
    w = {}; w[0].resize(T.words); w[1].resize(RESPONSE + 8 * RESIDUE); F *a = w[0].data(), *l = w[1].data(); const TableWeights& t = r.table;
    auto put = [&](u32 at, const Word* x, u32 n) { for (u32 i = 0; i < n; i++) a[at + i] = phi(F::load(x[i].b)); };
    memcpy((void*)(a + T.statementAt), r.statement, 32); memcpy((void*)(a + T.digestAt), r.digest, 1024);
    put(T.targetAt, &r.target, 1); put(T.productAt, r.product, 2); put(T.sentAt, r.sent, T.sent()); put(T.portAt, r.port, T.x1At - T.portAt); put(T.x1At, r.x1, 316); put(T.x2At, r.x2, 156);
    put(T.x3At, r.x3, T.f.np3); put(T.gateAt, r.gate, 242); put(T.entryAt, r.entry, 1664); put(T.psiAt, r.psi, T.f.delta);
    Vec X = Xt(phi(F::load(t.theta)), 1, 11); std::copy(X.begin(), X.begin() + T.BITS, a + T.thetaAt); scale(a + T.xiAt, X.data(), phi(F::load(t.xi)), T.f.delta);
    for (u32 q = 0; q < T.T; q++) {
      for (u32 d = 0; d < T.DEPTH; d++) a[T.bitAt + T.DEPTH * q + d] = u64(t.point[q] >> d & 1);
      for (u32 j = 0; j <= T.SHUT; j++) a[T.pickAt + (T.SHUT + 1) * q + j] = u64(q + j == t.point[q] / 1024);
      for (u32 j = 0; j < T.symbols; j++) a[T.columnAt + T.symbols * q + j] = sy(t.column[q][8 + j]);
      F c = nu[T.rColumns + q]; if (c.zero()) continue;
      X = Xt(wt(t.point[q]), c, 13); for (u32 i = 0; i < RESPONSE; i++) l[i] += X[i];
      F b[8]; for (int j = 0; j < 8; j++) b[j] = sy(t.residue[q][j]);
      for (u32 e = 0; e < RESIDUE; e++) for (int j = 0; j < 8; j += 4) { F* o = l + RESPONSE + 8 * e + j; store4(o, add4(load4(o), mul4(spread4(X[e]), load4(b + j)))); }
    }
  }
  void calls(State* In) const override {
    const u8 *at[17], *p = body; for (int i = 0; i < 17; i++) at[i] = p, p += i < 16 ? T.f.bytes[i] : 0;
    u8 roots[4096]; bool open[64] = {};
    for (u32 q = 0; q < T.T; q++) {
      Bytes s(32 + 2 * T.symbols); const u8* tail = p + 126 + 2 * T.f.groups; u32 x = r.table.point[q];
      memcpy(&s[0], p, 16); memcpy(&s[16], tail, 16); memcpy(&s[32], p + 16, 110); memcpy(&s[144], p + 126, 2 * T.f.groups); p = tail + 16 + 640;
      Hash y = climbCalls(In + T.column(q) + T.blocks, hashCalls(In + T.column(q), 28, 0, s.data(), s.size()), x, tail + 16, T.DEPTH);
      memcpy(roots + 64 * (x / 1024), y.data(), 64); open[x / 1024] = true;
    }
    for (int s = 0; s < 64; s++) if (!open[s]) memcpy(roots + 64 * s, p, 64), p += 64;
    Hash c = hashCalls(In + T.roots, 31, ROOTS, roots, 4096); Bytes s(64 + 8 * T.portLanes());
    memcpy(&s[0], body, 32); memcpy(&s[32], r.statement, 32); memcpy(&s[64], body + 32, T.f.bytes[0] - 32); hashCalls(In + T.message[0], 30, 1ULL << 32, s.data(), s.size(), c.data(), 64);
    for (u32 i = 1; i < 16; i++) { c = hashCalls(In + T.message[i], 31, MESSAGE + i + 1, r.statement, 32, at[i], T.f.bytes[i]); hashCalls(In + T.chain[i], 30, u64(i + 1) << 32, r.digest[i - 1], 64, c.data(), 64); }
  }
};
}
