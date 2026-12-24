// head.h: a head item. It opens the first digest d1 of a merged group and tests Tie. There is one type for each p and g mod 8, and no product.
// Calls: the hash chi_1 of key | nx | ports | cr, three steps of the climb to d1, and one call for each name.
#pragma once
#include "api.h"
#include "rows.h"
namespace seal {
/// Images that keep the bits below n.
inline Vec keepBelow(int n) { Vec m(128); for (int i = 0; i < 128 && i < n; i++) m[i] = F::x(i); return m; }

struct HeadType {
  Program P;
  const u32 p, g, portLanes, blocks, climb, names;   // blocks of chi_1; the first calls of the climb and of the names
  enum { D1 = 0, NX = 4, NAME = 6, NWORD = 18 };     // words: d1, nx, then two for each of nf00 nf01 nf10 nf11 a a'
  static u64 climbNumber(int h) { return (7ULL << 40) + (1ULL << 34) + (u64(h + 1) << 32); }
  /// The ports whose names are tested: y for nf00 and nf01, for nf10 and nf11 if p = 1, then B and B'.
  std::vector<u32> ports() const { return p ? std::vector<u32>{0, 1, 2, 3, 4, 5} : std::vector<u32>{0, 1, 4, 5}; }

  HeadType(u32 p, u32 g, u32 portBytes) : p(p), g(g), portLanes(portBytes / 8), blocks((16 + portLanes) / 17 + 1), climb(blocks), names(blocks + 3) {
    P.ncall = names + ports().size(); P.npub = P.recl = NWORD;
    auto io = [&](u32 b, u32 l) { std::vector<u32> v{inLane(b, l)}; if (b) v.push_back(outLane(b - 1, l)); return v; };
    auto lane = [&](u32 j) { return io(j / 17, j % 17); };   // lane j of chi_1's string
    auto row = [&](u32 view, u32 word, F c = 0) { P.row(P.sum(c, {view, P.word(WORD, word)})); };
    for (u32 b = 0; b < blocks; b++) for (u32 l = 17; l < 25; l++) P.link(io(b, l), 0);
    for (u32 j = 16 + portLanes; j < 17 * blocks - 1; j++) P.link(lane(j), 0);
    P.link(io(blocks - 1, 16), frameLane(30, 1ULL << 32));
    if (!p) for (u32 j = 24; j < 40; j++) P.link(lane(j), 0);
    for (u32 k = 0; k < 2; k++) row(P.view(0, lane(4 + 2 * k), lane(5 + 2 * k)), NX + k);
    for (u32 h = 0; h < 3; h++) {
      u32 c = climb + h;
      for (u32 l = 0; l < 8; l++) P.link({outLane(c - 1, l), inLane(c, 8 * (g >> h & 1) + l)}, 0);
      for (u32 l = 17; l < 25; l++) P.link({inLane(c, l)}, 0);
      if (h < 2) P.link({inLane(c, 16)}, frameLane(31, climbNumber(h)));
    }
    Vec upper(128); for (int i = 32; i < 64; i++) upper[i] = F::x(i);   // the nonce, in the low half of the lane, is free
    P.row(P.sum(frameLane(31, climbNumber(2)), {P.view(P.map(upper.data()), {inLane(climb + 2, 16)}, {})}));
    for (u32 k = 0; k < 4; k++) row(P.view(k < 3 ? 0 : P.map(keepBelow(96).data()), {outLane(climb + 2, 2 * k)}, {outLane(climb + 2, 2 * k + 1)}), D1 + k);
    Vec named = keepBelow(128); named[0] = 0; named[1] += 1;            // bit 0 of a name is the complement of bit 1
    u32 c = names;
    for (u32 t : ports()) {
      for (u32 l = 0; l < 8; l++) { auto v = lane(8 + 8 * t + l); v.push_back(inLane(c, l)); P.link(v, 0); }
      for (u32 l = 8; l < 25; l++) P.link({inLane(c, l)}, l == 16 ? frameLane(12, 0) : 0);
      row(P.view(P.map(named.data()), {outLane(c, 0)}, {outLane(c, 1)}), NAME + 2 * t, 1);
      row(P.view(0, {outLane(c, 2)}, {outLane(c, 3)}), NAME + 2 * t + 1);
      c++;
    }
  }
};

struct HeadItem : Item {
  const HeadType& T; u8 record[16 * HeadType::NWORD] = {}; Bytes head;   // head, unpacked: key | ports | cr | nonce | siblings
  /// The type of a statement's head among the 16 of its step.
  static u32 typeOf(const u8* hd) { u32 n; memcpy(&n, hd + 20, 4); return 8 * !!hd[12] + (n >> 12 & 7); }
  /// hd: the 784 bytes of the statement; wire: the head as sent, or null for a verifier. A wire of the wrong length leaves head empty.
  HeadItem(const HeadType& T, const u8* hd, const u8* stub, const u8* wire = nullptr, size_t n = 0) : T(T) {
    memcpy(record, stub, 60); memcpy(record + 64, hd + 304, 32);
    memcpy(record + 96, hd + 368, 32 * (2 + 2 * T.p)); memcpy(record + 224, hd + 112, 32); memcpy(record + 256, hd + 240, 32);
    if (wire) unpack(hd, wire, n);
  }
  /// The wire leaves out y^1 if p = 0, B' if the ring has one group, the fill of the first stage's ports, and siblings of absent groups.
  void unpack(const u8* hd, const u8* wire, size_t n) {
    u32 ng; memcpy(&ng, hd + 20, 4);
    u32 g = ng >> 12, groups = ((ng & 4095) + 1) / 2, e = 32 + 8 * T.portLanes, fill = T.portLanes > 48 ? 8 : 0;
    std::vector<std::pair<u32, u32>> gaps{{160, T.p ? 0 : 128}, {352, groups < 2 ? 64 : 0}, {e - fill, fill}};
    for (u32 h = 0; h < 3; h++) gaps.push_back({e + 68 + 64 * h, ((g >> h ^ 1) << h) >= groups ? 64 : 0});
    gaps.push_back({e + 260, 0});
    size_t left = e + 260; for (auto& z : gaps) left -= z.second;
    if (n != left) return;
    head.assign(e + 260, 0); u32 a = 0;
    for (auto& z : gaps) { memcpy(head.data() + a, wire, z.first - a); wire += z.first - a; a = z.first + z.second; }
    if (groups < 2) memcpy(&head[352], &head[288], 64);
  }
  void words(const F*, Words& w) const override { w = {}; w[0].resize(HeadType::NWORD); memcpy((void*)w[0].data(), record, sizeof record); }
  void calls(State* In) const override {
    std::vector<State> c; u32 e = 32 + 8 * T.portLanes, nonce; memcpy(&nonce, &head.at(e + 64), 4);
    Bytes s(136 * T.blocks); u64 last = frameLane(30, 1ULL << 32);
    memcpy(&s[0], &head[0], 32); memcpy(&s[32], record + 64, 32); memcpy(&s[64], &head[32], e + 32); memcpy(&s[s.size() - 8], &last, 8);
    State out = sponge(s.data(), s.size() - 1, c);
    for (u32 h = 0; h < 3; h++) {
      State a{}; int side = T.g >> h & 1;
      memcpy(&a[8 * side], &out[0], 64); memcpy(&a[8 - 8 * side], &head[e + 68 + 64 * h], 64);
      a[16] = frameLane(31, HeadType::climbNumber(h) + (h == 2 ? nonce : 0)); c.push_back(a); out = perm(a);
    }
    for (u32 t : T.ports()) { State a{}; memcpy(&a[0], &head[32 + 64 * t], 64); a[16] = frameLane(12, 0); c.push_back(a); }
    std::copy(c.begin(), c.end(), In);
  }
  Digest digest(u64) const override { Digest type{u8(T.p), u8(T.g)}; return call3(102, 0, 2, 0, bytesDigest(54, record, sizeof record), type, {}); }
};
/// Type J = 8p + g mod 8 of a stage. The first stage's groups have more ports.
inline const HeadType& headType(int stage, u32 J) {
  static const auto types = [] { std::vector<std::unique_ptr<HeadType>> v;
    for (u32 i = 0; i < 32; i++) v.push_back(std::make_unique<HeadType>(i >> 3 & 1, i & 7, i < 16 ? 1696 : 384));
    return v; }();
  return *types.at(16 * (stage - 1) + J);
}
inline Program headProgram(int stage, u32 /*K*/, u32 p, u32 g) { return headType(stage, 8 * p + g).P; }
/// A head of the second stage; null if the prover's wire has the wrong length.
inline std::unique_ptr<Item> headItem(const jc& c, bool prover, int& J) {
  J = HeadItem::typeOf(c.hd);
  auto h = std::make_unique<HeadItem>(headType(2, J), c.hd, c.stub, prover ? c.head : nullptr, c.nh);
  if (prover && h->head.empty()) return nullptr;
  return h;
}
}
