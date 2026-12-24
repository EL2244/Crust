// side_program OUT LABEL LINK ROW.. : the program of a group's authority side: the link's verifier, one verifier for each key proof, and the SHA3 call of the message.
// LABEL is the 64-byte prefix of that call, in hex.
// Record: s, v_0, txid, v_1 .. v_r, psi, the link proof, the key proofs, each without its public words.
// side_program OUT LABEL START ROW.. : the variant with no link (Section 8), where the chain runs from the constant START, in hex, to the group word,
// and key proof n has its own message s_n. Record: s_1, v_r, txid, j (8 bytes), s_2 .. s_r, v_0 .. v_(r-1), psi, the key proofs.
#include <cstring>
#include <functional>
#include <map>
#include "keccak.h"
#include "program.h"
using namespace wallet;

static Program U;
static std::map<F, u32> constant_index;
static u32 constant(const F& c) {
  auto [it, fresh] = constant_index.try_emplace(c, U.constants.size());
  if (fresh) U.constants.push_back(c);
  return it->second;
}
static u32 map_number(const F* m) {
  for (size_t j = 0; j < U.maps.size(); j += 128)
    if (std::equal(m, m + 128, &U.maps[j])) return j / 128;
  return U.maps.insert(U.maps.end(), m, m + 128), U.maps.size() / 128 - 1;
}
// Appends P at this call. byte: where a byte of its record lies; carrier: the lane that holds its public word k, or NO_LANE if the word stays public.
static void append(const Program& P, u32 call, std::function<u32(u32)> byte, std::function<u32(u32)> carrier, const u64* start = nullptr) {
  u32 wires = U.wires.size(), plain = U.plain.size(), scaled = U.scaled.size(), products = U.products.size(), hints = U.hints;
  auto place = [&](u32 l) { return l == NO_LANE ? l : l < 50 * P.calls ? l + 50 * call : U.hint_lane((l / 50 - P.calls) * 12 + l % 50 / 4 + hints) + l % 50 % 4; };
  std::vector<u32> map;
  for (size_t m = 0; m < P.maps.size(); m += 128) map.push_back(map_number(&P.maps[m]));
  for (LaneOp o : P.ops) {
    if (o.type == LaneOp::CALL) o.d += call;
    else {
      if (o.type != LaneOp::COMPARE) o.d = place(o.d);
      o.a = o.type == LaneOp::READ ? byte(o.a) : place(o.a);
      if (o.type != LaneOp::BITS) o.b = o.type == LaneOp::COMPARE ? byte(o.b) : place(o.b);
    }
    U.ops.push_back(o);
  }
  for (Wire w : P.wires) {
    if (w.type == Wire::PUBLIC && start && w.k / 4 == 1) {
      u32 k = constant(F(start[w.k % 4]));
      w = Wire(), w.type = Wire::SUM, w.k = k;
    } else if (w.type == Wire::PUBLIC && carrier(w.k) != NO_LANE) {
      u32 l = carrier(w.k);
      w = Wire(), w.lane[0] = l;
    } else if (w.type == Wire::SUM) w.k = constant(P.constants[w.k]), w.first_plain += plain, w.first_scaled += scaled, w.first_product += products;
    else if (w.type != Wire::PUBLIC) {
      if (w.type == Wire::HINT) w.k = map[w.k], w.source += wires, w.first_plain += w.op == Wire::DECOMPOSE ? plain : 0;
      w.map = map[w.map];
      for (u32& l : w.lane) l = place(l);
    }
    U.wires.push_back(w);
  }
  for (u32 x : P.plain) U.plain.push_back(x + wires);
  for (u32 x : P.zero) U.zero.push_back(x + wires);
  for (Scaled t : P.scaled) U.scaled.push_back({t.wire + wires, constant(P.constants[t.constant])});
  for (Product t : P.products) U.products.push_back({t.u + wires, t.v + wires});
  for (FixedRow x : P.fixed) {
    for (u32& l : x.lane) l = place(l);
    U.fixed.push_back(x);
  }
  U.hints += P.hints, U.depth = std::max(U.depth, P.depth);
}
// SHA3-256 of 128 bytes, whose digest is public (shaP in Lean). Record: digest, then the 64 free bytes.
static Program sha3_call(const u64* label) {
  Program P;
  P.calls = 1, P.constants = {F()};
  for (int i = 0; i < 128; i++) P.maps.push_back(F::bit(i));
  auto fixed = [&](int l) { return l < 8 ? label[l] : l == 16 ? 0x8000000000000006 : 0; };
  for (u32 l = 0; l < 25; l++)
    P.ops.push_back(l >= 8 && l < 16 ? LaneOp{LaneOp::READ, in_lane(0, l), 8 * (l - 4), NO_LANE, 8} : LaneOp{LaneOp::XOR, in_lane(0, l), NO_LANE, NO_LANE, fixed(l)});
  P.ops.push_back({LaneOp::CALL, 0, 0, 0, 0});
  for (u32 k = 0; k < 4; k++) {
    Wire view, pub, sum;
    view.lane[0] = out_lane(0, k), pub.type = Wire::PUBLIC, pub.k = k, sum.type = Wire::SUM, sum.first_plain = 2 * k, sum.plain = 2;
    P.wires.insert(P.wires.end(), {view, pub, sum}), P.plain.insert(P.plain.end(), {3 * k, 3 * k + 1}), P.zero.push_back(3 * k + 2);
  }
  for (u32 l : {0, 2, 4, 6, 16, 18, 20, 22, 24})
    P.fixed.push_back({{in_lane(0, l), NO_LANE, l < 24 ? in_lane(0, l + 1) : NO_LANE, NO_LANE, NO_LANE, NO_LANE}, {}, F(fixed(l), l < 24 ? fixed(l + 1) : 0)});
  return P;
}

// r calls on label, v_r, txid, j and n (shaQ in Lean). The first digest is public.
static Program sha3_calls(const u64* label, u32 r) {
  Program P = sha3_call(label);
  P.calls = r, P.ops.clear(), P.fixed.clear();
  for (int i = 0; i < 128; i++) P.maps.push_back(i > 15 ? F::bit(i) : F());
  Wire view, sum;
  view.map = 1, view.lane[0] = in_lane(0, 16), sum.type = Wire::SUM, sum.k = 1, sum.first_plain = 8, sum.plain = 1;
  P.constants.push_back(F(0x8000000006010000)), P.wires.insert(P.wires.end(), {view, sum}), P.plain.push_back(12), P.zero.push_back(13);
  bool half = false;
  for (u32 n = 0; n < r; n++) {
    for (u32 l = 0; l < 25; l++) {
      u32 d = in_lane(n, l), from = l > 7 && l < 17 ? in_lane(0, l) : NO_LANE;
      u64 c = l < 8 ? label[l] : l == 16 ? u64(n + 1) << 16 ^ 0x10000 : 0;
      if (from == d) {
        P.ops.push_back({LaneOp::READ, d, 8 * (l - 4), NO_LANE, l < 16 ? 8u : 2u});
        if (l == 16) P.ops.push_back({LaneOp::XOR, d, d, NO_LANE, 0x8000000006010000});
        continue;
      }
      P.ops.push_back({LaneOp::XOR, d, from, NO_LANE, c});
      if ((half = !half)) P.fixed.push_back({{d, from, NO_LANE, NO_LANE, NO_LANE, NO_LANE}, {}, F(c)});
      else P.fixed.back().lane[2] = d, P.fixed.back().lane[3] = from, P.fixed.back().value.hi = c;
    }
    P.ops.push_back({LaneOp::CALL, n, 0, 0, 0});
  }
  return P;
}
static void without_link(const u64* label, const u64* start, const std::vector<Program>& R) {
  u32 r = R.size(), sha = 0, words = 104 + 32 * (r - 1), at = words + 32 * (r + 1);
  std::vector<u32> first;
  for (auto& P : R) first.push_back(sha), sha += P.calls;
  Program S = sha3_calls(label, r);
  U.calls = sha + r, U.public_words = 4, constant(F()), map_number(&S.maps[0]);
  for (u32 n = 0; n < r; n++) {
    auto byte = [&](u32 j) { return !j ? (n ? 104 + 32 * (n - 1) : 0) : j == 3 ? words + 32 * r : n + j - 1 == r ? 32 : words + 32 * (n + j - 1); };
    auto lane = [&](u32 j, u32 i) { return !j ? out_lane(sha + n, i) : j == 3 ? in_lane(first[0], 16 + i) : n + j - 1 == r ? in_lane(sha, 8 + i) : in_lane(first[n + j - 2], 12 + i); };
    append(R[n], first[n], [&](u32 a) { return a < 128 ? byte(a / 32) + a % 32 : at + a - 128; }, [&](u32 k) { return !n && k < 4 ? NO_LANE : lane(k / 4, k % 4); }, n ? nullptr : start);
    at += R[n].record_bytes - 128;
  }
  append(S, sha, [](u32 a) { return a; }, [](u32) { return NO_LANE; });
  U.record_bytes = at;
}
static void with_link(const u64* label, const Program& L, const std::vector<Program>& R) {
  Program S = sha3_call(label);
  u32 r = R.size(), sha = L.calls, at = 32 * (r + 4);
  std::vector<u32> first(r);
  for (u32 n = 0; n < r; n++) first[n] = sha, sha += R[n].calls;
  U.calls = sha + 1, U.public_words = 4, constant(F()), map_number(&S.maps[0]);
  auto chain = [&](u32 n) { return n ? 64 + 32 * n : 32; };  // the place of v_n in the record; n = r + 1 is psi
  auto lane = [&](u32 n, u32 i) { return !n ? in_lane(sha, 8 + i) : n <= r ? in_lane(first[n - 1], 12 + i) : in_lane(first[0], 16 + i); };
  u32 head = 8 * L.public_words;  // the link shows v_r, and in one variant v_0 as well
  append(L, 0, [&](u32 a) { return a < 32 ? chain(r) + a : a < head ? chain(0) + a - 32 : at + a - head; }, [&](u32 k) { return lane(k < 4 ? r : 0, k % 4); });
  U.symbol_map = map_number(&L.maps[128 * L.symbol_map]), at += L.record_bytes - head;
  for (u32 n = 0; n < r; n++) {
    auto word = [&](u32 j) { return j < 3 ? n + j - 1 : r + 1; };
    append(R[n], first[n], [&](u32 a) { return a < 32 ? a : a < 128 ? chain(word(a / 32)) + a % 32 : at + a - 128; }, [&](u32 k) { return k < 4 ? NO_LANE : lane(word(k / 4), k % 4); });
    at += R[n].record_bytes - 128;
  }
  append(S, sha, [](u32 a) { return a; }, [](u32) { return NO_LANE; });
  U.record_bytes = at;
}

int main(int argc, char** argv) {
  if (argc < 5) return puts("side_program out label link|start row.."), 2;
  auto words = [](const char* hex, int n) {
    std::vector<u64> w(n);
    for (int i = 0; i < 8 * n; i++) w[i / 8] |= std::stoull(std::string(hex + 2 * i, 2), 0, 16) << 8 * (i % 8);
    return w;
  };
  std::vector<Program> R(argc - 4);
  for (u32 n = 0; n < R.size(); n++) R[n].read(argv[4 + n]);
  if (Program L; strspn(argv[3], "0123456789abcdef") == 64) without_link(words(argv[2], 8).data(), words(argv[3], 4).data(), R);
  else L.read(argv[3]), with_link(words(argv[2], 8).data(), L, R);
  U.write(argv[1]);
  printf("record %u bytes, calls %u, hints %u, wires %zu, products %zu, constraints %zu, maps %zu\n", U.record_bytes, U.calls, U.hints, U.wires.size(), U.products.size(), U.zero.size() + U.fixed.size(), U.maps.size() / 128);
}
