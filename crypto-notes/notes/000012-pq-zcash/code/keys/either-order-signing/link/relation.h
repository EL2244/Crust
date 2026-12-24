// The link relation (L1)-(L3) on values, the host's draw of shifted keys, and the inputs of the two witness programs
#pragma once
#include "../../../systems/tower-specification/circuits/witness.h"
#include "link_file.h"
#include "schemes.h"

namespace link_proof {
enum Tag : u64 { OWNER = 1, RK = 13, CELL = 16, ITEM = 26, RANGE = 30, ACCOUNT = 192, NODE_TAG = 193, SEAT = 194 };
constexpr int DEPTH = 4, ACTIONS = 4;

// An account: a threshold and up to sixteen seat words; an empty subtree is 0
struct Account {
  u64 threshold = 1;
  Word view{};
  std::vector<Word> seats;
  Word node(const Scheme& s, int height, size_t index) const {
    if (index << height >= seats.size()) return Word{};
    return height ? s.hash(NODE_TAG, {node(s, height - 1, 2 * index), node(s, height - 1, 2 * index + 1)}) : seats[index];
  }
  Word root(const Scheme& s) const { return node(s, DEPTH, 0); }
  Word word(const Scheme& s) const { return s.hash(ACCOUNT, {{threshold, 1, DEPTH, 0}, root(s), view}); }
};

// What opens a group's word, besides the account and the range
struct Opening {
  Word z{}, rest{}, blind[ACTIONS] = {};
  Word rk(const Scheme& s, const Word& account, u64 lo, u64 hi) const {
    std::vector<Word> w{s.hash(RANGE, {z, {lo, hi, 0, 0}})};
    for (auto& b : blind) w.push_back(s.hash(OWNER, {account, b}));
    return s.hash(RK, w);
  }
  Word word(const Scheme& s, const Word& account, u64 lo, u64 hi) const { return s.hash(CELL, {rk(s, account, lo, hi), rest}); }
};

// One row of a link: the shifted key, the witness of the link equation, and the seat
struct Row {
  lane::KeyWitness ring;
  Word salt[2], key_word, upgrade{}, path[DEPTH] = {}, kd;
  unsigned seat = 0;
  std::vector<u8> wire;  // the shifted key as it travels
  void sit(const Scheme& s, const Account& a, unsigned at) { seat = at; for (int h = 0; h < DEPTH; h++) path[h] = a.node(s, h, (at >> h) ^ 1); }
};
inline std::vector<u8> planes(const std::vector<int>& v, int bits) {
  int rows = v.size() / 256;
  std::vector<u8> out(256 * ((rows * bits + 7) / 8));
  for (int p = 0; p < bits; p++)
    for (int j = 0; j < rows; j++)
      for (int n = 0; n < 256; n++) out[256 * ((rows * p + j) / 8) + n] |= (v[256 * j + n] >> p & 1) << (rows * p + j) % 8;
  return out;
}
// One message: the draw writes the try and kd into the request of 164 bytes
inline bool draw_one(const Scheme& s, const u8* exported, u8* request, Row& row) {
  auto& k = row.ring;
  k.h.resize(2048), k.t1.resize(2048), k.r.resize(1792), k.e.resize(2048), row.wire.resize(SK_KEY);
  if (!sk_draw(s.one_params, exported, request, 164, row.wire.data(), (u8*)row.salt, k.h.data(), k.t1.data(), k.r.data(), k.e.data())) return false;
  memcpy(row.kd.data(), request + 100, 32);
  return sk_key_word(s.one_params, exported, (u8*)row.key_word.data());
}
// Many messages: one try; false asks for a new draw
inline bool draw_many(const Scheme& s, const u8* exported, const u8 theta[64], const Word& group, int n, Row& row) {
  auto& k = row.ring;
  k.h.resize(1536), k.t1.resize(1536), k.r.resize(2560), k.e.resize(1536), row.wire.resize(SKM_KEY);
  return skm_try(s.many_params, exported, theta, (const u8*)group.data(), n, row.wire.data(), (u8*)row.kd.data(), (u8*)row.salt, k.h.data(), k.t1.data(), k.r.data(), k.e.data()) &&
         skm_key_word(s.many_params, exported, (u8*)row.key_word.data());
}

struct Relation {
  Word group{}, message{}, previous{};  // A_l, the sighash or the part of it that the link reads, A_(l-1)
  u64 index = 0, lo = 0, hi = 1, threshold = 1;
  Word account{}, root{}, view{};
  Opening here, before;
  bool first = true;  // l = lo
  Row row[lane::KEYS];
  Word item(const Scheme& s) const { return s.hash(ITEM, {group, message, {index, 0, 0, 0}, previous}); }
  void set(const Scheme& s, const Account& a) { account = a.word(s), root = a.root(s), view = a.view, threshold = a.threshold; }
};

// The tables that the prover reads
struct Witness {
  std::vector<u64> words;
  lane::Lane::Bits bits;
  std::vector<u8> keys;  // planes of t1, for both rows
  std::string failed;    // the first false check of the hash part
};
inline Witness fill(const Link& l, const wc_program* p, const Relation& x) {
  if (!p) throw std::runtime_error("cannot read the witness program");
  std::vector<u64> main(p->inputs[0]), key[lane::KEYS], values(p->values);
  int words = 0, numbers = 0, bits = 0;  // variable 6 i + 0..3 is word i, 6 i + 4 is number i, 6 i + 5 is bit i
  auto word = [&](const Word& w) { std::copy(w.begin(), w.end(), &main[6 * words++]); };
  for (auto& w : {x.group, x.message, x.previous, x.account, x.here.z, x.here.rest, x.before.z, x.before.rest}) word(w);
  for (auto* o : {&x.here, &x.before}) for (auto& b : o->blind) word(b);
  word(x.root), word(x.view);
  for (u64 n : {x.index, x.lo, x.hi, x.threshold}) main[6 * numbers++ + 4] = n;
  main[6 * bits++ + 5] = x.first;
  Witness w;
  lane::KeyWitness ring[lane::KEYS];
  for (int n = 0; n < lane::KEYS; n++) {
    const Row& r = x.row[n];
    word(r.key_word), word(r.upgrade);
    for (int h = 0; h < DEPTH; h++) word(r.path[h]), main[6 * bits++ + 5] = r.seat >> h & 1;
    key[n].assign(p->inputs[1 + n], 0);
    std::vector<u8> h = planes(r.ring.h, l.lane.h.planes), t = planes(r.ring.t1, l.lane.t1.planes);
    memcpy(&key[n][0], r.key_word.data(), 32), memcpy(&key[n][8], r.salt, 64), memcpy(&key[n][16], h.data(), h.size());
    w.keys.insert(w.keys.end(), t.begin(), t.end());
    ring[n] = r.ring;
  }
  const u64* in[3] = {main.data(), key[0].data(), key[1].data()};
  const char* name = nullptr;
  w.words.resize(p->blocks * p->words);
  if (wc_fill(p, in, values.data(), w.words.data(), &name)) w.failed = name;
  w.bits = l.lane.fill(ring);
  return w;
}
}  // namespace link_proof
