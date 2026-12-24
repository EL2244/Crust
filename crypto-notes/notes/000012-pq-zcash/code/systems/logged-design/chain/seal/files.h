// files.h: the circuit files of a branch, their digests f0 and fd (Setup.lean), and the start of a proof, sid (SealItems.lean).
#pragma once
#include <fstream>
#include <iterator>
#include <string>
#include "front.h"
namespace seal {
inline Bytes readFile(const std::string& name) { std::ifstream f(name, std::ios::binary); need(bool(f)); return Bytes(std::istreambuf_iterator<char>(f), {}); }
inline void writeFile(const std::string& name, const Bytes& b) { std::ofstream f(name, std::ios::binary); f.write((const char*)b.data(), b.size()); need(bool(f)); }
template <class T> void append(Bytes& b, const T& x, size_t n = sizeof(T)) { b.insert(b.end(), (const u8*)&x, (const u8*)&x + n); }
inline void append(Bytes& b, const Bytes& x) { b.insert(b.end(), x.begin(), x.end()); }

/// A class's number is 64 times its step plus its kind.
enum ClassKind : u32 { PAIR = 0, FULL = 1, HEAD = 2, TOP = 18, HEADS = 16, TOPS = 8 };

/// The file tabs has 64 bytes and then items: the groups' tables by step, the approval's table, one empty item, and for each step the covers
/// (16 items each) of full and pair, thin and then stacked. In the second stage the thin covers of the tops follow.
struct Files {
  Digest pid; u32 stage, steps; Bytes hm, tabs, approval;
  std::vector<Bytes> full, pair, heads, tops;
  static Bytes pack(const std::vector<Bytes>& items) { Bytes b(64); for (auto& x : items) append(b, u64(x.size())), append(b, x); return b; }
  std::vector<Bytes> items() const {
    std::vector<Bytes> r;
    for (size_t o = 64; o < tabs.size();) { u64 n; need(o + 8 <= tabs.size()); memcpy(&n, &tabs[o], 8); o += 8; need(n <= tabs.size() - o); r.emplace_back(tabs.data() + o, tabs.data() + o + n); o += n; }
    need(r.size() == 65 * steps + 2 + 16 * tops.size()); return r;
  }
  static Bytes entries() { return Bytes((const u8*)SHAPE_WORDS, (const u8*)SHAPE_WORDS + sizeof SHAPE_WORDS); }
  Bytes headDigests() const { Bytes b; for (auto& p : heads) append(b, bytesDigest(7, p)); return b; }
  Digest f0() const {
    Bytes b; append(b, pid);
    for (u32 x : {stage - 1, 133u, 5u, 2u, 1u, 0u, u32(tabs.size()), u32(22160 + 576 * steps + 32 * tops.size())}) append(b, x);
    append(b, bytesDigest(23, tabs)); append(b, hm); b.resize(96 + 192); append(b, headDigests());
    for (u32 s = 0; s < steps; s++) append(b, bytesDigest(7, full[s])), append(b, bytesDigest(7, pair[s]));
    append(b, bytesDigest(7, approval)); append(b, entries()); b.resize((b.size() + 31) / 32 * 32);
    for (auto& p : tops) append(b, bytesDigest(7, p));
    return bytesDigest(8, b);
  }
  /// names: the branch, the group types (at least 64 bytes), the approval type, and in the second stage the merge types
  Digest fd(const Bytes& names) const { return call3(24, 0, 0, 0, f0(), bytesDigest(40, names), {}); }
  template <class Fn> void each(Fn f) {
    full.resize(steps), pair.resize(steps), heads.resize(HEADS * steps), tops.resize(stage == 2 ? TOPS * steps : 0);
    f("tabs", tabs), f("hm", hm), f("approval", approval);
    for (u32 s = 0; s < steps; s++) {
      auto n = std::to_string(s); f("full" + n, full[s]), f("pair" + n, pair[s]);
      for (u32 j = 0; j < HEADS; j++) f("head" + n + "-" + std::to_string(j), heads[HEADS * s + j]);
      for (u32 j = 0; j < TOPS && stage == 2; j++) f("top" + n + "-" + std::to_string(j), tops[TOPS * s + j]);
    }
  }
  void read(const std::string& dir) { each([&](const std::string& n, Bytes& b) { b = readFile(dir + "/" + n); }); need(hm.size() == 144); }
  void write(const std::string& dir) {
    each([&](const std::string& n, Bytes& b) { writeFile(dir + "/" + n, b); });
    Digest a = bytesDigest(7, approval), f = f0();
    writeFile(dir + "/entries", entries()); Bytes h = headDigests(); append(h, a); writeFile(dir + "/hashed", h); writeFile(dir + "/f0", Bytes(f.begin(), f.end()));
  }
};
/// In the file of a pair, the approval's words are numbered after the group's record (progOf).
inline Program programOf(const Bytes& b, const Program* full = nullptr) {
  Program p; need(p.read(b));
  if (full) {
    p.fw = full->W.size(); u32 shift = (full->recl + 63) / 64 * 4;
    for (size_t j = p.fw; j < p.W.size(); j++) if (p.W[j].t == WORD || p.W[j].t == WORD4) p.W[j].k -= std::min(shift, p.W[j].k);
  }
  return p;
}
/// The circuits of a branch by class number. Each is loaded and tested at its first use.
class Circuits {
  Files f; std::vector<Bytes> items; std::map<u32, std::unique_ptr<Circuit>> loaded;
 public:
  explicit Circuits(Files files) : f(std::move(files)), items(f.items()) {}
  const Circuit* operator()(u32 number) {
    auto at = loaded.find(number); if (at != loaded.end()) return at->second.get();
    u32 s = number / 64, k = number % 64; need(s < f.steps && k < (f.stage < 2 ? HEAD : TOP + TOPS)); std::unique_ptr<Circuit> G;
    if (k < HEAD) {
      Program full = programOf(f.full[s]); const Bytes* cover = &items[f.steps + 2 + 64 * s + (k == PAIR ? 16 : 0)];
      G = std::make_unique<Circuit>(k == FULL ? full : programOf(f.pair[s], &full)); G->cover(false, cover); G->cover(true, cover + 32);
    } else if (k < TOP) { G = std::make_unique<Circuit>(programOf(f.heads[HEADS * s + k - HEAD])); need(G->linear); }
    else { u32 j = TOPS * s + k - TOP; G = std::make_unique<Circuit>(programOf(f.tops[j])); G->cover(false, &items[65 * f.steps + 2 + 16 * j]); }
    return (loaded[number] = std::move(G)).get();
  }
  /// The verifier's form of a top: part() gives the file's program with its last row left empty.
  template <class Fn> const Circuit* beside(u32 number, Fn part) {
    auto& G = loaded[number + (1u << 31)]; u32 j = TOPS * (number / 64) + number % 64 - TOP;
    if (!G) { auto c = std::make_unique<Circuit>(part()); c->cover(false, &items[65 * f.steps + 2 + 16 * j]); G = std::move(c); }
    return G.get();
  }
};

/// The state from which a proof starts. numbers holds the class number of each class, rising; pay is the field of 33 bytes for the prover's pay.
inline Digest sidOf(const Digest& fd, u32 stage, u32 entry, const std::vector<Class>& cs, const std::vector<u32>& numbers, const u8* pay) {
  static std::map<Digest, Digest> known;   // digests of tables, by name
  std::vector<const Item*> items; std::vector<u64> tableOf; std::vector<Digest> names, tables; Bytes shape(512), lengths;
  for (size_t a = 0; a < cs.size(); a++) {
    u16 n = cs[a].items.size(); memcpy(&shape.at(2 * numbers[a]), &n, 2);
    for (auto* x : cs[a].items) {
      Digest name; const Bytes* t = x->table(name); items.push_back(x); tableOf.push_back(0);
      if (!t) continue;
      tableOf.back() = std::find(names.begin(), names.end(), name) - names.begin();
      if (tableOf.back() < names.size()) continue;
      need(names.size() < 8); names.push_back(name); append(lengths, u32(t->size()));
      if (known.size() > 64) known.clear();
      if (!known.count(name)) { Bytes b(32); append(b, *t); known[name] = bytesDigest(86, b); }
      tables.push_back(known[name]);
    }
  }
  append(shape, stage); append(shape, u64(entry)); append(shape, u32(names.size())); lengths.resize(32); append(shape, lengths); tables.resize(8);
  std::vector<Digest> d(items.size()); parallel(items.size(), [&](size_t i) { d[i] = items[i]->digest(tableOf[i]); });
  return call3(0, 0, 0, 0, call3(16, 0, 0, 0, fd, bytesDigest(118, shape), treeDigest(182, tables)), treeDigest(6, d), bytesDigest(166, pay, 33));
}
/// The entry of a list; it throws Refused if the list does not fit. The cap of 1,000 rounds needs no test: with at most four capacities, and so eight
/// stacked classes, steps 1 to 3 take fewer than 400 rounds, step 4 at most 248, and the tower fewer than 150.
inline u32 fit(std::vector<Class>& cs) {
  size_t records = 0, slow = 0;
  for (auto& c : cs) records += c.items.size(), slow += c.stacked() || c.G->linear ? 0 : c.items.size();
  int rowBits = 0, recordBits = 0;
  for (auto& c : cs) rowBits = std::max(rowBits, lg(c.G->P.nr())), recordBits = std::max(recordBits, lg(c.items.size()));
  u32 e = entryFor(laySites(cs)); need(rowBits + lg(cs.size()) + recordBits <= 32 && records && records <= 8192 && cs.size() <= 64 && slow <= 128 && e < 105); return e;
}
}
