// items.cpp: see items.h. It is built on the block proof's sources as ../lift/patch.py leaves them.
#include <cstdio>
#include "files.h"
#include "front_prove.h"
#include "full_fold.h"
#include "head.h"
#include "top.h"
#include "cap_item.h"
using namespace seal;
enum { CAP = 26, NODE = 27, BESIDE = 1000 };   // class numbers: pair 0, group alone 1, heads from 2, the cap, then nodes of four slots and of one, by the steps of their climbs. BESIDE: the verifier's form of a node
static std::unique_ptr<TopType> tops[8];
static std::unique_ptr<CapType> cap; static std::unique_ptr<GroupKit> kit; static std::unique_ptr<FullType> types[2]; static std::map<u32, std::unique_ptr<Circuit>> circuits; static Digest start;
static void load(u32 number, Program p, bool stack, Bytes& all) {
  Bytes b = p.bytes(); append(all, bytesDigest(7, b)); auto c = std::make_unique<Circuit>(p);
  for (int s = 0; s <= stack; s++) { auto files = c->compile(s); c->cover(s, files.data()); for (auto& x : files) append(all, bytesDigest(23, x)); }
  circuits[number] = std::move(c);
}
void items_init(const CapForm* f, const u8* tables, size_t n, const u8* approval, const u8* statement, const void* four, const void* one) {
  cap = std::make_unique<CapType>(*f); kit = std::make_unique<GroupKit>(Bytes(tables, tables + n)); memcpy(kit->approvalType.data(), approval, 32); memcpy(kit->pid.data(), statement + Head::PID, 32); memcpy(kit->type.data(), statement + Head::TY, 32);
  Bytes all; Program full = kit->program(false); load(PAIR, programOf(kit->program(true).bytes(), &full), true, all); load(FULL, programOf(full.bytes()), true, all);
  for (u32 j = 0; j < 18; j++) load(HEAD + j, headType(2, j).P, false, all);
  for (u32 j = 0; j < 8; j++) { nd_shape s; ((const nd_top*)(j < 4 ? four : one))->shape(2 + j / 4, &s); tops[j] = std::make_unique<TopType>(s, j % 4 == 3 ? 8 : 2 * (j % 4)); load(NODE + j, tops[j]->P, false, all);
    auto c = std::make_unique<Circuit>(tops[j]->beside()); c->cover(false, circuits[NODE + j]->compile(false).data()); circuits[BESIDE + j] = std::move(c); }
  load(CAP, cap->P, false, all); append(all, Files::entries()); start = bytesDigest(8, all); for (int p = 0; p < 2; p++) types[p] = std::make_unique<FullType>(*kit, !p);
}
void items_describe() {
  for (u32 k : std::vector<u32>{CAP, PAIR, FULL, HEAD, HEAD + 8, HEAD + 16, HEAD + 17, NODE, NODE + 3, NODE + 4, NODE + 7}) {
    const Circuit& c = *circuits[k]; printf("%s: %u calls, %zu rows", k == CAP ? "cap" : k >= NODE ? (k < NODE + 4 ? (k == NODE ? "four-slot node, depth 0" : "four-slot node, depth 8") : k == NODE + 4 ? "one-slot node, depth 0" : "one-slot node, depth 8") : k == PAIR ? "group with approval" : k == FULL ? "group alone" : k < 10 ? "head, p = 0" : k < 18 ? "head, p = 1" : k < 19 ? "head with the anchor check, p = 0" : "head with the anchor check, p = 1", c.P.ncall, c.P.nr());
    for (int s = 0; s <= (k < HEAD); s++) { printf(s ? "; stacked" : "; thin"); if (c.linear) printf(", no product"); for (int d = 1; d < 5; d++) if (auto n = (s ? c.stacked : c.thin).entries[d].size()) printf(", depth %d: %zu pivots", d, n); }
    puts("");
  }
}
void items_write(const char* dir) {
  std::string d = dir; writeFile(d + "/cap", cap->P.bytes()); writeFile(d + "/basis", Bytes((u8*)ZE.data(), (u8*)(ZE.data() + 128)));
  for (u32 j = 0; j < 18; j++) writeFile(d + "/head" + std::to_string(j), headType(2, j).P.bytes());
  for (u32 j = 0; j < 8; j++) writeFile(d + "/node" + std::to_string(j), tops[j]->P.bytes());
#define W(x) printf("cap." #x " %u\n", cap->x);
  W(statementAt) W(digestAt) W(bitAt) W(pickAt) W(targetAt) W(productAt) W(sentAt) W(portAt) W(x1At) W(x2At) W(x3At) W(gateAt) W(entryAt) W(psiAt) W(thetaAt) W(xiAt) W(columnAt) W(words) W(f.groups) W(f.m3)
  for (int i = 0; i < 16; i++) printf("cap.bytes%d %u\n", i, cap->f.bytes[i]);
  for (int j = 0; j < 8; j++) { auto& t = *tops[j]; auto& s = t.s; printf("node%d", j); for (u32 x : std::vector<u32>{t.cl, t.bitAt, t.sideAt, t.offAt, t.selAt, t.rootAt, t.gateAt, t.yAt, u32(s.keyed), u32(s.oneSlot), u32(s.t), u32(s.dep), u32(s.cb), u32(s.NL), u32(s.mu)}) printf(" %u", x);
    for (int i = 0; i < 8; i++) printf(" %d %d", s.L[i], s.B[i]); puts(""); }
}
static std::unique_ptr<Item> item(const Listed& x, bool prover, u32& number) {
  if (x.kind == 2) { number = CAP; return (prover && x.nb != CapItem::length(*cap)) || !CapItem::placed(*x.cap) ? nullptr : std::make_unique<CapItem>(*cap, *x.cap, x.body); }
  if (x.kind == 3) {
    auto* lib = (const nd_top*)x.library; nd_record r; lib->record(x.record, &r); u32 j = 4 * (r.ty & 1) + (r.depth < 1 ? 0 : r.depth < 3 ? 1 : r.depth < 5 ? 2 : 3); number = NODE + j;
    auto i = std::make_unique<TopItem>(*tops[j], *lib, x.record, r, prover ? x.body : nullptr, x.nb); if (prover && i->in.empty()) return nullptr; return i;
  }
  Head h; memcpy(h.b, x.hd, 784); if (!kit->admits(h) || !anchorFits(h)) return nullptr;
  if (x.kind == 1) { u32 j = HeadItem::typeOf(x.hd); number = HEAD + j; auto i = std::make_unique<HeadItem>(headType(2, j), x.hd, x.stub, prover ? x.head : nullptr, x.nh); i->salt = x.salt; if (prover && i->head.empty()) return nullptr; return i; }
  number = x.approval_stub ? PAIR : FULL; auto i = std::make_unique<FullItem>(*kit, x.hd, kit->table(h, x.tables), x.stub, x.approval_stub); i->salt = x.salt;
  if (!i->derive() || (prover && !i->hold(x.body, x.nb, x.approval, x.na))) return nullptr;
  return i;
}
struct List {
  std::vector<std::unique_ptr<Item>> items; std::vector<Class> classes; std::vector<u32> numbers; u32 entry; bool refused = false;
  List(int n, const Listed* x, bool prover) {
    std::map<u32, std::vector<const Item*>> by;
    for (int i = 0; i < n; i++) { u32 k; items.push_back(item(x[i], prover, k)); if (!items.back()) { refused = true; return; } by[k].push_back(items.back().get()); }
    for (auto& [k, v] : by) classes.push_back({circuits[k >= NODE && !prover ? k - NODE + BESIDE : k].get(), k < HEAD ? types[k].get() : nullptr, v, k < HEAD}), numbers.push_back(k);
    entry = fit(classes);
  }
  Digest sid() const { static const u8 pay[33] = {}; return sidOf(start, 2, entry, classes, numbers, pay); }
};
long items_close(int n, const Listed* x, int t, int any, u8* out, size_t room, long* sites) try {
  threads = t; List l(n, x, true); if (l.refused) return -2;
  Shape S = shapeAt(l.entry); *sites = laySites(l.classes); std::vector<State> In(S.J, IDLE);
  for (auto& c : l.classes) parallel(c.items.size(), [&](size_t i) { c.items[i]->calls(&In[c.site + i * c.stride()]); });
  Writer w(l.sid()); bool holds = true; proveBack(w, S, In.data(), [&](int lgJ) { return proveFront(w, l.classes, In.data(), S.J, lgJ, holds); });
  Bytes b = w.finish(); if (!holds && !any) return -3;
  if (b.size() > room) return -1;
  memcpy(out, b.data(), b.size()); return b.size();
} catch (...) { return -1; }
int items_verify(int n, const Listed* x, const u8* proof, size_t len, int t) try {
  threads = t; List l(n, x, false); if (l.refused) return 1;
  Reader in(l.sid(), proof, len); verifyBack(in, shapeAt(l.entry), [&](int lgJ) { return verifyFront(in, l.classes, lgJ); }); in.finish(); return 0;
} catch (...) { return 1; }

// ---- the rows evaluated directly on the calls
static u64 rnd() { static u64 s = 1; u64 z = s += 0x9e3779b97f4a7c15; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9; z = (z ^ z >> 27) * 0x94d049bb133111eb; return z ^ z >> 31; }
static F weighed(const Program& P, const Item& it, const std::vector<State>& in, const Vec& nu) {
  static std::map<const Program*, std::vector<Lin>> all; auto& maps = all[&P]; if (maps.empty()) for (auto& m : P.maps) maps.emplace_back(m.data());
  std::vector<State> out; for (auto& s : in) out.push_back(perm(s));
  auto lane = [&](u32 l) { return l == NOL ? 0 : (l & 1 ? out : in)[l / 50][l / 2 % 25]; }; Words w; it.words(nu.data(), w); Vec a(P.W.size()); F v;
  for (u32 i = 0; i < a.size(); i++) {
    auto& q = P.W[i];
    if (q.t == VIEW) { F x(lane(q.lanes[0]) ^ lane(q.lanes[1]), lane(q.lanes[2]) ^ lane(q.lanes[3])); a[i] = q.map ? maps[q.map](x) : x; }
    else if (q.t == SUM) { F s = q.kc; for (u32 x : q.xs) s += a[x]; for (auto u : q.ls) s += u.second * a[u.first]; for (auto u : q.ps) s += a[u.first] * a[u.second]; a[i] = s; }
    else a[i] = w[2 * (i >= P.fw) + (q.t == LATE)].at(q.k);
  }
  for (size_t j = 0; j < P.rows.size(); j++) v += P.one(j) ? a[P.rows[j]] : nu[j] * a[P.rows[j]];
  for (size_t j = 0; j < P.fixed.size(); j++) { auto* l = P.fixed[j].lanes; v += nu[P.rows.size() + j] * (F(lane(l[0]) ^ lane(l[1]) ^ lane(l[4]), lane(l[2]) ^ lane(l[3]) ^ lane(l[5])) + P.fixed[j].c); }
  return v;
}
static Vec weights(const Program& P, const std::function<bool(size_t)>& on) { Vec nu(1 << 16); for (size_t j = 0; j < P.nr(); j++) if (on(j)) nu[j] = F(rnd(), rnd()); return nu; }
int item_fails(const Listed* x) {
  u32 k; auto it = item(*x, true, k); if (!it) return -1;
  const Program& P = circuits[k]->P; std::vector<State> in(P.ncall); it->calls(in.data());
  if (k != CAP) return !weighed(P, *it, in, weights(P, [](size_t) { return true; })).zero();
  auto bit = [&](size_t j) { return j < cap->rSums || j > cap->rEnd ? 4 : j < cap->rRead ? 8 << (j - cap->rSums) : j < cap->rColumns ? 256 : 512; }; int bad = 0;
  for (int b : {4, 8, 16, 32, 64, 256, 512}) if (!weighed(P, *it, in, weights(P, [&](size_t j) { return bit(j) == b; })).zero()) bad |= b;
  return bad;
}
long item_loose(const Listed* x, long tries) {
  u32 k; auto it = item(*x, true, k); if (!it) return -1;
  const Program& P = circuits[k]->P; std::vector<State> in(P.ncall); it->calls(in.data()); Vec nu = weights(P, [](size_t) { return true; }); long n = 0, all = 1600L * P.ncall;
  for (long i = 0; i < (tries ? tries : all); i++) { long b = tries ? rnd() % all : i; u64& w = in[b / 1600][b / 64 % 25]; w ^= 1ULL << b % 64; n += weighed(P, *it, in, nu).zero(); w ^= 1ULL << b % 64; }
  return n;
}
