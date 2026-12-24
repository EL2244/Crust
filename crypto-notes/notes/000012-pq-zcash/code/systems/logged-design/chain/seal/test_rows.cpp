// test_rows DIR THREADS ITEM..: forgeries against each constraint of a pair's program, on honest items from dump_items.py.
// A forgery alters one thing, hashes on from there, and sets the digests and names to fit, under the same challenges. Each constraint must be the only one
// to refuse some forgery, so that none can be left out. An altered bit of a call that no constraint refuses must be a bit of the body or an absent sibling.
#include <cstdio>
#include <set>
#include <string>
#include "field.h"
namespace forge {
using namespace seal;
inline thread_local struct { const State* at = nullptr; int lane = 0; u64 mask = 0; int value = -1, seen = 0; } plan;
inline void call(const State* at, State& s) { if (at == plan.at) s[plan.lane] ^= plan.mask; }
inline void value(F& x) { if (plan.seen++ == plan.value) x += 1; }
}
#define FORGE(...) __VA_ARGS__
#include "full_item.h"
using namespace seal;
static Bytes slurp(const std::string& f) { FILE* a = fopen(f.c_str(), "rb"); if (!a) return {}; Bytes b; u8 t[65536]; for (size_t n; (n = fread(t, 1, sizeof t, a));) b.insert(b.end(), t, t + n); fclose(a); return b; }
using States = std::vector<State>;

struct Bench {
  const GroupKit& K; const Program& P; FullItem& it; std::vector<Lin> maps; ApprovalCoins coins; u32 base, rows;
  Words w; States In, Out; Vec value; std::vector<Vec> late[2];   // late[k][word]: its value when one row weighs 1, by row
  Bench(const GroupKit& K, const Program& P, FullItem& it) : K(K), P(P), it(it), coins(K.A, it.ac.data()), base(K.at.ncall), rows(P.rows.size()), In(P.ncall) {
    for (auto& m : P.maps) maps.emplace_back(m.data());
    Vec nu(P.nr()); it.words(nu.data(), w); it.calls(In.data()); for (auto& s : In) Out.push_back(perm(s));
    late[0].assign(7648, Vec(40)); late[1].assign(V_LATE, Vec(185)); GroupCoins n(K.G, it.co.data());
    for (int q = 0; q < 40; q++) { Vec e(40), o(7648); e[q] = 1; lateWords(n.y, it.columns->mb, e.data(), o.data()); for (int k = 0; k < 7648; k++) late[0][k][q] = o[k]; }
    for (int j = 0; j < 185; j++) { Vec e(185), o(V_LATE); e[j] = 1; coins.late(e.data(), o.data()); for (u32 k = 0; k < V_LATE; k++) late[1][k][j] = o[k]; }
    value.resize(P.W.size()); for (u32 i = 0; i < value.size(); i++) value[i] = wire(i, In, Out, value, w[0].data(), w[2].data());
  }
  static u64 lane(u32 l, const States& In, const States& Out) { return l == NOL ? 0 : (l & 1 ? Out : In)[l / 50][l / 2 % 25]; }
  F wire(u32 i, const States& In, const States& Out, const Vec& a, const F* group, const F* approval) const {
    auto& q = P.W[i]; bool second = i >= P.fw;
    if (q.t == VIEW) { F x(lane(q.lanes[0], In, Out) ^ lane(q.lanes[1], In, Out), lane(q.lanes[2], In, Out) ^ lane(q.lanes[3], In, Out)); return q.map ? maps[q.map](x) : x; }
    if (q.t == LATE) return 0;
    if (q.t != SUM) return q.k < (second ? V_PATH : W_PATH) ? (second ? approval : group)[q.k] : w[2 * second][q.k];
    F s = q.kc; for (u32 x : q.xs) s += a[x];
    for (auto u : q.ls) s += u.second * a[u.first];
    for (auto u : q.ps) s += a[u.first] * a[u.second];
    return s;
  }
  /// One forgery: its calls, and the first words of the group and of the approval.
  struct Try {
    const Bench& B; States In, Out; F group[W_PATH], approval[V_PATH]; Vec a, defect; std::vector<u8> moved;
    explicit Try(const Bench& B) : B(B), In(B.In), Out(B.Out), a(B.value), defect(B.rows), moved(a.size()) {}
    void groupCalls(const GroupBody& b, const Head& h) { u32 place[40]; memcpy(place, &B.it.co[B.K.T.n6()], 160); b.calls(B.K.T, h, place, In.data()); }
    void approvalCalls(const u8* wire, const u8* rk, const u8* m) { forge::plan.seen = 0; B.coins.calls(wire, rk, m, B.it.h.g(), &In[B.base]); }
    /// Outputs, and the digests and names that fit them.
    void fit() {
      for (size_t c = 0; c < In.size(); c++) Out[c] = In[c] == B.In[c] ? B.Out[c] : perm(In[c]);
      std::copy(&B.w[0][0], &B.w[0][W_PATH], group); std::copy(&B.w[2][0], &B.w[2][V_PATH], approval);
      auto digest = [&](F* o, u32 c) { u8 d[64] = {}; memcpy(d, Out[c].data(), 60); memcpy((void*)o, d, 64); };
      for (int i = 0; i < 7; i++) digest(group + 4 * i, B.K.at.last[i] + 3);
      digest(approval, B.base + A_C1), digest(approval + 4, B.base + A_C2), digest(approval + 8, B.base + A_C3);
      for (u32 t = 0; t < 6; t++) if (t / 2 != 1 || B.it.h.p()) {
        F* o = group + (t < 4 ? W_NF + 2 * t : t == 4 ? W_NAME : W_PREV); const State& y = Out[B.K.at.names + t];
        o[0] = F((y[0] & ~1ULL) | (~y[0] >> 1 & 1), y[1]); o[1] = F(y[2], y[3]);
      }
    }
    /// The constraints that fail: rows, then halves of fixed rows.
    std::vector<u32> failing() {
      const Program& P = B.P; std::vector<u8> call(In.size() + 1); for (size_t c = 0; c < In.size(); c++) call[c] = In[c] != B.In[c];
      for (u32 i = 0; i < a.size(); i++) {
        auto& q = P.W[i]; bool touched = q.t == WORD && q.k < W_PATH;
        if (q.t == VIEW) for (u32 l : q.lanes) touched |= l != NOL && call[l / 50];
        if (q.t == SUM) { for (u32 x : q.xs) touched |= moved[x]; for (auto& u : q.ls) touched |= moved[u.first]; for (auto u : q.ps) touched |= moved[u.first] | moved[u.second]; }
        a[i] = touched ? B.wire(i, In, Out, a, group, approval) : B.value[i]; moved[i] = touched && a[i] != B.value[i];
      }
      for (u32 j = 0; j < B.rows; j++) defect[j] = a[P.rows[j]] + B.value[P.rows[j]];
      for (int k = 0; k < 2; k++) for (auto [u, v] : P.W[P.rows[k ? B.rows - 1 : B.K.fa - 1]].ps) if (moved[v]) {
        auto& l = B.late[k][P.W[u].k]; F d = a[v] + B.value[v]; for (size_t j = 0; j < l.size(); j++) if (!l[j].zero()) defect[k * B.K.fa + j] += l[j] * d;
      }
      std::vector<u32> bad; for (u32 j = 0; j < B.rows; j++) if (!defect[j].zero()) bad.push_back(j);
      for (u32 j = 0; j < P.fixed.size(); j++) {
        auto& f = P.fixed[j]; auto l = [&](int i) { return lane(f.lanes[i], In, Out); };
        if ((l(0) ^ l(1) ^ l(4)) != f.c.lo()) bad.push_back(B.rows + 2 * j);
        if ((l(2) ^ l(3) ^ l(5)) != f.c.hi()) bad.push_back(B.rows + 2 * j + 1);
      }
      return bad;
    }
    /// Moves the hints to the values of the columns' tests.
    void hints() { failing(); u64 h[100]; memcpy(h, &B.In[B.K.at.hints], 800); for (int q = 0; q < 40; q++) (F::load(h + 2 * q) + phiInv(defect[q])).store(h + 2 * q); memcpy(&In[B.K.at.hints], h, 800); fit(); }
    /// Moves the first symbol of each column so that its test passes, and then the hints.
    void columns(GroupBody& b) {
      groupCalls(b, B.it.h); fit(); failing(); auto low = [](F x) { return symbols(phiInv(x).lo() & 65535); };
      for (int q = 0; q < 40; q++) { u16 d = phiInv(low(defect[q]) * inverse(low(B.it.columns->word(q, 8)))).lo(); b.columns[q][32] ^= d; b.columns[q][33] ^= d >> 8; }
      groupCalls(b, B.it.h); fit(); hints();
    }
    u64 firstChange() const { for (size_t c = 0; c < In.size(); c++) for (int l = 0; l < 25; l++) if (u64 d = In[c][l] ^ B.In[c][l]) return (25 * c + l) * 64 + __builtin_ctzll(d); return ~0ULL; }
  };
};

int main(int argc, char** argv) {
  std::string dir = std::string(argv[1]) + "/"; threads = atoi(argv[2]);
  GroupKit K(slurp(dir + "tables")); memcpy(K.approvalType.data(), slurp(dir + "aty").data(), 32);
  Program P = K.program(true); const Tables& T = K.T; size_t rows = P.rows.size(); std::vector<std::atomic<bool>> alone(rows + 2 * P.fixed.size()); int faults = 0;
  for (int x = 3; x < argc; x++) {
    auto f = [&](const char* e) { return slurp(dir + argv[x] + "." + e); };
    Bytes head = f("head"), stub = f("stub"), as = f("astub"), body = f("body"), ap = f("approval"); Head h; memcpy(h.b, head.data(), 784);
    char name[32]; snprintf(name, 32, "rows-%016llx", (unsigned long long)__builtin_bswap64(*(u64*)(h.b + Head::NR))); Bytes table = slurp(dir + name);
    FullItem it(K, head.data(), K.table(h, table.data()), stub.data(), as.data()); need(it.derive() && it.hold(body.data(), body.size(), ap.data(), ap.size()));
    Bench B(K, P, it); GroupBody honest; honest.read(T, h, body.data(), body.size()); { Bench::Try t(B); t.fit(); need(t.failing().empty()); }
    std::atomic<long> tries{0}, one{0}; std::mutex guard; std::set<u64> free[3];   // where the forgeries that pass differ first: in calls, in wires, not counted
    // make(i, t) makes forgery i in t
    auto run = [&](size_t n, int list, auto make) {
      parallel((n + 63) / 64, [&](size_t block) {
        Bench::Try t(B);
        for (size_t i = 64 * block; i < std::min(n, 64 * block + 64); i++) {
          t.In = B.In; make(i, t); forge::plan = {}; auto bad = t.failing(); tries++;
          if (bad.size() == 1) one++, alone[bad[0]] = true;
          if (bad.empty()) { std::lock_guard<std::mutex> lock(guard); free[list].insert(t.firstChange()); }
        }
      });
    };
    const u8* m = h.b + Head::M; u32 base = K.at.ncall;
    // the low bit of each 16 bits of each call's input
    run(100 * P.ncall, 0, [&](size_t i, auto& t) {
      u32 c = i / 100; int l = i / 4 % 25; u64 mask = 1ULL << 16 * (i % 4); forge::plan = {&t.In[c], l, mask};
      if (c >= base) t.approvalCalls(ap.data(), honest.rk, m); else if (c >= K.at.hints && c < K.at.roots) t.In[c][l] ^= mask; else t.groupCalls(honest, h);
      t.fit();
    });
    // the same in the two wires
    run(body.size() / 2, 1, [&](size_t i, auto& t) { Bytes y = body; y[2 * i] ^= 1; GroupBody b; b.read(T, h, y.data(), y.size()); t.groupCalls(b, h); if (memcmp(b.rk, honest.rk, 112)) t.approvalCalls(ap.data(), b.rk, m); t.fit(); t.hints(); });
    run(ap.size() / 2, 1, [&](size_t i, auto& t) { Bytes y = ap; y[2 * i] ^= 1; t.approvalCalls(y.data(), honest.rk, m); t.fit(); });
    // another digest or name; calls under another nx, txid or rk; a false value where the approval's wire leaves one out
    run(8 * 44, 2, [&](size_t i, auto& t) { t.fit(); t.group[i / 8] += F::x(16 * (i % 8) + 1); });
    run(8 * 12, 2, [&](size_t i, auto& t) { t.fit(); t.approval[i / 8] += F::x(16 * (i % 8) + 1); });
    run(16, 0, [&](size_t i, auto& t) { Head g = h; g.b[Head::NX + 2 * i] ^= 1; t.groupCalls(honest, g); t.fit(); });
    run(16, 0, [&](size_t i, auto& t) { u8 y[32]; memcpy(y, m, 32); y[2 * i] ^= 1; t.approvalCalls(ap.data(), honest.rk, y); t.fit(); });
    run(56, 0, [&](size_t i, auto& t) { u8 y[112]; memcpy(y, honest.rk, 112); y[2 * i] ^= 1; t.approvalCalls(ap.data(), y, m); t.fit(); });
    run(17 + 37, 0, [&](size_t i, auto& t) { forge::plan.value = i; t.approvalCalls(ap.data(), honest.rk, m); t.fit(); });
    // a symbol of fill or of the last message, with the columns' tests made to pass
    run(40 * 4, 2, [&](size_t i, auto& t) { GroupBody b = honest; auto& c = b.columns[i / 4]; c[i % 4 ? c.size() - 2 * (i % 4) : 142] ^= 1; t.columns(b); });
    run(64, 2, [&](size_t i, auto& t) { Bytes y = body; y[honest.message[6] - body.data() + 218 * i] ^= 1; GroupBody b; b.read(T, h, y.data(), y.size()); t.columns(b); });
    // a second nullifier where none is due, with rk moved so that the first test of the sumcheck passes
    run(8 * !h.p(), 0, [&](size_t i, auto& t) {
      GroupBody b = honest; b.ports[128 + 16 * i] ^= 1; t.groupCalls(b, h); t.fit(); t.failing();
      (F::load(b.rk) + phiInv(t.defect[K.fa - 6] * inverse(B.w[0][W_PORT + T.ports()]))).store(b.rk); t.groupCalls(b, h); t.approvalCalls(ap.data(), b.rk, m); t.fit();
    });
    long absent = 0, other = 0;
    for (u64 z : free[0]) if (!free[1].count(z)) {
      u32 c = z / 1600, l = z / 64 % 25; bool sibling = false;
      for (int i = 0; i < 7; i++) for (u32 k = 0; k < 3; k++) sibling |= c == K.at.last[i] + 1 + k && ((h.g() >> k ^ 1) << k) >= h.groups() && l / 8 == (~h.g() >> k & 1);
      if (sibling) absent++; else if (other++ < 40) printf("  free: call %d lane %u bit %d\n", int(c), l, int(z % 64));
    }
    printf("item %s (p %u, group %u of %u): forgeries %ld, refused by one constraint %ld; free bits of calls %zu, of them in the wires %zu, in absent siblings %ld, others %ld\n",
      argv[x], h.p(), h.g(), h.groups(), tries.load(), one.load(), free[0].size(), free[0].size() - absent - other, absent, other);
    faults += other;
  }
  long all = 0, missed = 0;
  for (size_t j = 0; j < alone.size(); j++) {
    if (j < rows ? P.one(j) : P.fixed[(j - rows) / 2].lanes[2 * ((j - rows) % 2)] == NOL) continue;
    all++; if (!alone[j]) { missed++; if (j < rows) printf("  never alone: row %zu\n", j); else { u32 l = P.fixed[(j - rows) / 2].lanes[2 * ((j - rows) % 2)]; printf("  never alone: link on call %u lane %u\n", l / 50, l / 2 % 25); } }
  }
  printf("constraints %ld, never the only one to refuse %ld\n", all, missed); return faults + missed > 0;
}
