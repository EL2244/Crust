// test_items DIR [FLIPS [OUT]]: the programs of full items on real bodies (dump_items.py). The rows of an item must all vanish exactly when the libraries'
// own Check and Tie accept it. On accepted items, a flipped bit of a wire must break a row, and so must one of the statement.
// With OUT it writes the programs, words and calls, for comparison with the Lean validator's.
#include <chrono>
#include <cstdio>
#include <random>
#include <string>
#include "full_fold.h"
using namespace seal;
static Bytes slurp(const std::string& f) { FILE* a = fopen(f.c_str(), "rb"); if (!a) return {}; Bytes b; u8 t[65536]; for (size_t n; (n = fread(t, 1, sizeof t, a));) b.insert(b.end(), t, t + n); fclose(a); return b; }
static void dump(const std::string& f, const void* p, size_t n, const char* mode = "wb") { FILE* a = fopen(f.c_str(), mode); fwrite(p, 1, n, a); fclose(a); }
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
/// The number of rows that do not vanish; a late row counts in the rows whose weights it reads, so it is tested on random weights.
static int failing(const Program& P, const std::vector<Lin>& maps, const Item& it, const std::vector<State>& In, const Vec& nu, bool say) {
  Words w; it.words(nu.data(), w); std::vector<State> Out; for (auto& s : In) Out.push_back(perm(s));
  auto lane = [&](u32 l) { return l == NOL ? 0 : (l & 1 ? Out : In)[l / 50][l / 2 % 25]; };
  Vec a(P.W.size());
  for (u32 i = 0; i < a.size(); i++) {
    auto& q = P.W[i];
    if (q.t == VIEW) { F x(lane(q.lanes[0]) ^ lane(q.lanes[1]), lane(q.lanes[2]) ^ lane(q.lanes[3])); a[i] = q.map ? maps[q.map](x) : x; }
    else if (q.t == SUM) { F s = q.kc; for (u32 x : q.xs) s += a[x]; for (auto u : q.ls) s += u.second * a[u.first]; for (auto u : q.ps) s += a[u.first] * a[u.second]; a[i] = s; }
    else a[i] = w[2 * (i >= P.fw) + (q.t == LATE)].at(q.k);
  }
  int bad = 0; F total;
  for (u32 j = 0; j < P.rows.size(); j++) { F v = a[P.rows[j]]; total += P.one(j) ? v : nu[j] * v; }
  for (auto& f : P.fixed) { bool b = F(lane(f.lanes[0]) ^ lane(f.lanes[1]) ^ lane(f.lanes[4]), lane(f.lanes[2]) ^ lane(f.lanes[3]) ^ lane(f.lanes[5])) != f.c; bad += b; if (b && say) printf("  fixed row on lane %u\n", f.lanes[0]); }
  if (!total.zero() && say) for (u32 j = 40; j < P.rows.size(); j++) if (!a[P.rows[j]].zero() && !P.one(j)) printf("  row %u\n", j);
  return bad + !total.zero();
}
int main(int argc, char** argv) {
  std::string dir = std::string(argv[1]) + "/", out = argc > 3 ? std::string(argv[3]) + "/" : ""; Bytes count = slurp(dir + "count");
  int n = stoi(std::string(count.begin(), count.end())), tries = argc > 2 ? atoi(argv[2]) : 40;
  GroupKit K(slurp(dir + "tables")); memcpy(K.approvalType.data(), slurp(dir + "aty").data(), 32);
  Program P[2] = {K.program(false), K.program(true)}; std::vector<Lin> maps[2]; std::mt19937_64 rnd(1); Vec nu(1 << 15); for (auto& x : nu) x = F(rnd(), rnd());
  for (int k = 0; k < 2; k++) {
    size_t ps = 0, terms = 0; for (auto& q : P[k].W) ps += q.ps.size(), terms += q.xs.size() + q.ls.size();
    for (auto& m : P[k].maps) maps[k].emplace_back(m.data());
    printf("%s K %u: calls %u, wires %zu, products %zu, linear terms %zu, rows %zu + %zu, maps %zu, file %zu bytes\n", k ? "pair" : "full", K.T.K, P[k].ncall, P[k].W.size(), ps, terms,
      P[k].rows.size(), P[k].fixed.size(), P[k].maps.size(), P[k].bytes().size());
    if (out.size()) { Bytes b = P[k].bytes(); dump(out + (k ? "pair0" : "full0"), b.data(), b.size()); }
  }
  if (out.size()) { Bytes b = K.A.T.bytes(); dump(out + "aptab", b.data(), b.size()); dump(out + "nu", nu.data(), 16 * nu.size()); dump(out + "items", 0, 0); dump(out + "calls", 0, 0); }
  int taken = 0, flips = 0, differ = 0, good = 0, unread = 0, loose = 0, stated = 0; double best[6] = {9, 9, 9, 9, 9, 9}; std::vector<std::unique_ptr<FullItem>> items;
  for (int i = 0; i < n; i++) {
    auto f = [&](const char* e) { return slurp(dir + std::to_string(i) + "." + e); };
    Bytes head = f("head"), stub = f("stub"), as = f("astub"), body = f("body"), ap = f("approval"); Head h; memcpy(h.b, head.data(), 784);
    char name[32]; snprintf(name, 32, "rows-%016llx", (unsigned long long)__builtin_bswap64(*(u64*)(h.b + Head::NR))); Bytes rows = slurp(dir + name); bool want = f("ok")[0];
    auto it = std::make_unique<FullItem>(K, head.data(), K.table(h, rows.data()), stub.data(), as.size() ? as.data() : nullptr); bool p = it->pair;
    double t0 = now(); bool ok = it->derive(); double t1 = now(); it->digest(0); double t2 = now(); ok = ok && it->hold(body.data(), body.size(), ap.data(), ap.size()); double t3 = now();
    std::vector<State> In(P[p].ncall); if (ok) it->calls(In.data()); double t4 = now(); Words w; if (ok) it->words(nu.data(), w); double t5 = now();
    if (p && ok) { double d[5] = {t1 - t0, t2 - t1, t3 - t2, t4 - t3, t5 - t4}; for (int k = 0; k < 5; k++) best[k] = std::min(best[k], d[k]); }
    ok = ok && !failing(P[p], maps[p], *it, In, nu, want); good += want;
    if (ok != want) differ++, printf("item %d (%s, p %u, group %u of %u): Check says %d, the rows say %d\n", i, p ? "pair" : "full", h.p(), h.g(), h.groups(), want, ok);
    if (!ok) continue;
    if (out.size()) {
      u8 z = 0; Bytes r = f("recs"); dump(out + "items", &z, 1, "ab"); for (auto* b : {&head, &stub, &as, &r}) dump(out + "items", b->data(), b->size(), "ab");
      dump(out + "calls", In.data(), 200 * In.size(), "ab"); for (int k = 0; k < 4; k++) dump(out + std::to_string(i) + ".w" + std::to_string(k), w[k].data(), 16 * w[k].size());
    }
    for (int k = 0; k < tries; k++) {
      Bytes& b = p && k % 2 ? ap : body; size_t j = k < 8 ? rnd() % 2000 : rnd() % b.size(); u8 m = 1 << rnd() % 8;
      b[j] ^= m; it->calls(In.data()); taken += !failing(P[p], maps[p], *it, In, nu, false); flips++; b[j] ^= m;
    }
    {   // the bits of In that no row forces are those of the wires, and those that a wire leaves out as 0 or as a copy
      long halves = 0; for (auto& f : P[p].fixed) halves += (f.lanes[0] != NOL) + (f.lanes[2] != NOL);
      long forced = 512 * (421 + 40) + 40 * (128 + 16 + 16 * (-K.T.g.size() % 4)) + 32 * 7 + 256 + 1024 * !h.p();
      if (p) forced += 512 * (148 + 37) + 37 * (48 + 128 + 416) + 64 + 256 + 96 + 128 * 20;
      long left = 64 * (K.T.ports() > 24) + 512 * (h.groups() < 2); for (u32 l = 0; l < 3; l++) left += 3584 * (((h.g() >> l ^ 1) << l) >= h.groups());
      loose += 64 * (25 * P[p].ncall - halves) - forced - left != long(8 * (body.size() + ap.size() * p));
    }
    it->calls(In.data());
    for (int k = 0; k < tries; k++) {   // a flipped bit of the statement, under the same challenges
      size_t j = 12 + rnd() % 709; u8 m = 1 << rnd() % 8; it->h.b[j] ^= m;
      bool read = !(j >= Head::TY && j < Head::NX || j >= Head::NR && j < Head::NF || j >= 688 && j < 720 || !p && j >= Head::M && j < Head::A || !h.p() && j >= Head::NF + 64 && j < Head::CM || h.g() && j >= Head::FEE && j < Head::PID || j == 720 || j >= 20 && j < 24);
      if (read && it->h.fits()) stated++, unread += !failing(P[p], maps[p], *it, In, nu, false);
      it->h.b[j] ^= m;
    }
    items.push_back(std::move(it));
  }
  printf("items %d, accepted by Check %d, verdicts that differ %d; flipped bits taken: of wires %d of %d, of statements %d of %d; counts of free bits that differ from the wires' %d\n", n, good, differ, taken, flips, unread, stated, loose);
  std::vector<int> read(K.T.NPW); for (auto& z : K.T.port) read[z.k] = 1;
  printf("port words that no equation reads:"); for (u32 k = 0; k < K.T.NPW; k++) if (!read[k]) printf(" %u", k);
  puts("");
  // folded words against the plain sum, on weights of the form that a stacked class gives
  FullType type[2] = {{K, false}, {K, true}}; differ = 0;
  for (int p = 0; p < 2; p++) {
    Weights W; W.c = F(rnd(), rnd()); W.y.resize(lg(64 * columnStride(K.T))); for (auto& y : W.y) y = F(rnd(), rnd());
    Vec at = pwt(W.y.data(), W.c, W.y.size()); size_t len[4] = {P[p].npub, 7648, V_WORDS, V_LATE}; for (int k = 0; k < 4; k++) W.w[k].resize(len[k]);
    for (u32 i = 0; i < P[p].W.size(); i++) { auto& q = P[p].W[i]; if (q.t >= WORD) W.w[2 * (i >= P[p].fw) + (q.t == LATE)][q.k] = F(rnd(), rnd()); }
    for (auto z : P[p].places) { auto& q = P[p].W[z.first]; W.w[2 * (z.first >= P[p].fw) + (q.t == LATE)][q.k] = at.at(z.second); }
    double t0 = now(); auto fold = type[p].fold(nu.data(), W); double t1 = now(); if (!fold) { puts("no fold"); continue; }
    for (auto& it : items) if (it->pair == p) {
      Words w; it->words(nu.data(), w); F s; for (int k = 0; k < 4; k++) s += dot(w[k].data(), W.w[k].data(), w[k].size());
      differ += s != (*fold)(*it);
      for (int r = 0; r < 10; r++) { double a = now(); (*fold)(*it); if (p) best[5] = std::min(best[5], now() - a); }
    }
    if (p) fprintf(stderr, "fold set-up %.2f ms\n", 1e3 * (t1 - t0));
  }
  printf("folded sums that differ from the plain ones %d\n", differ);
  fprintf(stderr, "pair, least microseconds: derive %.0f digest %.0f columns %.0f calls %.0f words %.0f fold %.0f\n", 1e6 * best[0], 1e6 * best[1], 1e6 * best[2], 1e6 * best[3], 1e6 * best[4], 1e6 * best[5]);
}
