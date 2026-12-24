// test_lists ITEMS LIB WORK: what the library refuses before it reads a proof. ITEMS holds first-stage groups at capacity 64 (dump_items.py).
// Each case breaks one rule for statements, challenges, lists or circuit files.
#include <cstdio>
#include <filesystem>
#include "judged.h"
#include "library.cpp"
static int wrong = 0;
static void expect(const char* what, bool taken, bool want = false) { printf("%-52s %s\n", what, taken ? "taken" : "refused"); wrong += taken != want; }
template <class Fn> static bool runs(Fn f) { return judged([&] { try { return bool(f()); } catch (std::exception&) { return false; } }); }
struct Group {
  Bytes head, stub, as, body, ap, tab; jc c;
  Group(const std::string& dir, int i) {
    auto f = [&](const char* e) { return readFile(dir + std::to_string(i) + "." + e); };
    head = f("head"), stub = f("stub"), as = f("astub"), body = f("body"), ap = f("approval"); tab.resize(784); need(head.size() == 784 && stub.size() == 420);
    char name[32]; snprintf(name, 32, "rows-%016llx", (unsigned long long)__builtin_bswap64(*(u64*)&head[Head::NR])); append(tab, readFile(dir + name));
  }
  seal_item item() { c = {head.data(), tab.data(), stub.data(), as.size() ? as.data() : nullptr, body.data(), body.size(), ap.data(), ap.size(), nullptr, 0}; return {0, 0, &c, nullptr, nullptr, 0}; }
  void set(int at, u64 x, int n = 4) { memcpy(&head[at], &x, n); }
  std::unique_ptr<FullItem> full() { Head h; memcpy(h.b, head.data(), 784); auto& K = *branch.groups[0]; return std::make_unique<FullItem>(K, h.b, K.table(h, &tab[784]), stub.data(), as.size() ? as.data() : nullptr); }
  /// New digests that grind as Derive asks, but by one bit less in round r.
  void grind(u32 r) {
    u8 in[128 + 64 * 7] = {}, y[64]; memcpy(in, &head[Head::TY], 96);
    for (u32 i = 0; i < 7; i++) {
      u32 t = (i + 1) << 24, b = i == 6 ? 20 : 18; memcpy(in + 188 + 64 * i, &t, 4);
      for (u32 n = 0;; n++) { memcpy(in + 128 + 64 * i, &n, 4); Answer(4, "q", in, 192 + 64 * i).out(y, 64, 0); if (le32(y) % (1u << b) == u32(i == r) << (b - 1)) break; }
      memcpy(&stub[60 * i], in + 128 + 64 * i, 60); memcpy(in + 96, y + 32, 32);
    }
  }
};
int main(int argc, char** argv) {
  if (argc != 4) { fputs("usage: test_lists ITEMS LIB WORK\n", stderr); return 2; }
  std::string dir = std::string(argv[1]) + "/", work = argv[3], good = work + "/files", bad = work + "/spoiled"; namespace fs = std::filesystem;
  Bytes pid = readFile(dir + "pid"), aty = readFile(dir + "aty"), ty(64), bd(32); unsigned K = 64, timing[3] = {}; u8 f0[32], fd[32]; need(pid.size() == 32 && aty.size() == 32);
  const Group lone(dir, 2), first(dir, 3), second(dir, 4), last(dir, 5); memcpy(ty.data(), &lone.head[Head::TY], 32);
  fs::create_directories(good); need(!seal_files(good.c_str(), argv[2], pid.data(), 1, &K, 1, timing, f0));
  auto init = [&](const std::string& d, unsigned k = 64) { return !seal_init(d.c_str(), argv[2], pid.data(), 1, &k, 1, bd.data(), ty.data(), aty.data(), nullptr, 0, f0, fd); };

  puts("== circuit files");
  auto spoiled = [&](const char* what, const char* file, auto change) {
    fs::remove_all(bad); fs::copy(good, bad); Bytes b = readFile(bad + "/" + file); change(b); writeFile(bad + "/" + file, b); expect(what, init(bad));
  };
  auto item = [&](const char* what, auto change) {
    spoiled(what, "tabs", [&](Bytes& b) { Files f; f.steps = 1; f.tabs = b; auto v = f.items(); change(v); b = Files::pack(v); });
  };
  for (const char* f : {"full0", "pair0", "head0-5"}) spoiled((std::string("another constant in ") + f).c_str(), f, [](Bytes& b) { b[b.size() - 16] ^= 1; });
  spoiled("another matrix", "hm", [](Bytes& b) { b[7] ^= 1; });
  spoiled("a longer matrix", "hm", [](Bytes& b) { b.push_back(0); });
  spoiled("tabs with four bytes more", "tabs", [](Bytes& b) { b.resize(b.size() + 4); });
  spoiled("tabs with an item past the end", "tabs", [](Bytes& b) { b[64 + 4] = 1; });
  item("tabs with an item more", [](auto& v) { v.emplace_back(); });
  item("another table for approval proofs", [](auto& v) { v[1][60] ^= 1; });
  fs::remove_all(bad); fs::copy(good, bad); fs::remove(bad + "/approval"); expect("a missing file", init(bad));
  expect("the files of another capacity", init(good, 128));
  { Files f; f.steps = 1; f.tabs = readFile(good + "/tabs"); auto v = f.items(); v[3 + 48 + 3][8] ^= 1; fs::copy(good + "/approval", bad); writeFile(bad + "/tabs", Files::pack(v));
    Group g = lone; auto x = g.item(); need(init(bad)); expect("a cover with a product that no wire has", seal_sites(1, &x) >= 0); }
  expect("the branch's files", init(good), true);
  { // each number of the group proof's tables in turn made far too large: what is taken must serve without a fault of memory
    Bytes b = readFile(dir + "tables"); int tried = 0, taken = 0; Bytes co(1 << 17, 7); Head h; memcpy(h.b, lone.head.data(), 784); Records R = Records::fromRows(&lone.tab[784], h.e(), branch.groups[0]->T.TN);
    for (size_t i = 66; i < b.size() / 8; i += i < 100 || i + 60 > b.size() / 8 ? 1 : 397) for (u64 x : {u64(1700), u64(1) << 31, ~u64(0)}) {
      Bytes c = b; memcpy(&c[8 * i], &x, 8); tried++;
      taken += runs([&] { Tables T(c); need(T.K == 64); GroupConstants K(T); GroupCoins n(K, co.data()); Vec w(T.PC()); sumWords(K, n, h, FoldedTops(K, R), w.data()); return true; });
    }
    b.resize(b.size() / 2); expect("half of the tables", runs([&] { return Tables(b).K; }));
    printf("altered tables %d, taken %d\n", tried, taken);
  }

  puts("== statements");
  auto statement = [&](const char* what, Group g, auto change) { change(g); auto x = g.item(); expect(what, seal_sites(1, &x) >= 0); };
  statement("three inputs a group", lone, [](Group& g) { g.set(0, 3); });
  statement("another capacity", lone, [](Group& g) { g.set(4, 128); });
  statement("an epoch past the capacity", lone, [](Group& g) { g.set(8, 65); });
  statement("p = 2", lone, [](Group& g) { g.set(12, 2); });
  statement("an anchor at 2^25", lone, [](Group& g) { g.set(Head::L, 1 << 25); });
  statement("one action", lone, [](Group& g) { g.set(20, 1); });
  statement("a group past the last", last, [](Group& g) { g.set(20, 5 + 3 * 4096); });
  for (int at : {Head::FEE, Head::VP, Head::VN}) statement("a value of 2^51", lone, [&](Group& g) { g.set(at, 1ULL << 51, 8); });
  statement("no fee", lone, [](Group& g) { g.set(Head::FEE, 0, 8); });
  statement("a fee in a later group", second, [](Group& g) { g.set(Head::FEE, 1, 8); });
  statement("a balance of both signs", lone, [](Group& g) { g.set(Head::VP, 1, 8); g.set(Head::VN, 1, 8); });
  statement("another chain", lone, [](Group& g) { g.head[Head::PID] ^= 1; });
  statement("another type", lone, [](Group& g) { g.head[Head::TY] ^= 1; });
  statement("a second nullifier where none is due", lone, [](Group& g) { g.head[Head::CM - 1] = 1; });
  for (int j : {0, 1}) statement("a commitment of 63 bytes", lone, [&](Group& g) { g.head[Head::CM + 64 * j + 62] = 1; });
  statement("one approval for three groups", first, [](Group& g) { g.head[720] = 1; });
  statement("more approvals than groups", first, [](Group& g) { g.head[720] = 4; });
  statement("17 approvals", first, [](Group& g) { g.set(20, 40); g.head[720] = 17; });
  statement("a number of approvals past one byte", first, [](Group& g) { g.head[783] = 1; });

  puts("== challenges");
  { Group g = lone; g.head[Head::CM - 1] = 1; expect("Derive on a statement out of range", runs([&] { return g.full()->derive(); })); }
  { Group g = first; g.as.clear(); expect("a group without its approval proof", runs([&] { return g.full()->derive(); })); }
  { Group g = last; g.as = first.as; expect("an approval proof that is not due", runs([&] { return g.full()->derive(); })); }
  for (u32 r = 0; r < 8; r++) { Group g = lone; g.grind(r); expect(r < 7 ? "one grinding bit less in a round" : "all grinding bits", runs([&] { return g.full()->derive(); }), r == 7); }
  { int off = 0; for (u32 n : {32u, 64u, 129u}) for (u32 j = 0; j < 1 << 16; j++) off += offAxis(phiInv(wt(j)), n) != (j >= n);
    expect("a point on an axis of the sumcheck", off + runs([] { return offAxis(phiInv(wt(31)), 32); })); }
  { // the point theta in a subfield; a modulus that vanishes at an opened point
    auto& kit = *branch.groups[0]; Program P = kit.program(true); Vec nu(P.nr(), 1); Weights W; W.c = 1; W.y.assign(lg(64 * columnStride(kit.T)), 1);
    W.w = {Vec(P.npub), Vec(7648), Vec(V_WORDS), Vec(V_LATE)}; for (auto z : P.places) W.w[3 * (z.first >= P.fw)][P.W[z.first].k] = 1;
    auto fold = branch.types[0]->fold(nu.data(), W); need(bool(fold));
    for (int k = 0; k < 3; k++) {
      Group g = lone; auto it = g.full(); need(it->derive()); u8* co = it->co.data();
      if (k == 1) memset(co + 20480 + 16 * kit.T.nv() + 72, 0, 8);
      if (k == 2) { GroupCoins n(kit.G, co); (F::load(co) + phiInv(valueAt(n.M.data(), 641, n.y[17]))).store(co); }
      const char* what[] = {"the challenges as drawn", "a point in a subfield", "a modulus with a root at an opened point"};
      Words w; expect(what[k], runs([&] { it->words(nu.data(), w); return true; }), !k); expect("  the same, stacked", runs([&] { (*fold)(*it); return true; }), !k);
    }
    // weights that are not those of the places: the fold stands aside, and the words are summed plainly
    for (int k : {0, 3}) { Weights V = W; auto z = k ? P.places.back() : P.places[0]; V.w[k][P.W[z.first].k] = 2; expect("a fold on other weights", runs([&] { return branch.types[0]->fold(nu.data(), V); })); }
    W.y.resize(8); expect("a fold on too few challenges", runs([&] { return branch.types[0]->fold(nu.data(), W); }));
  }
  { Group g = lone; u8* r = &g.tab[784 + 80 + 64 * branch.groups[0]->T.TN]; r[7] = 2; expect("a record with too many subroots", runs([&] { Records::fromRows(&g.tab[784], 1, branch.groups[0]->T.TN); return true; })); }

  puts("== lists");
  Group g = lone; auto x = g.item();
  for (int step : {-1, 1}) { auto y = x; y.step = step; expect("a capacity that the branch lacks", seal_sites(1, &y) >= 0); }
  for (int kind : {-1, 1, 2, 3}) { auto y = x; y.kind = kind; expect("a sort of item that the stage lacks", seal_sites(1, &y) >= 0); }
  expect("an empty list", seal_sites(0, &x) >= 0);
  for (int n : {8, 9}) { std::vector<Group> v(n, lone); std::vector<seal_item> l; for (int i = 0; i < n; i++) v[i].head[Head::NR] ^= i, l.push_back(v[i].item()); expect(n == 8 ? "eight tables" : "nine tables", seal_sites(n, l.data()) >= 0, n == 8); }
  for (int n : {1424, 1425}) { std::vector<seal_item> l(n, x); expect(n == 1424 ? "as many groups as 2^21 sites hold" : "one group more", seal_sites(n, l.data()) >= 0, n == 1424); }
  { // lists of small records
    auto circuit = [](u32 rows, bool product) { Program P; P.ncall = 1; u32 v = P.view(0, {0}, {}); P.row(product ? P.product(v, v) : v); for (u32 i = 2; i < 2 * rows; i++) P.link({2}, 0); return Circuit(P); };
    Circuit plain = circuit(1, false), slow = circuit(1, true), wide = circuit(8193, false);
    auto fits = [&](std::vector<std::pair<const Circuit*, int>> l) { std::vector<Class> cs; for (auto [G, n] : l) cs.push_back({G, nullptr, std::vector<const Item*>(n)}); return runs([&] { fit(cs); return true; }); };
    using L = std::vector<std::pair<const Circuit*, int>>;
    expect("8,192 records", fits({{&plain, 8192}}), true); expect("8,193 records", fits({{&plain, 8193}}));
    expect("64 classes", fits(L(64, {&plain, 1})), true); expect("65 classes", fits(L(65, {&plain, 1})));
    expect("128 thin records with products", fits({{&slow, 128}}), true); expect("129 thin records with products", fits({{&slow, 129}}));
    for (int n : {32, 33}) { L l(n, {&plain, 1}); l[0] = {&wide, 4097}; expect(n == 32 ? "degree 32 in step 1" : "degree 33 in step 1", fits(l), n == 32); }
  }
  Bytes proof(1 << 17);
  for (int pay : {0, 1}) { seal_pay[32] = pay; long n = seal_close(1, &x, 1, 0, proof.data(), proof.size()); need(n > 0); expect(pay ? "a proof made for another pay field" : "a proof", !seal_verify(1, &x, proof.data(), n, 1, nullptr), !pay); }
  { // a proof for a group alone, whose approval proof is due
    seal_pay[32] = 0; Group a = first; a.as.clear(); auto it = a.full(); it->co = groupCoins(it->K.T, it->h, it->stub); need(it->hold(a.body.data(), a.body.size(), nullptr, 0));
    std::vector<Class> cs{{(*branch.G)(FULL), branch.types[FULL].get(), {it.get()}, true}}; Shape S = shapeAt(fit(cs)); std::vector<State> In(S.J, IDLE); it->calls(In.data());
    Writer w(sidOf(branch.fd, 1, S.number, cs, {FULL}, seal_pay)); bool holds;
    proveBack(w, S, In.data(), [&](int l) { return proveFront(w, cs, In.data(), S.J, l, holds); });
    Bytes b = w.finish(); auto y = a.item(); need(holds); expect("a proof that leaves out an approval proof", !seal_verify(1, &y, b.data(), b.size(), 1, nullptr));
  }
  printf("verdicts that are wrong %d\n", wrong); return wrong > 0;
}
