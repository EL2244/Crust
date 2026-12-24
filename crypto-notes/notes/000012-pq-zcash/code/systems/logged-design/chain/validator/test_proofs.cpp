// test_proofs CHAIN (env FILES): each test of proofs/ on an input that only this test refuses, and on one beside it that passes.
// CHAIN gives the net, whose first branch is of the second stage with one capacity. Each case runs in a process of its own; all data are fixed.
#define PROOFS
#include "ledger.h"
#include <sys/wait.h>
#include <filesystem>
using namespace pv;
static int cases, failed;
typedef function<void()> Run;
/// The reason of the refusal, or "" if there is none
static B reason(const Run& f) { try { f(); } catch (Ref& x) { return x.r; } return ""; }
static void expectStatus(const B& name, int want, const function<int()>& f) {
  fflush(stdout); int status, pid = fork();
  if (!pid) { alarm(60); close(2); _exit(f()); }
  waitpid(pid, &status, 0); cases++;
  if (!WIFEXITED(status) || WEXITSTATUS(status) != want) failed++, printf("FAILS %s\n", name.c_str());
}
static void expect(const B& name, const char* why, const Run& f) { expectStatus(name, 0, [&] { return reason(f) != why; }); }
static void holds(const B& name, const function<bool()>& f) { expectStatus(name, 0, [&] { return !f(); }); }
static void stops(const B& name, const Run& f) { expectStatus(name, 2, [&] { f(); return 0; }); }
static D32 number(u64 i) { D32 d; d.w[0] = i; return d; }
static B packed(const B& bits, char pad, size_t more) { B s((bits.size() + more) / 8 + 1, 0); for (size_t i = 0; i < 8 * s.size(); i++) if ((i < bits.size() ? bits[i] : pad) == '1') s[i / 8] |= 1 << i % 8; return s; }
static B framedProof(const B& nonces, const B& rest) { return le(nonces.size(), 2) + nonces + rest; }
/// Finds nonces bit by bit, and gives the verdict of run on the proof with them.
static B solved(const B& rest, const function<void(Stream&)>& run) {
  auto verdict = [&](const B& bits, char pad, size_t more) { B p = framedProof(packed(bits, pad, more), rest); return reason([&] { Stream s(number(1), p); run(s); }); };
  for (B bits; bits.size() < 999; bits += verdict(bits + '0', '1', 64) == "vseal.nonce" ? '1' : '0') { B v = verdict(bits, '0', 0); if (v != "vseal.nonce" && v != "vseal.bits") return v; }
  return "no nonces";
}

static void streams() {
  auto on = [](B p, function<void(Stream&)> f) { return [=] { Stream s(number(1), p); f(s); }; };
  auto nothing = [](Stream&) {}; auto end = [](Stream& s) { s.end(); }; B zero(1, 0), ones(1, -1), w(64, 0);
  expect("shortest proof", "", on(framedProof(zero, ""), nothing));
  expect("one byte", "vseal", on(zero, nothing));
  expect("no nonces", "vseal", on(B(2, 0), nothing));
  expect("nonces cut", "vseal", on(le(1, 2), nothing));
  expect("message cut", "vseal", on(framedProof(zero, B(15, 0)), [](Stream& s) { s.send(1); }));
  expect("nonce past its bytes", "vseal.bits", on(framedProof(ones, w), [](Stream& s) { s.round(5, 1); }));
  for (auto c : {array<int, 3>{0, 1, 0}, {1, 1, 1}, {31, 1, 1}, {32, 1, 0}, {5, 1021, 1}, {5, 1022, 0}})
    expect("round " + to_string(c[0]) + " " + to_string(c[1]), c[2] ? "vseal.bits" : "vseal", on(framedProof(ones, ""), [=](Stream& s) { s.round(c[0], c[1]); }));
  expect("high part 512", "vseal", on(framedProof(packed(B(512, '1'), '0', 0), ""), [](Stream& s) { s.round(5, 1); }));
  holds("high part 511", [&] { return reason(on(framedProof(packed(B(511, '1'), '0', 0), ""), [](Stream& s) { s.round(5, 1); })) != "vseal"; });
  for (int b : {1, 2, 5, 7, 10}) holds("least nonce, " + to_string(b) + " bits", [&] {   // against one call at a time
    for (u64 i = 0; i < 200; i++) {
      u64 high = i % 3, low = b > 7 ? i % 8 : 0, first = (high << (b - 1)) + 64 * low; B bits = B(high, '1') + '0', want = "vseal.nonce", got; u8 o[64];
      for (int k = 0; k + 7 < b; k++) bits += '0' + (low >> k & 1);
      for (u64 k = min(1 << (b - 1), 64); k--;) { Call c(2, 0, 0, b, 0, number(i)); c.w[11] = first + k; b2((u8*)c.w, o); if (LE(o + 48, 8) % (1 << b) == 0) want.assign((char*)o + 32, 16); }
      B p = framedProof(packed(bits, '0', 0), ""), why = reason([&] { Stream s(number(i), p); F x = s.coin(b); got.assign((char*)&x, 16); });
      if (why + got != want) return false;
    }
    return true;
  });
  holds("coins off the half field", [] { return !offHalf(phi(F(~0ull))) && !offHalf(ZERO) && offHalf(phi(F(0, 1))); });
  expect("two roots", "vseal", on(framedProof(zero, w), [](Stream& s) { s.root(1, 1); s.root(1, 1); }));
  holds("end", [&] {
    auto after = [&](size_t n, int words, bool root) { return solved(B(n, 0), [=](Stream& s) { s.round(5, 1); if (words) s.send(words); if (root) s.root(1, 1); s.end(); }); };
    return after(0, 0, 0) == "" && after(64, 4, 0) == "" && after(1, 0, 0) == "vseal" && after(16, 1, 0) == "vseal" && after(32, 0, 1) == "vseal";
  });
  expect("a byte of nonces left", "vseal", on(framedProof(zero, ""), end));
  holds("a nonce bit left", [&] {
    for (u64 i = 0;; i++) { B p = framedProof(zero, ""), q = framedProof(B(1, -128), ""); auto f = [&](const B& x) { return reason([&] { Stream s(number(i), x); s.round(5, 1); s.end(); }); };
      if (f(p) == "") return f(q) == "vseal"; }
  });
  holds("columns", [&] {   // two columns of 100 bytes under one root
    auto open = [&](int flip) { return solved(B(), [=](Stream&) {
      B c[2] = {B(100, 1), B(100, 2)}; D32 h[2];
      for (u32 q = 0; q < 2; q++) h[q] = Call(20, 0, 0, 0, q, Call(20, 1, 1, 0, q, number(1)).data(&c[q][0], 88).digest()).data(&c[q][88], 12).digest();
      B p = framedProof(zero, str(Call(21, 1, 0, 0, 0, number(1)).two(h[0], h[1]).digest()) + c[1] + str(h[0])); if (flip) p[flip] ^= 1;
      Stream s(number(1), p); s.root(1, 1); s.columns(0, 100, 2, {1, 1}); }); };
    return open(0) == "" && open(3) == "vseal" && open(134) == "vseal" && open(166) == "vseal";
  });
}

/// Two views and their product, in the format of File.lean. at[k] is the place of array k.
struct Toy {
  B s; size_t at[9];
  explicit Toy(int rows = 1) {
    auto wire = [](vector<u32> w) { B o; w.resize(14); for (u32 x : w) o += le(x, 4); return o; };
    B a[9] = {"", wire({0, 0, 0, 0, 0, NOL, NOL, NOL}) + wire({0, 0, 0, 0, 1, NOL, NOL, NOL}) + wire({1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1}), "", "", "", le(0, 4) + le(1, 4), B(16, 0)};
    static const int width[9] = {24, 56, 4, 4, 8, 8, 16, 16, 48}; while (rows--) a[3] += le(2, 4);
    s = zf(le(1, 4), 24); for (int i = 0; i < 9; i++) s += le(a[i].size() / width[i], 8), at[i] = s.size(), s += a[i];
  }
  Toy with(size_t o, u32 x) const { Toy t = *this; t.s.replace(o, 4, le(x, 4)); return t; }
  Program load(bool cover = true) const {
    return Program(s, NOL, 0, [=](int j) { return !cover ? B() : j == 0 ? le(0, 4) : j == 1 ? le(0, 4) + le(1, 4) : j == 3 ? le(2, 4) + le(0, 4) + le(1, 4) : B(); });
  }
};
static void fronts() {
  Toy t;
  holds("program", [&] { return t.load().nr() == 1; });
  stops("program cut", [&] { Toy u = t; u.s.pop_back(); u.load(); });
  stops("later wire", [&] { t.with(t.at[5], 2).load(); });
  holds("last lane", [&] { return t.with(t.at[1] + 16, 49).load().nr() == 1; });
  stops("lane of no call", [&] { t.with(t.at[1] + 16, 50).load(); });
  stops("map out of range", [&] { t.with(t.at[1] + 4, 1).load(); });
  stops("row out of range", [&] { t.with(t.at[3], 3).load(); });
  auto front = [](const Program& G, size_t count) { Class c{&G, count}; c.words = [](size_t, const V&) { return Words(); }; return vector<Class>{c}; };
  for (bool cover : {true, false}) holds(cover ? "product in the cover" : "product left out of the cover", [&] {
    Program G = t.load(cover); auto l = front(G, 1); return solved(B(999, 7), [&](Stream& s) { checkFront(s, l, 7); }) == (cover ? "" : "vseal");
  });
  for (int rows : {1, 2}) expect("degree " + to_string(31 + rows), rows == 1 ? "vseal.bits" : "vseal", [&] {
    Program G = Toy(rows).load(); B p = framedProof(B(1, -1), ""); Stream s(number(1), p); checkFront(s, front(G, 1ull << 32), 7);
  });
  expect("list at its limits", "", [] { refuseUnlessFits(8192, 64, 128, 8, 104); refuseUnlessFits(1, 1, 0, 0, 0); });
  size_t edge[5] = {8192, 64, 128, 8, 104};
  for (int i = 0; i < 5; i++) expect("list past limit " + to_string(i), "vseal.list", [&] { edge[i]++; refuseUnlessFits(edge[0], edge[1], edge[2], edge[3], edge[4]); });
  expect("empty list", "vseal.list", [] { branchFiles(BR[0]).verify({}, ""); });
}

/// Changes digest i of the stub until the first three bytes of round i's answer meet ok; link is that of the round before.
static B grindGroup(Stmt& x, int i, const B& link, const function<bool(const u8*)>& ok) {
  B d = x.head.substr(Stmt::TY, 96) + link; u8 a[64];
  for (int k = 0; k <= i; k++) d += x.stub.substr(60 * k, 60) + le(0, 3) + char(k + 1);
  for (u32 n = 0;; n++) { memcpy(&d[d.size() - 8], &n, 4); GB(4, "q", d).blk(0, a); if (ok(a)) { memcpy(&x.stub[60 * i + 56], &n, 4); return B((char*)a + 32, 32); } }
}
static void groups() {
  const Tables& T = *branchFiles(BR[0]).tables[0]; History none; Stmt x{zf(le(2, 4) + le(T.K, 4) + B(12, 0) + le(2, 4), 784), B(420, 0), "", &none, 0};
  auto bits = [](int n) { return [=](const u8* a) { return LE(a, 3) % (1 << n) == 0; }; };
  auto only = [](u32 set, u32 all) { return [=](const u8* a) { u32 w = LE(a, 3); return w & set && !(w & all & ~set); }; };
  B link[8] = {B(32, 0)}; for (int i = 0; i < 7; i++) link[i + 1] = grindGroup(x, i, link[i], bits(i < 6 ? 18 : 20));
  holds("group's rounds", [&] { B last; groupCoins(T, x, &last); return last == link[7]; });
  for (u32 set : {0xffu, 0xff00u, 0x30000u, 0xc0000u}) expect("last round not ground at " + to_string(set), "vderive", [&] { grindGroup(x, 6, link[6], only(set, 0xfffff)); groupCoins(T, x); });
  expect("sixth round not ground", "vderive", [&] { grindGroup(x, 6, grindGroup(x, 5, link[5], only(0x30000, 0x3ffff)), bits(20)); groupCoins(T, x); });
  u8 y[64] = {};
  expect("four coins in the half field", "vderive", [&] { firstOfFour(y, highHalf); });
  holds("the fourth coin", [&] { y[63] = 1; return firstOfFour(y, highHalf) == y + 48; });
  holds("coins off the axis", [] { return !offAxis(phiInv(WT[63]), 64) && offAxis(phiInv(WT[64]), 64) && !offAxis(ZERO, 1); });
  B co = groupCoins(T, x); size_t th = 20480 + 16 * T.nv() + 64;
  auto place = [&](int q, u32 stratum) { return [&, q, stratum] { co.replace(T.n6() + 4 * q, 4, le(1024 * stratum, 4)); Group(T, x, co); }; };
  expect("least stratum", "", place(5, 5)); expect("stratum too low", "vderive", place(5, 4));
  expect("last stratum", "", place(5, 29)); expect("stratum too high", "vderive", place(5, 30));
  expect("point in the half field", "vderive", [&] { co.replace(th + 8, 8, B(8, 0)); Group(T, x, co); });
  for (bool zero : {false, true}) for (bool fold : {false, true}) expect(B("modulus ") + (zero ? "zero" : "not zero") + (fold ? ", folded" : ""), zero ? "vderive" : "", [&] {
    if (zero) { Group G(T, x, co); F m = phiInv(G.M[0] + dot(G.M.data(), Xt(WT[G.place[39]], ONE, 641).data(), 641)); co.replace(0, 16, (char*)&m, 16); }
    V nu(40, ONE), w, w5; if (fold) GroupFold(T, nu, w, w5)(Group(T, x, co)); else Group(T, x, co).words(nu, w, w5);
  });
}

static void merges() {
  Branch& F_ = branchFiles(BR[0]); const MergeType& T = F_.slots->merge(3);
  // A one-slot proof over a cut slot of type ty. Its nonces grind, but for round miss, whose window holds none that does.
  auto derive = [&](int ty, int miss) { return [&, ty, miss] {
    MergeRecord r(T); Child ch[4] = {{0, ty, 8, B(32, 1), B(16, 2)}}; u64 nonce[8]; B link = T.pid; r.om = B(16, 3); r.depth = 0;
    for (int i = 0; i < 8; i++) if (T.w[i].B) {
      r.root[i] = B(64, i); r.place[i] = 0;
      GB q(4, "node round", link + char(i) + char(T.id) + (i ? i == 2 ? r.om : B() : '\0' + le(8 + (ty << 15), 3) + ch[0].name) + r.root[i] + B(7, 0));
      u8 a[64]; u32 n = 0; auto ground = [&] { memcpy(q.b + 124, &n, 4); q.blk(0, a); return LE(a, 4) % (1u << T.gb[i]) == 0; };
      while (!ground()) n++;
      nonce[T.ri[i]] = n / 64 - (i == miss); link.assign((char*)a + 32, 32);
    }
    deriveMerge(*F_.slots, *F_.approval, r, ch, nonce);
    if (r.name != nodeId(link + 'n' + char(T.id) + ch[0].value)) NO("name");
  }; };
  for (int ty : {1, 2, 3, 4}) expect("slot of type " + to_string(ty), "", derive(ty, -1));
  expect("slot of a type not admitted", "vnode.list", derive(5, -1));
  expect("last round not ground", "vnode", derive(1, 7));
  F I[128];
  expect("point off the half field", "", [&] { basisAt(frob(phi(F(5, 1)), 15), I); });
  expect("point in the half field", "vnode", [&] { basisAt(frob(phi(F(5)), 15), I); });
}

static void files() {
  namespace fs = std::filesystem; fs::path root = getenv("FILES"), from, to = root / ".." / ("spoiled." + to_string(getpid()));
  for (auto& e : fs::directory_iterator(root)) if (rdf(e.path() / "f0", 0) == BR[0].f0) from = e.path();
  if (from.empty()) { fprintf(stderr, "no circuit files with the digest of the branch record\n"); exit(2); }
  for (B name : {"", "tabs", "entries", "approval", "full0", "pair0", "head0-15", "top0-7"}) {
    fs::remove_all(to); fs::create_directories(to / from.filename()); fs::copy(from, to / from.filename());
    if (name.size()) { FILE* f = fopen((to / from.filename() / name).c_str(), "r+b"); if (!f) exit(2); int c = fgetc(f); rewind(f); fputc(c ^ 16, f); fclose(f); }
    expectStatus("files with " + name + " altered", name.size() ? 2 : 0, [&] { setenv("FILES", to.c_str(), 1); branchFiles(BR[0]); return 0; });
  }
  fs::remove_all(to);
  stops("another f0", [] { BR[0].f0[0] ^= 1; branchFiles(BR[0]); });
  stops("another n0", [] { BR[0].n0[0] ^= 1; branchFiles(BR[0]); });
}
static void ranges() {
  auto with = [](int rule, u64 x) { Br b = BR[0]; b.r[rule] = x; return inrange(b); };
  for (int r : {G0, PRC, RS, DS, DE, DT, DN}) holds(B(RN[r]) + " zero", [=] { return with(r, 1) && !with(r, 0); });
  for (auto c : {pair<int, u64>{RS, 16}, {ROOM, 1 << 14}, {BCAP, 1 << 28}, {NIT, 8192}, {SCAP, 1 << 14}, {HCAP, 16}, {RCAP, 8}, {LAM, EE - GG0}, {E_, 0xffffffff}})
    holds(B(RN[c.first]) + " too large", [=] { return with(c.first, c.second) && !with(c.first, c.second + 1); });
  expect("integer of eleven bytes", "parse", [] { B x = char(192) + B(9, 128) + char(1); Rd(x).leb(1 << 28); });
  holds("capacities", [] { Br b = BR[0]; auto k = [&](vector<u32> K) { b.K = K; return inrange(b); }; return k({1, 2, 3, 1022}) && !k({}) && !k({1023}) && !k({2, 2}) && !k({1, 2, 3, 4, 5}); });
}

int main(int, char** av) {
  finit(); B s = rdf(av[1]); const char* p = s.c_str(); net(jp(p));
  files(); ranges(); streams(); fronts(); groups(); merges();
  printf("cases %d failed %d\n", cases, failed); return failed > 0;
}
