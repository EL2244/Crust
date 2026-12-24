// test_reader SITES : proves random calls under a stand-in for steps 1 to 3 while logging the trees' calls, then reads the calls back from parts of the log.
#include <random>
#include "code.h"
#include "reader.h"
#include "stand_in.h"
using namespace seal;
static std::vector<std::pair<Digest, Call>> all;
int main(int argc, char** argv) {
  if (argc != 2 || atol(argv[1]) < 1 || entryFor(atol(argv[1])) >= 105) { fputs("usage: test_reader SITES\n", stderr); return 2; }
  int bad = 0; size_t n = atol(argv[1]); Shape E = shapeAt(entryFor(n)); const Level& L = E.levels[0]; std::mt19937_64 g(n); std::vector<State> In(E.J, IDLE); Digest sid{7};
  for (size_t c = 0; c < n; c++) for (u64& x : In[c]) x = g();
  logCalls = [](const Lanes* w, const Lanes* h) { for (int u = 0; u < 8; u++) { auto& e = all.emplace_back(); for (int i = 0; i < 4; i++) ((u64*)e.first.data())[i] = h[i][u]; for (int i = 0; i < 16; i++) e.second[i] = w[i][u]; } };
  Writer w(sid); proveBack(w, E, In.data(), [&](int l) { return proveStandIn(w, In, l); }); Bytes s = w.finish();
  printf("sites %zu entry %u: %u columns of %u words, k %u, agreement %u\n", n, E.number, L.N(), L.w, L.k(), L.A);
  for (u32 keep : {L.N() / 64, L.A, L.A - 1}) {   // the log keeps the calls of that many columns, drawn at random, and all nodes
    std::vector<bool> in(L.N()); for (u32 c = 0; c < keep;) { u32 q = g() % L.N(); c += !in[q]; in[q] = true; }
    Log log; for (auto& e : all) if ((e.second[0] >> 40 & 255) == 21 || in[(e.second[0] >> 8 & 0xffffffff) % L.N()]) log.calls.insert(e);
    Reader r(sid, s.data(), s.size()); Reading x = read(r, E, [&](int l) { return readStandIn(r, l); }, log);
    printf("columns found %zu, passing %zu: %s\n", x.found, x.passing, x.In.empty() ? "no reading" : x.In == In ? "all calls read" : "WRONG"); bad += keep >= L.A ? x.In != In : !x.In.empty();
  }
  u32 k = 64, rows = 3;   // the equation D U = P, with wrong columns
  for (int wrong : {0, 1, 13, 14}) {
    std::vector<Vec> T(rows, Vec(k)), U; Vec x;
    for (auto& t : T) for (F& a : t) a = F(g(), g());
    for (u32 i = 0; i < k + 26; i++) { x.push_back(om(1000 * i + 5)); Vec X = Xt(x[i], 1, 6); U.emplace_back(); for (auto& t : T) U[i].push_back(dot(t.data(), X.data(), k)); }
    for (int i = 0; i < wrong; i++) U[6 * i + 1][i % rows] += F(g(), g());
    auto R = solve(k, x, U); printf("%d wrong columns among k + 26: %s\n", wrong, !R ? "no solution" : *R == T ? "decoded" : "WRONG"); bad += wrong <= 13 ? !R || *R != T : bool(R);
  }
  return bad > 0;
}
