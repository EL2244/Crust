// test_back SITES THREADS [STEP] : proves random calls under a stand-in for steps 1 to 3 and verifies; then flips bits, reframes the proof, and lets the
// prover cheat (cheats.h), in every STEP-th message. test_back alone tests the 105 shapes.
#include <chrono>
#include <ctime>
#include <random>
#include "judged.h"
#include "stages.h"
#include "stand_in.h"
using namespace seal;
static double wall() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
/// What the verifier takes from a shape without a test: every cell has a place of its own, levels hold what they are handed, rounds keep their limits.
static bool sound(const Shape& E) {
  Layout Y(E); const Level& Z = E.levels[0]; bool ok = E.J % 16 == 0 && Z.lm >= E.g && Y.runs <= E.P * Y.per && 200 * E.P <= Z.w * Y.G;
  for (size_t j = 0; j < E.levels.size(); j++) {
    const Level& L = E.levels[j]; bool last = j + 1 == E.levels.size();
    for (u32 b : {L.gq, L.gf, L.gz, last ? L.gg : 5}) ok &= b >= 5 && b < 32;
    ok &= u64(L.nco) << L.lk < 1ULL << 32 && L.N() % 16 == 0 && L.H >= 2 && 16 * L.w <= 88 * 256;
    if (last) ok &= L.k() % 4 == 0 && 2 * L.np < 1022 && L.np + (1 << L.lm) < 1022;
    else ok &= L.w <= 16 && wordsAbove(L) <= E.levels[j + 1].w * E.levels[j + 1].k() && 7 * sampleCoins(L) < 1022 && L.t + (L.t + 1) / 2 + L.t3 < 1022;
  }
  return ok;
}
int main(int argc, char** argv) {
  if (argc < 2) { int n = 0; for (u32 e = 0; e < 105; e++) n += sound(shapeAt(e)); printf("shapes 105, in order %d\n", n); return n != 105; }
  if (argc < 3 || atol(argv[1]) < 1 || entryFor(atol(argv[1])) >= 105 || atoi(argv[2]) < 1) { fputs("usage: test_back [SITES THREADS [STEP]]\n", stderr); return 2; }
  size_t n = atol(argv[1]); threads = atoi(argv[2]); int step = argc > 3 ? atoi(argv[3]) : 0, bad = 0;
  Shape E = shapeAt(entryFor(n)); std::mt19937_64 g(n); std::vector<State> In(E.J, IDLE); Digest sid;
  for (size_t c = 0; c < n; c++) for (u64& x : In[c]) x = g();
  for (u8& x : sid) x = 7;
  double off = 0, offc = 0;
  auto prove = [&](std::string how, int lie = 0, bool coded = true) {
    setenv("CHEAT", how.c_str(), 1); Writer w(sid, coded);
    proveBack(w, E, In.data(), [&](int l) { double s = wall(), c = clock(); Front a = proveStandIn(w, In, l, lie); off = wall() - s; offc = clock() - c; return a; });
    return w.finish();
  };
  auto verify = [&](const Bytes& b, bool coded = true) { return judged([&] {
    try { Fenced f(b.data(), b.size()); Reader r(sid, f.p, b.size(), coded); verifyBack(r, E, [&](int l) { return readStandIn(r, l); }); r.finish(); return true; }
    catch (Refused&) { return false; }
  }); };
  double t = wall(), cpu = clock(); Bytes s = prove(""); t = wall() - t - off; cpu = (clock() - cpu - offc) / CLOCKS_PER_SEC;
  int messages = cheat::count["message"], th = threads, taken = 0; threads = 1;
  bool ok = verify(s); double v = 1e9;
  for (int i = 0; i < 5; i++) { double a = wall(); verify(s); v = std::min(v, wall() - a); }
  for (int i = 0; i < 200; i++) { Bytes b = s; b[g() % b.size()] ^= 1 << g() % 8; taken += verify(b); }
  printf("sites %zu entry %u levels %zu bytes %zu accepted %d flips taken %d of 200\n", n, E.number, E.levels.size(), s.size(), ok, taken); bad += !ok + taken;
  fprintf(stderr, "prove %.3f s wall, %.3f s cpu; verify %.2f ms\n", t, cpu, 1e3 * v);
  size_t k = s[0] | s[1] << 8; std::vector<Bytes> frames(7, s);   // k bytes of nonces
  frames[0].push_back(0); frames[1].pop_back(); frames[2].resize(1); frames[3].resize(k + 1);
  frames[4].insert(frames[4].begin() + 2 + k, 0); frames[4][0] = k + 1; frames[4][1] = (k + 1) >> 8;
  frames[5][1 + k] ^= 128; frames[6].assign(64, 255); frames[6][0] = 1; frames[6][1] = 0;
  taken = 0; for (auto& b : frames) taken += verify(b);
  printf(" other frames taken %d of 7\n", taken); bad += taken;
  if (step < 1) return bad > 0;
  threads = th; int stages = E.levels.size() > 1 ? 3 + 8 * (lg(E.J) + 10) : 0;   // the messages of step 4 are tried on one level only
  auto cheats = [&](const char* kind, int to, int by, bool coded = true) {
    int tries = 0; taken = 0;
    for (int i = 0; i < to; i += by) { if (i > 2 && i < stages) i = stages; Bytes b = prove(kind + (" " + std::to_string(i)), 0, coded); if (cheat::done) tries++, taken += verify(b, coded); }
    printf(" %s%s: taken %d of %d\n", kind, coded ? "" : ", whole nonces", taken, tries); bad += taken + !tries;
  };
  bool lie = verify(prove("", 1)); printf(" false value in step 3: taken %d\n", lie); bad += lie;
  cheats("table", E.levels.size(), 1); cheats("kept", E.levels.size(), 1); cheats("message", messages, step); cheats("unground", 2, 1); cheats("late", 3, 2);
  if (step == 1) { bool whole = verify(prove("", 0, false), false); printf(" whole nonces accepted %d\n", whole); bad += !whole; cheats("unground", 2, 1, false); }
  return bad > 0;
}
