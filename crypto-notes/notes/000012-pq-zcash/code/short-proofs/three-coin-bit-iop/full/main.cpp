// usage: coin MODE calls a m k2 eta a0 e P n1 t1 n2 t2 b1 b2 b3
//   run    proves and checks one statement, and prints sizes and counts
//   sizes  prints the mean body and hash calls over 32 proofs made without grinding
//   test   tries altered proofs and cheating provers
//   time   prints times and peak memory
#include <sys/resource.h>
#include <cstdio>
#include "prover.h"
#include "verifier.h"

static void hex(const char* n, const u8* b, int k) { printf("%s ", n); for (int i = 0; i < k; i++) printf("%02x", b[i]); puts(""); }
static double median(std::vector<double> v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; }
int main(int argc, char** argv) {
  if (argc != 17) return fputs("usage: coin run|sizes|test|time calls a m k2 eta a0 e P n1 t1 n2 t2 b1 b2 b3\n", stderr), 2;
  std::string mode = argv[1]; Params p; int* a[] = {&p.calls, &p.a, &p.m, &p.k2, &p.eta, &p.a0, &p.e, &p.P, &p.n1, &p.t1, &p.n2, &p.t2, p.b, p.b + 1, p.b + 2};
  for (int i = 0; i < 15; i++) *a[i] = atoi(argv[i + 2]);
  if (mode == "sizes" || mode == "test") p.b[0] = p.b[1] = p.b[2] = mode == "test" ? 4 : 0;
  Clock c0; init_fields(); p.derive(); c0.lap("shared"); Setup S(p); c0.lap("prover");
  u8 start[64]; for (int i = 0; i < 64; i++) start[i] = i;
  Key seed{{1, 2, 3, 4, 5, 6, 7, 8}}; Proof pf; Clock ck;
  auto make = [&](Hash& x, Cheat ch = HONEST, bool gate = false, bool glue_ = false, int cut = -1) {
    Bits w(p); x = assign(p, w, start, cut);
    if (gate) w.words(p.step_cell(p.cpl - 1, 3), 0, p.m / 2)[5] ^= 1u << 9;
    if (glue_) x.b[7] ^= 4;
    if (!prove(p, S, seed, x, w, pf, ck, ch)) exit(1);
  };
  auto verify = [&](const Hash& x, int skip = 0, Counts* n = nullptr) { Record q; return (validate(p, x, pf.stub, q) || skip & GRIND) && check(p, q, pf.body, skip, n); };
  Hash x;
  if (mode == "run") {
    u64 h = compressions; make(x); h = compressions - h;
    Counts n; u64 v = compressions; bool ok = verify(x, 0, &n); v = compressions - v - n.hashing;
    printf("m1 %d m2' %d p* %d nQ %d k* %d D %d glue %d\n", p.m1, p.m2p, p.ps, p.nQ, p.ks, p.D, glue(p, x, [](int, int, int, int) {}, [](int, K) {}));
    Bytes in(50000); for (size_t i = 0; i < in.size(); i++) in[i] = i % 251;
    for (int len : {0, 35, 96, 1024, 1063, 2049, 50000}) { u8 o[128]; Xof k = xof(Key{{9, 10, 11, 12, 13, 14, 15, 16}}, in.data(), len); k.block(0, o); k.block(1, o + 64); printf("keyed %d", len); hex("", o, 128); }
    hex("statement", x.b, 32); hex("stub", pf.stub[0].b, 96);
    printf("accepted %d body %zu\nhash calls: prover %lu validator %lu check %lu\n", ok, pf.body.size(), h, v, n.hashing);
    printf("products in F: weights %lu mu %lu nu %lu conjugate %lu rest %lu total %lu\n", n.weights, n.mu, n.nu, n.conj, n.rest, n.weights + n.mu + n.nu + n.conj + n.rest);
    return !ok;
  }
  if (mode == "sizes") {
    double by = 0, hc = 0; size_t big = 0; int ok = 0, N = 32;
    for (int i = 0; i < N; i++) { seed.w[0] = 100 + i; start[0] = i; make(x); Counts n; ok += verify(x, 0, &n); by += pf.body.size(); hc += n.hashing; big = std::max(big, pf.body.size()); }
    printf("accepted %d of %d, mean body %.0f, largest %zu, mean hash calls %.0f\n", ok, N, by / N, big, hc / N);
    return ok != N;
  }
  if (mode == "time") {
    std::vector<double> tp, tv, tc; std::vector<std::vector<double>> laps;
    for (int i = 0; i < 5; i++) {
      seed.w[0] = 200 + i; ck = Clock(); Clock t; make(x); t.lap(""); Record q; bool ok = validate(p, x, pf.stub, q); t.lap(""); ok &= check(p, q, pf.body); t.lap("");
      if (!ok) return 1;
      double g = 0; laps.resize(ck.laps.size());
      for (size_t j = 0; j < ck.laps.size(); j++) { laps[j].push_back(ck.laps[j].second); if (!strncmp(ck.laps[j].first, "grinding", 8)) g += ck.laps[j].second; }
      tp.push_back(t.laps[0].second - g); tv.push_back(t.laps[1].second); tc.push_back(t.laps[2].second);
    }
    for (size_t j = 0; j < laps.size(); j++) if (strncmp(ck.laps[j].first, "grinding", 8)) printf("  %-40s %.3f s\n", ck.laps[j].first, median(laps[j]));
    Record q; validate(p, x, pf.stub, q); Params g = p; g.b[2] = 31; Clock t; u8 nonce[3]; grind(g, q, 3, x, nonce); t.lap("");  // 2^24 tries
    double tries = 0; for (int b : p.b) tries += 1 << b;
    rusage r; getrusage(RUSAGE_SELF, &r);
    printf("prover without grinding %.3f s, mean grinding %.3f s, validator %.1f us, check %.1f ms, peak memory %ld MB, tables %.3f s for both and %.3f s for the prover\n",
           median(tp), t.laps[0].second * tries / (1 << 24), median(tv) * 1e6, median(tc) * 1e3, r.ru_maxrss * 1024 / 1000000, c0.laps[0].second, c0.laps[1].second);
    return 0;
  }
  int bad = 0; auto line = [&](const char* n, bool got, bool want) { printf("%-58s %s\n", n, got ? "accepted" : "refused"); bad += got != want; };
  make(x); line("honest proof", verify(x), true);
  Proof first = pf; make(x); bool same = first.body == pf.body; seed.w[1]++; make(x);
  printf("the same seed repeats the proof: %d; another seed changes it: %d\n", same, first.body != pf.body); bad += !same || first.body == pf.body;
  int acc = 0, N = 2000; u64 z = 1;
  for (int i = 0; i < N; i++) {
    z = z * 6364136223846793005ull + 1442695040888963407ull; size_t at = i < 64 ? i : (z >> 20) % pf.body.size(); u8 bit = 1 << (z >> 61);
    pf.body[at] ^= bit; acc += verify(x); pf.body[at] ^= bit;
  }
  for (int i = 0; i < 96; i++) { ((u8*)pf.stub)[i] ^= 1; acc += verify(x); ((u8*)pf.stub)[i] ^= 1; }
  printf("one bit flipped in the body (%d tries) or the stub (96): %d accepted\n", N, acc); bad += acc;
  pf.body.push_back(0); line("body one byte longer", verify(x), false); pf.body.resize(pf.body.size() - 2); line("body one byte shorter", verify(x), false);
  make(x); Hash y = x; y.b[0] ^= 1; line("the same proof for another statement", verify(y), false);
  for (int i = 0, at = 32; i < 3; i++, at += 3 + vec_bytes(i == 1 ? p.nS + p.e : p.k2 + p.kp)) {
    std::string n = std::to_string(i + 1); pf.body[at] ^= 1;
    line(("nonce " + n + " changed in the body").c_str(), verify(x), false); line(("  the same, without the test of digest " + n).c_str(), verify(x, D1 << i), true);
    pf.body[at] ^= 1;
  }
  struct { const char* n; Cheat ch; bool room; } P[] = {
      {"a column of bit rows", PAD_U, p.nB % 4 != 0}, {"a column of symbol rows", PAD_Q, p.nsym() % 4 != 0}, {"a column of the second matrix", PAD_F, p.m2p * c % 4 != 0},
      {"message 2", PAD_M2, (p.nS + p.e) * f % 8 != 0}, {"message 3", PAD_M3, (p.k2 + p.kp) * f % 8 != 0}};
  for (auto& t : P) if (t.room) { make(x, t.ch); line((std::string("a padding bit set in ") + t.n).c_str(), verify(x), false); line("  the same, without the test of padding", verify(x, FORMAT), true); }
  for (int cut : {7, 15, 23}) {
    make(x, HONEST, 0, 0, cut); line(cut == 7 ? "chain cut at the newer input" : cut == 15 ? "chain cut at the older input" : "chain cut at a chaining value", verify(x), false);
    line("  the same, without (V2)", verify(x, V2), true);
  }
  struct { const char* n; Cheat ch; bool gate, glue; int skip; const char* off; } T[] = {
      {"false gate", HONEST, 1, 0, V1, "(V1)"}, {"false gate, S refitted", FIX_S, 1, 0, V3, "(V3)"}, {"false gate, rem refitted", FIX_REM, 1, 0, V4G, "(V4) for g"},
      {"false statement", HONEST, 0, 1, V2, "(V2)"}, {"false statement, G refitted", FIX_G, 0, 1, V4G, "(V4) for g"},
      {"no grinding in round 1", IDLE1, 0, 0, GRIND, "the test of grinding"}, {"no grinding in round 2", IDLE2, 0, 0, GRIND, "the test of grinding"},
      {"no grinding in round 3", IDLE3, 0, 0, GRIND, "the test of grinding"}, {"a bit row that differs from the fold", BEND_U, 0, 0, V4G, "(V4) for g"},
      {"E changed at a tail wire", BEND_E, 0, 0, V4E, "(V4) for E"}, {"g changed in the middle", BEND_G, 0, 0, V4G, "(V4) for g"}, {"g changed in its top piece", BEND_TOP, 0, 0, V3 | V4G, "(V3) and (V4) for g"}};
  for (auto& t : T) { make(x, t.ch, t.gate, t.glue); line(t.n, verify(x), false); line((std::string("  the same, without ") + t.off).c_str(), verify(x, t.skip), true); }
  line("  the same, without (V4) for g only", verify(x, V4G), false);
  return bad != 0;
}
