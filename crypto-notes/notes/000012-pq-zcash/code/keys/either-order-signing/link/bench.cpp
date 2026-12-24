// bench one|many STEM [runs] : sizes and times of the link's witness, prover and verifier. STAGES=1 prints the prover's stages, and RECORDS=file keeps the records.
#include <chrono>
#include "../../../shared/wallet-proof/check.h"
#include "prover.h"
#include "sample.h"
using namespace link_proof;
static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static double median(std::vector<double> v) { return std::sort(v.begin(), v.end()), v[v.size() / 2]; }

int main(int argc, char** argv) {
  if (argc < 3 || (argc > 3 && atoi(argv[3]) < 1)) return puts("bench one|many STEM [runs]"), 2;
  Scheme scheme(!strcmp(argv[1], "many"));
  std::string stem = argv[2];
  int runs = argc > 3 ? atoi(argv[3]) : 21, bad = 0;
  Link link(File::parse(read_words(stem + ".link")));
  wc_program* program = wc_load((stem + ".wit").c_str());
  link_proof::Prover prover(link);
  Sample sample(scheme, 1, 3, 2);
  Checker checker(stem + ".prog");
  std::vector<double> t[4];
  std::map<std::string, std::vector<double>> stages;
  double last;
  prover.stage_done = [&](const char* s) { double x = now(); auto& v = stages[s]; v.resize(t[0].size() + 1), v.back() += x - last, last = now(); };
  std::vector<u8> proof(link.proof_bytes());
  u64 calls = 0;
  for (int i = 0; i < runs; i++) {
    Relation x = sample.relation(0, 0, 1, 0, 2);
    double a = now();
    Witness w = fill(link, program, x);
    double b = last = now();
    Outcome o = prover.prove(w.words.data(), w.bits, w.keys.data(), sample.word(), sample.word(), proof.data());
    double c = now();
    hash_calls = 0;
    auto failed = verify(link, (u8*)x.item(scheme).data(), w.keys.data(), proof.data());
    calls = hash_calls;
    double d = now();
    Digest item = x.item(scheme);
    std::vector<u8> record((u8*)item.data(), (u8*)item.data() + 32);
    record.insert(record.end(), w.keys.begin(), w.keys.end()), record.insert(record.end(), proof.begin(), proof.end());
    if (!checker.accepts(record.data(), record.size())) failed.push_back("program");
    t[0].push_back(b - a), t[1].push_back(c - b), t[2].push_back(d - c), t[3].push_back(now() - d);
    if (FILE* f = getenv("RECORDS") ? fopen(getenv("RECORDS"), i ? "ab" : "wb") : nullptr) fwrite(record.data(), 1, record.size(), f), fclose(f);
    if (o != Outcome::PROVED || !failed.empty() || !w.failed.empty()) bad++, printf("outcome %d, %s %s\n", int(o), w.failed.c_str(), failed.empty() ? "" : failed[0].c_str());
  }
  printf("%s: proof %ld bytes, verifier's hash calls %lu, refused %d of %d\n", argv[1], link.proof_bytes(), calls, bad, runs);
  printf("ms, median (least): witness %.1f (%.1f), prove %.1f (%.1f), reference verifier %.1f, program %.1f\n", median(t[0]), *std::min_element(t[0].begin(), t[0].end()), median(t[1]),
         *std::min_element(t[1].begin(), t[1].end()), median(t[2]), median(t[3]));
  if (getenv("STAGES")) for (auto& [s, v] : stages) printf("  %s %.2f\n", s.c_str(), median(v));
  return bad != 0;
}
