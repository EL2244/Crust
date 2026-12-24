// prove.cpp: prove circuit shape witnesses count records [first]
// Proves witnesses first, first + 1, ... (cyclically) from fixed seeds, writes the records one after another, and prints a digest of each and the times.
#include <chrono>
#include <map>
#include "prover.h"
using namespace wallet;

static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

int main(int argc, char** argv) {
  if (argc < 6) return fprintf(stderr, "usage: prove circuit shape witnesses count records [first]\n"), 2;
  Circuit circuit(Shape::parse(argv[2]), read_words(argv[1]));
  const Format& f = circuit.format;
  std::ifstream witnesses(argv[3], std::ios::binary | std::ios::ate);
  size_t size = size_t(f.blocks) * f.words, have = size_t(witnesses.tellg()) / (8 * size);
  if (!witnesses || !have) return fprintf(stderr, "no witness in %s\n", argv[3]), 2;
  std::vector<u64> witness(size);
  int count = atoi(argv[4]), first = argc > 6 ? atoi(argv[6]) : 0;
  std::vector<u64>().swap(circuit.expanded);
  Prover prover(circuit);
  std::vector<std::pair<std::string, double>> stages;
  double mark = 0;
  prover.stage_done = [&](const char* name) {
    auto it = std::find_if(stages.begin(), stages.end(), [&](auto& s) { return s.first == name; });
    if (it == stages.end()) it = stages.insert(it, {name, 0});
    it->second += now() - mark, mark = now();
  };
  std::vector<u8> record(f.record_bytes() + 64);
  std::vector<double> times;
  FILE* out = fopen(argv[5], "wb");
  u64 calls = 0;
  for (int i = first; i < first + count; i++) {
    witnesses.seekg(i % have * 8 * size), witnesses.read((char*)witness.data(), 8 * size);
    double start = mark = now();
    hash_calls = 0;
    Digest seed{1, 2, 3, 4}, fresh{u64(i)};
    MARK_SECRET(witness.data(), 8 * size), MARK_SECRET(&seed, 32), MARK_SECRET(&fresh, 32);
    Outcome o = prover.prove(witness.data(), seed, fresh, record.data());
    MARK_PUBLIC(record.data(), f.record_bytes());
    if (getenv("CONTROL") && prover.block[prover.stride + 1] == 1) puts("a branch on a committed wire, which Valgrind must report");
    times.push_back(now() - start), calls += hash_calls;
    if (o != Outcome::PROVED) return printf("proof %d refused (%d)\n", i, int(o)), 1;
    if (i == first && count > 1) stages.clear();
    Digest d{};
    chain(d, 12, (const u64*)record.data(), (f.record_bytes() + 7) / 8);
    printf("proof %d digest %016llx%016llx\n", i, (unsigned long long)d[0], (unsigned long long)d[1]);
    fwrite(record.data(), f.record_bytes(), 1, out);
  }
  fclose(out);
  std::sort(times.begin(), times.end());
  printf("bytes %ld, hash calls %llu a proof, ms: least %.1f median %.1f;", f.record_bytes(), (unsigned long long)(calls / count), times[0], times[count / 2]);
  for (auto& s : stages) printf(" %s %.1f", s.first.c_str(), s.second / std::max(1, count - 1));
  puts("");
}
