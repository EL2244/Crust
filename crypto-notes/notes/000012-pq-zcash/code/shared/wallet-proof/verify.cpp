// verify.cpp: verify circuit shape records : runs the verifier on field elements, with no program, and names the checks that fail.
#include <chrono>
#include "verifier.h"
using namespace wallet;

int main(int argc, char** argv) {
  if (argc != 4) return puts("verify circuit shape records"), 2;
  Circuit circuit(Shape::parse(argv[2]), read_words(argv[1]));
  std::ifstream file(argv[3], std::ios::binary);
  Vec<u8> record(circuit.format.record_bytes());
  Vec<double> times;
  int refused = 0;
  while (file.read((char*)record.data(), record.size())) {
    auto start = std::chrono::steady_clock::now();
    hash_calls = 0;
    auto failed = reference_check(circuit, record.data());
    times.push_back(std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
    printf("%s %zu", failed.empty() ? "accept" : "refuse", times.size() - 1), refused += !failed.empty();
    for (auto& name : failed) printf(", %s", name.c_str());
    puts("");
  }
  if (times.empty() || file.gcount()) return puts("refuse: wrong length"), 1;
  std::sort(times.begin(), times.end());
  printf("record %zu bytes, calls %llu, ms: median %.1f\n", record.size(), (unsigned long long)hash_calls, times[times.size() / 2]);
  return refused != 0;
}
