// check.cpp: check program records.. : runs the program on each record of each file and says whether it is accepted.
//            check program -t records reps : median time of one check, and of eight checks run together.
#include <chrono>
#include <fstream>
#include <iterator>
#include "check8.h"
using namespace wallet;

static std::vector<u8> read_file(const char* path) {
  std::ifstream f(path, std::ios::binary);
  return std::vector<u8>(std::istreambuf_iterator<char>(f), {});
}

int main(int argc, char** argv) {
  if (argc < 3) return puts("check program records.. | check program -t records reps"), 2;
  Checker checker(argv[1]);
  size_t size = checker.program.record_bytes;
  if (argv[2] == std::string("-t") && argc == 5) {
    std::vector<u8> records = read_file(argv[3]);
    int count = records.size() / size, runs = count * atoi(argv[4]), refused = 0;
    auto median = [&](auto run) {
      std::vector<double> times;
      for (int i = 0; i < runs; i++) {
        auto start = std::chrono::steady_clock::now();
        refused += !run(i);
        times.push_back(std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
      }
      return std::sort(times.begin(), times.end()), times[runs / 2];
    };
    EightChecker eight(checker.program);
    double one = median([&](int i) { return checker.accepts(&records[i % count * size], size); });
    double together = median([&](int i) {
      const u8* group[8];
      for (int j = 0; j < 8; j++) group[j] = &records[(i + j) % count * size];
      return eight.accepts(group) == 255;
    });
    return printf("refused %d; one record %.2f ms, eight together %.2f ms\n", refused, one, together), refused != 0;
  }
  int refused = 0;
  for (int i = 2; i < argc; i++) {
    std::vector<u8> records = read_file(argv[i]);
    bool whole = records.size() && records.size() % size == 0;
    for (size_t o = 0; o < (whole ? records.size() : 1); o += size) {
      bool ok = whole && checker.accepts(&records[o], size);
      refused += !ok, printf("%s %s %zu\n", ok ? "accept" : "refuse", argv[i], o / size);
    }
  }
  return refused != 0;
}
