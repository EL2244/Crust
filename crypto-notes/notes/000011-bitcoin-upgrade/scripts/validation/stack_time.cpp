// How long a block-sized script can spend on large stack items, without checking a signature (Chapter 6, Appendix E).
//
// The interpreter is a plain one, with a byte vector for each item. The hashing loop is Antoine Poinsot's
// (delvingbitcoin.org/t/3338/200). Each run is 1% of a 4 MB script, and its time is multiplied by 100.
//
//   g++ -O2 stack_time.cpp -lcrypto -o stack_time && ./stack_time
#undef NDEBUG
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/ripemd.h>

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>

enum Op { DUP3, IFDUP, DROP, DROP2, HASH };  // each is one byte of script
using Item = std::vector<unsigned char>;
using Script = std::vector<Op>;

static bool is_true(const Item &item) {  // false for zero and negative zero
  for (size_t i = 0; i < item.size(); i++)
    if (item[i]) return i + 1 < item.size() || item[i] != 0x80;
  return false;
}

static void run(const Script &script, std::vector<Item> &stack) {
  for (Op op : script) {
    switch (op) {
      case DUP3:
        for (int i = 0; i < 3; i++) stack.push_back(Item(stack.end()[-3]));
        break;
      case IFDUP:
        if (is_true(stack.back())) stack.push_back(Item(stack.back()));
        break;
      case DROP2:
        stack.pop_back();
        [[fallthrough]];
      case DROP:
        stack.pop_back();
        break;
      case HASH:
        Item digest(RIPEMD160_DIGEST_LENGTH);
        RIPEMD160(stack.back().data(), stack.back().size(), digest.data());
        stack.back() = std::move(digest);
    }
    assert(stack.size() <= 1000);
  }
}

// The times of 61 runs, in rising order.
static std::vector<double> seconds(const Script &loop, size_t item_size) {
  Script script;
  while (script.size() < 40000) script.insert(script.end(), loop.begin(), loop.end());
  std::vector<double> times;
  for (int i = 0; i < 61; i++) {
    std::vector<Item> stack(3, Item(item_size, 0));
    auto start = std::chrono::steady_clock::now();
    run(script, stack);
    times.push_back(std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() * 4e6 / script.size());
    assert(stack == std::vector<Item>(3, Item(item_size, 0)));
  }
  std::sort(times.begin(), times.end());
  return times;
}

int main() {
  std::vector<Item> stack = {{'a', 'b', 'c'}};
  run({HASH}, stack);
  assert(stack.back()[0] == 0x8e && stack.back()[19] == 0xfc);  // RIPEMD-160 of "abc"
  stack = {{0, 0x80}, {0x80, 0}};
  run({IFDUP, DROP2, IFDUP}, stack);
  assert(stack.size() == 1);  // only the nonzero item was copied
  stack = {{1}, {2}, {3}};
  run({DUP3}, stack);
  assert((stack == std::vector<Item>{{1}, {2}, {3}, {1}, {2}, {3}}));

  Script fill_and_empty(332, DUP3);
  fill_and_empty.insert(fill_and_empty.end(), 498, DROP2);
  struct { const char *name; Script loop; } rows[] = {
      {"Hashing", {DUP3, HASH, DROP, HASH, DROP, HASH, DROP}},
      {"Testing for zero", {IFDUP}},
      {"Copying", fill_and_empty}};
  printf("%-24s %9s %9s %9s %9s\n", "Seconds, in 61 runs", "bytes", "fastest", "median", "slowest");
  for (auto &row : rows)
    for (int size : {520, 5974}) {
      auto times = seconds(row.loop, size);
      printf("%-24s %9d %9.2f %9.2f %9.2f\n", row.name, size, times[0], times[30], times[60]);
    }
}
