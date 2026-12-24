// Counts the evidence builder's steps for a whole epoch (Appendix E, residue evidence, Section 4).
//
// The program follows the builder of ../node/witness_sync.h (Net::build and Net::go) on the sizes of the
// columns alone. Each value's class at each level is a fair coin, so a column of n values sends a
// binomial(n, 1/2) number of them to side 0. Both sides of every split are followed. Test CI is taken to pass.
//
// Usage: builder_network INGEST ROUTE STORE TJOIN SPLIT. The first four are step times in milliseconds. SPLIT is
// the further time, in microseconds per value, to find square roots and multiply out the witnesses of a split.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>

const int CHUNK = 3712;          // rule K5: the most values in a chunk
const int COLUMN = 4095;         // the most roots in a column
const int MERGE_UP_TO = 3840;    // two neighbouring columns are multiplied, unsplit, up to this total
const int E = 4096;              // blocks in an epoch
const double BLOCK = 75;         // seconds per block
const int VALUES = 4;            // values that the reference payment records
const int EPOCHS_PER_YEAR = 103;

// xoshiro256**, seeded by SplitMix64.
static uint64_t s[4];
static void seed(uint64_t x) {
  for (auto &w : s) {
    uint64_t z = x += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    w = z ^ z >> 31;
  }
}
static inline uint64_t rotl(uint64_t x, int k) { return x << k | x >> (64 - k); }
static inline uint64_t next() {
  uint64_t r = rotl(s[1] * 5, 7) * 9, t = s[1] << 17;
  s[2] ^= s[0], s[3] ^= s[1], s[1] ^= s[2], s[0] ^= s[3], s[2] ^= t, s[3] = rotl(s[3], 45);
  return r;
}
static int coins(int n) {  // heads in n fair coins
  int h = 0;
  for (; n >= 64; n -= 64) h += __builtin_popcountll(next());
  return n ? h + __builtin_popcountll(next() >> (64 - n)) : h;
}

struct Column {
  uint16_t n;   // values in it
  bool late;    // it holds, or was made from, values of the epoch's last block
};
enum { INGEST, ROUTE, MERGE, STORE, TJOIN, KINDS };  // ROUTE splits, MERGE is a Route that does not

struct Count {
  uint64_t steps[KINDS] = {}, late = 0, buckets = 0;
  uint64_t split = 0;  // values split, summed over the steps
  int depth = 0;  // the most classes on a path to a bucket
  void add(int kind, bool is_late) { steps[kind]++, late += is_late; }
  uint64_t all() const {
    uint64_t t = 0;
    for (auto x : steps) t += x;
    return t;
  }
};

// Routes the columns at one position of the tree, and everything below it.
static void route(std::vector<Column> list, int depth, Count &c) {
  size_t kept = 0, left = list.size();
  for (size_t i = 1; i < list.size(); i++) {
    Column &a = list[kept];
    if (left > 2 && a.n + list[i].n <= MERGE_UP_TO) {
      a.n += list[i].n, a.late |= list[i].late, left--;
      c.add(MERGE, a.late);
    } else {
      list[++kept] = list[i];
    }
  }
  list.resize(kept + 1);

  bool two = list.size() == 2;
  if (list.size() <= 2 && list[0].n + (two ? list[1].n : 0) <= COLUMN) {  // one bucket, no split
    c.add(STORE, true), c.buckets++;
    if (depth > c.depth) c.depth = depth;
    return;
  }
  std::vector<uint16_t> side0(list.size());
  for (size_t i = 0; i < list.size(); i++) side0[i] = coins(list[i].n);
  auto fits = [&](size_t i) {  // columns i and i + 1 can be split in one step
    int a = side0[i] + side0[i + 1], n = list[i].n + list[i + 1].n;
    return a <= COLUMN && n - a <= COLUMN;
  };
  if (two && fits(0)) {  // two buckets
    c.add(STORE, true), c.buckets += 2, c.split += list[0].n + list[1].n;
    if (depth + 1 > c.depth) c.depth = depth + 1;
    return;
  }
  std::vector<Column> side[2];
  for (auto &v : side) v.reserve(list.size() / 2 + 1);
  for (size_t i = 0; i < list.size(); i++) {
    int n = list[i].n, a = side0[i];
    bool late = list[i].late;
    if (i + 1 < list.size() && fits(i)) i++, n += list[i].n, a += side0[i], late |= list[i].late;
    c.add(ROUTE, late), c.split += n;
    side[0].push_back({(uint16_t)a, late});
    side[1].push_back({(uint16_t)(n - a), late});
  }
  list = {}, side0 = {};
  route(std::move(side[0]), depth + 1, c);
  route(std::move(side[1]), depth + 1, c);
  c.add(TJOIN, true);
}

// Ingests the chunks in the order of the chain, then routes them.
static Count build(const std::vector<Column> &chunks) {
  Count c;
  std::vector<Column> list;
  for (size_t i = 0; i < chunks.size(); i++) {
    Column a = chunks[i];
    if (!list.empty() && list.back().n + a.n <= MERGE_UP_TO) {  // multiply it into the last column
      list.back().n += a.n, list.back().late |= a.late;
      c.add(INGEST, list.back().late);
    } else if (i + 1 < chunks.size() && a.n + chunks[i + 1].n > MERGE_UP_TO) {  // name two chunks
      Column b = chunks[++i];
      a.late = b.late = a.late || b.late;
      list.push_back(a), list.push_back(b);
      c.add(INGEST, a.late);
    } else {
      list.push_back(a);
      c.add(INGEST, a.late);
    }
  }
  route(std::move(list), 0, c);
  return c;
}

// Rule K5 on an epoch of blocks that each record n values.
static std::vector<Column> epoch(uint64_t n) {
  std::vector<Column> chunks;
  uint64_t k = (n + CHUNK - 1) / CHUNK;
  for (int b = 0; b < E; b++)
    for (uint64_t i = 0; i < k; i++) chunks.push_back({(uint16_t)(n * (i + 1) / k - n * i / k), b == E - 1});
  return chunks;
}

static double formula(double m) { return m * (log2(2 * m) + 2) - 1; }

int main(int argc, char **argv) {
  if (argc != 6) return fputs("usage: builder_network INGEST ROUTE STORE TJOIN SPLIT\n", stderr), 2;
  double ms[KINDS] = {atof(argv[1]), atof(argv[2]), atof(argv[2]), atof(argv[3]), atof(argv[4])}, us = atof(argv[5]);
  auto time = [&](const Count &c) {  // core-seconds
    double t = c.split * us / 1e6;
    for (int j = 0; j < KINDS; j++) t += c.steps[j] * ms[j] / 1e3;
    return t;
  };
  auto kinds = [](const Count &c) {
    printf("  Ingest %llu, Route %llu, Route without a split %llu, RouteStore %llu, TJoin %llu\n",
           (unsigned long long)c.steps[0], (unsigned long long)c.steps[1], (unsigned long long)c.steps[2],
           (unsigned long long)c.steps[3], (unsigned long long)c.steps[4]);
  };
  printf("ms per step: Ingest %.0f, Route %.0f, RouteStore %.0f, TJoin %.0f; a split adds %.1f us per value\n\n",
         ms[INGEST], ms[ROUTE], ms[STORE], ms[TJOIN], us);

  for (auto [k, n] : {std::pair{16, 3712}, {36, 3333}, {40, 300}}) {  // the runs of builder_run
    seed(k);
    Count c = build(std::vector<Column>(k, {(uint16_t)n, false}));
    printf("%d chunks of %d values: %llu steps, %.2f s\n", k, n, (unsigned long long)c.all(), time(c));
    kinds(c);
  }
  puts("\nm parcels of two full chunks, m a power of two");
  for (int m : {8, 1024, 16384}) {
    seed(m);
    Count c = build(std::vector<Column>(2 * m, {CHUNK, false}));
    printf("  m %5d, %9d values: %6llu steps, m(d+2)-1 = %.0f\n", m, 2 * m * CHUNK,
           (unsigned long long)c.all(), formula(m));
  }
  puts("other m, steps over m(d+2)-1 with d = log2(2m) unrounded");
  for (int low : {1024, 16384}) {
    double least = 9, most = 0, sum = 0;
    int runs = 64;
    for (int i = 0; i < runs; i++) {
      int m = low + (2 * i + 1) * (low / (2 * runs)) + 1;
      seed(m);
      double r = build(std::vector<Column>(2 * m, {CHUNK, false})).all() / formula(m);
      least = fmin(least, r), most = fmax(most, r), sum += r;
    }
    printf("  %d values of m between %d and %d: least %.3f, mean %.3f, most %.3f\n", runs, low, 2 * low, least,
           sum / runs, most);
  }

  for (int tps : {1, 100, 50000}) {
    uint64_t per_block = VALUES * BLOCK * tps;
    double payments = BLOCK * tps * E, n = payments * VALUES, m = n / (2 * CHUNK);
    seed(tps);
    auto chunks = epoch(per_block);
    size_t k = chunks.size();
    Count c = build(chunks);
    double seconds = time(c);
    printf("\n%d transactions per second: n = %.4g values in %zu chunks of about %.0f, m = n/7,424 = %.0f\n", tps,
           n, k, n / k, m);
    kinds(c);
    printf("  builder's steps %.3g, or %.2f times m(d+2)-1\n", (double)c.all(), c.all() / formula(m));
    printf("  buckets %llu, of %.0f values on average, at depth up to %d\n", (unsigned long long)c.buckets,
           n / c.buckets, c.depth);
    printf("  steps that wait for the last block %.3g, or %.2f m\n", (double)c.late, c.late / m);
    printf("  time per payment %.2f ms, in all %.4g core-seconds = %.3g core-hours = %.3g core-days\n",
           seconds * 1e3 / payments, seconds, seconds / 3600, seconds / 86400);
    printf("  cores to finish in half an epoch %.3g; core-seconds per year of history %.2g\n",
           seconds / (BLOCK * E / 2), seconds * EPOCHS_PER_YEAR);
  }
}
