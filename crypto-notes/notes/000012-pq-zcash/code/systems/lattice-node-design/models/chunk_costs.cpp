// The cost of a name (Appendix C, lattice instance, Section 4): a chunk named by its polynomial against a chunk
// hashed into a quaternary tree. Counts go to standard output and times to standard error.
#include "driver.h"
#include <functional>
#include <unistd.h>

// Median time of 41 runs, in microseconds.
static double median_us(const std::function<void()> &job) {
  std::vector<double> t;
  for (int r = 0; r < 41; r++) {
    double start = now();
    job();
    t.push_back((now() - start) * 1e6);
  }
  std::sort(t.begin(), t.end());
  return t[t.size() / 2];
}

static int tree_permutations(int n, int depth) {
  int total = 0;
  while (depth--) total += n = (n + 3) / 4;
  return total;
}

// The same root as ctree, with each level hashed in one batch on the vector kernels.
static F batched_tree(VF level, int depth) {
  for (int d = 0; d < depth; d++) {
    level.resize((level.size() + 3) / 4 * 4, zemp(d));
    VF up(level.size() / 4);
    HnN(G_NODE, level.data(), up.size(), up.data());
    level = up;
  }
  return level[0];
}

int main() {
  init();
  MM.on = 0;  // no memo of permutations
  printf("permutations to hash a commitment of 256 words: %d; its digest of 11 words: %d\n", 256 / 4, (11 + 3) / 4);
  static F poly[4200], U[512];
  static int8_t *entries = al<int8_t>(NC);
  Col column = entries;
  F sink = F0;
  double one = median_us([&] { for (int i = 0; i < 100; i++) sink = Hn(G_NODE, {sink, F1, F1, F1}); }) / 100;
  fprintf(stderr, "one permutation %.2f us\n", one);
  for (auto [n, depth] : {std::pair{3712, 6}, {1024, 5}}) {
    VF v(n);
    for (int i = 0; i < n; i++) v[i] = hashF("value", i);
    std::sort(v.begin(), v.end(), ltF);
    bool same = ctree(v, 0, 0, depth) == batched_tree(v, depth);
    printf("a chunk of %d values: a tree of depth %d takes %d permutations, %.3f per value; batched root %s\n", n,
           depth, tree_permutations(n, depth), tree_permutations(n, depth) * 1. / n, same ? "equal" : "DIFFERS");
    auto show = [&](const char *what, double us) {
      fprintf(stderr, "  %-44s %6.2f ms %6.2f us per value\n", what, us / 1e3, us / n);
    };
    fprintf(stderr, "a chunk of %d values\n", n);
    show("hash tree, one permutation at a time", median_us([&] { sink = ctree(v, 0, 0, depth); }));
    show("hash tree, batched", median_us([&] { sink = batched_tree(v, depth); }));
    if (depth == 5) continue;
    double roots = median_us([&] { memset(poly, 0, sizeof poly), fastroots(poly, v.data(), n); });
    double commitment = median_us([&] { cells(entries, poly, 4096), commit(&column, 1, U); });
    double name = median_us([&] { sink = nameof(poly, 0); });
    double test = median_us([&] { sink = fu(admc(poly)); });
    By list;
    double list_hash = median_us([&] {
      list.clear();
      for (auto &x : v) pf(list, x);
      sink = id2f(b2("PQnode-ChunkList", list.data(), list.size()));
    });
    show("multiplying out the polynomial (a wallet)", roots);
    show("committing to it", commitment);
    show("commitment, digest and hash", name);
    show("polynomial and name", roots + name);
    show("test CI", test);
    show("hash of the list", list_hash);
    show("all of recording, by name", roots + name + test + list_hash);
  }
  fflush(0);
  _exit(0);
}
