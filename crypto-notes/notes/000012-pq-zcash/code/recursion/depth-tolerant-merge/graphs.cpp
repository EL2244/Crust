// Runs a graph of merges on N leaves, from encoded bytes to the final proof.
// Arguments: the graph's name and N. Sizes go to stdout and times to stderr. The folder objects/NAME
// receives the inputs a and b of the last merge that folds, and the result before and after Seal.
#include "test_util.h"
#include <random>

static vector<double> took[3];
static size_t most_bodies, largest_node;
static FoldStats total;
static i64 top_norm[3][P];
static Object last_a, last_b;
static Object join(const Object& a, const Object& b) {
  Object o;
  MergeStats st;
  double t = now_ms();
  if (!merge(a, b, o, st)) exit(printf("merge refused: %x %x\n", st.fold.inputs_bad, st.fold.self_check));
  encode_graph(o);
  took[st.folds].push_back(now_ms() - t);
  if (st.folds) last_a = a, last_b = b;
  size_t s = 0;
  for (auto& e : o.bodies) s += e.size();
  most_bodies = std::max(most_bodies, s);
  if (o.tops[0]->node) largest_node = std::max(largest_node, o.bodies[0].size());
  for (int k = 0; k < 3; k++) total.retry[k] += st.fold.retry[k];
  for (int j = 0; j < P && st.folds; j++) {
    i64& x = top_norm[o.tops[0]->id.shape][j];
    x = std::max(x, st.fold.norms[j]);
  }
  return o;
}
static Object tree(int lo, int hi) {
  return hi - lo == 1 ? load_leaf(lo) : join(tree(lo, (lo + hi) / 2), tree((lo + hi) / 2, hi));
}
static double median(vector<double> v) {
  std::sort(v.begin(), v.end());
  return v.empty() ? 0 : v[v.size() / 2];
}

int main(int ac, char** av) {
  std::string name = av[1];
  int n = atoi(av[2]);
  setup_all();
  std::mt19937_64 rng(1);
  Object o;
  if (name == "chain" || name == "blocks") {  // one leaf at a time, or objects of seven leaves
    int step = name == "chain" ? 1 : 7;
    o = tree(0, step);
    for (int i = step; i < n; i += step) o = join(o, tree(i, std::min(n, i + step)));
  } else if (name == "tree") o = tree(0, n);
  else {
    // a pool of objects, merged in random pairs
    bool overlap = name != "random";
    vector<Object> pool;
    int next = 0;
    while (next < n || pool.size() > 1) {
      if (next < n && (pool.size() < 2 || (pool.size() < 64 && rng() % 2))) {
        pool.push_back(load_leaf(next++));
        continue;
      }
      size_t i = rng() % pool.size(), j = rng() % (pool.size() - 1);
      if (j >= i) j++;
      Object m = join(pool[i], pool[j]);
      // overlaps: an input stays in the pool, so that two later objects share it
      bool keep = overlap && next < n && rng() % 8 == 0;
      if (name == "cuts" && rng() % 8 == 0 && m.tops[0]->node) {
        Ptr c = m.tops[0]->child[4 + rng() % 4];
        if (c && !c->node) m = cut(m, c.get());
      }
      pool[i] = m;
      if (!keep) pool.erase(pool.begin() + j);
    }
    o = pool[0];
  }
  std::string dir = "objects/" + name;
  write_object(dir + "/a", last_a), write_object(dir + "/b", last_b), write_object(dir + "/open", o);
  MergeStats st;
  if (!seal(o, st)) return printf("seal refused\n");
  write_object(dir + "/sealed", o);
  ChainBytes done = encode_graph(o);
  printf("%s: %zu leaves, %zu nodes, height %zu, merges with 0, 1, 2 folds: %zu %zu %zu\n", name.c_str(),
         done.leaves, done.nodes, done.height, took[0].size(), took[1].size(), took[2].size());
  printf(
      "  on chain %zu bytes besides statements, %.2f a leaf; final proof %zu; with it %.2f a leaf, %.1f with "
      "statements\n",
      done.history(), (double)done.history() / done.leaves, o.bodies[0].size(),
      (double)(done.history() + o.bodies[0].size()) / done.leaves,
      (double)(done.b.size() + o.bodies[0].size()) / done.leaves);
  printf("  largest node body %zu, most bodies in an object %zu\n", largest_node, most_bodies);
  printf("  retries in rounds 1, 2, 3: %d %d %d\n", total.retry[0], total.retry[1], total.retry[2]);
  for (int s = 0; s < 3; s++) {
    if (!top_norm[s][0]) continue;
    printf("  largest squared norms / 10^6, shape %s:", s == LL ? "LL" : s == NL ? "NL" : "NN");
    for (int j = 0; j < P; j++) printf(" %.2f", top_norm[s][j] / 1e6);
    puts("");
  }
  double sum = 0, top = 0;
  for (auto& t : took)
    for (double x : t) sum += x, top = std::max(top, x);
  fprintf(stderr, "%s: merge medians %.0f ms (one fold), %.0f ms (two), mean of all %.1f, slowest %.0f\n",
          name.c_str(), median(took[1]), median(took[2]),
          sum / (took[0].size() + took[1].size() + took[2].size()), top);
}
