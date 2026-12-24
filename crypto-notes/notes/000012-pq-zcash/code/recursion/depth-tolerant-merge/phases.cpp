// Where a validator's time goes: the steps that rebuild the records of one node and its four leaves.
#include "test_util.h"

static double total;
template <class F> static void timed(const char* what, int count, F f) {
  const int runs = 4000;
  double t = now_ms();
  for (int i = 0; i < runs; i++) f(i);
  t = (now_ms() - t) * 1000 / runs;
  total += count * t;
  printf("  %-52s %d x %5.1f us\n", what, count, t);
}
template <class T> static void keep(T& x) { asm volatile("" : : "r"(&x) : "memory"); }

int main() {
  setup_all();
  Object o = leaves(0, 16), l = load_leaf(16);
  LeafRecord& r = *l.tops[0]->leaf;
  NodeRecord n = *o.tops[0]->rec, child = n;
  K X[27], f;
  puts("records of a node over a node and four leaves");
  timed("a leaf's queries, with the x_I and c_j", 4,
        [&](int i) { memcpy(r.d, &i, 4), leaf_query1(r), leaf_query2(r), leaf_link(r); });
  timed("the node's queries, with psi and the c_j", 1,
        [&](int i) { memcpy(n.d, &i, 4), node_query1(n), node_query2(n), node_query3(n); });
  timed("powers and Lagrange values", 1, [&](int) {
    Powers p(n.c, tau_count(n.id));
    Point x(p, n.r);
    Halves h(lagrange(p.c.nu, M));
    keep(x), keep(h);
  });
  Powers p(n.c, tau_count(n.id));
  Point x(p, n.r);
  Halves Lnu(lagrange(p.c.nu, M));
  timed("a leaf's entry and fingerprint", 4,
        [&](int) { leaf_scalars(r, X), f += fingerprint_leaf(n, p, Lnu, 1, r, X); });
  timed("the child node's fingerprint", 1, [&](int) { f += fingerprint_node(n, p, x.L, Lnu, child); });
  timed("the own values", 1, [&](int) { x.sums.clear(), x.four.clear(), own_values(n, p, x); });
  printf("  in all %.0f us, or %.0f us a leaf\n", total, total / 4);
  HashWeights h;
  timed("of the own values: the wiring", 1, [&](int) {
    Evaluate e(x, NROW_N, NCOEF + 3);
    e.wiring(PROG[n.id.child[0]], p.tau);
  });
  timed("of the own values: the claims of the leaf slot", 1, [&](int) {
    Evaluate e(x, NROW_L, 6);
    x.sums.clear(), x.four.clear(), leaf_claims(e, p, h.use + 16);
  });
  timed("of the own values: the hash lanes", 1, [&](int) {
    HashWeights g = h;
    K w[512];
    g.compute(p, x.L324.data()), hash_lane_weights(g, p, x.L, f, w), keep(w);
  });
  keep(f);
}
