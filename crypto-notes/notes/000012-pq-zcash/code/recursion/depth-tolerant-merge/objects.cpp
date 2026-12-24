// Verify, Merge and Seal on objects in folders, so that nothing but bytes passes between parties.
//   objects verify A       prints 0 if A is accepted
//   objects merge A B C    writes the merge of A and B to C
//   objects seal A C       writes A with its final proof to C
// The exit status is 0 on success. Times go to stderr, as medians of five runs.
#include "test_util.h"

static double median_ms(const std::function<void()>& f) {
  vector<double> t;
  for (int i = 0; i < 5; i++) {
    double t0 = now_ms();
    f();
    t.push_back(now_ms() - t0);
  }
  std::sort(t.begin(), t.end());
  return t[2];
}
static bool records(const Stored& s, Object& o) {
  o = Object();
  o.bodies = s.bodies;
  return parse_graph(s.graph, o) && derive_tops(o) && o.bodies.size() == o.tops.size();
}

int main(int ac, char** av) {
  std::string op = ac > 2 ? av[1] : "";
  if (ac != (op == "verify" ? 3 : op == "seal" ? 4 : op == "merge" ? 5 : -1))
    return puts("usage: objects verify A | merge A B C | seal A C"), 2;
  setup_all();
  Stored a = read_object(av[2]);
  Object x, y, out;
  MergeStats st;
  bool ok = false;
  if (op == "verify") {
    int v = 0;
    double all = median_ms([&] { x = Object(), v = verify(a.graph, a.bodies, x); });
    printf("  Verify on %s: %d\n", av[2], v);
    if (v) return 1;
    double rec = median_ms([&] { records(a, x); }), top = median_ms([&] { check_tops(x); });
    size_t n = encode_graph(x).leaves;
    fprintf(stderr, "%s: Verify %.0f ms; records %.0f ms, %.1f us a leaf; %s %.1f ms\n", av[2], all, rec,
            1000 * rec / n, x.sealed ? "final proof" : "deciders", top);
    return 0;
  }
  if (op == "seal") {
    double t = median_ms([&] { ok = records(a, out) && seal(out, st); });
    double rec = median_ms([&] { records(a, x); });
    fprintf(stderr, "%s: Seal %.0f ms besides the records\n", av[2], t - rec);
  } else {
    Stored b = read_object(av[3]);
    Bytes graph;
    double t = median_ms([&] {
      st = MergeStats();
      if ((ok = records(a, x) && records(b, y) && merge(x, y, out, st))) graph = encode_graph(out).b;
    });
    double more = ok ? median_ms([&] { ok &= !check_tops(x) && !check_tops(y); }) : 0;
    fprintf(stderr, "%s: a stranger's merge with %d folds %.0f ms; the deciders on its inputs %.0f ms more\n",
            av[4], st.folds, t, more);
  }
  if (ok) write_object(av[ac - 1], out);
  return !ok;
}
