// bench.cpp: times each kind of step.
//   bench layers threads [repeats] [path]
// path 1 selects the portable back end of gate/ and times only a merge. Times are processor
// time, the median over the repeats, and include the prover's own check of the proof.
// With DUMP=prefix, each proof of the two-child format is written out for checks/plain_verifier.
#include "step.h"
#include <string>

static int repeats = 3;

static double median(vector<double> v) {
  std::sort(v.begin(), v.end());
  return v[v.size() / 2];
}

// processor time that the last proof spent on the two polynomials along the curves
static double curve_ms() {
  double s = 0;
  for (int i = 0; i < TM.k; i++)
    for (const char *n : {"q1", "fold1", "p2"})
      if (!strcmp(TM.n[i], n)) s += TM.c[i];
  return s;
}

static void dump(const char *name, const Obj &o) {
  const char *prefix = getenv("DUMP");
  if (!prefix) return;
  FILE *f = fopen((std::string(prefix) + name + ".bin").c_str(), "w");
  if (!f) DIE("%s: cannot write the proof", name);
  fwrite(o.pf.data(), 16, o.pf.size(), f);
  if (fclose(f)) DIE("%s: cannot write the proof", name);
  f = fopen((std::string(prefix) + name + ".st").c_str(), "w");
  if (!f) DIE("%s: cannot write the statement", name);
  fwrite(IVK, 16, 2, f);
  fwrite(LG.anc(o.h), 16, 2, f);
  fwrite(o.list.data(), 16, o.list.size(), f);
  if (fclose(f)) DIE("%s: cannot write the statement", name);
}

// Runs one step, prints its median time and the share of the curves, and returns the last proof.
static Obj timed(const char *name, Step step, bool final_form = false) {
  Cheat honest;
  honest.term = final_form;
  vector<double> prove, curves, check;
  Obj o;
  size_t bytes = 0;
  for (int r = 0; r < repeats; r++) {
    double t0 = cpu_ms();
    o = step.run(honest);
    prove.push_back(cpu_ms() - t0);
    curves.push_back(curve_ms() / prove.back());
    bytes = final_form ? packT(o.pf).size() : 16 * o.pf.size();
    t0 = cpu_ms();
    u32 fail = step.rep ? verify(o.pf, 0, final_form) : accept(o.pf, o.list, LG.anc(o.h), final_form);
    check.push_back(cpu_ms() - t0);
    if (fail) DIE("%s: refused", name);
  }
  printf("%-16s %6.2f s  curves %2.0f%%  verify %4.1f ms  %zu bytes  %zu items\n", name, median(prove) / 1e3,
         100 * median(curves), median(check), bytes, o.list.size() / 2);
  fflush(stdout);
  dump(name, o);
  return o;
}

// A step that keeps the first n items of its inputs, repeats included, to make long lists cheaply.
static Step keep_first(vector<Slot> in, int n) {
  Step s(in, 4);
  s.rep = 1;
  s.keep = [=](int i) { return i < n; };
  return s;
}

// Caches a child's share of the first polynomial, and prints the time and memory that this takes.
static void cache(const vector<const Obj *> &children) {
  vector<u8 *> buf(children.size(), nullptr);
  vector<double> t;
  for (int r = 0; r <= repeats; r++) { // the first pass allocates
    PREP.clear();
    KEPT.clear();
    double t0 = cpu_ms();
    for (size_t i = 0; i < children.size(); i++)
      if (admit(children[i]->pf, buf[i])) DIE("child refused");
    if (r) t.push_back((cpu_ms() - t0) / children.size());
  }
  int wide = 1; // as in admit: the wide group is cached only if it holds no call of the node
  for (auto &c : PN.calls)
    if (!c.sec && c.cls != -3 && P.wide(c.cell / P.n1)) wide = 0;
  size_t bytes = (P.gc - 1) * gate_prep_size(GC, 1) + wide * gate_prep_size(GC, 4);
  printf("%-16s %6.2f s  %.0f MB, for each child\n", "cache", median(t) / 1e3, bytes / 1e6);
}

static void two_children() {
  Obj a = timed("leaf", Step(fund(1), fund(2), 2)), b = mkleaf(3, 3);
  Obj m = timed("merge", Step(a, b, 4));
  {
    Step s(m, {}, 9);
    s.keep = [](int i) { return i % 3 != 0; };
    timed("cut", s);
  }
  { // two recent notes, one signer
    Tx t({NT_[0], NT_[1]}, AC_[0].avk, 7000, 10, 5);
    timed("pay", Step(t.V, t.S(AC_[0], 0, 0, 0), 5));
  }
  { // two signers out of three: the signatures, then the values
    Tx t({NT_[4], NT_[5]}, AC_[1].avk, 7000, 10, 5);
    Obj s = timed("pay2of3_sign", Step(t.S(AC_[1], 0, 0, 0), t.S(AC_[1], 2, 0, 1), -1));
    timed("pay2of3_values", Step(t.V, s, 6));
  }
  { // two notes from four epochs ago: their histories, the values, the signature
    Slot r = reads(XN[5]), s = reads(XN[21]);
    Obj h = timed("payold_reads", Step(r, s, -1));
    Tx t({XN[5], XN[21]}, AC_[0].avk, 100, 10, 5);
    Obj v = timed("payold_values", Step(t.V, h, 5));
    timed("payold_sign", Step(v, t.S(AC_[0], 0, 0, 0), 6));
  }
  { // a note from 25 epochs ago: 20 epochs in one step, then a step that extends that history
    Slot r = reads(NT_[2]), s = reads(NT_[2]);
    Obj h = Step(r, s, -1).run();
    timed("history", Step(reads(NT_[2]), h, -1));
    printf("%-16s %d epochs a step\n", "history", P.nrd);
  }
  timed("terminal", Step(m, b, 10), true);
  cache({&m, &b});
  timed("merge_cached", Step(m, b, 10));
}

static void four_children() {
  Obj s[4];
  for (int i = 0; i < 4; i++) s[i] = mkleaf(i, 4);
  timed("merge4", Step({s[0], s[1], s[2], s[3]}, 4));
  timed("merge2", two(s[0], s[1], 4));
  {
    Tx t({NT_[0], NT_[1]}, AC_[0].avk, 7000, 10, 5);
    timed("pay", two(t.V, t.J(t.S(AC_[0], 0, 0, 0)), 5));
  }
  timed("terminal", Step({s[0], s[1], s[2], s[3]}, 5), true);
  // long lists: 8, 32 and 128 items, then 256 and 512
  Obj a = keep_first({s[0], s[0], s[1], s[1]}, 8).run();
  Obj b = keep_first({a, a, a, a}, 32).run(), c = keep_first({b, b, b, b}, 128).run();
  Obj q[4], h[2];
  for (auto &x : q) x = keep_first({c, c}, 256).run();
  for (int i = 0; i < 2; i++) h[i] = keep_first({q[i], q[i]}, 512).run();
  timed("merge4_long", keep_first({q[0], q[1], q[2], q[3]}, 1024));
  timed("merge2_long", keep_first({h[0], h[1]}, 1024));
}

int main(int argc, char **argv) {
  if (argc > 3) repeats = atoi(argv[3]);
  if (argc < 3 || repeats < 1) DIE("bench layers threads [repeats] [path]");
  P.nl = atoi(argv[1]);
  int path = argc > 4 ? atoi(argv[4]) : 0;
  double t0 = cpu_ms();
  setup(atoi(argv[2]), path);
  double t1 = cpu_ms();
  shape();
  world(30, 25, 40, 22);
  printf("%-16s %6.2f s  tables and index; test ledger and keys %.2f s\n", "start", (t1 - t0) / 1e3,
         (cpu_ms() - t1) / 1e3);
  if (path) {
    Obj a = mkleaf(1, 2), b = mkleaf(3, 3);
    timed("merge", Step(a, b, 4));
  } else if (SB == 1)
    two_children();
  else
    four_children();
}
