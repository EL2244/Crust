// An attacker programs a set at 1,000 points. A wallet's step reads it at a private point. The step is released
// with no pads, with pads after the joint test fails, and with pads from the first try, as the prover does
// (Appendix C, column pads). It prints times if run with an argument.
enum { R_ANY = 29, R_ECHO, T_TEST = 40 };
#define TEST_RULES "pad_rules.h"
#define ULTAB "cdcadddedmbgbaacaaadddddddg--dc"
#include "views.h"

// All bytes are 127, but for the top one.
static F shaped() {
  F x;
  memset(&x, 127, 32);
  x.l[3] &= P3 - 1;
  return x;
}
// A set whose low column has a shaped value at each given point, and appears random otherwise
static F* programmed(const VF& points) {
  F *s = al<F>(8192), *roots = al<F>(8192), *rest = al<F>(8192);
  int n = points.size();
  expect(points, roots);
  for (int i = 0; i < 4096 - n; i++) rest[i] = rnd();
  pmul(s, roots, n, rest, 4095 - n);
  s[0] += shaped();
  for (int i = 4096; i < 8192; i++) s[i] = rnd();
  return s;
}
static Input step(int id, O* child, const F* set, const F& word) {
  Input in = {S_(id), child, 0, set};
  in.step.w[0] = word;
  return in;
}

enum Policy { NEVER, AFTER_FAILURE, ALWAYS };
static O* result;
// The number of failed tries, or -1 for a refusal
static int attempt(Input in, Policy policy, bool check = 1) {
  int failed = 0;
  const char* e = in.release(*result, [&](At w, void* a, void*) {
    if (w != AT_PADS || MD != 1) return;
    if (npad == 1 && policy != ALWAYS) memset((F*)a + 48, 0, 32 * (4 * SE - 48));
    failed = npad - 1;
    if (failed && policy == NEVER) failed = -1, throw Stop();
  });
  if (e || (check && failed >= 0 && (e = Decide(*result)))) throw Err{e};
  return failed;
}

int main(int argc, char**) try {
  init();
  result = al<O>(1);
  VF points(1000);
  for (auto& x : points) x = rnd();
  O *made = al<O>(1), *list = al<O>(1);  // the attacker's release of the set
  const char* e = rprove(S_(R_ANY), 0, 0, programmed(points), *made, 0, F0);
  if (e || (e = step(S_ID, made, made->set, F0).release(*list)) || (e = Admit(*list))) throw Err{e};
  auto echo = [&](bool on, int i) { return step(R_ECHO, list, list->set, on ? points[i] : rnd()); };
  if (argc > 1) {
    for (Policy policy : {AFTER_FAILURE, ALWAYS}) {
      std::vector<double> t[2], later[2];  // the threshold is set on t and scored on later
      for (int i = 0; i < 800; i++) {
        Input in = echo(i & 1, i);
        double start = now();
        attempt(in, policy, 0);
        (i & 2 ? later : t)[i & 1].push_back(now() - start);
      }
      int right = 0;
      for (auto& v : t) std::sort(v.begin(), v.end());
      for (int k = 0; k < 2; k++)
        for (double x : later[k]) right += (x > (t[0][100] + t[1][100]) / 2) == k;
      printf("%s: median %.0f ms off the list, %.0f ms on it; a threshold guesses %d of 400 others\n",
             policy == ALWAYS ? "pads from the first try" : "pads after a failure", 1e3 * t[0][100], 1e3 * t[1][100],
             right);
    }
    fflush(stdout);
    _exit(0);
  }
  printf("%-32s %18s %26s %26s\n", "20 inputs each", "no pads: refused", "after a failure: retries",
         "from the first: retries");
  bool good = 1;
  for (bool on : {true, false}) {
    int count[3] = {};
    for (Policy policy : {NEVER, AFTER_FAILURE, ALWAYS})
      for (int i = 0; i < 20; i++) count[policy] += abs(attempt(echo(on, i), policy));
    printf("%-32s %18d %26d %26d\n", on ? "at one of the programmed points" : "at another point", count[0], count[1],
           count[2]);
    good &= count[NEVER] == 20 * on && count[AFTER_FAILURE] == 20 * on && !count[ALWAYS];
  }
  fflush(stdout);
  _exit(!good);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
