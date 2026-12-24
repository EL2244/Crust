// Times of single steps and of the checks that a receiver runs. Usage: step_times REPEATS
// Each line gives the least and the median time over REPEATS runs on one input.
#include "driver.h"
#include <unistd.h>

// Records REPS timings of f under the given label.
template <class Fn> static void timed(const char* label, Fn f) {
  for (int r = 0; r < REPS; r++) {
    double t = now();
    f();
    rec(label, now() - t);
  }
}

static void check(const char* error) {
  if (error) throw Err{error};
}

// A copy of an object without the commitments and digests that its maker or receiver kept.
static O* uncached(const O* x) {
  O* y = nO();
  memcpy(y, x, sizeof(O));
  y->hu = y->pk = 0;
  return y;
}

static void hashing() {
  const int n = 4096;
  std::vector<F> x(4 * n), y(n);
  for (int i = 0; i < 4 * n; i++) x[i] = rnd();
  MM.on = 0;  // no memo of earlier permutations
  timed("Poseidon: 4,096 permutations, one by one", [&] {
    for (int i = 0; i < n; i++) y[i] = Hn(G_NODE, &x[4 * i], 4);
  });
  timed("Poseidon: 4,096 permutations, batched", [&] { HnN(G_NODE, x.data(), n, y.data()); });

  static F column[4200];
  VF values(x.begin(), x.begin() + 3600);
  timed("chunk of 3,600: coefficients", [&] { fastroots(column, values.data(), 3600); });
  timed("chunk of 3,600: test CI", [&] { check(admc(column) ? 0 : "CI"); });
  timed("chunk of 3,600: name", [&] { nameof(column, 0); });
  timed("chunk of 3,600: hash tree of depth 6", [&] { ctree(values, 0, 0, 6); });
  values.resize(1024);
  timed("chunk of 1,024: hash tree of depth 5", [&] { ctree(values, 0, 0, 5); });
  MM.on = 1;
}

// One Sig step of signer number j of the account, counted onto prev.
static O* sig_step(const char* label, Acct& account, Plan& plan, int j, O* prev, int release) {
  int seat = account.n - account.t + j;
  Sw& p = sigw(0, account, plan.msg(0), seat, j ? account.t - j : 0, j ? seat : 0);
  plan.head(wv<WSJ>(p).p, 0);
  return go(label, p, 0, prev, release);
}

int main(int argc, char** argv) {
  REPS = atoi(argv[1]);
  MEMO = 2080;
  init();
  printf("room for a rule: %d constraints\n", CAPR);
  try {
    hashing();
    Led ledger;
    Acct payer = acct(1), shared = acct(2, 2, 3);
    std::vector<Held> notes;
    for (int i = 0; i < 4; i++) {
      notes.push_back(minto(ledger, payer, 700));
      ledger.filler(3600, i);
      check(blk(ledger, {}));
    }
    ledger.to(64);
    u64 expiry = (ledger.h + GAP) / XG_ * XG_ - 1;

    // Two payments, each released, slimmed and received, as an aggregator would hold them.
    O *released[2], *received[2], *kept[2];
    std::vector<Plan> plans;
    for (int i = 0; i < 2; i++) {
      Plan p = plan(ledger, {{notes[2 * i], 0}, {notes[2 * i + 1], 0}}, {{&payer, 1300, 0}},
                    {&payer}, 100, 50, 0);
      p.fill(expiry, 10);
      O* spends = acts(i ? 0 : "w", ledger, p, 0);
      int output = OL;
      kept[i] = close(i ? 0 : "closing step, mode P", p, spends, payer, 0);
      OL = output;
      released[i] = close(i ? 0 : "closing step, released", p, spends, payer, 1);
      received[i] = recv(0, *released[i]);
      plans.push_back(p);
    }

    // Steps by their number of children.
    O* first = stretch("StretchExt, no child", ledger, 1, 1, 6);
    stretchjoin("StretchJoin, two children", first, stretch(0, ledger, 1, 1, 5));
    one1("identity step, one child", S_ID, received[0]);
    merge("Merge, two received children", received[0], received[1]);
    merge("Merge, two private children", kept[0], kept[1]);
    one1("identity step, child not cached", S_ID, uncached(received[0]));
    merge("Merge, children not cached", uncached(received[0]), uncached(received[1]));
    one1("rerandomize", S_ID, received[0], 0, 1);

    // The signature step alone.
    O* one_signer = sig_step("Sig, no child", shared, plans[0], 0, 0, 0);
    sig_step("Sig, one child", shared, plans[0], 1, one_signer, 0);
    sig_step("Sig, no child, released", shared, plans[0], 0, 0, 1);
    sig_step("Sig, one child, released", shared, plans[0], 1, one_signer, 1);

    // Receiving a release in loose form and in slim form.
    O* x = nO();
    By loose = WIRE[released[0]], slim = wire(*released[0]);
    slim.erase(slim.begin());
    printf("loose form %zu B, slim form %zu B\n", loose.size() - 32 * len(released[0]->set),
           slim.size());
    for (int r = 0; r < REPS; r++) {
      double t0 = now();
      check(unpack(loose, *x));
      double t1 = now();
      check(Decide(*x));
      double t2 = now();
      check(unslim(slim, *x, released[0]->set));
      double t3 = now();
      check(DecideS(*x));
      double t4 = now();
      rec("loose form: decode, with test Adm", t1 - t0);
      rec("loose form: Dec", t2 - t1);
      rec("loose form: in all", t2 - t0);
      rec("slim form: decode, with test Adm", t3 - t2);
      rec("slim form: Dec", t4 - t3);
      rec("slim form: in all", t4 - t2);
    }
    timed("test Adm", [&] { check(admo(*x) ? 0 : "Adm"); });
    {
      std::vector<F> roots(7685);
      for (auto& r : roots) r = rnd();
      static F set[8192];
      expect(roots, set);
      timed("test SI, 7,685 roots", [&] { check(adms(set) ? 0 : "SI"); });
    }
    // A merge whose second child has just been decoded from each form.
    check(unpack(loose, *x));
    check(Decide(*x));
    merge("Merge after a loose receipt", received[1], x);
    check(unslim(slim, *x, released[0]->set));
    check(DecideS(*x));
    merge("Merge after a slim receipt", received[1], x);
  } catch (Err& e) {
    printf("FAILED: %s\n", e.e), fflush(0), _exit(1);
  }
  table();
  fflush(stdout);
  _exit(0);
}
