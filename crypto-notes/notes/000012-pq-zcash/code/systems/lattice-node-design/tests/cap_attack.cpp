// The challenge cap (Appendix C, column pads, Section 4). A prover picks a nonce whose challenges
// exceed the cap. Dec must refuse the object, and also a step that folds it as a child.
// Build with -DREAL. Usage: cap_attack, or cap_attack 1 for a circuit without the cap's check.
#include "circuit.h"

static bool attack;
static int largest;  // the largest squared norm among the challenges last tested

// Takes the place of the prover's filter. Under attack it passes only challenges above the cap.
static bool filter(const int8_t* c) {
  largest = 0;
  for (int j = 0; j < K; j++) {
    int norm = 0;
    for (int u = 0; u < 64; u++) norm += c[64 * j + u] * c[64 * j + u];
    largest = std::max(largest, norm);
  }
  return (largest > CCAP) == attack;
}
#define cfil filter
#include "driver.h"
#include <unistd.h>

static void report(const char* what, const char* error) {
  printf("  %-44s %s\n", what, error ? error : "ACCEPTED");
}

// An identity step over the child, proved whatever the child's checks say.
static const char* fold_child(O* child) {
  O* parent = nO();
  force = 1;
  const char* e = rprove(S_(S_ID), child, 0, ST(*child), *parent, 0, F0);
  force = 0;
  return e ? e : Decide(*parent);
}

int main(int argc, char** argv) try {
  if (argc > 1) DEL = 1ULL << C_LC;
  init();
  printf("%s the check of the cap (number %d)\n", argc > 1 ? "without" : "with", C_LC);
  Led ledger;
  ledger.to(8);
  for (int bad = 0; bad < 2; bad++) {
    attack = bad;
    O* step = stretch(0, ledger, 1);
    attack = false;
    printf(" largest squared norm %s %d\n", largest > CCAP ? "above" : "at most", CCAP);
    report("the object", Decide(*step));
    report("a step over it (forced)", fold_child(step));
  }
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
