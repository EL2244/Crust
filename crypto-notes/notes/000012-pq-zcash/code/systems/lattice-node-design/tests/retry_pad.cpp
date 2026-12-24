// Rule K4 as rule TK uses it: two attempts to pay one debt from different notes carry the same
// pad, and the ledger refuses the second. Both attempts have real proofs. Build with -DREAL.
#include "driver.h"
#include <unistd.h>

// A payment from two notes whose payee line has the blinder theta, and so the pad H(theta, ak).
static Bu attempt(const Led& ledger, Acct& payer, Acct& payee, const Held* notes, const F& theta) {
  Plan p = plan(ledger, {{notes[0], 0}, {notes[1], 0}}, {{&payee, 1300, 0}}, {&payer}, 100, 50, 0);
  p.ou[0].th = theta;
  int position = std::find(p.src.begin(), p.src.end(), 100) - p.src.begin();
  p.q[position] = opO(p.ou[0]);
  p.u.a[position] = aof(p.q[position]);
  p.fill(ledger.h + GAP - 1, 10);
  return stamped(p.u, close(0, p, acts(0, ledger, p, 0), payer, 1), {}, 1);
}

static void report(const char* what, const char* error) {
  printf("%-56s %s\n", what, error ? error : "accepted");
}

int main() try {
  init();
  Led ledger;
  Acct payer = acct(1), payee = acct(2);
  std::vector<Held> notes;
  for (int i = 0; i < 6; i++) notes.push_back(minto(ledger, payer, 700));
  blk(ledger, {});
  F code = hashF("code", 1), other = hashF("code", 2);
  Bu first = attempt(ledger, payer, payee, &notes[0], code);
  Bu second = attempt(ledger, payer, payee, &notes[2], code);
  Bu unrelated = attempt(ledger, payer, payee, &notes[4], other);
  report("second attempt alone, not appended", blk(ledger, {second}, 0));
  report("both attempts in one block", blk(ledger, {first, second}, 0));
  report("first attempt", blk(ledger, {first}));
  report("second attempt, in the next block", blk(ledger, {second}));
  report("control: a payment under another code", blk(ledger, {unrelated}));
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
