// Why rule TK needs a narrow range of deadlines: two attempts under one pad and one deadline, 8,255, are
// mined at heights 4,095 and 8,192. Built at full size with -DREAL, with and without -DLGD=11.
#include <unistd.h>

#include "driver.h"

// A payment from two notes with pad H(theta, ak), proved even if a check of the circuit fails.
static const char* pay(Led& ledger, Acct& payer, Acct& payee, const Held* notes, const F& theta, u64 expiry,
                       u64 deadline) try {
  Plan p =
      plan(ledger, {{notes[0], 0}, {notes[1], 0}}, {{&payee, 1300, 0}}, {&payer}, 100, 50, 0, 0, deadline - ledger.h);
  p.ou[0].th = theta;
  int position = std::find(p.src.begin(), p.src.end(), 100) - p.src.begin();
  p.q[position] = opO(p.ou[0]);
  p.u.a[position] = aof(p.q[position]);
  p.fill(expiry, 10);
  return blk(ledger, {stamped(p.u, close(0, p, acts(0, ledger, p, 0), payer, 1), {}, 1)});
} catch (Err& e) {
  return e.e;
}

static std::vector<Held> mint(Led& ledger, Acct& to, int n) {
  std::vector<Held> notes;
  for (int i = 0; i < n; i++) notes.push_back(minto(ledger, to, 700));
  blk(ledger, {});
  return notes;
}

static void report(const Led& ledger, const char* what, const char* error) {
  printf("%-52s %s (next height %llu)\n", what, error ? error : "accepted", (unsigned long long)ledger.h);
}

int main() {
  init();
  FORCE = 1;
  printf("range of deadlines: 2^%d blocks\n", LGD);
  Led ledger;
  Acct payer = acct(1), payee = acct(2);
  F code = hashF("code", 1);
  ledger.to(4000);
  auto notes = mint(ledger, payer, 6);
  ledger.to(4093);
  report(ledger, "control: expiry 4,095, deadline 6,142",
         pay(ledger, payer, payee, &notes[0], hashF("code", 2), 4095, 6142));
  report(ledger, "control: expiry 4,095, deadline 6,143",
         pay(ledger, payer, payee, &notes[2], hashF("code", 3), 4095, 6143));
  ledger.to(4095);
  report(ledger, "first attempt: expiry 4,095, deadline 8,255", pay(ledger, payer, payee, &notes[4], code, 4095, 8255));
  ledger.to(8100);
  notes = mint(ledger, payer, 4);
  ledger.to(8191);
  report(ledger, "second attempt at 8,191: expiry 8,255", pay(ledger, payer, payee, &notes[0], code, 8255, 8255));
  ledger.to(8192);
  report(ledger, "second attempt at 8,192: expiry 8,255", pay(ledger, payer, payee, &notes[2], code, 8255, 8255));
  fflush(stdout);
  _exit(0);
}
