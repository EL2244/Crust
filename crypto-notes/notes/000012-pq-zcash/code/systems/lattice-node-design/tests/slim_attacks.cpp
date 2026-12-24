// The slim form has one encoding (Lemma SL): altered bytes, another nonce and a child that is no release
// are all refused. Build with -DREAL.
#include "driver.h"
#include <unistd.h>

static O* decoded;

// DecideS, or with strict = false only decoding and Decide.
static const char* check(const By& bytes, bool strict = true) {
  if (auto e = unslim(bytes, *decoded, 0, strict)) return e;
  return strict ? DecideS(*decoded) : Decide(*decoded);
}

static void report(const char* what, const char* error) {
  printf("%-58s %s\n", what, error ? error : "ACCEPTED");
}

// Flips one bit at each of n places in [from, to), and counts the verdicts.
static void flips(const char* part, const By& bytes, size_t from, size_t to, int n) {
  std::map<std::string, int> verdicts;
  for (int i = 0; i < n; i++) {
    By altered = bytes;
    u64 r = lo64(rnd());
    altered[from + (r >> 3) % (to - from)] ^= 1 << (r & 7);
    const char* e = check(altered);
    verdicts[e ? e : "ACCEPTED"]++;
  }
  printf("%-44s %d flips, %d accepted\n", part, n, verdicts["ACCEPTED"]);
}

int main() try {
  init();
  ssetup();
  decoded = al<O>(1);
  Led ledger;
  Acct payer = acct(1), payee = acct(2);
  Held a = minto(ledger, payer, 700), b = minto(ledger, payer, 700);
  ledger.filler(300, 1);
  blk(ledger, {});
  Plan p = plan(ledger, {{a, 0}, {b, 0}}, {{&payee, 1300, 0}}, {&payer}, 100, 50, 0);
  p.fill(ledger.h + GAP - 1, 10);
  O* release = close(0, p, acts(0, ledger, p, 0), payer, 1);
  O* step = nO();
  By bytes, again;
  while (Slim(*release, 0, *step, bytes)) release = one1(0, S_ID, release, 0, 1);
  int part[7];
  memcpy(part, SZ, sizeof part);
  report("honest (must pass)", check(bytes));
  Slim(*release, 0, *step, again);
  printf("%-58s %s\n", "slimming twice gives", bytes == again ? "the same bytes" : "OTHER BYTES");

  // The scales and coder states come first, then the coded residual, and then one string of bits with the other parts.
  size_t rest = part[6];
  flips("scales and coder states", bytes, 0, 268, 100);
  flips("coded residual", bytes, 268, rest, 100);
  flips("lengths, nonce, norm and rank", bytes, rest, rest + 15, 100);
  flips("messages and transcripts", bytes, rest + 15, rest + part[0], 300);
  flips("pairs of the unknown columns", bytes, rest + part[0], rest + part[1], 100);
  flips("vector that closes the wiring claim", bytes, rest + part[1], rest + part[2], 100);
  flips("hints", bytes, rest + part[2], rest + part[3], 100);
  flips("the set", bytes, rest + part[3], rest + part[4], 100);
  flips("challenges and the column Y", bytes, rest + part[4], rest + part[5], 100);
  flips("low bits of the residual", bytes, rest + part[5], bytes.size(), 100);
  flips("the last byte", bytes, bytes.size() - 1, bytes.size(), 24);
  By longer = bytes, shorter = bytes;
  longer.push_back(0);
  shorter.pop_back();
  report("a zero byte appended", check(longer));
  report("the last byte dropped", check(shorter));

  // With all but one row of the table of cosines cleared, the nonces score differently. Some such table
  // makes the prover take another nonce.
  static int32_t saved[64][64];
  memcpy(saved, CS, sizeof CS);
  By other = bytes;
  for (int row = 0; row < 64 && other == bytes; row++) {
    memset(CS, 0, sizeof CS);
    memcpy(CS[row], saved[row], sizeof CS[row]);
    other.clear();
    const char* e = Slim(*release, 0, *step, other);
    memcpy(CS, saved, sizeof CS);
    if (e) throw Err{e};
  }
  report("another nonce", check(other));
  report("  the same, without the test of the nonce", check(other, false));

  O* public_step = one1(0, S_ID, release);
  By unreleased;
  if (auto e = Slim(*public_step, 0, *step, unreleased, 1, 0)) throw Err{e};
  report("a child of mode P", check(unreleased));
  report("  the same, without the test of the mode", check(unreleased, false));
  fflush(stdout);
  _exit(0);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
