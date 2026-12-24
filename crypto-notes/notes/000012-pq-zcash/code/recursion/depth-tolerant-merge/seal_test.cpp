// Tests of the final proof on a random table of the real shape. The claims are random, and the
// test sets their constant from the table, so that they are true. Times go to stderr.
#include "faults.h"
#include "seal.h"

static SealShape shape;
static vector<Col> table;
static double claims_ms;
static SealClaims claims(const SealRho& rho, const K& error) {
  double t0 = now_ms();
  Oracle g(D_TEST);
  g.add(rho.tau).add(rho.xi).add(rho.sigma).add(rho.nu).add(rho.kappa);
  SealClaims c;
  c.forms.resize(129);
  vector<KV> lam;
  for (size_t k = 0; k < c.forms.size(); k++) {
    c.forms[k].col = k % table.size();
    for (auto& x : c.forms[k].pi) x = g.ext();
    lam.emplace_back(M);
    contract(table[c.forms[k].col].data(), c.forms[k].pi, lam[k].data());
  }
  for (int n = 0; n < 169; n++) {
    SealClaims::Term t{KV(M), n % 129, n < 129 ? -1 : 1 + (7 * n) % 128};
    K step = g.ext(), w = step;
    for (int i = 0; i < M; i++, w *= step) {
      t.weight[i] = w;
      c.constant -= t.k2 < 0 ? w * lam[t.k1][i] : w * lam[t.k1][i] * lam[t.k2][i];
    }
    c.terms.push_back(t);
  }
  c.constant += error;
  claims_ms += now_ms() - t0;
  return c;
}
static Transcript last(false);
// want names the first check that must refuse, or is "accepted"
static void expect(const std::string& what, bool accepted, const std::string& want) {
  std::string got = accepted ? "accepted" : last.refused;
  printf("%-62s %s%s\n", what.c_str(), got.c_str(), got == want ? "" : "  WRONG");
  failures += got != want;
}

int main() {
  setvbuf(stdout, 0, _IONBF, 0);
  init0();
  setup_code();
  bool primitive = g_pow(G(2), ~(U)0) == G1;
  for (u64 p : {3ULL, 5ULL, 17ULL, 257ULL, 641ULL, 65537ULL, 274177ULL, 6700417ULL, 67280421310721ULL})
    primitive &= !(g_pow(G(2), ~(U)0 / p) == G1);
  printf("the generator has order 2^128 - 1: %s\n", primitive ? "yes" : "NO");
  failures += !primitive;

  shape.rows = {M, M, M, M, M, M, M, M, 1056, 578, M, M, 240};
  shape.width = {6, 8, 7, 7, 7, 7, 7, 6, 1, 1, 6, 6, 6};
  Oracle g(D_TEST);
  vector<const i16*> cols;
  for (size_t j = 0; j < shape.rows.size(); j++) {
    table.emplace_back(N, 0);
    vector<u8> r(shape.rows[j] * D);
    g.get(r.data(), r.size());
    for (size_t i = 0; i < r.size(); i++)
      table[j][i] = r[i] % (1 << shape.width[j]) - Seal::offset(shape.width[j]);
    cols.push_back(table[j].data());
  }
  SealClaimsFn good = [](const SealRho& r) { return claims(r, K()); };
  SealClaimsFn bad = [](const SealRho& r) { return claims(r, K(1)); };
  vector<u8> prefix(100, 7), proof;
  std::map<std::string, size_t> sizes;
  size_t least = -1, most = 0, sum = 0;
  for (int n = 0; n < 8; n++) {
    prefix[0] = n, claims_ms = 0;
    double t0 = now_ms();
    proof = seal_prove(shape, cols, prefix, good, {}, &sizes);
    double t1 = now_ms(), c1 = claims_ms;
    bool ok = seal_verify(shape, prefix, proof, good);
    fprintf(stderr, "prove %.0f ms, verify %.0f ms, without the claims\n", t1 - t0 - c1,
            now_ms() - t1 - claims_ms + c1);
    failures += !ok;
    least = std::min(least, proof.size()), most = std::max(most, proof.size()), sum += proof.size();
  }
  printf("places %zu; 8 proofs of %zu to %zu bytes, mean %zu, without the clear part\n",
         Seal(shape, 0).places, least, most, sum / 8);
  for (auto& [step, n] : sizes) printf("  step %-20s %6zu bytes\n", step.c_str(), n);
  auto check = [&](const vector<u8>& p, const SealClaimsFn& fn) {
    return seal_verify(shape, prefix, p, fn, &last);
  };
  puts("each line names the first check that refuses");
  expect("true claims", check(proof, good), "accepted");
  Transcript honest = last;
  failures += honest.work_bits != vector<int>{8, 20, 22, 16, 16, 16, 16, 22};
  failures += honest.drawn[0].size() != 22 || honest.drawn[1].size() != 16;
  expect("true proof, false claims", check(proof, bad), "forms");
  prefix[50]++, expect("another prefix", check(proof, good), "forms"), prefix[50]--;
  auto p = proof;
  p.push_back(0), expect("one byte more", check(p, good), "length");
  p = proof, p.pop_back(), expect("one byte less", check(p, good), "length");
  expect("no bytes", check({}, good), "length");
  p = proof, memset(&p[TV], 255, 6), expect("a field value above q", check(p, good), "field value");
  // Every message and nonce enters the state before the next challenge.
  int missed = 0, tried = 0;
  for (size_t i = 0, from = 0; i < honest.arrows.size(); from = honest.arrows[i++].first) {
    for (auto& o : honest.openings)
      if (o.first == from) from = o.second;
    size_t to = honest.arrows[i].first;
    if (i > 40 && i + 40 < honest.arrows.size() && i % 8) continue;
    for (size_t at : {from, (from + to) / 2, to - 1}) {
      if (from == to) continue;
      p = proof, p[at] ^= 1, tried++;
      missed += check(p, good) || last.arrows[i].second == honest.arrows[i].second ||
                last.arrows.back().second == honest.arrows.back().second;
    }
  }
  printf("%d bits flipped in messages or nonces: %d left the next or the last challenge as it was\n", tried,
         missed);
  failures += missed;
  for (auto& o : honest.openings)
    for (size_t at : {o.first, o.first + 200, o.second - 200, o.second - 1})
      p = proof, p[at] ^= 1, expect("a bit flipped in an opening", check(p, good), "root");
  // A prover with false claims alters the value that each check reads, so that the check passes.
  for (int c = 0; c <= SEAL_CHECKS; c++) {
    const char *first[] = {"forms", "Theta", "m_v"}, *then[] = {"s_v", "y_c", "last vector", "positions"};
    expect("false claims, with " + std::to_string(c) + " checks bent to pass",
           check(seal_prove(shape, cols, prefix, bad, {c}), bad),
           c < 3                ? first[c]
           : c < 3 + PLACE_BITS ? "factors"
                                : then[c - 3 - PLACE_BITS]);
  }
  for (int k = 0; k < 8; k++)
    expect("no work at arrow " + std::to_string(k) + " of the 8 with work bits",
           check(seal_prove(shape, cols, prefix, good, {0, k}), good), "work");
  SealCheat c;
  c.other_tree = true;
  expect("a first tree on other words", check(seal_prove(shape, cols, prefix, good, c), good), "last vector");
  c = {1}, c.opposite_values = true;
  expect("false claims, with two values moved in opposite ways",
         check(seal_prove(shape, cols, prefix, bad, c), bad), "Theta");
  c = {}, c.odd_positions = true;
  bool passed;
  do prefix[1]++, passed = check(seal_prove(shape, cols, prefix, good, c), good);
  while (last.drawn[1][0] % 2);
  expect("a second tree that is wrong at odd positions, not at the first", passed, "positions");
  c = {}, c.wrong_sample = true;
  expect("a wrong value at zeta", check(seal_prove(shape, cols, prefix, good, c), good), "last vector");
  c = {}, c.top_sum = true;
  expect("m_v = 2^128 - 1", check(seal_prove(shape, cols, prefix, good, c), good), "range of m_v");
  // Claims that hold only for a cell outside its range.
  struct {
    const char* what;
    int col, row, value;
  } out[] = {{"a cell of 2 in a bit row", 8, 5, 2},
             {"a cell of 32 in six planes", 0, 9, 32},
             {"a cell of -65 in a page", 3, 1295, -65},
             {"a cell beyond the rows of a column", 12, 240, 1}};
  for (auto& o : out) {
    i16 &cell = table[o.col][o.row * D + 3], old = cell;
    cell = o.value;
    expect(o.what, check(seal_prove(shape, cols, prefix, good, {SEAL_CHECKS}), good), "positions");
    cell = old;
  }
  return finish();
}
