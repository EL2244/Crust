// Sizes, times and fault tests, for any relation.
#pragma once
#include <algorithm>
#include <cstdio>
#include <functional>
#include "fold_proof.h"

namespace fold {

using Next = std::function<void()>;               // draws the next instance
using Write = std::function<Bytes(Witness &)>;  // writes its witness and returns its public input

inline double median(std::vector<double> v) { return std::sort(v.begin(), v.end()), v[v.size() / 2]; }
inline double mean(const std::vector<double> &v) {
  double s = 0;
  for (double x : v) s += x;
  return s / v.size();
}
inline double spread(const std::vector<double> &v) {
  double m = mean(v), s = 0;
  for (double x : v) s += (x - m) * (x - m);
  return std::sqrt(s / v.size());
}
struct Timer {
  std::chrono::steady_clock::time_point start = std::chrono::steady_clock::now();
  double ms() const { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count(); }
};
template <class F>
double milliseconds(F f) {
  Timer t;
  f();
  return t.ms();
}

inline void describe(const System &sys, int entries) {
  const Params &p = sys.par;
  printf("%s: %s\n", sys.rel.name.c_str(), p.name.c_str());
  printf("  %d columns of %d x %d ring elements, %d entries in use; %d rows, %d blinding columns, %zu mask rows\n", p.k,
         sys.h1, sys.h2, entries, p.rows, p.blinding, sys.monomial.size());
  printf("  degrees below %d and %d; log2 beta %.2f, T %.0f, M %.1f\n", sys.d2, sys.d3, p.log_beta, sys.bound,
         std::exp(sys.log_tries));
}

inline void size_proofs(System &sys, Stream &s, int count, Next next, Write write) {
  std::vector<double> size, tries, queries, shift, norm, lean;
  Report r;
  int accepted = 0;
  for (int i = 0; i < count; i++) {
    Witness w(sys.rel.strips, sys.h1);
    uint8_t tape[32];
    next(), s.fill(tape, 32);
    Bytes x = write(w), proof = sys.prove(x, w, tape, &r);
    accepted += sys.verify(x, proof);
    size.push_back(proof.size()), tries.push_back(r.tries), queries.push_back(r.queries);
    shift.push_back(r.shift), norm.push_back(r.norm), lean.push_back(r.lean);
  }
  auto top = [](std::vector<double> &v) { return *std::max_element(v.begin(), v.end()); };
  printf("  honest proofs accepted: %d of %d\n", accepted, count);
  printf("  bytes: mean %.0f, most %.0f\n", mean(size), top(size));
  const Sizes &b = r.bytes;
  printf("  bytes of the last: commitments %zu, sumcheck %zu, claims %zu, response %zu + %zu, hint %zu, "
         "nonces and digest %zu\n", b.commitments, b.sumcheck, b.claims, b.response, b.blinding, b.hint, b.other);
  printf("  tries: mean %.1f; log2 of the mean number of queries %.1f\n", mean(tries), std::log2(mean(queries)));
  printf("  |v| / T: mean %.3f, deviation %.3f, most %.3f; |z - mu| / beta: mean %.3f, deviation %.3f, most %.3f\n",
         mean(shift), spread(shift), top(shift), mean(norm), spread(norm), top(norm));
  printf("  component of z along v, in deviations: mean %.2f, deviation %.2f; without rejection the mean is %.2f\n",
         mean(lean), spread(lean), mean(shift) * sys.bound / sys.par.sigma_w);
}

// Proving times are means, since grinding and tries vary. The total is the whole call, with the tries taken at
// their expected number. The other times are medians. setup is the time to build the relation and the system.
inline void time_proofs(System &sys, Stream &s, int count, Next next, Write write, double setup) {
  std::vector<double> witness, prove, verify, weights, part[6], tries, again;
  for (int i = 0; i < count; i++) {
    Witness w(sys.rel.strips, sys.h1);
    uint8_t tape[32];
    Bytes x, proof;
    Report r;
    next(), s.fill(tape, 32);
    witness.push_back(milliseconds([&] { x = write(w); }));
    prove.push_back(milliseconds([&] { proof = sys.prove(x, w, tape, &r); }));
    verify.push_back(milliseconds([&] { sys.verify(x, proof); }));
    weights.push_back(sys.weights_ms), tries.push_back(r.tries), again.push_back(r.long_responses);
    for (int j = 0; j < 6; j++) part[j].push_back(r.ms[j]);
  }
  double each = mean(part[4]) / mean(tries), fixed = mean(prove) - mean(part[4]);
  double expected = std::exp(sys.log_tries) * (1 + mean(again));
  printf("%s: %s\n", sys.rel.name.c_str(), sys.par.name.c_str());
  printf("  witness %.1f ms; proving %.1f ms at %.1f tries; verifying %.1f ms, of which public coefficients %.1f\n",
         median(witness), fixed + each * expected, expected, median(verify), median(weights));
  printf("  proving by part: commitments %.1f, coefficients %.1f, first round %.1f, second round %.1f, "
         "each try %.2f, coding %.1f\n",
         mean(part[0]), mean(part[1]), mean(part[2]), mean(part[3]), each, mean(part[5]));
  printf("  once for all proofs: %.0f ms to expand the keys, which take %.0f MB\n", setup, sys.key_bytes() / 1e6);
}

// A proof for the second verifier: the identifier, the public input and the proof, in hexadecimal. A label
// comes first if there is one, with this verifier's verdict.
inline void print_sample(const char *label, System &sys, const Bytes &x, const Bytes &proof) {
  if (label) printf("%s, %s by the C++ verifier\n", label, sys.verify(x, proof) ? "accepted" : "refused");
  for (const Bytes *b : {&std::as_const(sys.id), &x, &proof}) {
    for (uint8_t c : *b) printf("%02x", c);
    printf("\n");
  }
}
inline void write_sample(System &sys, Next next, Write write) {
  Witness w(sys.rel.strips, sys.h1);
  uint8_t tape[32] = {0};
  next();
  Bytes x = write(w);
  print_sample(nullptr, sys, x, sys.prove(x, w, tape));
}

struct Planted {
  Fault fault;
  const char *name;
  bool false_witness = false;
};
inline const Planted planted[] = {
    {WIDE_MASK, "a response above the norm bound"},
    {FAR_HINT, "an identity part above the norm bound"},
    {Fault(NO_WORK), "no work in round 1"},
    {Fault(NO_WORK + 1), "no work in round 2"},
    {Fault(NO_WORK + 2), "no work in round 3"},
    {Fault(NO_WORK + 3), "no work in round 4"},
    {WRONG_CLAIM, "a false claim Y"},
    {WRONG_MASK_SUM, "a false sum of the mask"},
    {OTHER_COMMITMENT, "a commitment to another column"},
    {OTHER_RESPONSE, "a commitment and response for another column"},
    {LATE_SUM, "a false witness, with the mask's sum chosen after its challenge", true},
    {LATE_CLAIMS, "a false witness, with claims chosen after the last challenge", true},
};

inline const Planted planted_encodings[] = {
    {LATE_FIRST, "a false witness, with s_1 chosen after its challenge", true},
    {LATE_SECOND, "a false witness, with s_2 chosen after its challenge", true},
    {LATE_COMMITMENTS, "commitments chosen after the last challenge"},
    {WIDE_COMMITMENT, "a commitment rounded from above p"},
    {WIDE_RESIDUE, "a residue of s_1 written with p added"},
    {Fault(OTHER_FORM + GaussianCode::OTHER_START), "a hint coded from another first state"},
    {Fault(OTHER_FORM + GaussianCode::WRONG_COUNT), "a hint with a false count of words"},
    {Fault(OTHER_FORM + GaussianCode::WORD_SHED), "a hint coded with one word more"},
    {Fault(OTHER_FORM + GaussianCode::WORD_KEPT), "a hint coded with one word less"},
};

// A relation that reads a fixed public input, whatever string the prover hashes.
struct Misread : Relation {
  Relation &inner;
  Bytes x;
  Misread(Relation &r, const Bytes &x) : Relation(r), inner(r), x(x) {}
  bool weigh(const Bytes &, const Batch &b, std::vector<Strip> &out, K &target) override { return inner.weigh(x, b, out, target); }
};
// Other strings for a public input of 36-bit residues, whose last byte is half padding.
inline std::vector<std::pair<const char *, Bytes>> respellings(const Bytes &x, int first) {
  Bytes padded = x, longer = x;
  padded.back() |= 128, longer.push_back(0);
  BitReader in(x.data(), x.size());
  BitWriter wide;
  bool done = false;
  for (int i = 0; i < (int)x.size() * 8 / 36; i++) {
    u64 a = in.residue();
    if (!done && i >= first && a >> 29 == 0) a += P, done = true;
    wide.put(a, 36);
  }
  return {{"a public word written with p added", wide.finish()}, {"a public input with a bit in its padding", padded},
          {"a public input with a byte added", longer}};
}

// A false witness. The honest prover declines. A prover who goes on fails the sumcheck, and one who
// alters a claim to pass the sumcheck fails the fold.
inline void refuse(const char *name, System &sys, const Bytes &x, const Witness &w, Stream &s) {
  uint8_t tape[32];
  s.fill(tape, 32);
  bool refused = sys.prove(x, w, tape).empty() && !sys.verify(x, sys.prove(x, w, tape, nullptr, UNCHECKED));
  const char *first = sys.failed;
  refused &= !sys.verify(x, sys.prove(x, w, tape, nullptr, PATCHED));
  printf("  %s: %s (%s; %s)\n", name, refused ? "refused" : "ACCEPTED", first, sys.failed);
}

inline void generic_faults(System &sys, const Bytes &x, const Witness &w, Stream &s) {
  uint8_t tape[32];
  s.fill(tape, 32);
  Bytes proof = sys.prove(x, w, tape);
  printf("  the same tape and input give the same proof: %s\n", proof == sys.prove(x, w, tape) ? "yes" : "NO");
  int accepted = 0;
  for (int i = 0; i < 300; i++) {
    Bytes bad = proof;
    size_t bit = s.word() % (8 * bad.size());
    bad[bit / 8] ^= 1 << bit % 8;
    accepted += sys.verify(x, bad);
  }
  Bytes longer = proof, shorter(proof.begin(), proof.end() - 1);
  longer.push_back(0);
  accepted += sys.verify(x, longer) + sys.verify(x, shorter);
  printf("  proofs with one bit flipped, a byte added or a byte cut: %d of 302 accepted\n", accepted);
  accepted = 0;
  for (int i = 0; i < 50; i++) {
    Bytes other = x;
    other[s.word() % other.size()] ^= 1;
    accepted += sys.verify(other, proof);
  }
  printf("  public inputs with one bit flipped: %d of 50 accepted\n", accepted);
  Witness bad = w;
  bad.w.back() = 8;
  for (const Planted &p : planted) {
    bool ok = sys.verify(x, sys.prove(x, p.false_witness ? bad : w, tape, nullptr, p.fault));
    printf("  %s: %s (%s)\n", p.name, ok ? "ACCEPTED" : "refused", sys.failed);
  }
  refuse("an unused entry out of range", sys, x, bad, s);
  printf("  rank of the sumcheck's mask: %d, of %d needed\n", sys.mask_rank(s), sys.d2 + sys.d3 + 8 * sys.k - 2);
}

}  // namespace fold
