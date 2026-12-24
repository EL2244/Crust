// test one|many STEM : honest links, planted faults with their controls, and the tests on loading.
// A fault is a false witness that a careless prover proves anyway. Its control removes the check that should refuse it:
// the lane rows of one stage, the constraints on t1, the range of a weight set, or the rows of the hash circuit (STEM-hollow.link).
#include "../../../shared/wallet-proof/check.h"
#include "prover.h"
#include "ring.h"
#include "sample.h"
using namespace link_proof;

static int wrong = 0;
static void line(const std::string& what, bool accepted, bool expected, const std::string& why = "") {
  printf("  %-66s %s%s%s\n", what.c_str(), accepted ? "accepted" : "refused", why.empty() ? "" : ": ", why.c_str());
  if (accepted != expected) wrong++, puts("  ^ UNEXPECTED");
}
struct Run {
  const Scheme& s;
  Link link;
  link_proof::Prover prover;
  std::vector<u8> proof;
  Run(const Scheme& s, const File& f, const std::function<void(Link&)>& change = nullptr) : s(s), link(f), prover((change ? change(link) : void(), link)), proof(link.proof_bytes()) { prover.careless = true; }
  // Proves w and verifies against the item and these keys; gives the first failed check
  std::string operator()(const Relation& x, const Witness& w, const std::vector<u8>* keys = nullptr) {
    if (prover.prove(w.words.data(), w.bits, (keys ? *keys : w.keys).data(), {1}, {2}, proof.data()) != Outcome::PROVED) return "no proof";
    auto failed = verify(link, (u8*)x.item(s).data(), (keys ? *keys : w.keys).data(), proof.data());
    return failed.empty() ? "" : failed[0].substr(0, failed[0].find(" ("));
  }
};
// Lane rows from..to of the file hold for all bits: both sides name the node of ones
static std::function<void(Link&)> without_rows(int from, int to) {
  return [=](Link& l) { for (int r = from; r < to; r++) std::fill_n(l.lane.rows[r].node, 10, l.lane.nodes); };
}
static std::string load(File f, int quotient = 0) {
  try { Link l(f, quotient); return ""; } catch (std::exception& e) { return e.what(); }
}

int main(int, char** argv) {
  Scheme s(!strcmp(argv[1], "many"));
  std::string stem = argv[2];
  File file = File::parse(read_words(stem + ".link")), hollow = File::parse(read_words(stem + "-hollow.link"));
  wc_program* program = wc_load((stem + ".wit").c_str());
  Run full(s, file), no_hash(s, hollow);
  const lane::Lane& L = full.link.lane;
  Checker checker(stem + ".prog");
  auto both = [&](const std::string& what, const Relation& x, const Witness& w, Run* control, const char* removed, const std::vector<u8>* keys = nullptr) {
    std::string why = full(x, w, keys);
    Digest item = x.item(s);
    std::vector<u8> record((u8*)item.data(), (u8*)item.data() + 32);
    record.insert(record.end(), (keys ? *keys : w.keys).begin(), (keys ? *keys : w.keys).end()), record.insert(record.end(), full.proof.begin(), full.proof.end());
    if (checker.accepts(record.data(), record.size()) != why.empty()) wrong++, puts("  the program and the verifier DIFFER");
    line(what, why.empty(), !control, why);
    if (control) why = (*control)(x, w, keys), line(std::string("   control, without ") + removed, why.empty(), true, why);
  };
  printf("%s message%s\nhonest links\n", argv[1], s.many ? "s" : "");
  Sample single(s, 1, 1, 1), shared(s, 2, 16, 2);
  for (auto& [what, x] : {std::pair{"one signer and a dummy", single.relation(0, 0, 1, 0, -1)}, {"two of sixteen, seats 3 and 15", shared.relation(2, 2, 5, 3, 15)},
                          {"a later group of a range, two dummies", shared.relation(4, 2, 5, -1, -1)}})
    both(what, x, fill(full.link, program, x), nullptr, "");

  puts("false witnesses of the hash part");
  auto hash_fault = [&](const char* what, Relation x) { Witness w = fill(full.link, program, x); both(what + (" (" + w.failed + ")"), x, w, &no_hash, "the circuit's rows"); };
  hash_fault("seats in falling order", shared.relation(0, 0, 1, 9, 4));
  hash_fault("one seat twice", shared.relation(0, 0, 1, 4, 4));
  hash_fault("a dummy where a second signer is due", shared.relation(0, 0, 1, 4, -1));
  hash_fault("a dummy in the first row", single.relation(0, 0, 1, -1, 0));
  hash_fault("index at the end of the range", shared.relation(5, 2, 5, -1, -1));
  hash_fault("index below the range", shared.relation(1, 2, 5, -1, -1));
  Relation x = shared.relation(2, 2, 5, -1, -1);
  x.first = false, x.previous = x.before.word(s, x.account, 2, 5), hash_fault("first group of a range passed off as a later one", x);
  x = shared.relation(3, 2, 5, -1, -1), x.previous = x.before.word(s, x.account, 1, 5), hash_fault("previous group in another range", x);
  x = shared.relation(3, 2, 5, -1, -1), x.previous = x.before.word(s, single.account.word(s), 2, 5), hash_fault("previous group of another account", x);
  x = shared.relation(0, 0, 1, 4, -1), x.threshold = 1, hash_fault("threshold lowered", x);
  shared.account.threshold = 3, hash_fault("threshold of three", shared.relation(0, 0, 1, 4, 5)), shared.account.threshold = 2;
  x = shared.relation(0, 0, 1, 4, 5), x.row[1].salt[0][0] ^= 1, hash_fault("wrong salt", x);
  x = shared.relation(0, 0, 1, 4, 5), x.row[1].path[2][0] ^= 1, hash_fault("wrong path", x);

  puts("false witnesses of the lane");
  x = shared.relation(0, 0, 1, 4, 5);
  Witness honest = fill(full.link, program, x);
  auto flip = [&](int d, int pos, bool refill) { Witness w = honest; w.bits[size_t(d + 1) * L.stride + pos] ^= 1; if (refill) L.fill_quotients(w.bits); return w; };
  int third = s.many ? 3 : 4, start[7] = {0, 4, 8, 8 + third, 12 + third, 16 + third, (int)L.rows.size()};
  for (int st = 0; st < 5; st++) {
    Run control(s, file, without_rows(start[st], start[st + 1]));
    both("a quotient bit of stage " + std::to_string(st + 1), x, flip(128 + 37, L.rows[start[st] + 1].quotient_pos + 18, false), &control, "that stage's lane rows");
  }
  for (int st = 0; st < 4; st++) {
    Run control(s, file, without_rows(start[st], start[st + 2]));
    both("a bit of u" + std::to_string(st + 1), x, flip(21, L.u[st].bit(5, 22), true), &control, "the two stages that read it");
  }
  {
    Run control(s, file, without_rows(start[4], start[6]));
    both("a bit of e'", x, flip(21, L.e.bit(5, 0), true), &control, "stage 5 and the cap");
    Relation y = shared.relation(0, 0, 1, 3, 5);
    y.row[0].ring.r = x.row[0].ring.r, y.row[0].ring.e = x.row[0].ring.e, y.row[0].ring.t1 = x.row[0].ring.t1;
    both("the key is shifted from another member's", y, fill(full.link, program, y), &control, "stage 5 and the cap");
  }
  // One past each end of each range, in a dummy row whose h, t1 and e' are set so that the ring equation holds
  auto past = [&](const char* name, int poly, int value) {  // poly < 0: e'
    long unit_t = L.spec.w_t[0], unit_h = -L.spec.w_h[0], ratio = unit_t / unit_h;
    Relation y;
    for (bool found = false; !found;) {
      y = shared.relation(1, 0, 2, -1, -1);
      auto& k = y.row[1].ring;
      if ((found = poly >= 0)) k.r[256 * poly + 7] = value;
      for (int i = 0; i < 256 * L.spec.rows; i++) {
        long ar = 0;
        for (int j = 0; j < L.spec.cols; j++)
          for (int m = 0, n = i % 256; m < 256; m++) ar += (m <= n ? 1 : -1) * (long(L.spec.matrix[256 * (L.spec.cols * (i / 256) + j) + (n - m & 255)]) * k.r[256 * j + m] % lane::Q);
        long v = lane::modq(ar + unit_h * k.h[i]), rest = lane::modq(ar - value);
        k.t1[i] = (v + unit_t / 2) / unit_t, k.e[i] = v - unit_t * k.t1[i];
        if (k.t1[i] >> L.t1.planes) k.t1[i] = 0, k.e[i] = v - lane::Q;
        if (!found && rest % unit_h == 0 && rest < lane::Q / 2) found = true, k.h[i] = ratio - rest / unit_h % ratio, k.t1[i] = (rest / unit_h + k.h[i]) / ratio, k.e[i] = value;
      }
    }
    auto h = planes(y.row[1].ring.h, L.h.planes);
    std::vector<Digest> w{y.row[1].salt[0], y.row[1].salt[1]};
    w.resize(2 + h.size() / 32), memcpy(&w[2], h.data(), h.size());
    y.row[1].key_word = s.hash(196, w);
    lane::Spec spec = L.spec;
    (poly < 0 || poly > 7 ? spec.w_e : spec.w_r).push_back(value > 0 ? 1 : -1), spec.cap = 0;
    File wide = file;
    wide.section = write_section(spec, s.pid);
    Run control(s, wide);
    std::string why = full(y, fill(full.link, program, y));
    line(std::string(name) + " = " + std::to_string(value), why.empty(), false, why);
    why = control(y, fill(control.link, program, y)), line("   control, with one more weight that reaches it", why.empty(), true, why);
  };
  for (int v : s.many ? std::array{-193, 193} : std::array{-4097, 4096}) past("a coefficient of r", 2, v);
  if (s.many) for (int v : {-288, 288}) past("a coefficient of the last polynomial of r", 9, v);
  for (int v : s.many ? std::array{-288, 288} : std::array{-5121, 5120}) past("a coefficient of e'", -1, v);
  if (s.many) {
    Relation z = shared.relation(1, 0, 2, -1, -1);
    z.row[1] = z.row[0];
    long norm = 0;
    for (auto* v : {&z.row[0].ring.r, &z.row[0].ring.e}) for (int c : *v) norm += c * c;
    for (long less : {0, 1}) {
      File tight = file;
      tight.section[8] = norm - less;
      Run r(s, tight), control(s, tight, without_rows(start[5] + 2, start[6]));
      std::string why = r(z, fill(r.link, program, z));
      line(less ? "cap at the squared norm less one" : "cap at the squared norm", why.empty(), !less, why);
      if (less) why = control(z, fill(r.link, program, z)), line("   control, without the rows of the rests", why.empty(), true, why);
    }
    Run control(s, file, without_rows(start[5], start[6]));
    for (int i : {3, 23, 44}) both("a bit of a partial sum or rest", x, flip(140, L.sums_pos + i, false), &control, "the cap's lane rows");
  }

  puts("the statement");
  std::vector<u8> keys = honest.keys;
  std::swap_ranges(keys.begin(), keys.begin() + keys.size() / 2, keys.begin() + keys.size() / 2);
  Run untied(s, file, [](Link& l) { l.tie = false; });
  both("proved for the two keys swapped", x, honest, &untied, "the constraints on t1", &keys);
  keys = honest.keys, keys[1000] ^= 4;
  both("proved for a key with one bit changed", x, honest, &untied, "the constraints on t1", &keys);
  full(x, honest);
  Digest item = x.item(s);
  line("verified against that key", verify(full.link, (u8*)item.data(), keys.data(), full.proof.data()).empty(), false);
  item[0] ^= 1, line("verified against another item", verify(full.link, (u8*)item.data(), honest.keys.data(), full.proof.data()).empty(), false), item[0] ^= 1;
  int flips = 0, passed = 0;
  std::vector<u8> record((u8*)item.data(), (u8*)item.data() + 32);
  record.insert(record.end(), honest.keys.begin(), honest.keys.end()), record.insert(record.end(), full.proof.begin(), full.proof.end());
  for (size_t i = 0; i < record.size(); i += 37, flips++) record[i] ^= 1 << i % 8, passed += checker.accepts(record.data(), record.size()), record[i] ^= 1 << i % 8;
  printf("  one bit flipped in every 37th byte of the record: %d of %d accepted\n", passed, flips), wrong += passed;

  puts("loading");
  line("the file", load(file).empty(), true);
  line("the file without the circuit's rows", load(hollow).empty(), true);
  no_hash(x, honest);
  line("   a proof under it, verified under the true digest", verify(full.link, (u8*)item.data(), honest.keys.data(), no_hash.proof.data()).empty(), false);
  std::string why = load(file, 5);
  line("quotients of 5 bits", why.empty(), false, why);
  File f = file;
  f.section[8] = 0, why = load(f, 10), line("quotients of 10 bits", why.empty(), false, why);
  f = file, f.section[8] = 0, why = load(f, 9), line("   control: (N1)-(N3) on quotients of 9 bits", why[0] != 'N', true);
  f = file, f.section[3] = 1754, why = load(f), line("psi of another order", why.empty(), false, why);
  f = file, f.section.back() = lane::Q, why = load(f), line("an entry of the matrix out of range", why.empty(), false, why);
  size_t tag = 14 + file.section[6] + 2 * L.spec.w_t.size();  // of the first weight of h
  f = file, f.section[tag] = HASHED, why = load(f), line("the first weight of h without its tag", why.empty(), false, why);
  f = file, f.section[tag + 2] = 5, why = load(f), line("a weight with an unknown tag", why.empty(), false, why);
  line("x has order 2^128 - 1 (N3)", lane::Lane::check_order().empty(), true);
  printf("%d unexpected\n", wrong);
  return wrong != 0;
}
