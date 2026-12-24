// usage: ledger counts | test | hiding | sizes [n] | times [n]
#include <chrono>
#include <cstdio>
#include <string>
#include "chain.h"

namespace lp { void shake128_words(const u8* in, size_t n, u64* out, size_t words) { shake128(in, n, (u8*)out, 8 * words); } }
using namespace ledger;
Shape Rules::shape(int n, bool dense) {  // from params.out
#include "shapes.inc"
  abort();
}
static Word random_word() { static u64 count = 0; count++; return H("test randomness", &count, 8); }
static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static const char* name(bool dense) { return dense ? "dense" : "structured"; }

struct Wallet {
  Device device{random_word()};
  Host host{device.view};
  vector<Note> notes;
  Request request(const Chain& chain, int n, vector<Note> in, Word payee, u64 amount, int64_t vbal, u64 cap) const {
    Request r;
    int64_t sum = -vbal - amount;
    for (auto& o : in) sum += o.v;
    while ((int)in.size() < n) { Note d; d.rcm = random_word(); in.push_back(d); }
    r.in = in; r.theta = random_word(); r.cap = cap; r.last_anchor = chain.roots.size() + 100; r.s.n = n; r.s.vbal = vbal;
    r.out = {{device.view.pk(0), random_word(), (u64)sum}, {payee, random_word(), amount}};
    while ((int)r.out.size() < n) r.out.push_back({random_word(), random_word(), 0});
    return r;
  }
};
static void credit(Wallet& w, const Chain& chain, const Request& r, const Payment& p, int j, u32 address) {
  w.notes.push_back({true, address, r.out[j].rcm, p.s.plan, r.out[j].v - (j ? 0 : p.fee), (u8)j, chain.tree.level[0].size() - p.s.n + j});
}
static Payment pay(Chain& chain, const Wallet& w, const Request& r, u64 fee) {
  Witness t;
  Payment p = w.host.version(chain, r, fee, t);
  p.signature = w.device.approve(r);
  if (!w.host.prove_with_checks(chain, p, t)) puts("  the host refuses");
  return p;
}
// A deposit has no real input, so approve() would refuse it; a throwaway wallet's device signs it with sign().
static Payment deposit(Chain& chain, Wallet& w, int n, u64 value, Word coin = random_word()) {
  Wallet once;
  Request r = w.request(chain, n, {}, w.device.view.pk(1), value / 2, -(int64_t)value, 100);
  r.s.coins = {{coin, value}};
  Witness t;
  Payment p = once.host.version(chain, r, 10, t);
  p.signature = once.device.sign(r);
  once.host.prove_with_checks(chain, p, t);
  if (!chain.mine(p)) credit(w, chain, r, p, 0, 0), credit(w, chain, r, p, 1, 1);
  return p;
}
static int failures = 0;  // results other than the expected ones; the exit status
static bool expect(bool ok) { failures += !ok; return ok; }
static const char* verdict(const char* rule, const char* expected) {
  const char* v = rule ? rule : "accepted";
  expect(!strcmp(v, expected));
  return v;
}
#include "tests.h"

int main(int argc, char** argv) {
  std::string mode = argc > 1 ? argv[1] : "";
  if (!std::set<std::string>{"counts", "test", "hiding", "sizes", "times"}.count(mode) || (argc > 2 && !std::set<int>{2, 4, 8, 16}.count(atoi(argv[2]))))
    return fputs("usage: ledger counts | test | hiding | sizes [n] | times [n]\n", stderr), 2;
  if (mode == "counts") {
    Relation relation(link::nu());
    for (int n : {2, 4, 8, 16}) {
      Statement x; x.n = n; x.nullifiers.resize(n); x.outputs.resize(n);
      Circuit c = relation.build(x, nullptr);
      for (bool dense : {true, false}) {
        Front f(c, dense);
        int factors = 0;  // of the random products' weights: w_r and one for each round over slots
        for (int l = 0; l < LAYERS; l++) factors += 1 + ceil_log(f.products(l) + 1);
        printf("n=%d %s calls=%zu words=%zu equations=%d slots=%zu entries=%d messages=%d rounds=%zu factors=%d\n", n, name(dense), c.calls.size(), c.word.size(), c.equations, c.slots.size(), f.entries, f.messages(), f.schedule.size(), factors);
      }
    }
  }
  if (mode == "test") {
    const u8 empty[8] = {0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d};
    u8 out[8];
    shake128(out, 0, out, 8);
    printf("SHAKE128 of the empty string: %s\n", expect(!memcmp(out, empty, 8)) ? "as in FIPS 202" : "wrong");
    for (bool dense : {true, false}) tests(dense);
  }
  if (mode == "hiding") hiding_tests();
  if (mode == "sizes" || mode == "times")
    for (bool dense : {true, false}) {
      Rules rules(dense);
      Chain chain(rules);
      for (int n : {2, 4, 8, 16}) {
        if (argc > 2 && n != atoi(argv[2])) continue;
        Wallet a, b;
        for (int i = 0; i < n / 2; i++) deposit(chain, a, 2, 100000);
        int runs = n == 2 ? 200 : 40;
        vector<double> prove, checked, check, check_proof, sign;
        double bytes = 0, calls = 0, least = 1e9, most = 0;
        Payment p;
        for (int i = 0; i < runs; i++) {
          Request r = a.request(chain, n, a.notes, b.device.view.pk(1), 500, 0, 100);
          Witness t;
          p = a.host.version(chain, r, 10, t);
          double t0 = now();
          p.signature = a.device.approve(r);
          double t1 = now();
          u64 before = compressions;
          p.proof = a.host.prove(chain, p, rules.relation.build(chain.statement(p), &t));
          calls += compressions - before;
          double t2 = now();
          bool ok = chain.bodies_verify(p);
          double t3 = now();
          Statement x = chain.statement(p);
          ok &= rules.of(n).verify(rules.relation.build(x, nullptr), x.bytes(), p.proof);
          double t4 = now();
          if (mode == "times") ok &= a.host.prove_with_checks(chain, p, t);
          if (!expect(ok)) puts("refused");
          sign.push_back(t1 - t0); prove.push_back(t2 - t1); check.push_back(t3 - t2); check_proof.push_back(t4 - t3); checked.push_back(now() - t4);
          bytes += p.proof.size(); least = std::min<double>(least, p.proof.size()); most = std::max<double>(most, p.proof.size());
        }
        auto mean = [](vector<double>& v) { double s = 0; for (double x : v) s += x; return s / v.size(); };
        auto median = [](vector<double>& v) { std::sort(v.begin(), v.end()); return v[v.size() / 2]; };
        if (mode == "sizes")
          printf("n=%d %s runs=%d version=%zu link=240 signature=%zu proof=%.0f (%.0f to %.0f) payment=%.0f hash_calls_to_prove=%.0f\n", n, name(dense), runs,
                 p.version_bytes(), p.signature.size(), bytes / runs, least, most, bytes / runs + p.bytes() - p.proof.size(), calls / runs);
        else
          printf("n=%d %s runs=%d ms: prove=%.1f prove_with_checks=%.1f check_payment=%.2f check_wallet_proof=%.2f sign=%.1f\n", n, name(dense), runs,
                 mean(prove), mean(checked), median(check), median(check_proof), mean(sign));
      }
      if (mode == "times") junk_times(chain);
    }
  return failures != 0;
}
