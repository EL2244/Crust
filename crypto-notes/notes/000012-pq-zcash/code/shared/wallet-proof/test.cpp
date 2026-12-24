// test.cpp: test circuit shape witnesses program [part..] : tests of soundness and hiding on the prover's own output.
// Parts: honest, retry, cheats, checks, flips, masks, chi, ranks, patched, calls, decoder, rounds. All run by default.
// With - for the program, the verifier on field elements gives the verdicts.
#include <map>
#include <random>
#include <set>
#include <utility>
#include <chrono>
#include "check8.h"
#include "compile.h"
#include "decode.h"
#include "prover.h"
using namespace wallet;

struct Bench {
  Circuit circuit;
  const Format& f;
  std::vector<u64> witnesses;
  std::optional<Checker> checker;
  std::string program_path;
  Prover prover;
  std::vector<u8> record, honest;
  std::vector<Answer> answers;
  std::mt19937_64 random{1};
  size_t size;
  int failures = 0;

  Bench(char** a) : circuit(Shape::parse(a[2]), read_words(a[1])), f(circuit.format), witnesses(read_words(a[3])), prover(circuit),
                    record(f.record_bytes() + 64), size(size_t(f.blocks) * f.words) {
    if (a[4] != std::string("-")) checker.emplace(program_path = a[4]);
  }
  const u64* witness(size_t i) const { return &witnesses[i % (witnesses.size() / size) * size]; }
  Outcome prove(const u64* w, u64 fresh = 0) { return prover.prove(w, {1, 2, 3, 4}, {fresh}, record.data()); }
  bool accepted() { return checker ? checker->accepts(record.data(), f.record_bytes()) : reference_check(circuit, record.data()).empty(); }
  void expect(bool ok) { failures += !ok; }
  void reset() {
    prover.careless = prover.skip_response = prover.seeds_fixed = false, prover.after_draws = nullptr, prover.patch = nullptr;
    prover.layers.tamper = nullptr, prover.transcript.tamper = nullptr, prover.transcript.replay = nullptr, prover.stage_done = nullptr;
  }

  void test_honest() {
    int ok = 0, same = 0, n = 8;
    for (int i = 0; i < n; i++) {
      ok += prove(witness(i), i) == Outcome::PROVED && reference_check(circuit, record.data()).empty() && (!checker || accepted());
      honest = record, prove(witness(i), i), same += honest == record;
    }
    printf("honest proofs accepted by %sthe reference: %d of %d; repeated byte for byte: %d\n", checker ? "the program and by " : "", ok, n, same), expect(ok == n && same == n);
  }

  void test_retry() {  // a fault in the first attempt
    u64 tries = 0;
    prover.transcript.tamper = [&](int round, u8* m, int) { if (tries == 1 && round == f.rounds() - 1) m[0] ^= 1; };
    Outcome o = prover.prove_checked(witness(0), {1, 2, 3, 4}, [&] { return Digest{++tries}; }, [&](const u8*) { return accepted(); }, record.data());
    printf("a fault in the first attempt: %s after %d attempts\n", o == Outcome::PROVED && accepted() ? "proved" : "not proved", int(tries)), expect(o == Outcome::PROVED && tries == 2);
    std::vector<u64> w(witness(0), witness(0) + size);
    break_glue(w);
    printf("an invalid witness: %s\n", prove(w.data()) == Outcome::INVALID_WITNESS ? "refused" : "not refused"), expect(prove(w.data()) == Outcome::INVALID_WITNESS);
  }

  // A careless prover goes on with a false table or a changed message. The table lists the checks that refuse its records.
  void cheat(const char* name, int runs, const std::function<void(std::vector<u64>&, int)>& set) {
    std::map<std::string, int> by;
    int passed = 0;
    for (int i = 0; i < runs; i++) {
      std::vector<u64> w(witness(i), witness(i) + size);
      prover.careless = true;
      set(w, i);
      if (prove(w.data(), i) != Outcome::PROVED) abort();
      auto failed = reference_check(circuit, record.data());
      passed += failed.empty() || (checker && accepted());
      std::set<std::string> names;
      for (auto& s : failed) names.insert(s.substr(0, s.find(" (")));
      for (auto& s : names) by[s]++;
      reset();
    }
    printf("%-62s accepted %d of %d; refused at", name, passed, runs), expect(!passed);
    for (auto& [s, n] : by) printf(" %s (%d)", s.c_str(), n);
    puts("");
  }
  void test_cheats() {
    static int bit, lane;
    auto word = [&](std::vector<u64>& w, int first, int count) -> u64& { return w[size_t(1 + random() % (f.blocks - 1)) * f.words + first - WIRES + random() % count]; };
    auto false_bit = [&](std::vector<u64>& w) { word(w, OUT, 4) ^= 1ull << random() % 64; };
    cheat("a committed wire flipped", 12, [&](auto&, int) {
      bit = wire_place(random() % 56, random() % 7, 1 + random() % 7), lane = random() % 256;
      prover.layers.tamper = [](Simd* bits, int octet) { if (!octet) words(bits + bit)[lane / 64] ^= 1ull << lane % 64; };
    });
    cheat("an output bit flipped", 8, [&](auto& w, int) { false_bit(w); });
    cheat("a bit of the adder or the AND flipped", 8, [&](auto& w, int) { word(w, CARRY, 3) ^= 1ull << random() % 64; });
    cheat("a word that the glue reads changed, with its call redone", 8, [&](auto& w, int) { break_glue(w); });
    cheat("a fixed public word changed", 4, [&](auto& w, int i) { w[MESSAGE - WIRES + (i ? 4 + i : 0)] ^= 2, redo(w, 0); });
    cheat("another statement", 4, [&](auto&, int i) { change_statement(1ull << 7 * i); });
    cheat("one message changed, in each round", f.rounds(), [&](auto&, int i) {
      prover.transcript.tamper = [&, i](int round, u8* m, int bytes) { if (round == i && bytes) m[random() % bytes] ^= 1 << random() % 8; };
      if (i >= 1 && i <= f.first_steps()) change_statement(1);  // these rounds have no message
    });
    static F guess;
    cheat("false table, cross term patched for a guessed challenge", 4, [&](auto& w, int) { false_bit(w), guess = F(random(), random()), prover.patch = &guess; });
    cheat("false table, h changed to meet the claim", 4, [&](auto& w, int) { false_bit(w), force(false); });
    cheat("the same, and g2 changed to meet h", 4, [&](auto& w, int) { false_bit(w), force(true); });
    cheat("a row of too high a degree", 4, [&](auto&, int) {
      prover.after_draws = [&](Prover& p) { p.commitment.extra = 8, p.commitment.row(random() % (2 * f.data_cells()))[f.dimension() + random() % 8] = random(); };
    });
    for (int w = 0; w < prover.commitment.width; w++) std::fill_n(prover.commitment.row(w) + f.dimension(), 8, 0);
    prover.commitment.extra = 0;
  }
  void change_statement(u64 by) {
    prover.stage_done = [=, this](const char* stage) { if (stage == std::string("load")) prover.block[(MESSAGE + 1) * prover.stride] ^= by; };
  }
  void force(bool also_g2) {  // moves the error of the claim into the first h_j past the masks, and then into eight symbols of g2
    static F error;
    int j = f.mask_places() / 16;
    prover.stage_done = [&](const char* stage) { if (stage == std::string("ring switch")) error = prover.claim_error(); };
    prover.transcript.tamper = [=, this](int round, u8* m, int) {
      auto& log = prover.transcript.log;
      if (round == f.rounds() - 7) {
        error *= log[round - 3].challenge(0) * inv(prover.folded_weights()[j]);
        for (int i = 0; i < 16; i++) m[16 * j + i] ^= ((u8*)&error)[i];
      }
      if (round != f.rounds() - 6 || !also_g2) return;
      F zeta = log.back().challenge(0), factor[3] = {zeta, subspace(1, zeta), subspace(2, zeta)}, basis[8];
      tensor_table(basis, F(1), nullptr, factor, 3);
      LinearMap solve;
      LinearMap::of([&](int i) { return CANTOR[i % 16] * basis[i / 16]; }).invert(solve);
      F c = solve(error * basis[j]);
      for (int i = 0; i < 16; i++) m[2 * (16 * (i / 2) + 15) + i % 2] ^= ((u8*)&c)[i];
    };
  }
  void redo(std::vector<u64>& w, size_t b) {  // puts the true output of block b's call in place
    u32 m[16], v[16];
    u64* x = &w[b * f.words] - WIRES;
    memcpy(m, x + MESSAGE, 64), memcpy(v, x + KEY, 32), memcpy(v + 12, x + COUNTER, 16);
    for (int i = 0; i < 4; i++) v[8 + i] = x[FLAGS] >> 56 & 1 ? BLAKE3_IV[i] : 0;
    v[14] &= 255, v[15] &= 255;
    for (int g = 0; g < 56; g++) {
      u32 &a = v[state_index(g, 0)], &bb = v[state_index(g, 1)], &c = v[state_index(g, 2)], &d = v[state_index(g, 3)], t[16];
      for (int h = 0; h < 2; h++) a += bb + m[2 * (g % 8) + h], d = std::rotr(d ^ a, h ? 8 : 16), c += d, bb = std::rotr(bb ^ c, h ? 7 : 12);
      if (g % 8 < 7) continue;
      for (int i = 0; i < 16; i++) t[i] = m[BLAKE3_PERMUTATION[i]];
      memcpy(m, t, 64);
    }
    for (int i = 0; i < 8; i++) v[i] ^= v[8 + i];
    memcpy(x + OUT, v, 32);
  }
  void break_glue(std::vector<u64>& w) {  // every call stays true, and only the glue fails
    for (;;) {
      auto& row = circuit.rows[random() % circuit.rows.size()];
      auto& e = row.entries[random() % row.entries.size()];
      u64 flags = w[size_t(e.block) * f.words + FLAGS - WIRES];
      if (row.slot < PRODUCT_SLOTS || e.block == 0 || e.word < MESSAGE || e.word >= KEY || flags >> 57) continue;
      w[size_t(e.block) * f.words + e.word - WIRES] ^= 1ull << random() % 64;
      return redo(w, e.block);
    }
  }

  // The verifier's run on the present record, with the lengths of its messages and the places of its points.
  struct LoggedRun : ValueChannel {
    Vec<std::pair<int, int>> messages;
    Vec<std::pair<F, int>> points;
    Vec<int> ground;
    LoggedRun(const Circuit& c, const u8* record) : ValueChannel(c, record) {
      Verifier<LoggedRun> verifier(c, *this);
      verifier.run(), ground = verifier.ground;
    }
    Step<F> step(int bytes, int lag) { return messages.push_back({bytes, lag}), ValueChannel::step(bytes, lag); }
    Vec<F> column(int stratum, const F& lane, int shift) { return points.push_back({lane, shift}), ValueChannel::column(stratum, lane, shift); }
  };
  // Byte p has changed since that run. True if a check on hash values alone fails, which only the calls that read the byte can show.
  bool hashes_fail(const LoggedRun& run, long p) {
    ValueChannel c = run;
    long openings = f.record_bytes() - long(f.queries) * f.query_bytes(), q = (p - openings) / f.query_bytes();
    if (p >= openings) c.at_byte = openings + q * f.query_bytes(), c.column(q, run.points[q].first, run.points[q].second);
    else c.at_byte = 0, c.steps = Format::calls_for(f.cap_words()), c.head();
    if (p >= openings || p < 8 * f.head_words()) return c.finish(), !c.failed.empty();
    for (size_t i = 0; i < run.messages.size(); i++)
      if (c.step(run.messages[i].first, run.messages[i].second).answer[TAG_LANE].lo & ((1ull << run.ground[i]) - 1)) return true;
    return false;
  }
  void test_rounds() {
    prove(witness(0));
    printf("ground bits in order:");
    for (int g : LoggedRun(circuit, record.data()).ground) printf(" %d", g);
    puts("");
  }

  void test_flips() {
    prove(witness(0));
    LoggedRun run(circuit, record.data());
    long passed = 0, nonces = 0, last = f.record_bytes() - long(f.queries) * f.query_bytes() - Format::NONCE_BYTES;
    for (long p = 0; p < f.record_bytes(); p++) {
      u8 bit = 1 << random() % 8;
      record[p] ^= bit, (p >= last && p < last + Format::NONCE_BYTES ? nonces : passed) += (checker || !hashes_fail(run, p)) && accepted(), record[p] ^= bit;
    }
    printf("records with one bit flipped, once in each byte: accepted %ld of %ld\n", passed + nonces, f.record_bytes()), expect(!passed && accepted());
    if (nonces) printf("  these are in the last nonce, where any value with its ground bits zero serves\n");
  }

#include "test_hiding.h"
#include "test_checks.h"

  // The extractor holds n1 columns that fit g, some of them wrong, among columns that do not fit; all others are erased.
  void test_decoder() {
    Decoder decoder(f);
    prove(witness(0));
    const u64* g = (const u64*)&record[8 * f.head_words() + 32];
    int r = f.seeds - 1, junk = 100, ring = f.data_cells();
    LinearMap offset = LinearMap::of([](int i) { return (i < 64 ? constants().theta[i / 16] : F::bit(1) * constants().theta[i / 16 - 4]) * CANTOR[i % 16]; }), solve;
    offset.invert(solve);
    for (int wrong : {0, r, r + 1, -1}) {
      std::vector<u32> points(f.points());
      for (int i = 0; i < f.points(); i++) points[i] = i;
      std::shuffle(points.begin(), points.end(), random);
      points.resize(f.agreement + junk - (wrong < 0));
      std::vector<u64> cells(points.size() * decoder.width);
      prover.commitment.columns(cells.data(), points.data(), points.size());
      std::vector<Decoder::Column> found;
      for (int j = 0; j < int(points.size()); j++) {
        found.push_back({points[j], {&cells[size_t(j) * decoder.width], &cells[size_t(j + 1) * decoder.width]}});
        if (j < junk + wrong) found[j].cells[random() % (2 * ring)] ^= random() | 1;
        if (j < junk || j >= junk + wrong) continue;
        u64 fix = solve(decoder.misfit(found[j], g, prover.multipliers)).lo;  // the offset is changed so that the column fits g again
        for (int q = 0; q < 8; q++) found[j].cells[2 * ring + q % 2] ^= (fix >> 8 * q & 255) << 8 * (4 + q / 2);
      }
      if (wrong < 0) found[junk - 1].cells[0] ^= 1;
      std::shuffle(found.begin(), found.end(), random);
      auto start = std::chrono::steady_clock::now();
      auto w = decoder.witness(found, g, prover.multipliers, random);
      fprintf(stderr, "decoder: %.0f ms\n", std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
      bool same = w && std::equal(w->begin(), w->end(), witness(0));
      printf("%d columns fit g, %d of them wrong, and %d do not fit: %s\n", f.agreement - (wrong < 0), std::max(wrong, 0), junk, same ? "witness recovered" : w ? "wrong table" : "refused");
      expect(wrong >= 0 && wrong <= r ? same : !w);
    }
  }

  void test_calls() {
    u64 total = 0, most = 0;
    int n = 16;
    for (int i = 0; i < n; i++) hash_calls = 0, prove(witness(i), i), total += hash_calls, most = std::max(most, hash_calls);
    long digest = 8 * ((size + 127) / 128) + 3, masks = 0, zn = f.mask_places();
    auto calls = [](long words) { return (words + 127) / 128 * 8; };
    masks = calls(2 * f.data_cells() * zn) + calls(f.key_words()) + 2 * calls(prover.commitment.length(f.data_cells())) + 4 * calls(f.dimension());
    printf("hash calls an attempt: mean %llu, most %llu of %d; for the digest of the input %ld, for masks %ld, for salts %d\n", (unsigned long long)(total / n),
           (unsigned long long)most, n, digest, masks, (f.points() + 4095) / 4096 * 2560 + 8 * f.queries);
    bool data_only = true;
    for (auto& L : circuit.layers) {
      for (auto& n : L.nodes)
        for (int v : n) data_only &= v < POSITIONS + 128 * f.block_cells() || v >= FIRST_NODE;
      for (auto& g : L.gate)
        for (int p = 0; p < POSITIONS; p++) data_only &= (g[p] < POSITIONS + 128 * f.block_cells() || g[p] >= FIRST_NODE) && g[p] != IDLE && (p != IDLE || g[p] < 0);
    }
    for (auto& r : circuit.rows)
      for (auto& e : r.entries) data_only &= int(e.word) < 2 * f.block_cells() && int(e.block) < f.blocks;
    printf("the forms read only data rows, and none uses the idle position: %s\n", data_only ? "yes" : "no"), expect(data_only);
  }
};

int main(int argc, char** argv) {
  if (argc < 5) return fprintf(stderr, "usage: test circuit shape witnesses program [part..]\n"), 2;
  Bench b(argv);
  std::pair<const char*, void (Bench::*)()> parts[] = {{"honest", &Bench::test_honest}, {"retry", &Bench::test_retry}, {"cheats", &Bench::test_cheats}, {"checks", &Bench::test_checks}, {"flips", &Bench::test_flips}, {"masks", &Bench::test_masks},
                                                       {"chi", &Bench::test_same_chi}, {"ranks", &Bench::test_ranks},   {"patched", &Bench::test_patched}, {"calls", &Bench::test_calls}, {"decoder", &Bench::test_decoder}, {"rounds", &Bench::test_rounds}};
  for (int i = 5; i < argc; i++)
    if (std::none_of(parts, std::end(parts), [&](auto& p) { return p.first == std::string(argv[i]); })) return fprintf(stderr, "no part %s\n", argv[i]), 2;
  for (auto [name, run] : parts)
    if (argc == 5 || std::count(argv + 5, argv + argc, std::string(name))) (b.*run)(), b.reset();
  printf("%s\n", b.failures ? "FAILED" : "passed");
  return b.failures != 0;
}
