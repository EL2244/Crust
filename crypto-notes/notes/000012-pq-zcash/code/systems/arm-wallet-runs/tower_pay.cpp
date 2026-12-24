// tower_pay FILES PAYMENTS NUMBER [RUNS] : proves one payment as systems/tower-specification/proofs/pay.cpp does, and prints the
// best time of each phase and a digest of the proofs. Each prover is set up just before its proof and freed after it.
// With HISTORY_ONLY set, it stops after the history proof.
#include <malloc.h>
#include <chrono>
#include "history/history.h"
#include "witness.h"
#include "check.h"
#include "prover.h"
using namespace wallet;
using std::string;
using std::vector;

#ifndef HISTORY
#define HISTORY(f) history4096_##f
#endif
enum { ITEM = 32, VARIABLE = 6 };  // bytes of an item; words of one of the ledger's variables


static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

static vector<u64> words_at(const string& file, size_t first, size_t count) {
  vector<u64> v(count);
  FILE* f = fopen(file.c_str(), "rb");
  if (!f || fseek(f, 8 * first, SEEK_SET) || fread(v.data(), 8, count, f) != count) perror(file.c_str()), exit(2);
  fclose(f);
  return v;
}

static string first_word(const string& file) {
  string s;
  std::ifstream(file) >> s;
  return s;
}

// One wallet circuit: its witness program, prover and check
struct Wallet {
  wc_program* filler;
  Circuit circuit;
  Prover prover;
  Checker checker;
  vector<u64> values, table;
  vector<u8> record;
  Wallet(const string& circuits, const string& files, const string& name)
      : filler(wc_load((circuits + "/" + name + ".wit").c_str())),
        circuit(Shape::parse(first_word(files + "/" + name + ".shape").c_str()), read_words((files + "/" + name + ".circ").c_str())),
        prover(circuit),
        checker((files + "/" + name + ".prog").c_str()),
        values(filler->values),
        table(filler->blocks * filler->words),
        record(circuit.format.record_bytes() + 64) {
  }
  ~Wallet() { wc_free(filler); }
  size_t bytes() const { return circuit.format.record_bytes(); }
  void fill(const vector<const u64*>& inputs) {
    const char* failed = nullptr;
    if (!wc_fill(filler, inputs.data(), values.data(), table.data(), &failed)) return;
    printf("the witness fails %s\n", failed);
    exit(1);
  }
  void prove(u64 payment) {
    if (prover.prove(table.data(), {1, 2, 3, 4}, {payment, filler->id, 0, 0}, record.data()) != Outcome::PROVED) puts("no proof"), exit(1);
  }
  void check() {
    if (!checker.accepts(record.data(), bytes())) puts("the proof fails its check"), exit(1);
  }
};

// The history proof's statement inside V's variables: hist is word 14, and port j is word 272 + j, number 13 + j and bit 250 + j.
static void history_statement(const u64* v, u64* statement) {
  memset(statement, 0, 8 * HISTORY_STATEMENT);
  memcpy(statement, v + VARIABLE * 14, 32);
  for (int j = 0; j < 8; j++) {
    memcpy(statement + 6 + 6 * j, v + VARIABLE * (272 + j), 32);
    statement[10 + 6 * j] = v[VARIABLE * (13 + j) + 4];
    statement[11 + 6 * j] = v[VARIABLE * (250 + j) + 5];
  }
}

int main(int argc, char** argv) {
  if (argc < 4) return puts("tower_pay FILES PAYMENTS NUMBER [RUNS]"), 2;
  string files = argv[1], pay = argv[2];
  size_t k = atol(argv[3]);
  mallopt(M_MMAP_THRESHOLD, 1 << 17);
  const char* name[] = {"start", "history proof", "before approval", "after approval"};
  double best[4] = {1e9, 1e9, 1e9, 1e9}, spent[4], mark = now();
  int current = 0;
  auto enter = [&](int next) { spent[current] += now() - mark, current = next, mark = now(); };
  u64 tries[2][2] = {};
  Digest digest;
  size_t reads = 0;
  for (int run = argc > 4 ? atoi(argv[4]) : 1; run--;) {
    std::fill(spent, spent + 4, 0), digest = {}, mark = now(), enter(0);
    static bool opened;
    if (!opened) HISTORY(open)(words_at(files + "/tag.bin", 4, 4).data()), opened = true;  // the tag block ends with the chain id
    vector<u64> proof(HISTORY_PROOF), value(HISTORY(variables)()), child;
    size_t nv = words_at(files + "/V.wit", 9, 1)[0], ns = words_at(files + "/S.wit", 9, 1)[0], ng = words_at(files + "/S.wit", 10, 1)[0];
    auto v = words_at(pay + "/v.vars", nv * k, nv), s = words_at(pay + "/s.vars", ns * k, ns), g = words_at(pay + "/s.sig", 2 * ng * k, 2 * ng);
    {
      auto span = words_at(pay + "/reads.index", 2 * k, 2), rows = words_at(pay + "/reads.rows", HISTORY_READ * span[0], HISTORY_READ * span[1]);
      u64 statement[HISTORY_STATEMENT];
      history_statement(v.data(), statement);
      enter(1);
      size_t words = HISTORY(prove)(statement, rows.data(), reads = span[1], proof.data());
      if (!words || HISTORY(values)(statement, proof.data(), words, value.data())) return puts("no history proof"), 1;
      enter(0), chain(digest, 11, proof.data(), words);
    }
    for (int lane = 0; lane < 2 && !getenv("HISTORY_ONLY"); lane++) {
      enter(0);
      std::ifstream list(files + "/V.vars");
      for (u64 x; !lane && list >> x;) child.push_back(value[x]);
      Wallet l(files, files, lane ? "S" : "V");
      enter(2 + lane);
      if (lane) l.fill({s.data(), g.data(), g.data() + ng});
      else l.fill({v.data(), child.data()});
#ifdef WALLET_TRIES
      search_done = search_mean = 0;
#endif
      l.prove(k);
      l.check();
#ifdef WALLET_TRIES
      tries[lane][0] = search_done, tries[lane][1] = search_mean;
#endif
      enter(0);
      chain(digest, 12, (const u64*)l.record.data(), l.bytes() / 8);
    }
    enter(0);
    for (int i = 0; i < 4; i++) best[i] = std::min(best[i], spent[i]);
  }
  printf("lookups %zu, digest %016llx%016llx\n", reads, (unsigned long long)digest[0], (unsigned long long)digest[1]);
  printf("tries\t%lu %lu %lu %lu\n", tries[0][0], tries[0][1], tries[1][0], tries[1][1]);  // made and mean, before and after approval
  for (int i = 0; i < 4; i++) printf("%s\t%.4f\n", name[i], best[i] / 1e3);
}
