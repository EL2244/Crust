// pay CIRCUITS FILES PAYMENTS FIRST COUNT OUT
// Proves payments FIRST .. FIRST + COUNT - 1 as a wallet does: history proof, table and proof of V, table and proof of S.
// CIRCUITS holds V.wit, V.vars and S.wit, FILES the parts of the circuit file, and PAYMENTS the witnesses that the ledger's
// program "payments" writes. OUT gets one record for each payment: item V, item S, proof V, proof S.
// With CARELESS set, the provers run on false witnesses too and nothing is checked, for tests of the verifiers.
// With TABLES=DIR in the environment, the filled tables are appended to DIR/V.tab and DIR/S.tab.
// The masks derive from a fixed seed and the payment's number, so the records can be reproduced.
#include <chrono>
#include "../circuits/history/history.h"
#include "../circuits/witness.h"
#include "check.h"
#include "prover.h"
using namespace wallet;
using std::string;
using std::vector;

#ifndef HISTORY
#define HISTORY(f) history4096_##f
#endif
enum { ITEM = 32, VARIABLE = 6 };  // bytes of an item; words of one of the ledger's variables

static const bool careless = getenv("CARELESS");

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
struct Lane {
  wc_program* filler;
  Circuit circuit;
  Prover prover;
  Checker checker;
  vector<u64> values, table;
  vector<u8> record;
  Lane(const string& circuits, const string& files, const string& name)
      : filler(wc_load((circuits + "/" + name + ".wit").c_str())),
        circuit(Shape::parse(first_word(files + "/" + name + ".shape").c_str()), read_words((files + "/" + name + ".circ").c_str())),
        prover(circuit),
        checker((files + "/" + name + ".prog").c_str()),
        values(filler->values),
        table(filler->blocks * filler->words),
        record(circuit.format.record_bytes() + 64) {
    prover.careless = careless;
  }
  size_t bytes() const { return circuit.format.record_bytes(); }
  void fill(const vector<const u64*>& inputs) {
    const char* failed = nullptr;
    if (!wc_fill(filler, inputs.data(), values.data(), table.data(), &failed)) return;
    printf("the witness fails %s\n", failed);
    if (!careless) exit(1);
  }
  void keep_table(const string& file) const { std::ofstream(file, std::ios::binary | std::ios::app).write((const char*)table.data(), 8 * table.size()); }
  void prove(u64 payment) {
    if (prover.prove(table.data(), {1, 2, 3, 4}, {payment, filler->id, 0, 0}, record.data()) != Outcome::PROVED) puts("no proof"), exit(1);
  }
  void check() {
    if (!careless && !checker.accepts(record.data(), bytes())) puts("the proof fails its check"), exit(1);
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
  if (argc < 7) return puts("pay CIRCUITS FILES PAYMENTS FIRST COUNT OUT"), 2;
  double start = now();
  string circuits = argv[1], files = argv[2], pay = argv[3];
  size_t first = atol(argv[4]), count = atol(argv[5]);
  HISTORY(open)(words_at(files + "/tag.bin", 4, 4).data());  // the tag block ends with the chain id
  Lane V(circuits, files, "V"), S(circuits, files, "S");
  vector<u64> wanted, proof(HISTORY_PROOF), value(HISTORY(variables)());
  std::ifstream list(circuits + "/V.vars");
  for (u64 v; list >> v;) wanted.push_back(v);
  vector<u64> child(wanted.size());
  FILE* out = fopen(argv[6], "wb");
  const char* part[] = {"history proof", "its values", "table of V", "proof V", "check V", "table of S", "proof S", "check S", "all"};
  vector<double> ms[9];
  size_t reads = 0, nv = V.filler->inputs[0], ns = S.filler->inputs[0], ng = S.filler->inputs[1];
  Digest digest{};
  double ready = now() - start;
  for (size_t k = first; k < first + count; k++) {
    auto v = words_at(pay + "/v.vars", nv * k, nv), s = words_at(pay + "/s.vars", ns * k, ns), g = words_at(pay + "/s.sig", 2 * ng * k, 2 * ng);
    auto span = words_at(pay + "/reads.index", 2 * k, 2), rows = words_at(pay + "/reads.rows", HISTORY_READ * span[0], HISTORY_READ * span[1]);
    u64 statement[HISTORY_STATEMENT];
    history_statement(v.data(), statement);
    reads += span[1];
    double begin = now(), mark = begin;
    int i = 0;
    auto lap = [&] { ms[i++].push_back(now() - mark), mark = now(); };
    size_t words = HISTORY(prove)(statement, rows.data(), span[1], proof.data());
    lap();
    if (!words || (HISTORY(values)(statement, proof.data(), words, value.data()) && !careless)) return puts("no history proof"), 1;
    for (size_t j = 0; j < wanted.size(); j++) child[j] = value[wanted[j]];
    lap();
    V.fill({v.data(), child.data()}), lap();
    V.prove(k), lap();
    V.check(), lap();
    S.fill({s.data(), g.data(), g.data() + ng}), lap();
    S.prove(k), lap();
    S.check(), lap();
    ms[8].push_back(now() - begin);
    if (const char* dir = getenv("TABLES")) V.keep_table(string(dir) + "/V.tab"), S.keep_table(string(dir) + "/S.tab");
    size_t head = V.circuit.format.extra_words ? 0 : ITEM;  // for a seal, the two records follow one another whole
    for (Lane* l : {&V, &S}) fwrite(l->record.data(), 1, head, out);
    for (Lane* l : {&V, &S}) {
      fwrite(l->record.data() + head, l->bytes() - head, 1, out);
      chain(digest, 12, (const u64*)l->record.data(), l->bytes() / 8);
    }
  }
  fclose(out);
  printf("payments %zu to %zu, reads %zu, V %zu bytes, S %zu bytes, digest %016llx%016llx\n", first, first + count - 1, reads, V.bytes(),
         S.bytes(), (unsigned long long)digest[0], (unsigned long long)digest[1]);
  fprintf(stderr, "start %.0f ms; medians, ms:", ready);
  for (int i = 0; i < 9; i++) std::sort(ms[i].begin(), ms[i].end()), fprintf(stderr, " %s %.1f;", part[i], ms[i][count / 2]);
  fputs("\n", stderr);
}
