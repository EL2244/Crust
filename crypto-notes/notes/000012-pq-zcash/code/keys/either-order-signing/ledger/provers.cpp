// provers CIRCUITS FILES LINK : the wallet's two provers, on requests from standard input. CIRCUITS holds V.wit and V.vars, FILES the parts of the circuit file.
// A request is a count of 64-bit words and the words, of which the first is its kind. The answer is a count of bytes and the bytes.
// Kind 0: V's variables and the rows of its history; gives V's record. Kind 1: the link relation; gives the link. Kind 2: the same, for a false witness.
#include "../../../systems/tower-specification/circuits/history/history.h"
#include "../link/prover.h"
#include "../link/relation.h"
using namespace link_proof;
using std::string;
using std::vector;

int main(int, char** argv) {
  string circuits = argv[1], files = argv[2], stem = argv[3], shape;
  std::ifstream(files + "/V.shape") >> shape;
  history4096_open(&read_words(files + "/tag.bin")[4]);
  Circuit value(Shape::parse(shape), read_words(files + "/V.circ"));
  wallet::Prover prove_value(value);
  Link link(File::parse(read_words(stem + ".link")));
  link_proof::Prover prove_link(link);
  wc_program *fill_value = wc_load((circuits + "/V.wit").c_str()), *fill_link = wc_load((stem + ".wit").c_str());
  vector<u64> wanted, history(HISTORY_PROOF), inside(history4096_variables()), scratch(fill_value->values), table(fill_value->blocks * fill_value->words);
  std::ifstream list(circuits + "/V.vars");
  for (u64 v; list >> v;) wanted.push_back(v);
  FILE* random = fopen("/dev/urandom", "rb");
  for (u64 n; fread(&n, 8, 1, stdin) == 1;) {
    vector<u64> q(n);
    Digest seed, fresh;
    if (fread(q.data(), 8, n, stdin) != n || !fread(&seed, 32, 1, random) || !fread(&fresh, 32, 1, random)) return 2;
    const u64* p = &q[1];
    vector<u8> out;
    if (q[0] == 0) {
      // the history proof's statement: hist is word 14, and port j is word 272 + j, number 13 + j and bit 250 + j
      u64 statement[HISTORY_STATEMENT] = {}, variables = fill_value->inputs[0];
      memcpy(statement, p + 6 * 14, 32);
      for (int j = 0; j < 8; j++) memcpy(statement + 6 + 6 * j, p + 6 * (272 + j), 32), statement[10 + 6 * j] = p[6 * (13 + j) + 4], statement[11 + 6 * j] = p[6 * (250 + j) + 5];
      vector<u64> child;
      size_t words = history4096_prove(statement, p + variables, (n - 1 - variables) / HISTORY_READ, history.data());
      bool ok = words && !history4096_values(statement, history.data(), words, inside.data());
      for (u64 v : wanted) child.push_back(inside[v]);
      const u64* in[2] = {p, child.data()};
      out.resize(value.format.record_bytes() + 64);
      ok = ok && !wc_fill(fill_value, in, scratch.data(), table.data(), nullptr) && prove_value.prove(table.data(), seed, fresh, out.data()) == Outcome::PROVED;
      out.resize(ok ? value.format.record_bytes() : 0);
    } else {
      Relation x;
      auto word = [&](Digest& w) { memcpy(w.data(), p, 32), p += 4; };
      auto numbers = [&](vector<int>& v, size_t count) { v.assign((const int*)p, (const int*)p + count), p += count / 2; };
      for (auto* w : {&x.group, &x.message, &x.previous, &x.account, &x.root, &x.view}) word(*w);
      for (auto* o : {&x.here, &x.before}) { word(o->z), word(o->rest); for (auto& b : o->blind) word(b); }
      x.index = *p++, x.lo = *p++, x.hi = *p++, x.threshold = *p++, x.first = x.index == x.lo;
      for (Row& r : x.row) {
        word(r.key_word), word(r.upgrade), word(r.salt[0]), word(r.salt[1]);
        for (auto& w : r.path) word(w);
        r.seat = *p++;
        numbers(r.ring.h, 2048), numbers(r.ring.t1, 2048), numbers(r.ring.r, 1792), numbers(r.ring.e, 2048);
      }
      Witness w = fill(link, fill_link, x);
      prove_link.careless = q[0] == 2;
      out.resize(link.proof_bytes());
      if (prove_link.prove(w.words.data(), w.bits, w.keys.data(), seed, fresh, out.data()) != Outcome::PROVED) out.clear();
    }
    n = out.size();
    fwrite(&n, 8, 1, stdout), fwrite(out.data(), 1, n, stdout), fflush(stdout);
  }
}
