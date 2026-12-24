// emit.cpp: emit circuit shape program [expanded [advice [skip]]] : writes the verifier's program, the expanded circuit and the advice for Lean's tests.
// With - for the program, only the expanded circuit is written. skip names a check to leave out, for tests. HINTS=n in the environment fills the program up to n hints.
#include "compile.h"
using namespace wallet;

static void write_words(const char* path, const Vec<u64>& w) { std::ofstream(path, std::ios::binary).write((const char*)w.data(), 8 * w.size()); }

int main(int argc, char** argv) {
  if (argc < 4) return puts("emit circuit shape program [expanded [advice [skip]]]"), 2;
  Circuit circuit(Shape::parse(argv[2]), read_words(argv[1]));
  if (argv[3] == std::string("-") && argc > 4) return write_words(argv[4], circuit.expanded), 0;
  Trace trace;
  TermChannel channel(circuit, trace);
  if (argc > 6) channel.skip = argv[6];
  Verifier<TermChannel>(circuit, channel).run();
  Compiler compiler(trace, 5, getenv("HINTS") ? atoi(getenv("HINTS")) : 0);
  Program& p = compiler.program;
  if (p.record_bytes != circuit.format.record_bytes()) return puts("record length differs"), 1;
  p.write(argv[3]);
  if (argc > 4) write_words(argv[4], circuit.expanded);
  if (argc > 5) write_words(argv[5], compiler.advice);
  printf("record %u bytes, calls %u, hints %u, wires %zu, products %zu, multiples %zu, plain terms %zu, zero tests %zu, fixed rows %zu, maps %zu, constants %zu\n", p.record_bytes,
         p.calls, p.hints, p.wires.size(), p.products.size(), p.scaled.size(), p.plain.size(), p.zero.size(), p.fixed.size(), p.maps.size() / 128, p.constants.size());
}
