// row_program TERMS PROGRAM ADVICE [SKIP] : compiles the key proof's verifier, from the terms that Lean's reference gives, to a program for the batch.
// SKIP is the number of a check to leave out, for tests.
#include "compile.h"
using namespace wallet;

int main(int argc, char** argv) {
  if (argc < 4) return puts("row_program terms program advice"), 2;
  Vec<u64> w = read_words(argv[1]);
  size_t at = 0;
  auto next = [&] { return w.at(at++); };
  auto element = [&] { u64 lo = next(); return F(lo, next()); };
  Trace trace;
  Terms::current() = &trace.terms;
  for (u64& x : trace.start) x = next();
  trace.public_words = trace.head_words = 16, trace.column_key = 4;
  int steps = 0, seeds = 0;
  for (u64 n = next(); n--;) {
    Event e{Event::Kind(next())};
    e.lanes = next(), e.bytes = 8 * e.lanes, e.nonce = next(), e.number = next(), e.shift = next(), e.bits = next(), e.position = next();
    if (e.kind == Event::CAP || e.kind == Event::STEP) e.number = steps++;
    if (e.kind == Event::SEED) e.number = seeds++;
    trace.events.push_back(e);
  }
  Vec<Term> node(next());
  std::map<u64, Map> maps;
  for (u64 i = 0; i < node.size(); i++) {
    u64 kind = next();
    if (kind == 1) node[i] = Term(element());
    else if (kind == 5) {
      Vec<F> image = table(128, [&](int) { return element(); });
      maps[i] = Map([&](int j) { return image[j]; });
    } else {
      u64 a = next();
      if (kind == 0) node[i] = Term::node(trace.terms.lane(a));
      if (kind == 2) node[i] = node[a] + node[next()];
      if (kind == 3) node[i] = scale(element(), node[a]);
      if (kind == 4) node[i] = frob(node[a], next());
      if (kind == 6) node[i] = view(maps.at(next()), node[a]);
      if (kind == 7) node[i] = node[a] * node[next()];
    }
  }
  for (u64 n = next(); n--;) trace.zero.push_back(node[next()].id);
  if (argc > 4) trace.zero.erase(trace.zero.begin() + atoi(argv[4]));
  trace.terms.symbol = Map([](int i) { return F::bit(i); });
  Compiler compiler(trace, 5);
  Program& p = compiler.program;
  p.write(argv[2]);
  std::ofstream(argv[3], std::ios::binary).write((const char*)compiler.advice.data(), 8 * compiler.advice.size());
  printf("record %u bytes, calls %u, hints %u, wires %zu, products %zu, multiples %zu, plain terms %zu, zero tests %zu, fixed rows %zu, maps %zu\n", p.record_bytes, p.calls, p.hints,
         p.wires.size(), p.products.size(), p.scaled.size(), p.plain.size(), p.zero.size(), p.fixed.size(), p.maps.size() / 128);
}
