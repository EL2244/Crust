// emit LINK PROGRAM [skip] : writes the link's verifier as the program that a batch slot runs. Its record is the item, the planes of the two keys and the proof.
// Its first calls are the chains that give the digests of the keys. skip names a check to leave out, for tests.
#include "../../../shared/wallet-proof/compile.h"
#include "verifier.h"
using namespace link_proof;

int main(int argc, char** argv) {
  if (argc < 3) return puts("emit LINK PROGRAM [skip]"), 2;
  Link link(File::parse(read_words(argv[1])));
  Trace trace;
  TermChannel channel(link.circuit, trace);
  if (argc > 3) channel.skip = argv[3];
  Vec<Term> keys;
  for (int n = 0; n < lane::KEYS; n++) {
    Vec<Term> lanes = channel.chain(link.pid, link.chain_calls(), 16 | n << 8);
    for (size_t i = 0; i < lanes.size() / 2; i++) keys.push_back(pack(lanes, i));
  }
  link_proof::Verifier<TermChannel>(link, channel).run(keys);
  Compiler compiler(trace, 5);
  Program& p = compiler.program;
  if (p.record_bytes != 32 + lane::KEYS * link.key_bytes() + link.proof_bytes()) return puts("record length differs"), 1;
  p.write(argv[2]);
  printf("record %u bytes, calls %u, hints %u, wires %zu, products %zu, multiples %zu, zero tests %zu, fixed rows %zu\n", p.record_bytes, p.calls, p.hints,
         p.wires.size(), p.products.size(), p.scaled.size(), p.zero.size(), p.fixed.size());
}
