// pack one|many STEM SHAPE [hollow] : joins STEM.circ with the lane section into STEM.link, and writes STEM.sec and STEM.exp for the Lean test.
// The blocks that hold the planes of h are read from the compiler's advice STEM.adv. "hollow" writes STEM-hollow.link, with no rows in the circuit.
#include <map>
#include "../link_file.h"
#include "../schemes.h"
using namespace link_proof;

static void write(const std::string& path, const std::vector<u64>& w) { std::ofstream(path, std::ios::binary).write((const char*)w.data(), 8 * w.size()); }

int main(int argc, char** argv) {
  if (argc < 4) return fprintf(stderr, "pack one|many STEM SHAPE [hollow]\n"), 2;
  bool many = !strcmp(argv[1], "many");
  std::string stem = argv[2];
  Scheme scheme(many);
  lane::Spec spec = scheme.spec();
  std::vector<u64> a = wallet::read_words(stem + ".adv");
  size_t at = 0;
  for (int part = 0; part < 3; part++) {
    at += 1 + a.at(at);
    std::map<u64, u64> column;
    for (u64 n = a.at(at++); n--;) { column[a.at(at)] = a.at(at + 2); at += 2 + 2 * a.at(at + 1); }
    for (u64 n = a.at(at++); n--;) { u64 forms = a.at(at + 2); at += 3; while (forms--) at += 1 + 2 * a.at(at); }
    for (int i = 0; part && i < (many ? 52 : 48); i++) spec.hash_blocks[part - 1].push_back(column.at(16 + 8 * i) >> 8);
  }
  File f{wallet::Shape::parse(argv[3]), wallet::read_words(stem + ".circ"), write_section(spec, scheme.pid)};
  if (argc > 4) f.circuit_words.resize(8), f.circuit_words.resize(8 + 128), stem += "-hollow";
  Link l(f);
  write(stem + ".link", f.words()), write(stem + ".circ", f.circuit_words), write(stem + ".sec", f.section), write(stem + ".exp", l.circuit.expanded);
  printf("%s: file %zu bytes, digest %016lx.., %d hash blocks, %d nodes, %zu lane rows, %d bits a lane block, quotients of %d %d %d %d %d bits, k %d, proof %ld bytes\n",
         argv[1], 8 * f.words().size(), l.circuit.digest[0], l.hash_blocks, l.lane.nodes, l.lane.rows.size(), l.lane.bits, l.lane.quotient_bits[0],
         l.lane.quotient_bits[1], l.lane.quotient_bits[2], l.lane.quotient_bits[3], l.lane.quotient_bits[4], l.table.dimension(), l.proof_bytes());
}
