// wallet.cpp: wallet proofs of cells, with the prover of shared/wallet-proof. DIR holds circuit, shape ("part shape") and prog.
//   wallet fd DIR                      the format's digest
//   wallet make DIR TOTAL FIRST N OUT  OUT.rec, OUT.txs and OUT.items for payments FIRST.. of TOTAL
//   wallet time DIR N                  the wallet's steps, in milliseconds
//   wallet test DIR                    altered proofs and false witnesses
//   wallet words DIR                   the words of one witness that can change alone
#include <sys/random.h>
#include <chrono>
#include "cell.h"
#include "check.h"
#include "prover.h"
using namespace wallet;
static double now() { return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

int main(int argc, char** argv) {
  if (argc < 3) return 2;
  std::string mode = argv[1], dir = argv[2], part, shape;
  std::ifstream(dir + "/shape") >> part >> shape;
  double start = now();
  Circuit circuit(Shape::parse(shape), read_words(dir + "/circuit"));
  if (mode == "fd") {
    for (int i = 0; i < 32; i++) printf("%02x", ((u8*)circuit.digest.data())[i]);
    return puts(""), 0;
  }
  const Format& f = circuit.format;
  Prover prover(circuit);
  Checker checker(dir + "/prog");
  double loaded = now() - start;
  bool make = mode == "make";
  size_t total = mode == "test" ? 8 : mode == "words" ? 1 : atol(argv[3]), first = make ? atol(argv[4]) : 0, count = make ? atol(argv[5]) : total, size = f.record_bytes();
  void* world = cell_world(part.c_str(), f.blocks, 1, total, (const uint64_t*)circuit.digest.data(), make ? (dir + "/mints." + argv[3]).c_str() : nullptr);
  std::vector<u64> witness(size_t(f.blocks) * f.words);
  std::vector<u8> record(size + 64), tx(4096);
  Digest seed, fresh, item, expected;
  if (getrandom(seed.data(), 32, 0) != 32) return 1;
  std::vector<double> t[6];
  std::ofstream out[3];
  for (int i = 0; i < 3 && make; i++) out[i].open(std::string(argv[6]) + (const char*[]){".rec", ".txs", ".items"}[i], std::ios::binary);
  long flips = 0, passed = 0, faults = 0, proved = 0, noticed = 0;
  for (size_t i = first; i < first + count; i++) {
    double m[6];
    m[0] = now();
    void* draft = cell_draft(world, i);
    m[1] = now();
    if (part != "value") cell_approve(world, i, draft);
    m[2] = now();
    if (!cell_witness(world, draft, (uint64_t*)witness.data(), (uint64_t*)item.data())) return puts("invalid witness"), 1;
    m[3] = now();
    do
      if (getrandom(fresh.data(), 32, 0) != 32) return 1;
    while (prover.prove(witness.data(), seed, fresh, record.data()) == Outcome::NO_NONCE);
    m[4] = now();
    cell_item(world, draft, (uint64_t*)expected.data());
    if (item != expected || memcmp(record.data(), item.data(), 32) || !checker.accepts(record.data(), size)) return puts("own proof refused"), 1;
    m[5] = now();
    for (int k = 0; k < 5; k++) t[k].push_back(m[k + 1] - m[k]);
    t[5].push_back(m[5] - m[2]);
    if (make) out[0].write((char*)record.data(), size), out[1].write((char*)tx.data(), cell_bytes(draft, tx.data(), tx.size())), out[2].write((char*)item.data(), 32);
    cell_free(draft);
    if (mode == "words") {
      for (size_t k = 0; k < witness.size(); k++) {
        witness[k] ^= 1ull << 7 * k % 64;
        passed += prover.prove(witness.data(), seed, fresh, record.data()) != Outcome::INVALID_WITNESS;
        witness[k] ^= 1ull << 7 * k % 64;
      }
      printf("words that can change alone: %ld of %zu\n", passed, witness.size());
    }
    if (mode != "test") continue;
    for (size_t b = i; b < size; b += b < 32 ? 8 : 61) {  // one bit in every byte of the item and in an eighth of the others, over the eight proofs
      record[b] ^= 1 << b % 7, flips++, passed += checker.accepts(record.data(), size), record[b] ^= 1 << b % 7;
    }
    for (int w = 0; w < f.words; w++) {  // one bit of word w in a block that holds a call of a signature check, or of the notes
      u64& x = witness[(i % 2 ? f.blocks / 2 + i : 8 + i) * f.words + w];
      x ^= 1ull << (7 * w + i) % 8, faults++;
      bool refused = prover.prove(witness.data(), seed, fresh, record.data()) == Outcome::INVALID_WITNESS;
      noticed += refused, prover.careless = true;
      if (refused) proved += prover.prove(witness.data(), seed, fresh, record.data()) == Outcome::PROVED && checker.accepts(record.data(), size);
      prover.careless = false, x ^= 1ull << (7 * w + i) % 8;
    }
  }
  if (mode == "test") printf("honest proofs accepted: %zu of %zu\nflipped bits accepted: %ld of %ld\nchanged words: %ld, of which false: %ld; proofs of false witnesses accepted: %ld\n", count, count, passed, flips, faults, noticed, proved);
  if (mode != "time") return 0;
  printf("proof %zu bytes and the item; loading %.1f; first proof %.1f\n", size - 32, loaded, t[5][0]);
  const char* name[6] = {"build", "approve and sign", "witness", "prover", "own check", "witness, prover and check"};
  for (int k = 0; k < 6; k++) std::sort(t[k].begin(), t[k].end()), printf("%s: least %.2f, median %.2f\n", name[k], t[k][0], t[k][count / 2]);
}
