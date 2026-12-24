// main.cpp: proves and verifies a list, prints the size and the times, and runs the tests.
// block ENTRY[,ENTRY..] [faults N | cheats N] -- PROGRAM RECORDS COUNT [PROGRAM RECORDS COUNT ..]. A list longer than its file of records repeats them.
// If RECORDS.in and a file "tables" lie beside RECORDS, the verifier derives the records itself, as a validator does, from statements, forms and stubs.
#include <fcntl.h>
#include <malloc.h>
#include <chrono>
#include <random>
#include "entries.h"
#include "row_entries.h"
#include "slices.h"
#include "type.h"
#include SET_DERIVE
using namespace block;
namespace block { extern std::vector<std::pair<std::string, double>> timings; extern size_t frontBytes; }
static double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static Big<u8> readFile(const std::string& path) {
  FILE* f = fopen(path.c_str(), "rb"); if (!f) return {};
  fseek(f, 0, SEEK_END); Big<u8> b(ftell(f)); rewind(f); if (fread(b.p, 1, b.n, f) != b.n) exit(2);
  fclose(f); return b;
}
/// The validator's inputs for one part of the list.
struct Source {
  Big<u8> in, tops; Big<Rec> records; size_t distinct; int K;
#ifdef SET_A
  Tops* t = nullptr;
#endif
  bool derive(std::vector<Item>& items) {
    size_t stride = in.n / distinct; std::atomic<int> bad{0};
#ifdef SET_A
    if (t) rec_tops_free(t);
    t = rec_tops(K, tops.p, tops.n / (8 * RL)); size_t z = SH;
#elif defined SET_BASE && !defined ROUTE
    size_t z = 592 + 64 * K;
#else
    size_t z = SH + 64 * K;
#endif
#if !defined SET_BASE || defined ROUTE   // here Derive leaves the type's digest to its caller; the chain has epochs of 16 blocks, lag 2 and life 4
    u32 chain[4] = {0, 16, 2, 4}; u8 ty[32]; memcpy(chain, &in[z + 18], 4); bad += rec_type(K, &in[48], chain, ty);
#endif
    parallel(items.size(), [&](size_t i) {
      const u8* p = &in[stride * (i % distinct)]; long n; memcpy(&n, p + z, 8);
#if !defined SET_BASE || defined ROUTE
      bad += memcmp(p + 176, ty, 32) != 0;
#endif
#ifdef SET_A
      bad += rec_lean(p, t, p + z + 8, n, p + z + 2056, &records[i]) != 0; items[i] = {&records[i], nullptr, t};
#else
      bad += rec_make(p, p + z + 8, n, p + z + 2056, &records[i]) != 0; items[i] = {&records[i], nullptr};
#endif
    });
    return !bad;
  }
};
#ifdef CHEATS
#include "test_cheats.h"
#endif
int main(int argc, char** argv) {
  int i = 2, faults = 0; if (strcmp(argv[i], "--")) faults = atoi(argv[i + 1]), i += 2;
  if (getenv("THREADS")) threads = atoi(getenv("THREADS"));
  mallopt(M_MMAP_THRESHOLD, 1 << 25); mallopt(M_TRIM_THRESHOLD, 1 << 30);   // a validator keeps its tables' memory from one proof to the next
  pw_init(); List list; std::vector<Big<u8>> files; std::vector<Source> sources; size_t total = 0; setbuf(stdout, 0);
  for (i++; i + 2 < argc; i += 3) {
    Type* T = new Type(argv[i]); std::string path = argv[i + 1]; files.push_back(readFile(path)); size_t n = files.back().n;
    size_t stride = (sizeof(Rec) + blen(T->G.beta) + 15) & ~size_t(15), count = atoi(argv[i + 2]); list.parts.push_back({T, {}}); total += count;
    for (size_t j = 0; j < count; j++) { u8* p = files.back().p + stride * (j % (n / stride)); list.parts.back().second.push_back({(Rec*)p, p + sizeof(Rec)}); }
    if (Big<u8> in = readFile(path + ".in"); in.n) {
      int K = 64; std::vector<int> old; for (int k = 64; k <= 1024; k *= 2) if (rec_params(k)) old.push_back(k);
      if (rec_open((path.substr(0, path.rfind('/') + 1) + "tables").c_str())) return 2;
      while (!rec_params(K) || std::count(old.begin(), old.end(), K)) K *= 2;
      sources.push_back({std::move(in), readFile(path + ".tops"), Big<Rec>(count), n / stride, K});
    }
    printf("type: %u calls, %u places, %u rows, products on %d, %d and %d bits; %zu payments, %zu distinct\n", T->calls, T->places, T->rows, T->level[3].bits, T->level[2].bits,
      T->level[1].bits, count, std::min(count, n / stride));
  }
  LevelList e; std::istringstream names(argv[1]);
  for (std::string name; std::getline(names, name, ',');) {
    if (name[0] == 'R') {   // R-places-slots or R-places-slots-seconds
      unsigned places, slots; double seconds = 0; sscanf(name.c_str(), "R-%u-%u-%lf", &places, &slots, &seconds); e.push_back(rowEntry(places, slots, seconds)->entry);
    } else {                // NAME/a takes units of 2^a slots
      size_t k = name.find('/'); e.push_back(entryNamed(name.substr(0, k)));
      if (k != name.npos) { int a = atoi(&name[k + 1]); e.back().b += e.back().a - a; e.back().a = a; }
    }
  }
  double t0 = now(); Bytes proof = prove(e, list); double t1 = now(), best = 1e9, derive = 1e9; bool ok = true; List seen = list;
  for (int j = 0; j < (getenv("REPEAT") ? atoi(getenv("REPEAT")) : 9); j++) {
    double t = now(); for (size_t k = 0; k < sources.size(); k++) ok &= sources[k].derive(seen.parts[k].second);
    double u = now(); ok &= verify(e, seen, proof.data(), proof.size()); derive = std::min(derive, u - t); best = std::min(best, now() - u);
  }
  if (getenv("PROOF")) { FILE* f = fopen(getenv("PROOF"), "wb"); fwrite(proof.data(), 1, proof.size(), f); fclose(f); }
  printf("entry %s: %zu bytes, %zu in steps 1 to 6, %s\n", argv[1], proof.size(), frontBytes, ok ? "accepted" : "REFUSED");
  fprintf(stderr, "time: prover %.2f s, %.1f ms a payment; records %.2f ms, verifier %.2f ms, together %.3f ms a payment;", t1 - t0, 1e3 * (t1 - t0) / total, 1e3 * derive, 1e3 * best,
    1e3 * (derive + best) / total);
  for (auto& x : timings) fprintf(stderr, " %s %.2f;", x.first.c_str(), x.second);
  fputs("\n", stderr);
  if (!faults) return !ok;
#ifdef CHEATS
  return cheats(e, list, seen, proof, faults);
#endif
  std::mt19937_64 rng(1); int accepted = 0;
  for (int j = 0; j < faults; j++) { size_t b = rng() % (8 * proof.size()); proof[b / 8] ^= 1 << b % 8; accepted += verify(e, list, proof.data(), proof.size()); proof[b / 8] ^= 1 << b % 8; }
  printf("flipped bits of the proof: %d accepted of %d\n", accepted, faults);
  accepted = verify(e, list, proof.data(), proof.size() - 1); proof.push_back(0); accepted += verify(e, list, proof.data(), proof.size()); proof.pop_back();
  printf("a byte less or more: %d accepted of 2\n", accepted);
  List other = list; auto& items = other.parts[0].second; std::swap(items.front(), items.back()); accepted = verify(e, other, proof.data(), proof.size());
  items.pop_back(); accepted += verify(e, other, proof.data(), proof.size());
  printf("records exchanged or dropped: %d accepted of 2\n", accepted);
  // The honest prover, run on one false body, or on a record whose public words do not fit its body. The record's digest is left alone.
  accepted = 0; int runs = std::max(2, faults / 20);
  for (int j = 0; j < runs; j++) {
    auto& part = list.parts[rng() % list.parts.size()]; const Item& x = part.second[rng() % part.second.size()]; std::vector<long> read;   // the bytes of a body that the program reads
    for (auto& h : part.first->G.h) if (h.t == 0 && h.a >= part.first->bodyAt) for (u64 i = 0; i < h.c; i++) read.push_back(h.a - part.first->bodyAt + i);
    u8* p = j % 4 == 3 ? (u8*)&x.record->r + rng() % 96 : j % 4 == 2 ? (u8*)x.record->d[rng() % 6] + rng() % 52 : (u8*)x.body + read[rng() % read.size()]; int bit = 1 << rng() % 8;
    *p ^= bit; Bytes q = prove(e, list); accepted += verify(e, list, q.data(), q.size()); *p ^= bit;
  }
  printf("false bodies and records: %d accepted of %d\n", accepted, runs);
  return !ok;
}
