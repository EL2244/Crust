// prover_library.cpp: a prover as a library. prover_open takes the layout (program.tab) for the commit-first proof and
// the circuit file for the four-layer proof, and returns the bytes of a witness.
#define main prover_main
#include "prover.cpp"
static u8 *record;
#if BARE
long prover_open(const char *circuit, const char *shape, long wire) {
  f_init();
  consts();
  load(circuit, shape);
  init();
  WL_ = wire;
  record = (u8 *)calloc(1, reclen() + 4096);
  return 8L * NB0 * nw0;
}
static int run(const u64 *witness, u8 *wire) {
  static const u64 none[4] = {};
  return release(witness, none, none, record, wire);
}
#else
long prover_open(const char *layout, const char *shape, long wire) {
  f_init();
  consts();
  WL_ = wire;
  char digest[32];
  int f = open(layout, O_RDONLY);
  vector<u8> b(std::max(0L, lseek(f, 0, SEEK_END)));
  if (f < 0 || pread(f, &b[0], b.size(), 0) != b.size()) return 0;
  close(f);
  b3(digest, 32, &b[0], b.size());
  if (memcmp(digest, DC.s + 128, 32)) return 0; // the decoder data holds the layout's digest
  shp(shape);
  wperm();
  tab(b, 0);
  dims();
  gate();
  dag0();
  init();
  record = (u8 *)calloc(1, reclen() + 4096);
  return 8L * NB0 * nw0;
}
static int run(const u64 *witness, u8 *wire) { return release(witness, record, wire); }
#endif
// 0: proved and checked; 1: the witness is false; 3: three attempts failed
int prover_run(const u64 *witness, u8 *wire) { return run(witness, wire) ? 0 : why_ ? 1 : 3; }
