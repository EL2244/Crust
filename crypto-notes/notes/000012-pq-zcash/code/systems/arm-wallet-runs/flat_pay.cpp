// flat_pay STATEMENT WITNESS [RUNS] : the flat design's wallet proof, compiled against systems/flat-ledger-theorems/payment-proof.
// Prints a digest of the proofs, and the best times.
#include "prover.cpp"
static void read_file(const char* name, void* p, size_t n) {
  FILE* f = fopen(name, "rb");
  if (!f || fread(p, 1, n, f) != n) printf("cannot read %s\n", name), exit(2);
  fclose(f);
}
int main(int argc, char** argv) {
  if (argc < 3 || (argc > 3 && atoi(argv[3]) < 1)) return puts("flat_pay STATEMENT WITNESS [RUNS]"), 2;
  double t = now(), best = 1e9, grinding = 0;
  pay_init();
  Stm* s = (Stm*)big(sizeof(Stm));
  Wit* w = (Wit*)big(sizeof(Wit));
  u8 *body = (u8*)big(BSZ + 64), stub[312], key[32] = {1};
  read_file(argv[1], s, sizeof *s), read_file(argv[2], w, sizeof *w);
  double start = now() - t;
  for (int run = argc > 3 ? atoi(argv[3]) : 1; run--;) {
    t = now();
    if (prove(s, w, key, stub, body, 0) || check(s, stub, body)) return puts("no proof"), 1;
    best = std::min(best, now() - t);
  }
  for (int g : GB) grinding += 1 << g;
  Xof x;
  u32 o[16];
  gin("md", body, BSZ, &x), gblk(&x, 0, o);
  printf("epochs %d, %zu bytes, tries %.0f of a mean of %.0f, digest %08x%08x\nstart\t%.4f\nproof\t%.4f\n", KS, BSZ, ntry / (argc > 3 ? atof(argv[3]) : 1), grinding, o[0], o[1], start / 1e3, best / 1e3);
}
