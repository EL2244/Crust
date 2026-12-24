// Times one parameter set and prints a line of JSON.
//   gcc -O3 -maes -mpclmul -mavx2 -mbmi -mbmi2 -mtune=skylake bench.c -o bench_optimized
//   gcc -O3 -fno-tree-vectorize -DPORTABLE bench.c -o bench_portable
//   python3 crt.py tau grinding_bits
//   ./bench_optimized [variant-|naest2-|naest3-]{aes|em} tau grinding_bits t_open [seconds [signatures]]
// Times are minima over about "seconds". They are taken with grinding skipped, which changes
// nothing for the verifier but the result of its last comparison. If "signatures" is given,
// that many are also made in full and verified.
#include "voleith.h"

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
#define TIME(best, ...) do { double t = now(); __VA_ARGS__; t = now() - t; if (t < best) best = t; } while (0)

int main(int argc, char **argv) {
  const relation *rel = NULL;
  if (argc >= 5) FOR(i, RELATION_COUNT) if (!strcmp(argv[1], RELATIONS[i].name)) rel = RELATIONS + i;
  if (!rel) return fprintf(stderr, "See the top of bench.c for usage.\n"), 1;
  primitives_init(), relations_init();
  int tau = atoi(argv[2]), bits = atoi(argv[3]), full = argc > 6 ? atoi(argv[6]) : 0;
  scheme *real = scheme_new(rel, tau, bits, atoi(argv[4])), *loose = scheme_new(rel, tau, bits, 160),
         *never = scheme_new(rel, tau, bits, 0);
  never->grind = 27;  // for timing the hash alone
  u8 secret[48], key[96], msg[32] = {0}, rho[16] = {0}, chall[16], sig[MAX_SIGNATURE];
  span m = {msg, 32};
  witness w;
  opening o;
  test_key(rel, 0, secret, key, &w);

  double sign_ms = 1e9, verify_ms = 1e9, try_ms = 1e9, open_ms = 1e9, end = now() + 1e3 * (argc > 5 ? atof(argv[5]) : 0.3);
  for (int n = 0; n < 3 || now() < end; n++) {
    volatile int ok, sink = 0;
    memcpy(msg, &n, 4);
    TIME(sign_ms, w.len = 0, rel->run(rel->em, &w, secret, key), sign(loose, sig, &w, key, m, rho, 1));
    TIME(verify_ms, ok = recompute_challenge(loose, sig, key, m, chall));
    assert(ok && !memcmp(chall, sig + loose->chall_at, 12));
    TIME(try_ms, sink += grind(never, sig, loose->rows, 1000, (u64[2]){0}, &o));
    TIME(open_ms, FOR(i, 500) sink += opening_size(real, loose->rows + i, &o));
  }
  printf("{\"bytes\": %d, \"leaves\": %d, \"verify_ms\": %.4f, \"sign_base_ms\": %.4f, \"try_ns\": %.1f, \"open_ns\": %.1f",
         real->size, real->leaves, verify_ms, sign_ms, try_ms * 1e3, open_ms * 2e3);

  double tries = 0, total = 0;
  FOR(n, full) {
    memcpy(msg, &n, 4);
    total -= now(), tries += sign(real, sig, &w, key, m, rho, 0), total += now();
    if (!verify(real, sig, key, m)) abort();
  }
  if (full) printf(", \"mean_tries\": %.0f, \"mean_sign_ms\": %.3f", tries / full, total / full);
  puts("}");
  scheme_free(real), scheme_free(loose), scheme_free(never);
}
