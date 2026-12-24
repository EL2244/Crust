// test.c: prints every oracle's answers on fixed inputs, for test.py to compare; with an argument, times them
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "oracles.h"
static void hex(const char *name, long n, const void *p, int len) { printf("%s %ld ", name, n); for (int i = 0; i < len; i++) printf("%02x", ((const uint8_t *)p)[i]); puts(""); }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
#define TIME(name, per, body) { double best = 1e18; for (int r = 0; r < 200; r++) { double t = now(); body; t = now() - t; if (t < best) best = t; } printf("%s %.1f ns\n", name, best / (per)); }
int main(int ac, char **av) {
  enum { N = 1 << 17 }; static uint8_t d[N + 64], o[64 * 64], q[8][64]; for (int i = 0; i < N + 64; i++) d[i] = i * 7 + (i >> 8);
  const uint8_t *in[8]; uint8_t *out[8]; for (int l = 0; l < 8; l++) in[l] = d + l, out[l] = q[l];
  fo_xof x; const char *P = "pq-block-G-items";
  if (ac > 1) {
    printf("%s, %d lanes\n", FO_NAME, FO_W);
    TIME("G, a byte of 64 kB in:", 65536, fo_g("t", d, 65536, &x)) TIME("G, a block out:", 64, fo_blocks(&x, r, 64, o))
    TIME("G' on 41 kB:", 1, fo_long(P, d + r, 41000, o)) TIME("G' on 41 kB, in lanes:", FO_W, fo_long_lanes(P, in, 41000, out))
    TIME("G' short:", 64, fo_shorts(P, d + r, 64, o, 32)) return o[0] == 256;
  }
  long L[] = {0, 1, 40, 79, 80, 81, 127, 128, 129, 160, 161, 200, 1023, 1024, 1025, 2048, 2049, 41000, N};
  for (int i = 0; i < sizeof L / sizeof *L; i++) {
    long n = L[i]; fo_g("q", d, n, &x); fo_blocks(&x, 0, 37, o); hex("g", n, o, 64 * 37); fo_block(&x, 5, o); hex("block5", n, o, 64);
    fo_gkey("ke", d, n, &x); fo_block(&x, 0, o); hex("key", n, o, 64); fo_long(P, d, n, o); hex("long", n, o, 32);
    fo_long_lanes(P, in, n, out); hex("lane3", n, q[3], 32);
  }
  fo_shorts(P, d, 11, o, 48); hex("shorts", 11, o, 11 * 48);
  fo_chain c; char l[40]; fo_label("pq ledger G ", "q", 1, l); fo_chain_in(1, l, d, 256, &c); uint64_t e[8][8]; long hits = 0;
  for (int t = 0; t < 8; t++) { for (int i = 0; i < 64; i++) e[i / 8][i % 8] = i / 8 ? i / 8 : 8 * t + i % 8; hits = hits << 8 | fo_chain_try8(&c, e, 3); }
  hex("try", 256, &hits, 8);
}
