// Writes the expanded gate tables for gates.py: for each layer, gate and selector, the entries (row, column, mask of
// positions), after checking that their digest is the one in every format's digest.
#include "tables.c"
extern const u64 NDG[4];
int main() {
  u8 d[32];
  f_init();
  tb_ndg(d);
  if (memcmp(d, NDG, 32)) return 1;
  W *u = aligned_alloc(64, 262 * 1024);
  R(i, 2048) {
    F k[128] = {0}, e[64], s[4] = {0};
    memset(u, 0, 262 * 1024);
    k[i >> 2 & 127] = s[i & 3] = F1;
    Z_ e[z] = uf((u128)1 << z);
    utr(i >> 9, k, e, s, u, u + 128, u + 256);
    R(j, 258 * 64)
      if (!fz(u[0][j])) {
        if (u[0][j][1]) return 2;
        fwrite((u64[]){i, j, u[0][j][0]}, 8, 3, stdout);
      }
  }
}
