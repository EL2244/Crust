// probe format program file out: runs a program that verifies a proof of the format, and writes its public words
#include "interface.h"
#include "programs.h"
#include "formats.h"
long gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
void *gk_px(const Pg *);
int main(int c, char **v) {
  static Fm f;
  if (c != 5) return puts("probe format program file out"), 2;
  f_init(), fm_load(&f, v[1]), tb_init();
  for (int i = 0; i < TMAX; i++) if (f.low[i]) tb_prog(i, f.low[i]);
  Pg *P = pg_load(v[2]);
  u8 *x = calloc(P->nin + 64, 1);
  F *w = big(16L * (P->nword + P->nform + 8)), o[4096]; // a place has 12 bits
  FILE *g = fopen(v[3], "rb");
  if (!g || fread(x, 1, P->nin, g) != P->nin || P->npub - 1u > 4096) return 1;
  gk_px(P);
  if (gk_run(P, x, w, w + P->nword, -1, 0, -1)) return puts("refused"), 1;
  for (u32 i = 0; i < P->nword; i++) if ((P->loc[i] & 4095) > 52) o[(P->loc[i] & 4095) - 53] = w[i];
  g = fopen(v[4], "wb");
  return !g || fwrite(o, 16, P->npub - 1, g) != P->npub - 1 || fclose(g);
}
