// dump_index.cpp: writes index.bin, the index of the two-child node with both slots written out.  dump_index layers
#include <array>
#include "step.h"
static FILE *o;
static void w32(u32 x) { fwrite(&x, 4, 1, o); }
static void wk(K x) { fwrite(&x, 16, 1, o); }
int main(int argc, char **v) {
  if (argc != 2) DIE("dump_index layers");
  P.nl = atoi(v[1]);
  setup(1, 0);
  const Tab &t = TB;
  u32 F = P.flip();
  o = fopen("index.bin", "wb");
  if (!o) DIE("cannot write index.bin");
  gk e[7];
  gate_epsc(e);
  for (int i = 0; i < 7; i++) wk(*(K *)&e[i]);
  wk(IVK[0]);
  wk(IVK[1]);
  for (int ps = 0, n = 0; ps < 2; ps++) {
    if (ps) w32(n);
    for (u32 r = 0; r < t.nrows; r++)
      for (int c = 0; c < (t.rc[r] < 5 ? 2 : 1); c++) {
        int k = t.rc[r];
        u32 cl = k % 5 ? 1 + 4 * c + k - 1 : 0, row = t.ri[r] + (cl ? 0 : c * t.HR);
        for (u32 g = t.rp[r]; g < t.rp[r + 1]; g++) {
          for (u32 i = t.g1[g]; i < t.g1[g + 1]; i++)
            if (ps)
              w32(cl), w32(row), w32(t.gs[g] + c * t.HS), w32(t.p1[i] ^ c * F), wk(1);
            else
              n++;
          for (u32 i = t.gk[g]; i < t.gk[g + 1]; i++)
            if (ps)
              w32(cl), w32(row), w32(t.gs[g] + c * t.HS), w32(t.pk[i] ^ c * F), wk(t.kk[i]);
            else
              n++;
        }
      }
  }
  w32(t.spos.size());
  for (u32 q : t.spos) w32(q);
  for (auto &c : t.ce) {
    for (int j = 0; j < 8; j++) w32(c.y[j]);
    vector<std::array<u32, 2>> f;
    for (int i = 0; i < 32; i++)
      for (int k = 0; k < 5; k++)
        if (c.tag[k] >> i & 1) f.push_back({(u32)i, k ? P.flagp(c.c, k - 1) : t.pub[0]});
    if (c.ds >= 0) {
      auto &d = t.dset[c.ds];
      if (d.top != NO) f.push_back({18, d.top});
      for (int l = c.l0; l < d.nl; l++)
        for (int i = 1; i < 5; i++)
          for (int k = 0; k < 3; k++)
            if (i >> k & 1) f.push_back({(u32)(3 * l + k), d.o[l][i]});
    }
    w32(f.size());
    for (auto &x : f) w32(x[0]), w32(x[1]);
  }
  for (int c = 0; c < 2; c++)
    for (int j = 0; j < 8; j++) w32(t.Y[c][j]);
  for (int c = 0; c < 3; c++)
    for (int j = 0; j < 32; j++) w32(t.Zt[c][j]);
  for (int n = 0; n < 5; n++)
    for (int j = 0; j < 56; j++) w32(t.T[n][j]);
  for (int n = 0; n < 4; n++) w32(t.val[n]);
  for (int i = 0; i < 11; i++) w32(t.pub[i]);
  for (int i = 0; i < 8; i++) w32(t.mk[i / 4][i % 4]);
  w32(t.pp[0]);
  w32(t.pp[1]);
  if (int failed = ferror(o); fclose(o) || failed) DIE("cannot write index.bin");
}
