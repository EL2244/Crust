// The part of setup.cc that uses proof-node.
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#include "formats.h"
void tabck(const Pg *, Pg **), tb_ndg(u8 *);
void setup_load(void) {
  static Fm f;
  u8 d[32];
  f_init();
  fm_load(&f, "block.fm");
  tb_init();
  tb_ndg(d);
  Pg *V = pg_load("block.check");
  tabck(V, f.low);
  ty_walk(V, f.low);
  ty_recount();
}
void setup_call(const u32 *cv, const u32 *m, u64 t, u32 len, u32 fl, u32 *o) {
  u32 y[16];
  b3c(cv, m, t, len, fl, y);
  memcpy(o, y, 64);
}
