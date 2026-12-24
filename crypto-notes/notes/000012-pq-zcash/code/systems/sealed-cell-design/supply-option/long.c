// The back end of the long seal: the commitment, layers and opening of the batch prover, with all trees under BLAKE3.
#include "params.h"
#include "block.h"
Shape ks; size_t kb_sz[8]; double kb_tm[8]; int kb_calls, kb_why; static int slots;
void kb_init(int LN) { slots = LN; sb_init(LN); pc_init(LN); }
void kb_header(Tr* t) { int p[4] = {0x6c6f, slots, HR, CH}; tr_pub(t, p, 16); }
void kb_commit(Tr* t, const V* IN) { if (t->ver) pc_vroot(t); else pc_commit(t, IN); }
void kb_keel(Tr* t, const V* IN) {}
int kb_finish(Tr* t, const V* IN, const F* rcl, F* Sin, F* Sout, F* Uin, F* Uout, F v) {
  static Wt w1, w2; static F s1[1600], s2[1600]; size_t a = t->n;
  if (t->ver) { kb_why = !sb_verify(t, rcl, Uin, Uout, v, &w1, s1, &w2, s2) ? 1 : !pc_verify(t, &w1, s1, &w2, s2) ? 2 : t->bad ? 4 : 0; return !kb_why; }
  sb_prove(t, IN, rcl, Sin, Sout, Uin, Uout, v, &w1, &w2); kb_sz[2] = t->n - a; a = t->n;
  pc_open(t, IN, &w1, &w2); kb_sz[3] = t->n - a; return 1;
}
