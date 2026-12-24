// Known-answer test: a fixed key, one accepted attempt and its verification. kat.py writes the answers. Include after mldsa.h.
#include "kat_answers.h"
NI u32 ml_kat(mldsa *x) {
  static const u32 xi[8] = {KAT_SEED}, want[4] = KAT_ANSWER; u32 got[4], ok;
  ml_keygen(x, xi); ml_message(x, xi, 0, xi, 32); ml_hedge(x, xi); ok = ml_attempt(x, 0);
  b3_state *s = (b3_state *)x->p; b3_init(s, 0, 0); b3_update(s, x->tr, 64); b3_update(s, x->w, SIG_BYTES); b3_final(s, got, 16);
  return !ok || differ(got, want, 16) || ml_verify(x);
}
