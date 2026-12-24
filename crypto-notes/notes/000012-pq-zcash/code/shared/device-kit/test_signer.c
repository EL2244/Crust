// A toy signer for test.py: the reply is a keyed hash of the message and aux, computed twice and compared.
#include "signer.h"
u32 signer_work[64]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 32; static b3_state s;
void signer_key(const u32 *seed, u8 *key) { b3_init(&s, 0, 0); b3_update(&s, seed, 32); b3_final(&s, key, 32); }
u32 signer_kat(void) { u32 o[16], z[16] = {0}; MARK(5); b3_compress(o, B3_IV, z, 0, 0, B3_LF(0, B3_START | B3_END | B3_ROOT)); MARK(6); b3_short(o, B3_IV, z, 0, B3_LF(0, B3_START | B3_END | B3_ROOT)); MARK(7); return o[0] ^ 0xb94913af; }
u32 lane[8];
u32 signer_sign(const struct sign_in *in) {
  for (int p = 0; p < 2; p++) { MARK(1 + p); copy(lane, in->seed, 32); b3_init(&s, lane, B3_KEYED); b3_update(&s, in->msg, 32); b3_update(&s, in->aux, in->aux_len); b3_final(&s, signer_work + 32 * p, 100); }
  MARK(3); if (differ(signer_work, signer_work + 32, 100)) return 1;
  port_send(signer_work, 100); return 0; }
