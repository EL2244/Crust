// A stand-in for the signer: the key is a hash of the seed, and the reply is key and message.
#include "signer.h"
u32 signer_work[100]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
void signer_key(const u32 *seed, u8 *key) { b3_state *s = (b3_state *)signer_work; b3_init(s, 0, 0); b3_update(s, seed, 32); b3_final(s, key, 32); }
#ifndef KAT_RESULT
#define KAT_RESULT 0
#endif
u32 signer_kat(void) { return KAT_RESULT; }
#ifdef KEY_PROOF   // the words that a prover is given: the message, u, cid, nu and a
u32 signer_sign(const struct sign_in *in) { port_send(in->msg, 128); port_send(in->seed + 24, 32); return 0; }
#else
u32 signer_sign(const struct sign_in *in) { u8 k[32]; signer_key(in->seed, k); port_send(k, 32); port_send(in->msg, 32); return 0; }
#endif
