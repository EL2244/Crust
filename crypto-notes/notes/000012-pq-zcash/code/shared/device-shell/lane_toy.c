// A stand-in for the transparent signer, as in the Lean tests: the key is the two seeds, and the signature is key, context and message.
#include "shell.h"
void lane_key(u8 *pk, const u8 *sk_seed, const u8 *pk_seed) { copy(pk, pk_seed, 16); copy(pk + 16, sk_seed, 16); }
u32 lane_sign(const u8 *sk, const u8 *ctx, const u8 *msg, const u8 *rnd) { port_send(sk + 32, 32); port_send(ctx, 8); port_send(msg, 32); return 0; }
