// The entry points of d87.h that d87.rs calls.
#include "d87.h"
_Static_assert(sizeof(Key) == 64 + 2 * 8192, "d87.rs has this size");
void sc_d87_init(u8 *id) { d87_init(); memcpy(id, P.id, 32); }
void sc_d87_key(Key *k, const u8 *dt) { d87_key(k, dt); }
void sc_d87_addr(u8 *ek, const Key *k, const u8 *name) { static _Thread_local Table x; d87_table(&x, name); d87_addr(ek, k, &x, name); }
int sc_d87_enc(u8 *c, const u8 *name, const u8 *ek, const u8 *mu, const u8 *ad) { return d87_enc(c, name, ek, mu, ad); }
void sc_d87_mask(u8 *out, const u8 *in, const u8 *mu, const u8 *ad) { mask(out, in, mu, ad); }
int sc_d87_trial(u8 *name, u8 *mu, const Key *k, const u8 *c, const u8 *ad) { return trial(name, mu, k, c, ad, 1); }
