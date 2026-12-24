// SLH-DSA with the standard's own key and inputs (slh.c with -DLANE). Lengths are for n = 16.
#pragma once
#include "device.h"
void lane_key(u8 *pk /* 32 */, const u8 *sk_seed, const u8 *pk_seed);
u32 lane_sign(const u8 *sk /* 64 */, const u8 *ctx /* 8 */, const u8 *msg /* 32 */, const u8 *rnd /* 16 */);   // sends the signature; 0 if it sent all
