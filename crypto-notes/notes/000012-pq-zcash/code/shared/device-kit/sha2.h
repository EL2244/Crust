// SHA-256 and SHA-512 compression on big-endian words (sha256.s, sha512.s). With -DPLAIN_C, sha2.c gives the two block functions in C.
#pragma once
#include "device.h"
void sha256_block(u32 out[8], const u32 in[8], const u32 w[16]);      // out may be in
void sha512_block(u32 out[16], const u32 in[16], const u32 w[32]);    // a 64-bit word is its high half, then its low half
// x = the first n bytes of the hash of (22 address bytes, x), after one block, for steps >= 1 successive values of address bytes 20 and 21
void sha256_chain16(u32 x[4], const u32 *pre, u32 index_shl_16, u32 steps);
void sha256_chain24(u32 x[6], const u32 *pre, u32 index_shl_16, u32 steps);
extern const u32 SHA256_IV[8], SHA512_IV[16];
