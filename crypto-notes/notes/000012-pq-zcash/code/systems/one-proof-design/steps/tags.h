#pragma once
// Tags of the digests that the close computes, in the rank field of BLAKE3's counter, and the field of fingerprints.
enum { TAG_CUT = 64, TAG_PRODUCT, TAG_LIST, TAG_PART, TAG_TOP, TAG_COMMIT, TAG_STUB, TAG_GAMMA };
// GF(2^256) = K[Y]/(Y^2 + Y + x^121); x^121 has trace 1 in K
#define OMEGA ((u128)1 << 121)
// statement of a block proof, in words of 16 bytes
enum { B_GAMMA = 0, B_PI = 2, B_CM = 4, B_SHIFT = 6, B_KEY = 8, B_WORDS = 14, SALT_WORDS = 5 };
