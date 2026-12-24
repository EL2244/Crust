// ML-KEM-1024 (FIPS 203) for a device that sends: the encapsulation key from its seed, the key test, and encapsulation. Link mlkem.c and shake.c.
#pragma once
#include "device.h"
enum { KEM_BYTES = 1568 };                                   // a key and a ciphertext have one length
typedef struct { u16 y[4][256], a[256], t[256]; u32 io[KEM_BYTES / 4]; } kem_work;
void kem_key(kem_work *w, const u32 d[8]);                   // io = the key that KeyGen_internal makes from d
u32 kem_bad_key(const kem_work *w);                          // the modulus test on io; 0 if it passes
void kem_encaps(kem_work *w, const u32 m[8], u32 key[8]);    // Encaps_internal: io holds the key, and then the ciphertext
