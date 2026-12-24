// Words have four 64-bit limbs. A key's name id has ten.
#pragma once
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
typedef struct { uint64_t alpha[4], omega[4], v[4], psi[4], s[4]; } Request;
void row_open(const char *row_file);
int row_bytes(void);
void row_first_nonce(int c);  // tests only: where the prover starts its search for a nonce
const uint64_t *row_format(void);
void compress(const uint64_t *cv, const uint64_t *a, const uint64_t *b, int len, int flags, uint64_t *out);  // one BLAKE3 compression, counter 0
void sha3_128_bytes(const uint64_t *in, uint64_t *out);
void row_key(const uint64_t *key_cv, const uint64_t *seed, const uint64_t *id, uint64_t *y);
// Sign: the reply is v' and the key proof. d names the program and o is the signer's random word. Returns 0 for a refusal.
int row_sign(const uint64_t *key_cv, const uint64_t *seed, const uint64_t *id, const uint64_t *d, const uint64_t *o, const Request *q, uint8_t *reply);
int row_check(const uint64_t *s, const uint64_t *v, const uint64_t *next, const uint64_t *psi, const uint8_t *proof, int least);
#ifdef __cplusplus
}
#endif
