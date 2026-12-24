// keccak8.c: Keccak-f on eight states with AVX-512, from ../flat-proof. Without AVX-512, simd.h has plain code and this file is empty.
#if defined(__AVX512VBMI2__) && defined(__GFNI__) && defined(__VPCLMULQDQ__) && !defined(WALLET_PLAIN)
#include "../binary-kernels/field.h"
#include "../binary-kernels/field8.h"
#include "../flat-proof/keccak8.h"
#include "../flat-proof/keccak_search.h"

void keccak8(V* state) { kq8(state); }
// The first four lanes of the output, for 20 lanes of input in five groups and a tag.
void keccak8_digest(const V* a, const V* b, const V* c, const V* d, const V* e, const V* tag, V* out) { kl8(a, b, c, d, e, *tag, out); }
// The states whose output has the masked bits of lane 20 zero, as a bit set; out is written if there is one.
int keccak8_ground(const V* state, const V* tag, u64 mask, V* out) { return kn8(state, *tag, _mm512_set1_epi64(mask), 255, out); }
#endif
