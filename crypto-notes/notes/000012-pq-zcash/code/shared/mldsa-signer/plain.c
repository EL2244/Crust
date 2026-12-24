// ML-DSA alone under signer.h: the seed is xi, the noise is rnd and aux is the context, of at most 255 bytes. The reply is the public key and the signature.
// The key is the handle, a BLAKE3 hash of tr and the expanded key (ML-DSA-87), or of tr and t1 (shared matrix, smaller sets).
//   CHECK  0 none   2 verify, repeat the accepted attempt and compare   3 verify, repeat key generation and every attempt and compare
// Marks: 1 key generated, 2 signed, 3 verified, 4 repeated.
#include "signer.h"
#include "mldsa.h"
#if SET == 87 && MATRIX != 1
#include "expanded.h"
#else
static void hash_expanded(mldsa *x, b3_state *s) { for (int i = 0; i < K; i++) b3_update(s, t1_row(x, i), 320); }
#endif
u32 signer_work[(sizeof(mldsa) + 3) / 4]; const u32 signer_work_len = sizeof signer_work, signer_key_len = 32;
#define X ((mldsa *)signer_work)
void signer_key(const u32 *seed, u8 *key) {
  b3_state *s = (b3_state *)X->w; ml_keygen(X, seed); MARK(1);
  b3_init(s, 0, 0); b3_update(s, X->tr, 64); hash_expanded(X, s); b3_final(s, key, 32);
}
NI void digest(u32 *d) { b3_state *s = (b3_state *)X->p; b3_init(s, 0, 0); b3_update(s, X->tr, 64); b3_update(s, X->w, SIG_BYTES); b3_final(s, d, 32); }
u32 signer_sign(const struct sign_in *in) {
  u32 a[8], b[8], n;
  if (in->aux_len > 255) return 5;
  ml_keygen(X, in->seed); MARK(1); ml_message(X, in->aux, in->aux_len, in->msg, 32); ml_hedge(X, in->noise);
  n = ml_sign(X); if (!n) return 1;
  MARK(2);
  if (CHECK > 1) digest(a);
  if (CHECK && ml_verify(X)) return 2;
  MARK(3);
  if (CHECK > 1) {
    if (CHECK == 3) { wipe(X, sizeof *X); ml_keygen(X, in->seed); } else if (MATRIX != 2) ml_seeds(X, in->seed);
    ml_message(X, in->aux, in->aux_len, in->msg, 32); ml_hedge(X, in->noise);
    if (!(CHECK == 3 ? ml_sign(X) : ml_attempt(X, (n - 1) * L))) return 3;
    digest(b); if (differ(a, b, 32)) return 4;
  }
  MARK(4); port_send(X->rho, 32);
  for (int i = 0; i < K; i++) port_send(t1_row(X, i), 320);
  port_send(X->w, SIG_BYTES); return 0;
}
#include "kat.h"
u32 signer_kat(void) { return ml_kat(X); }
