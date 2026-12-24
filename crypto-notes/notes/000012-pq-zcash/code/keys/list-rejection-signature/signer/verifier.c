// Verify alone, in the signer's frame. aux holds tag, sighash, tau and the signature; the result is 0 if it accepts.
#include "scheme.h"
const u32 signer_key_len = 0;
void signer_key(const u32 *seed, u8 *key) {}
u32 signer_kat(void) { return 0; }
u32 signer_sign(const struct sign_in *in) {
  const u8 *tau = in->aux + 2 * LAM; u32 rho[LAM / 4];
  if (in->aux_len != 2 * LAM + TAULEN + SIGLEN) return 1;
  MARK(1); if (!tau_unpack(tau)) return 1;
  MARK(2); h_two(rho, 'R', tau, TAULEN, 0, 0); h_two(S->mu, 'T', rho, LAM, in->aux, LAM); copy(S->mu + LAM, in->aux + LAM, LAM);
  MARK(3); return !verify(tau + TAULEN);
}
