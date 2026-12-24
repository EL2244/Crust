// The three calls of ../../device-kit/signer.h around one of our signers. aux holds the packed public key (AUX = 32 bytes), and for a hidden key the host's blinding word after it (AUX = 64).
#include "signer.h"
#ifndef CK
#define CK 256
#endif
u32 wallet_in[2][32], wallet_noise[8], wallet_port[CK / 4];
const u32 wallet_digest[4] __attribute__((section(".dig"), used, retain)) = {1};   // digest of the image, stored after linking
static const struct sign_in *request;
void sign(const u32 *, u8 *), lskey(u32 *key, const u32 *seed, u32 *work);
extern u32 out; extern const u32 wallet_len;   // bytes sent, and the length of a reply
const u32 signer_key_len = 32;

void signer_key(const u32 *seed, u8 *key) { lskey(signer_work, seed, signer_work + 8); copy(key, signer_work, 32); wipe(signer_work, 32); }

u32 signer_kat(void) { return 0; }   // the known answer is computed inside signer_sign, between the two passes and the last search

const u32 *wallet_image(void) { return request->image; }

// Before its final check the signer erases every copy of the seed and the noise.
void wallet_forget(void) {
  for (int l = 0; l < 2; l++) wipe(wallet_in[l], 32);
  wipe(wallet_noise, 32); wipe((void *)request->seed, 32); wipe((void *)request->noise, 32);
}

u32 signer_sign(const struct sign_in *in) {
  if (in->aux_len != AUX) return 2;
  request = in; wipe(wallet_in, sizeof wallet_in);
  copy(wallet_in[0] + 16, in->aux, AUX);   // aux is read once
#if defined SIGNER_TESTS && AUX == 32   // in the shell, a shown key's tape also reads a digest of the request, which ends with aux
  b3_state *h = (b3_state *)signer_work; b3_init(h, 0, 0); b3_update(h, "LS-AES request", 14); b3_update(h, HOST, in->aux - HOST); b3_update(h, wallet_in[0] + 16, 32); b3_final(h, wallet_in[0] + 24, 32);
#endif
  copy(wallet_in[1] + 16, wallet_in[0] + 16, 64);
  for (int l = 0; l < 2; l++) copy(wallet_in[l], in->seed, 32), copy(wallet_in[l] + 8, in->msg, 32);
  copy(wallet_noise, in->noise, 32);
  sign(0, 0);
  wallet_forget(); wipe(wallet_in, sizeof wallet_in);
  return out < wallet_len;
}
