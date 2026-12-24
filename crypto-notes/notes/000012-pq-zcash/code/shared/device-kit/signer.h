// What a signer offers to the firmware around it: bare.c here, or the wallet shell in ../device-shell.
#pragma once
#include "device.h"
struct sign_in {
  const u32 *seed;    // 32 bytes: the signing seed of the account
  const u32 *msg;     // 32 bytes: the message
  const u32 *noise;   // 32 bytes from the device's random source; a deterministic signer ignores it
  const u32 *image;   // 32 bytes: the digest of the firmware image
  const u8 *aux;      // the signer's own part of the request (public key, shift, blinding word), read from the host
  u32 aux_len;
};
extern const u32 signer_key_len;                       // bytes that signer_key writes, at most 64
void signer_key(const u32 *seed, u8 *key);             // the public key, or the digest of it that the account commits to
u32 signer_sign(const struct sign_in *in);             // makes its own rechecks, sends the reply with port_send; 0 if it sent all, else a refusal code
u32 signer_kat(void);                                  // known-answer test; 0 if it passes
extern u32 signer_work[]; extern const u32 signer_work_len;   // the signer's large buffers (length in bytes); the shell may use them until it calls the signer
