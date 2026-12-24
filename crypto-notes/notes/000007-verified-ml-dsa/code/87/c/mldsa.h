#ifndef MLDSA_H
#define MLDSA_H
#include <stdint.h>

/* Filled by the shell. The arrays passed to an entry are disjoint, and no pointer is null.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct mldsa_io {
  void *ctx;
  /* these bytes turn public; the shell does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
} mldsa_io;

/* The local arrays of the entries. Owned by the caller, any content, for one call at a time. */
typedef union mldsa_work {
  uint64_t align_;
  struct { uint8_t none_; uint8_t ix[2]; uint8_t x[128]; uint8_t b[2560]; uint8_t pk[2592]; uint8_t sk[4896]; uint32_t A[14336]; uint32_t s[3840]; uint32_t t[2048]; uint32_t u[2048]; } keygen;
  struct { uint8_t none_; uint8_t mu[64]; uint8_t sig[4627]; } sign;
  struct { uint8_t none_; uint8_t mu[64]; uint8_t sig[4627]; } sign_mu;
  struct { uint8_t none_; uint8_t mu[64]; uint8_t sig[4627]; } quick;
  struct { uint8_t none_; uint8_t mu[64]; uint8_t sig[4627]; } quick_mu;
  struct { uint8_t none_; uint8_t out[1]; uint8_t pk[2592]; uint8_t sig[4627]; uint8_t h[2048]; uint32_t A[14336]; uint8_t tr[64]; uint8_t mu[64]; uint32_t c[256]; uint32_t z[1792]; uint32_t t[2048]; uint32_t w[2048]; uint8_t b[1024]; } verify;
} mldsa_work;
#define MLDSA_WORK_BYTES sizeof(mldsa_work)
/* The stack that a call needs, without the callbacks. */
#define MLDSA_STACK_BYTES 126864

void mldsa_keygen(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
