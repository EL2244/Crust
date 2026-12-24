#ifndef MLDSA_H
#define MLDSA_H
#include <stdint.h>
#if !defined(__ELF__) || !defined(__LP64__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ || defined(__arm64e__) || !defined(__aarch64__)
#error "The image is for another target."
#endif

#ifndef MLDSA_IO
#define MLDSA_IO
/* Filled by the shell. The arrays passed to an entry are disjoint, and no pointer is null.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct mldsa_io {
  void *ctx;
  /* these bytes turn public; the shell does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
} mldsa_io;
#endif

/* Frames of the code. Owned by the caller, any content, for one call at a time. */
typedef union mldsa_work { uint64_t align_; uint8_t bytes[122224]; } mldsa_work;
#define MLDSA_WORK_BYTES sizeof(mldsa_work)
/* The stack that a call uses and wipes. Callbacks and signal frames must fit into it, or wipe what they use below it. */
#define MLDSA_STACK_BYTES 16960

void mldsa_keygen(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]);
void mldsa_verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
