#ifndef BATCH_H
#define BATCH_H
#include <stdint.h>
#if !defined(__ELF__) || !defined(__LP64__) || __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__ || defined(__arm64e__) || !defined(__aarch64__)
#error "The image is for another target."
#endif

#ifndef BATCH_IO
#define BATCH_IO
/* Filled by the caller. The arrays passed to an entry are disjoint, and no pointer is null.
   An entry leaves the store in pub and sec. A call runs whole and alone. Pointers given to callbacks hold until these return.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct batch_io {
  void *ctx;
  /* reads nothing and returns 1; it is no veto */
  int (*commit)(void *ctx, uint8_t *pub, uint64_t pub_len, const uint8_t *sec, uint64_t sec_len);
  /* these bytes turn public; the caller does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
  void (*reveal32)(void *ctx, uint32_t *p, uint64_t words);
} batch_io;
#endif

/* Frames of the code. Owned by the caller, any content, for one call at a time. */
typedef union batch_work { uint64_t align_; uint8_t bytes[3192048]; } batch_work;
#define BATCH_WORK_BYTES sizeof(batch_work)
/* The stack that a call uses and wipes. Callbacks and signal frames must fit into it, or wipe what they use below it. */
#define BATCH_STACK_BYTES 17104

void batch_l_open(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_note(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_sheet(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_form(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_load(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_list(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_tell(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_step(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void batch_l_same(const batch_io *io, batch_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
