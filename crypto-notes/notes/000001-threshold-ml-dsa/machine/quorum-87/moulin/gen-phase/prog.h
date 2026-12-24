#ifndef PROG_H
#define PROG_H
#include <stdint.h>

/* Filled by the caller. The arrays passed to an entry are disjoint, and no pointer is null.
   An entry leaves its store in pub and sec: the last commit was given these arrays as they are. A store on which a call has not returned is never used again. Pointers given to reply hold until it returns.
   The callbacks read only their arguments, change nothing in them (tests alone write through the pointers) and call no entry. */
typedef struct prog_io {
  void *ctx;
  /* reads nothing and returns 1; it is no veto */
  int (*commit)(void *ctx, uint8_t *pub, uint64_t pub_len, const uint8_t *sec, uint64_t sec_len);
  /* these bytes turn public; the caller does nothing */
  void (*reveal)(void *ctx, uint8_t *p, uint64_t len);
  void (*reply)(void *ctx, const uint8_t *out, uint64_t len, const uint8_t *outsec, uint64_t seclen);
  void (*reveal32)(void *ctx, uint32_t *p, uint64_t words);
} prog_io;

/* Only for programs that are not linked with their own Keccak: out gets the first len bytes of the output on the joined parts. */
enum { PROG_SHAKE256, PROG_SHAKE128, PROG_CSHAKE };
void prog_xof(int dom, uint8_t *out, uint64_t len, uint64_t parts, const uint8_t *const *in, const uint64_t *in_len);

/* The local arrays of the entries. Owned by the caller, any content, for one call at a time. */
typedef union prog_work {
  uint64_t align_;
  struct { uint8_t none_; } r_open;
  struct { uint8_t none_; uint8_t su[64]; } r_take;
  struct { uint8_t none_; uint8_t st[16]; uint8_t cb[51600]; uint8_t pc[1536]; uint8_t ks[192]; uint8_t sig[4627]; uint8_t out[5143]; } r_next;
  struct { uint8_t none_; uint8_t out[12288]; } r_call;
  struct { uint8_t none_; uint8_t out[12288]; } r_claim;
  struct { uint8_t none_; } h_open;
  struct { uint8_t none_; } h_take;
  struct { uint8_t none_; uint8_t r[3]; } h_next;
  struct { uint8_t none_; uint8_t t[4096]; } h_call;
} prog_work;
#define PROG_WORK_BYTES sizeof(prog_work)
/* The stack that a call needs, without the callbacks. */
#define PROG_STACK_BYTES 2018144

void prog_r_open(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_r_take(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_r_next(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_r_call(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_r_claim(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_h_open(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_h_take(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_h_next(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_h_call(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
