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
  struct { uint8_t none_; uint8_t hd[608]; uint8_t tk[6464]; uint8_t pk[2592]; } l_open;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t cx[65]; uint8_t th[64]; uint64_t pl[2320]; uint64_t ix[1288]; } l_note;
  struct { uint8_t none_; uint8_t out[27436]; } l_sheet;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t h0[608]; uint8_t v[1]; } l_form;
  struct { uint8_t none_; uint8_t hd[608]; uint64_t pl[2320]; uint64_t ix[1288]; uint8_t no[64]; } l_load;
  struct { uint8_t none_; uint8_t hd[608]; uint64_t a[384]; uint64_t x[128]; uint8_t out[128]; } l_list;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t t[10752]; uint8_t ks[85672]; uint64_t res[4]; uint8_t x[64]; uint8_t no[64]; } l_tell;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t rho[32]; uint8_t ks[85672]; uint64_t pl[2320]; uint64_t li[9]; uint64_t ix[1288]; uint64_t res[4]; } l_step;
  struct { uint8_t none_; uint8_t th[64]; uint8_t h[64]; uint8_t v[1]; } l_same;
} prog_work;
#define PROG_WORK_BYTES sizeof(prog_work)
/* The stack that a call needs, without the callbacks. */
#define PROG_STACK_BYTES 3085784

void prog_l_open(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_note(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_sheet(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_form(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_load(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_list(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_tell(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_step(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_l_same(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
