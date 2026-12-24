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
  struct { uint8_t none_; uint8_t a[64]; uint8_t b[64]; } c_hash;
  struct { uint8_t none_; uint8_t a[1]; uint8_t h[64]; } c_ending;
  struct { uint8_t none_; uint8_t a[1276]; } c_place;
  struct { uint8_t none_; uint8_t a[1]; } c_valid;
  struct { uint8_t none_; uint8_t a[1]; } c_young;
  struct { uint8_t none_; uint8_t a[170]; uint64_t p[260]; uint8_t hd[4]; uint8_t th[64]; } c_naming;
  struct { uint8_t none_; uint8_t a[293]; uint64_t p[260]; uint8_t hd[4]; uint8_t th[64]; uint8_t h[64]; } c_committee;
  struct { uint8_t none_; uint8_t a[6638]; } c_share;
  struct { uint8_t none_; uint8_t a[311087]; uint8_t b[26528]; uint8_t s[1275]; uint8_t q[128]; uint8_t h[192]; uint8_t hd[8]; uint8_t t[700]; uint8_t y[64]; uint8_t fp[6637]; uint8_t g[9]; } c_start;
  struct { uint8_t none_; uint8_t a[669]; uint8_t z[2]; uint8_t h[64]; } c_request;
  struct { uint8_t none_; uint8_t a[65]; uint8_t x[172]; uint8_t t[64]; } c_frame;
  struct { uint8_t none_; uint8_t a[129]; uint8_t y[128]; uint8_t x[138]; uint8_t t[64]; } c_answer;
  struct { uint8_t none_; uint8_t a[33]; uint8_t x[81]; uint8_t t[64]; } c_nonce;
} prog_work;
#define PROG_WORK_BYTES sizeof(prog_work)
/* The stack that a call needs, without the callbacks. */
#define PROG_STACK_BYTES 16664

void prog_c_hash(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_ending(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_place(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_valid(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_young(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_naming(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_committee(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_share(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_start(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_request(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_frame(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_answer(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_c_nonce(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
