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
  struct { uint8_t none_; uint8_t ek[1568]; uint8_t out[1568]; uint8_t os[1632]; } j_makee;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t kt[8736]; uint8_t tk[6464]; uint8_t set[128]; } j_keygene;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t tk[6464]; } j_batche;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t tk[6464]; } j_leavee;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t tk[6464]; uint8_t pk[2592]; } j_joine;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t cx[65]; uint64_t ft[2]; uint64_t res[4]; uint8_t ks[85672]; } j_firste;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t th[64]; uint8_t kt[8736]; uint8_t nm[1]; uint64_t fl[2]; uint64_t pl[2320]; uint64_t ix[1288]; uint64_t res[4]; uint64_t to[4]; uint8_t ks[85672]; uint8_t fs[31424]; } j_stepe;
  struct { uint8_t none_; } j_begin;
  struct { uint8_t none_; uint8_t hd[608]; } j_phase;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t sk[64]; uint8_t ks[85672]; } j_closee;
  struct { uint8_t none_; uint8_t hd[608]; uint64_t to[4]; uint8_t t[64]; uint8_t nm[1]; } j_handede;
  struct { uint8_t none_; uint8_t hd[608]; uint8_t ks[85672]; uint64_t a[7680]; uint64_t key[10]; uint64_t pt[128]; uint64_t x[10]; } j_free;
  struct { uint8_t none_; } j_assist;
  struct { uint8_t none_; uint8_t out[12192]; } j_hear;
  struct { uint8_t none_; uint8_t tr[64]; uint8_t mu[64]; uint32_t A[14336]; uint16_t e[12288]; uint16_t w[2048]; uint32_t u[2048]; uint8_t p[1024]; uint8_t ct[64]; uint32_t c[256]; uint32_t z[1792]; uint8_t sig[4627]; } j_asm;
} prog_work;
#define PROG_WORK_BYTES sizeof(prog_work)
/* The stack that a call needs, without the callbacks. */
#define PROG_STACK_BYTES 3086401

void prog_j_makee(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_keygene(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_batche(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_leavee(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_joine(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_firste(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_stepe(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_begin(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_phase(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_closee(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_handede(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_free(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_assist(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_hear(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
void prog_j_asm(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len);
#endif
