/* The generated C without its tests on z and h. Under a public key with t1 = 0 the challenge plays no part in w1', so the value that
   verify compares with c~ makes a signature of any z and h; whether it is accepted then rests on those tests alone. */
#include "untested.c"
#include <string.h>
static mldsa_work work;
static void reveal_(void *c, uint8_t *p, uint64_t n) { (void)c; (void)p; (void)n; }
static void reply_(void *sig, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { (void)o; (void)n; (void)s; (void)m; memcpy(sig, work.verify.tr, CT); }
void forge(const uint8_t *pk, uint64_t p, const uint8_t *M, uint64_t n, uint8_t *sig, uint64_t s) {
  const mldsa_io io = {sig, reveal_, reply_}; uint8_t none[1];
  mldsa_verify(&io, &work, pk, p, M, n, sig, s, none, 0); }
