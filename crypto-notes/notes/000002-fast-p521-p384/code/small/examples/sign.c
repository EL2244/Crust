/* Draws a key, signs a digest and verifies it. With -DDUMPED the curve comes from tools/dump.c, as p521. */
#include "fastp.h"
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/random.h>
#include <unistd.h>

/* draw gives a candidate for a key or a nonce on P-521. A deterministic nonce (RFC 6979) needs the host library's
 * HMAC. */
static int draw(uint8_t x[66]) {
  if (getentropy(x, 66)) return 1;
  x[0] &= 1;
  return 0;
}

/* wipe clears a secret. The compiler has to assume that the empty assembly reads it, and so keeps the stores. */
static void wipe(uint8_t x[66]) {
  memset(x, 0, 66);
  __asm__ volatile("" ::"r"(x) : "memory");
}

int main(void) {
  static fastp_work w;
  uint8_t d[66], k[66], point[132], signature[132], digest[64] = "SHA-512 of the message";
#ifdef __x86_64__
  /* For this thread, against the data-dependent prefetcher of Granite and Emerald Rapids (README). Systems may refuse. */
  if (fastp_store_bypass(0)) fputs("store bypass stays on\n", stderr);
#endif
#ifdef DUMPED
  extern const fastp_curve p521;
  extern const unsigned p521_cpu;
  const fastp_curve *c = &p521;
  if (p521_cpu != fastp_cpu()) return 1; /* made for another processor */
#else
  static fastp_curve curve;
  const fastp_curve *c = &curve;
  if (fastp_init(&curve, &w, 521, fastp_cpu())) return 1;
#endif
  /* No call clears an alternate signal stack (README). A program whose handlers run on one blocks signals meanwhile,
   * with threads by pthread_sigmask. */
  sigset_t all, old;
  sigfillset(&all);
  sigprocmask(SIG_BLOCK, &all, &old);
  /* A candidate is out of range less than once in 2^250. */
  int failed = draw(d) || fastp_public_key(c, &w, point, d) || draw(k)
      || fastp_sign(c, &w, signature, d, k, digest, sizeof digest);
  wipe(d);
  wipe(k);
  sigprocmask(SIG_SETMASK, &old, 0);
  int status = failed || fastp_verify(c, &w, point, digest, sizeof digest, signature);
  puts(status ? "refused" : "verified");
  return status;
}
