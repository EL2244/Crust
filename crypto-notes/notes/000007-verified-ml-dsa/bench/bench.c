/* bench KEYS ROUNDS: times of key generation, signing and verification at the set SET, for the library chosen by a macro.
   Prints the clock, for each operation and key the least time over the rounds, and a checksum of all keys and signatures.
   For the entries it also prints the number of attempts of each signature. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define JOIN(a, b, c) a##b##c
#define NAME(a, b, c) JOIN(a, b, c)
enum { PK = SET == 44 ? 1312 : SET == 65 ? 1952 : 2592, SK = SET == 44 ? 2560 : SET == 65 ? 4032 : 4896, SIG = SET == 44 ? 2420 : SET == 65 ? 3309 : 4627 };
/* M is M' of 64 bytes: two zeros for the empty context, then the message. */
typedef struct { uint8_t seed[32], rnd[32], M[64], pk[PK], sk[SK], sig[SIG]; void *key; } Case;
static void load(Case *c);      /* not timed */

#if defined(ENTRIES)      /* the entries of the binary or of the generated C */
#include "mldsa.h"
#define QUICK
static uint8_t *out, *sec, none[3][8], verdict; static mldsa_work work;
static void reply(void *x, const uint8_t *o, uint64_t n, const uint8_t *s, uint64_t m) { (void)x; memcpy(out, o, n); memcpy(sec, s, m); }
static void reveal(void *x, uint8_t *p, uint64_t n) { (void)x; (void)p; (void)n; }
static const mldsa_io io = {0, reveal, reply};
static int shown;      /* not timed: the quiet form reveals one word for each attempt, and its other reveals are longer */
static void count(void *x, uint8_t *p, uint64_t n) { (void)x; (void)p; shown += n <= 8; }
static int attempts(Case *c) { static const mldsa_io counted = {0, count, reply}; shown = 0; out = c->sig; sec = none[2];
  mldsa_sign(&counted, &work, none[0], 0, c->M, 64, c->sk, SK, c->rnd); return shown; }
static void load(Case *c) { (void)c; }
static int keygen(Case *c) { out = c->pk; sec = c->sk; mldsa_keygen(&io, &work, none[0], 0, none[1], 0, none[2], 0, c->seed); return 1; }
static int sign(Case *c, int quick) { out = c->sig; sec = none[2];
  (quick ? mldsa_quick : mldsa_sign)(&io, &work, none[0], 0, c->M, 64, c->sk, SK, c->rnd); return 1; }
static int verify(Case *c) { out = &verdict; sec = none[2]; mldsa_verify(&io, &work, c->pk, PK, c->M, 64, c->sig, SIG, none[0], 0); return verdict; }

#elif defined(SHELL)      /* the shell on the binary; it draws from the kernel, and the draw is then overwritten by the rnd of the case */
#include "ml_dsa.h"
#include <sys/syscall.h>
#include <unistd.h>
#define QUICK
#define F(x) NAME(mldsa, SET, _##x)
static const uint8_t *coins;
ssize_t getrandom(void *p, size_t n, unsigned flags) { ssize_t r = syscall(SYS_getrandom, p, n, flags); if (coins && n == 32) memcpy(p, coins, n); return r; }
static void load(Case *c) { (void)c; }
static int keygen(Case *c) { return !F(keygen_from_seed)(c->pk, c->sk, c->seed); }
static int sign(Case *c, int quick) { coins = c->rnd; return !F(sign)(c->sig, c->M + 2, 62, 0, 0, c->sk, quick ? MLDSA_QUICK : 0); }
static int verify(Case *c) { return !F(verify)(c->sig, SIG, c->M + 2, 62, 0, 0, c->pk); }

#elif defined(FASTPQ)      /* note 000003 */
#include "fastpq.h"
#define F(x) NAME(fastpq_mldsa, SET, _##x)
static unsigned cpu = -1u;
static void load(Case *c) { (void)c; if (cpu == -1u) cpu = fastpq_cpu(); }
static int keygen(Case *c) { return F(keygen)(cpu, c->pk, c->sk, c->seed); }
static int sign(Case *c, int quick) { (void)quick; return F(sign)(cpu, c->sig, c->sk, c->M + 2, 62, 0, 0, c->rnd); }
static int verify(Case *c) { return F(verify)(cpu, c->pk, c->sig, c->M + 2, 62, 0, 0); }

#elif defined(AWSLC)      /* below EVP, where rnd can be given */
#include "crypto/fipsmodule/ml_dsa/ml_dsa.h"
#define F(x) NAME(ml_dsa_, SET, _##x)
static void load(Case *c) { (void)c; }
static int keygen(Case *c) { return F(keypair_internal)(c->pk, c->sk, c->seed); }
static int sign(Case *c, int quick) { size_t n = SIG; (void)quick; return F(sign_internal)(c->sk, c->sig, &n, c->M + 2, 62, c->M, 2, c->rnd); }
static int verify(Case *c) { return F(verify_internal)(c->pk, c->sig, SIG, c->M + 2, 62, c->M, 2); }

#elif defined(OPENSSL)      /* EVP; with IMPORT each call first imports the encoded key, else the key is loaded before */
#include <openssl/evp.h>
#define TEXT2(x) #x
#define TEXT(x) TEXT2(x)
static EVP_SIGNATURE *alg; static EVP_PKEY_CTX *maker;
static EVP_PKEY *from(const char *name, uint8_t *p, size_t n, int part) { EVP_PKEY *k = 0;
  OSSL_PARAM q[] = {OSSL_PARAM_construct_octet_string(name, p, n), OSSL_PARAM_END};
  if (EVP_PKEY_fromdata_init(maker) <= 0 || EVP_PKEY_fromdata(maker, &k, part, q) <= 0) abort();
  return k; }
static void load(Case *c) {
  if (!alg) { alg = EVP_SIGNATURE_fetch(0, "ML-DSA-" TEXT(SET), 0); maker = EVP_PKEY_CTX_new_from_name(0, "ML-DSA-" TEXT(SET), 0); }
  c->key = from("seed", c->seed, 32, EVP_PKEY_KEYPAIR); }
static int keygen(Case *c) { EVP_PKEY *k = 0; size_t n; OSSL_PARAM q[] = {OSSL_PARAM_construct_octet_string("seed", c->seed, 32), OSSL_PARAM_END};
  int ok = EVP_PKEY_keygen_init(maker) > 0 && EVP_PKEY_CTX_set_params(maker, q) > 0 && EVP_PKEY_generate(maker, &k) > 0 &&
    EVP_PKEY_get_octet_string_param(k, "pub", c->pk, PK, &n) && EVP_PKEY_get_octet_string_param(k, "priv", c->sk, SK, &n);
  EVP_PKEY_free(k); return ok; }
#ifdef IMPORT
#define KEY(name, p, n, part) EVP_PKEY *k = from(name, p, n, part)
#define DROP EVP_PKEY_free(k)
#else
#define KEY(name, p, n, part) EVP_PKEY *k = c->key
#define DROP
#endif
static int sign(Case *c, int quick) { size_t n = SIG; (void)quick; KEY("priv", c->sk, SK, EVP_PKEY_KEYPAIR); EVP_PKEY_CTX *x = EVP_PKEY_CTX_new_from_pkey(0, k, 0);
  OSSL_PARAM q[] = {OSSL_PARAM_construct_octet_string("test-entropy", c->rnd, 32), OSSL_PARAM_END};
  int ok = EVP_PKEY_sign_message_init(x, alg, q) > 0 && EVP_PKEY_sign(x, c->sig, &n, c->M + 2, 62) > 0;
  EVP_PKEY_CTX_free(x); DROP; return ok; }
static int verify(Case *c) { KEY("pub", c->pk, PK, EVP_PKEY_PUBLIC_KEY); EVP_PKEY_CTX *x = EVP_PKEY_CTX_new_from_pkey(0, k, 0);
  int ok = EVP_PKEY_verify_message_init(x, alg, 0) > 0 && EVP_PKEY_verify(x, c->sig, SIG, c->M + 2, 62) == 1;
  EVP_PKEY_CTX_free(x); DROP; return ok; }
#endif

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return 1e6 * (double)t.tv_sec + 1e-3 * (double)t.tv_nsec; }
/* MHz of the core: a chain of dependent additions of two registers, one cycle each; the best of nine. */
static double clock_mhz(void) { double best = 0;
  for (int j = 0; j < 9; j++) { uint64_t x = 0, y = 3; double t = now();
    for (int i = 0; i < 100000; i++)
#ifdef __aarch64__
      __asm__ __volatile__(".rept 100\n add %0, %0, %1\n .endr" : "+r"(x) : "r"(y));
#else
      __asm__ __volatile__(".rept 100\n add %1, %0\n .endr" : "+r"(x) : "r"(y) : "cc");
#endif
    t = 1e7 / (now() - t); if (t > best) best = t; }
  return best; }
int main(int argc, char **argv) {
  int K = atoi(argv[1]), R = atoi(argv[argc - 1]); Case *c = calloc(K, sizeof *c); double *t = malloc(sizeof *t * K);
  uint64_t s = 1, h = 14695981039346656037u; static const char *const name[] = {"keygen", "sign", "quick", "verify"};
  for (int k = 0; k < K; k++) { uint8_t *p = c[k].seed;
    for (int i = 0; i < 128; i++) { s = s * 6364136223846793005u + 1442695040888963407u; p[i] = (uint8_t)(s >> 56); }
    c[k].M[0] = c[k].M[1] = 0; load(c + k); }
  printf("clock %.0f\n", clock_mhz());
  for (int op = 0; op < 4; op++) {
#ifndef QUICK
    if (op == 2) continue;
#endif
    for (int r = 0; r < R; r++) for (int k = 0; k < K; k++) {
      if (op == 1 || op == 2) memset(c[k].sig, 0, SIG);
      double a = now(); int ok = op == 0 ? keygen(c + k) : op == 3 ? verify(c + k) : sign(c + k, op == 2); a = now() - a;
      if (!r || a < t[k]) t[k] = a;
      if (!ok) { puts("failed"); return 1; } }
    printf("%s", name[op]); for (int k = 0; k < K; k++) printf(" %.2f", t[k]); puts(""); }
  for (int k = 0; k < K; k++) for (const uint8_t *p = c[k].pk; p < c[k].sig + SIG; p++) h = (h ^ *p) * 1099511628211u;
  printf("checksum %016llx\n", (unsigned long long)h);
#ifdef ENTRIES
  printf("attempts"); for (int k = 0; k < K; k++) printf(" %d", attempts(c + k)); puts("");
#endif
}
