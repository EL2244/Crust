/* pq.h: the C interface that a plug exports. Any symbol may be missing; the harness skips the operation.
 * S is 44, 65 or 87, and K is 512, 768 or 1024. Functions return 1 on success unless stated otherwise. Handles are opaque
 * and are freed by the matching free function.
 *
 * ML-DSA  keygenS fromseedS importS freeS pkofS signS(h, m, ml, ctx, cl, rnd, sig)
 *         verifyS(pk, pl, m, ml, ctx, cl, sig, sl) prepS prepfreeS prepverifyS
 *         Libraries that store private keys as seeds have no importS. expandS(h) turns a fromseed handle into a
 *         precomputed key, for signxS and xfreeS. sign_expands_each_call marks a sign that starts from the encoded key.
 * ML-KEM  kem_keygenK(seed64 = d || z, ek, dk)
 *         kem_ekK(ek, len) kem_ekfreeK kem_encK(h, m32, ct, ss)
 *         kem_dkK(dk, len) kem_dkfreeK kem_decK(h, ct, len, ss)
 *         kem_prepK(ek, len) kem_pfreeK(h) kem_pencK(h, m32, ct, ss): precomputed encapsulation key
 *         kem_ek and kem_dk include the modulus and hash checks of FIPS 203. Libraries that store private keys as
 *         seeds have kem_dkseedK(seed64) in place of kem_dkK.
 * Optional, for libraries whose API has a direct call (otherwise the harness uses the handles):
 *         sign1S(sk, len, m, ml, ctx, cl, rnd, sig) kem_enc1K(ek, len, m32, ct, ss) kem_dec1K(dk, len, ct, cl, ss)
 *         kem_kgdecK(seed64, ek, ct, cl, ss): key generation, then decapsulation
 *         int plug_ok(void): 0 if this CPU cannot run the library
 * Flags (any exported symbol of the name): dsa_keygen_random, dsa_sign_random, kem_keygen_random and kem_enc_random mark
 * a library whose public API takes no seed, rnd or m; dsa_no_ctx one that takes no context string.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <dlfcn.h>
typedef const uint8_t *B;
typedef struct {
  char name[64];
  int n;
  void *h[4];
} Lib;
/* spec: NAME=a.so+b.so : a symbol comes from the first file that has it */
static Lib lib_open(const char *spec) {
  Lib l = {0};
  char *s = strdup(spec), *e = strchr(s, '=');
  if (e) {
    *e = 0;
    snprintf(l.name, 64, "%s", s);
    s = e + 1;
  } else
    snprintf(l.name, 64, "%s", s);
  if ((e = strchr(l.name, '@')))
    setenv("FASTPQ_CPU", e + 1, 1); /* NAME@n: the target n of this note's library, which reads it as it is loaded */
  for (char *p = strtok(s, "+"); p; p = strtok(0, "+")) {
    void *h = dlopen(p, RTLD_NOW | RTLD_LOCAL);
    if (!h) {
      puts(dlerror());
      exit(2);
    }
    l.h[l.n++] = h;
  }
  if (e)
    unsetenv("FASTPQ_CPU");
  int (*ok)(void) = dlsym(l.h[0], "plug_ok");
  if (ok && !ok()) {
    printf("# not on this CPU: %s\n", l.name);
    l.n = 0;
  }
  return l;
}
static void *sym(Lib *l, const char *n, int s) {
  char b[64];
  if (s)
    sprintf(b, "%s%d", n, s);
  else
    sprintf(b, "%s", n);
  for (int i = 0; i < l->n; i++) {
    void *p = dlsym(l->h[i], b);
    if (p)
      return p;
  }
  return 0;
}
typedef struct {
  int s;
  size_t pk, sk, sg;
  int (*keygen)(B, uint8_t *, uint8_t *);
  void *(*fromseed)(B);
  void *(*import)(B, size_t);
  void (*fr)(void *);
  void (*pkof)(void *, uint8_t *);
  int (*sign)(void *, B, size_t, B, size_t, B, uint8_t *);
  int (*verify)(B, size_t, B, size_t, B, size_t, B, size_t);
  void *(*prep)(B, size_t);
  void (*pfree)(void *);
  int (*pverify)(void *, B, size_t, B, size_t, B, size_t);
  void *(*expand)(void *);
  void (*xfree)(void *);
  int (*signx)(void *, B, size_t, B, size_t, B, uint8_t *);
  void *oneoff;
  void *(*fromseedx)(B);
  int (*sign1)(B, size_t, B, size_t, B, size_t, B, uint8_t *);
  void *krand, *srand, *noctx;
} DSA;
static DSA dsa_of(Lib *l, int s) {
  DSA d = {s,
           s == 44   ? 1312
           : s == 65 ? 1952
                     : 2592,
           s == 44   ? 2560
           : s == 65 ? 4032
                     : 4896,
           s == 44   ? 2420
           : s == 65 ? 3309
                     : 4627,
           sym(l, "keygen", s),
           sym(l, "fromseed", s),
           sym(l, "import", s),
           sym(l, "free", s),
           sym(l, "pkof", s),
           sym(l, "sign", s),
           sym(l, "verify", s),
           sym(l, "prep", s),
           sym(l, "prepfree", s),
           sym(l, "prepverify", s),
           sym(l, "expand", s),
           sym(l, "xfree", s),
           sym(l, "signx", s),
           sym(l, "sign_expands_each_call", 0),
           sym(l, "fromseedx", s),
           sym(l, "sign1", s),
           sym(l, "dsa_keygen_random", 0),
           sym(l, "dsa_sign_random", 0),
           sym(l, "dsa_no_ctx", 0)};
  return d;
}
typedef struct {
  int k;
  size_t ek, dk, ct;
  int (*keygen)(B, uint8_t *, uint8_t *);
  void *(*iek)(B, size_t);
  void (*ekfree)(void *);
  int (*enc)(void *, B, uint8_t *, uint8_t *);
  void *(*idk)(B, size_t);
  void (*dkfree)(void *);
  int (*dec)(void *, B, size_t, uint8_t *);
  void *(*dkseed)(B);
  void *(*prep)(B, size_t);
  void (*pfree)(void *);
  int (*penc)(void *, B, uint8_t *, uint8_t *);
  int (*enc1)(B, size_t, B, uint8_t *, uint8_t *);
  int (*dec1)(B, size_t, B, size_t, uint8_t *);
  int (*kgdec)(B, uint8_t *, B, size_t, uint8_t *);
  void *krand, *erand;
} KEM;
static KEM kem_of(Lib *l, int k) {
  KEM m = {k,
           k == 512   ? 800
           : k == 768 ? 1184
                      : 1568,
           k == 512   ? 1632
           : k == 768 ? 2400
                      : 3168,
           k == 512   ? 768
           : k == 768 ? 1088
                      : 1568,
           sym(l, "kem_keygen", k),
           sym(l, "kem_ek", k),
           sym(l, "kem_ekfree", k),
           sym(l, "kem_enc", k),
           sym(l, "kem_dk", k),
           sym(l, "kem_dkfree", k),
           sym(l, "kem_dec", k),
           sym(l, "kem_dkseed", k),
           sym(l, "kem_prep", k),
           sym(l, "kem_pfree", k),
           sym(l, "kem_penc", k),
           sym(l, "kem_enc1", k),
           sym(l, "kem_dec1", k),
           sym(l, "kem_kgdec", k),
           sym(l, "kem_keygen_random", 0),
           sym(l, "kem_enc_random", 0)};
  return m;
}
