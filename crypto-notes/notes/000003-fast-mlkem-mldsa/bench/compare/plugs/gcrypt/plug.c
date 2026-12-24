/* libgcrypt plug. -DSHIPPED: default generator and a secure-memory pool. */
#include <gcrypt.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef const uint8_t *B;
__attribute__((constructor)) static void init(void) {
#ifdef SHIPPED
  gcry_check_version(0);
  gcry_control(GCRYCTL_DISABLE_SECMEM_WARN);
  gcry_control(GCRYCTL_INIT_SECMEM, 32768, 0);
  gcry_control(GCRYCTL_AUTO_EXPAND_SECMEM, 32768, 0);
  gcry_control(GCRYCTL_INITIALIZATION_FINISHED, 0);
  {
    char b[8];
    gcry_randomize(b, 8, GCRY_STRONG_RANDOM);
  } /* the pool is live, as in any process that has drawn random bytes */
#else
  gcry_control(GCRYCTL_SET_PREFERRED_RNG_TYPE, GCRY_RNG_TYPE_SYSTEM);
  gcry_check_version(0);
  gcry_control(GCRYCTL_DISABLE_SECMEM, 0);
  gcry_control(GCRYCTL_INITIALIZATION_FINISHED, 0);
#endif
}
/* ML-DSA */
int sign_expands_each_call = 1;
static void *fromseed(const char *a, B seed) {
  gcry_sexp_t g, k = 0;
  if (gcry_sexp_build(&g, 0, "(genkey(%s(S%b)))", a, 32, seed))
    return 0;
  gcry_pk_genkey(&k, g);
  gcry_sexp_release(g);
  return k;
}
static int bytes(gcry_sexp_t s, const char *t, uint8_t *o, size_t n) {
  size_t l;
  gcry_sexp_t q = gcry_sexp_find_token(s, t, 1);
  const char *p = q ? gcry_sexp_nth_data(q, 1, &l) : 0;
  int ok = p && l == n;
  if (ok)
    memcpy(o, p, n);
  gcry_sexp_release(q);
  return ok;
}
static void *dk(const char *f, const char *a, B k, size_t l, size_t n) {
  gcry_sexp_t s;
  return l != n || gcry_sexp_build(&s, 0, f, a, (int)l, k) ? 0 : s;
}
static gcry_sexp_t dm(B m, size_t ml, B cx, size_t cl, B rnd) {
  gcry_sexp_t s;
  int e;
  uint8_t st[1024], *p = st;
  size_t l = 2 + cl + ml;
  if (cl > 255)
    return 0;
  if (l > sizeof st)
    p = malloc(l);
  p[0] = 0;
  p[1] = cl;
  memcpy(p + 2, cx, cl);
  memcpy(p + 2 + cl, m, ml); /* M' of FIPS 204: an S-expression cannot carry an empty context or message */
  e = rnd ? gcry_sexp_build(&s, 0, "(data(flags no-prefix)(value%b)(random-override%b))", (int)l, p, 32, rnd)
          : gcry_sexp_build(&s, 0, "(data(flags no-prefix)(value%b))", (int)l, p);
  if (p != st)
    free(p);
  return e ? 0 : s;
}
static int dsign(void *k, B m, size_t ml, B cx, size_t cl, B rnd, uint8_t *sig, size_t sg) {
  gcry_sexp_t d = dm(m, ml, cx, cl, rnd), s = 0;
  int ok = k && d && !gcry_pk_sign(&s, d, k) && bytes(s, "s", sig, sg);
  gcry_sexp_release(d);
  gcry_sexp_release(s);
  return ok;
}
static int dver(const char *a, void *k, B m, size_t ml, B cx, size_t cl, B sig, size_t sl, size_t sg) {
  gcry_sexp_t d = dm(m, ml, cx, cl, 0), s = dk("(sig-val(%s(s%b)))", a, sig, sl, sg);
  int ok = k && d && s && !gcry_pk_verify(s, d, k);
  gcry_sexp_release(d);
  gcry_sexp_release(s);
  return ok;
}
#define SK "(private-key(%s(s%b)))"
#define PK "(public-key(%s(p%b)))"
#define DSA(S, a, pl, sl, sg)                                                                                          \
  void *fromseed##S(B s) { return fromseed(a, s); }                                                                    \
  void free##S(void *h) { gcry_sexp_release(h); }                                                                      \
  int keygen##S(B s, uint8_t *pk, uint8_t *sk) {                                                                       \
    void *k = fromseed(a, s);                                                                                          \
    int ok = k && bytes(k, "p", pk, pl) && bytes(k, "s", sk, sl);                                                      \
    gcry_sexp_release(k);                                                                                              \
    return ok;                                                                                                         \
  }                                                                                                                    \
  void *import##S(B sk, size_t l) { return dk(SK, a, sk, l, sl); }                                                     \
  void pkof##S(void *h, uint8_t *o) { bytes(h, "p", o, pl); }                                                          \
  int sign##S(void *h, B m, size_t ml, B cx, size_t cl, B r, uint8_t *s) { return dsign(h, m, ml, cx, cl, r, s, sg); } \
  int sign1##S(B sk, size_t l, B m, size_t ml, B cx, size_t cl, B r, uint8_t *s) {                                     \
    void *k = dk(SK, a, sk, l, sl);                                                                                    \
    int ok = dsign(k, m, ml, cx, cl, r, s, sg);                                                                        \
    gcry_sexp_release(k);                                                                                              \
    return ok;                                                                                                         \
  }                                                                                                                    \
  void *prep##S(B pk, size_t l) { return dk(PK, a, pk, l, pl); }                                                       \
  void prepfree##S(void *h) { gcry_sexp_release(h); }                                                                  \
  int prepverify##S(void *h, B m, size_t ml, B cx, size_t cl, B s, size_t l) {                                         \
    return dver(a, h, m, ml, cx, cl, s, l, sg);                                                                        \
  }                                                                                                                    \
  int verify##S(B pk, size_t p, B m, size_t ml, B cx, size_t cl, B s, size_t l) {                                      \
    void *k = dk(PK, a, pk, p, pl);                                                                                    \
    int ok = dver(a, k, m, ml, cx, cl, s, l, sg);                                                                      \
    gcry_sexp_release(k);                                                                                              \
    return ok;                                                                                                         \
  }
DSA(44, "dilithium2", 1312, 2560, 2420)
DSA(65, "dilithium3", 1952, 4032, 3309) DSA(87, "dilithium5", 2592, 4896, 4627)
    /* ---- ML-KEM ---- */
    static void *cp(B p, size_t l, size_t n) {
  return l == n ? memcpy(malloc(n), p, n) : 0;
}
#define KEM(K, el, dl, cl)                                                                                             \
  int kem_keygen##K(B s, uint8_t *ek, uint8_t *d) {                                                                    \
    return !gcry_kem_genkey(GCRY_KEM_MLKEM##K, ek, el, d, dl, s, 64);                                                  \
  }                                                                                                                    \
  int kem_enc1##K(B ek, size_t l, B m, uint8_t *ct, uint8_t *ss) {                                                     \
    return l == el && !gcry_kem_encap(GCRY_KEM_MLKEM##K, ek, el, ct, cl, ss, 32, m, 32);                               \
  }                                                                                                                    \
  int kem_dec1##K(B d, size_t l, B ct, size_t c, uint8_t *ss) {                                                        \
    return l == dl && c == cl && !gcry_kem_decap(GCRY_KEM_MLKEM##K, d, dl, ct, cl, ss, 32, 0, 0);                      \
  }                                                                                                                    \
  void *kem_ek##K(B p, size_t l) { return cp(p, l, el); }                                                              \
  void kem_ekfree##K(void *h) { free(h); }                                                                             \
  void *kem_dk##K(B p, size_t l) { return cp(p, l, dl); }                                                              \
  void kem_dkfree##K(void *h) { free(h); }                                                                             \
  int kem_enc##K(void *h, B m, uint8_t *ct, uint8_t *ss) { return kem_enc1##K(h, el, m, ct, ss); }                     \
  int kem_dec##K(void *h, B ct, size_t c, uint8_t *ss) { return kem_dec1##K(h, dl, ct, c, ss); }                       \
  int kem_kgdec##K(B s, uint8_t *ek, B ct, size_t c, uint8_t *ss) {                                                    \
    uint8_t d[dl];                                                                                                     \
    return kem_keygen##K(s, ek, d) && kem_dec1##K(d, dl, ct, c, ss);                                                   \
  }
KEM(512, 800, 1632, 768) KEM(768, 1184, 2400, 1088) KEM(1024, 1568, 3168, 1568)
