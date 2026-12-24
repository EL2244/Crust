/* OpenSSL 3.5+ behind the pq.h ABI. One thread at a time.
 * PQ_EVP=1: EVP_PKEY for ML-KEM and ML-DSA
 * (default: the provider's dispatch table).
 * PCT=1 keeps the pairwise test on ML-KEM private key import. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <string.h>
#include <stdint.h>
#include <stdlib.h>
#include <openssl/evp.h>
#include <openssl/err.h>
#include <openssl/provider.h>
#include <openssl/core_names.h>
#include <openssl/core_dispatch.h>
#include <openssl/params.h>
#include <openssl/param_build.h>
typedef const uint8_t *B;
#define OCT(k, p, n) OSSL_PARAM_octet_string(k, (void *)(p), n)
static OSSL_PROVIDER *prov;
static void init(void) {
  if (prov)
    return;
  OPENSSL_init_crypto(OPENSSL_INIT_NO_LOAD_CONFIG | OPENSSL_INIT_NO_ATEXIT, 0);
  prov = OSSL_PROVIDER_load(0, "default");
#if !PCT
  OSSL_PROVIDER_add_conf_parameter(prov, OSSL_PKEY_PARAM_ML_KEM_IMPORT_PCT_TYPE, "none");
#endif
}
#ifdef __aarch64__
#include <sys/auxv.h>
#endif
int plug_ok(void) {
#if defined __AVX512VBMI2__
  return __builtin_cpu_supports("avx512vbmi2");
#elif defined __AVX512F__
  return __builtin_cpu_supports("avx512vl");
#elif defined __AVX2__
  return __builtin_cpu_supports("avx2");
#elif defined __ARM_FEATURE_SVE2
  return !!(getauxval(AT_HWCAP2) & HWCAP2_SVE2);
#elif defined __ARM_FEATURE_SVE
  return !!(getauxval(AT_HWCAP) & HWCAP_SVE);
#else
  return 1;
#endif
}
static int fail(void) {
  ERR_clear_error();
  return 0;
}

    /* ---------- ML-KEM and ML-DSA ---------- */
    enum {
      SIGN,
      VERIFY,
      ENC,
      DEC
    };
typedef struct {
  const char *name;
  size_t pk, sk, out;
  int kem, up;
#if PQ_EVP
  EVP_PKEY_CTX *gen, *imp;
  EVP_SIGNATURE *sa;
#else
  const OSSL_DISPATCH *km, *op;
  void *pc, *gen, *x;
  OSSL_FUNC_keymgmt_new_fn *knew;
  OSSL_FUNC_keymgmt_free_fn *kfree;
  OSSL_FUNC_keymgmt_import_fn *kimp;
  OSSL_FUNC_keymgmt_gen_fn *kgen;
  OSSL_FUNC_keymgmt_gen_set_params_fn *kgs;
  OSSL_FUNC_keymgmt_get_params_fn *kget;
  int (*ini[4])(void *, void *, const OSSL_PARAM *);
  OSSL_FUNC_signature_sign_fn *sign;
  OSSL_FUNC_signature_verify_fn *ver;
  OSSL_FUNC_kem_encapsulate_fn *enc;
  OSSL_FUNC_kem_decapsulate_fn *dec;
#endif
} A;
static A D44 = {"ML-DSA-44", 1312, 2560, 2420}, D65 = {"ML-DSA-65", 1952, 4032, 3309},
         D87 = {"ML-DSA-87", 2592, 4896, 4627}, K512 = {"ML-KEM-512", 800, 1632, 768, 1},
         K768 = {"ML-KEM-768", 1184, 2400, 1088, 1}, K1024 = {"ML-KEM-1024", 1568, 3168, 1568, 1};
#define SP(cx, cl, rnd) OSSL_PARAM q[] = {OCT("context-string", cx, cl), OCT("test-entropy", rnd, 32), OSSL_PARAM_END}
#define VP(cx, cl) OSSL_PARAM q[] = {OCT("context-string", cx, cl), OSSL_PARAM_END}
#if PQ_EVP
typedef struct {
  EVP_PKEY *k;
  EVP_PKEY_CTX *x;
} K;
static A *up(A *a) {
  if (a->up)
    return a;
  init();
  a->up = 1;
  a->gen = EVP_PKEY_CTX_new_from_name(0, a->name, 0);
  EVP_PKEY_keygen_init(a->gen);
  a->imp = EVP_PKEY_CTX_new_from_name(0, a->name, 0);
  EVP_PKEY_fromdata_init(a->imp);
  if (!a->kem)
    a->sa = EVP_SIGNATURE_fetch(0, a->name, 0);
  return a;
}
static K *wrap(EVP_PKEY *k) {
  if (!k) {
    fail();
    return 0;
  }
  K *h = malloc(sizeof *h);
  h->k = k;
  h->x = 0;
  return h;
}
static void kfree(A *a, K *h) {
  EVP_PKEY_CTX_free(h->x);
  EVP_PKEY_free(h->k);
  free(h);
}
static K *gen(A *a, B s) {
  OSSL_PARAM q[] = {OCT("seed", s, a->kem ? 64 : 32), OSSL_PARAM_END};
  EVP_PKEY *k = 0;
  if (EVP_PKEY_CTX_set_params(a->gen, q) > 0)
    EVP_PKEY_generate(a->gen, &k);
  return wrap(k);
}
static K *imp(A *a, int prv, B p, size_t l) {
  OSSL_PARAM q[] = {OCT(prv ? "priv" : "pub", p, l), OSSL_PARAM_END};
  EVP_PKEY *k = 0;
  if (l)
    EVP_PKEY_fromdata(a->imp, &k, prv ? EVP_PKEY_KEYPAIR : EVP_PKEY_PUBLIC_KEY, q);
  return wrap(k);
}
static int get(A *a, K *h, OSSL_PARAM *q) { return EVP_PKEY_get_params(h->k, q); }
/* the key's context is made at its first use and kept */
static int ready(A *a, K *h, int op, const OSSL_PARAM *q) {
  if (h->x)
    return !q || EVP_PKEY_CTX_set_params(h->x, q) > 0;
  h->x = EVP_PKEY_CTX_new_from_pkey(0, h->k, 0);
  return (op == SIGN     ? EVP_PKEY_sign_message_init(h->x, a->sa, q)
          : op == VERIFY ? EVP_PKEY_verify_message_init(h->x, a->sa, q)
          : op == ENC    ? EVP_PKEY_encapsulate_init(h->x, q)
                         : EVP_PKEY_decapsulate_init(h->x, q)) > 0;
}
static int dsign(A *a, K *h, B m, size_t ml, B cx, size_t cl, B rnd, uint8_t *o) {
  SP(cx, cl, rnd);
  size_t l = a->out;
  return ready(a, h, SIGN, q) && EVP_PKEY_sign(h->x, o, &l, m, ml) > 0 ? 1 : fail();
}
static int dver(A *a, K *h, B m, size_t ml, B cx, size_t cl, B s, size_t sl) {
  VP(cx, cl);
  return ready(a, h, VERIFY, q) && EVP_PKEY_verify(h->x, s, sl, m, ml) == 1 ? 1 : fail();
}
static int kenc(A *a, K *h, B m, uint8_t *ct, uint8_t *ss) {
  OSSL_PARAM q[] = {OCT("ikme", m, 32), OSSL_PARAM_END};
  size_t l = a->out, n = 32;
  return ready(a, h, ENC, q) && EVP_PKEY_encapsulate(h->x, ct, &l, ss, &n) > 0 ? 1 : fail();
}
static int kdec(A *a, K *h, B ct, size_t cl, uint8_t *ss) {
  size_t n = 32;
  return ready(a, h, DEC, 0) && EVP_PKEY_decapsulate(h->x, ss, &n, ct, cl) > 0 ? 1 : fail();
}
#else
typedef void K;
static const OSSL_DISPATCH *alg(int op, const char *n) {
  int nc;
  size_t l = strlen(n);
  for (const OSSL_ALGORITHM *p = OSSL_PROVIDER_query_operation(prov, op, &nc); p->algorithm_names; p++)
    if (!strncmp(p->algorithm_names, n, l) && (p->algorithm_names[l] == ':' || !p->algorithm_names[l]))
      return p->implementation;
  abort();
}
static void *fn(const OSSL_DISPATCH *d, int id) {
  for (; d->function_id; d++)
    if (d->function_id == id)
      return (void *)d->function;
  abort();
}
static A *up(A *a) {
  if (a->up)
    return a;
  init();
  a->up = 1;
  a->pc = OSSL_PROVIDER_get0_provider_ctx(prov);
  const OSSL_DISPATCH *k = alg(OSSL_OP_KEYMGMT, a->name), *o = alg(a->kem ? OSSL_OP_KEM : OSSL_OP_SIGNATURE, a->name);
  a->knew = fn(k, OSSL_FUNC_KEYMGMT_NEW);
  a->kfree = fn(k, OSSL_FUNC_KEYMGMT_FREE);
  a->kimp = fn(k, OSSL_FUNC_KEYMGMT_IMPORT);
  a->kgen = fn(k, OSSL_FUNC_KEYMGMT_GEN);
  a->kgs = fn(k, OSSL_FUNC_KEYMGMT_GEN_SET_PARAMS);
  a->kget = fn(k, OSSL_FUNC_KEYMGMT_GET_PARAMS);
  a->gen = ((OSSL_FUNC_keymgmt_gen_init_fn *)fn(k, OSSL_FUNC_KEYMGMT_GEN_INIT))(a->pc, OSSL_KEYMGMT_SELECT_KEYPAIR, 0);
  if (a->kem) {
    a->x = ((OSSL_FUNC_kem_newctx_fn *)fn(o, OSSL_FUNC_KEM_NEWCTX))(a->pc);
    a->ini[ENC] = fn(o, OSSL_FUNC_KEM_ENCAPSULATE_INIT);
    a->ini[DEC] = fn(o, OSSL_FUNC_KEM_DECAPSULATE_INIT);
    a->enc = fn(o, OSSL_FUNC_KEM_ENCAPSULATE);
    a->dec = fn(o, OSSL_FUNC_KEM_DECAPSULATE);
  } else {
    a->x = ((OSSL_FUNC_signature_newctx_fn *)fn(o, OSSL_FUNC_SIGNATURE_NEWCTX))(a->pc, 0);
    a->ini[SIGN] = fn(o, OSSL_FUNC_SIGNATURE_SIGN_MESSAGE_INIT);
    a->ini[VERIFY] = fn(o, OSSL_FUNC_SIGNATURE_VERIFY_MESSAGE_INIT);
    a->sign = fn(o, OSSL_FUNC_SIGNATURE_SIGN);
    a->ver = fn(o, OSSL_FUNC_SIGNATURE_VERIFY);
  }
  return a;
}
static void kfree(A *a, K *h) { a->kfree(h); }
static K *gen(A *a, B s) {
  OSSL_PARAM q[] = {OCT("seed", s, a->kem ? 64 : 32), OSSL_PARAM_END};
  return a->kgs(a->gen, q) ? a->kgen(a->gen, 0, 0) : 0;
}
static K *imp(A *a, int prv, B p, size_t l) {
  OSSL_PARAM q[] = {OCT(prv ? "priv" : "pub", p, l), OSSL_PARAM_END};
  K *k = a->knew(a->pc);
  if (!a->kimp(k, prv ? OSSL_KEYMGMT_SELECT_KEYPAIR : OSSL_KEYMGMT_SELECT_PUBLIC_KEY, q)) {
    a->kfree(k);
    fail();
    return 0;
  }
  return k;
}
static int get(A *a, K *h, OSSL_PARAM *q) { return a->kget(h, q); }
static int dsign(A *a, K *h, B m, size_t ml, B cx, size_t cl, B rnd, uint8_t *o) {
  SP(cx, cl, rnd);
  size_t l;
  return a->ini[SIGN](a->x, h, q) && a->sign(a->x, o, &l, a->out, m, ml) ? 1 : fail();
}
static int dver(A *a, K *h, B m, size_t ml, B cx, size_t cl, B s, size_t sl) {
  VP(cx, cl);
  return a->ini[VERIFY](a->x, h, q) && a->ver(a->x, s, sl, m, ml) == 1 ? 1 : fail();
}
static int kenc(A *a, K *h, B m, uint8_t *ct, uint8_t *ss) {
  OSSL_PARAM q[] = {OCT("ikme", m, 32), OSSL_PARAM_END};
  size_t l = a->out, n = 32;
  return a->ini[ENC](a->x, h, q) && a->enc(a->x, ct, &l, ss, &n) ? 1 : fail();
}
static int kdec(A *a, K *h, B ct, size_t cl, uint8_t *ss) {
  size_t n = 32;
  return a->ini[DEC](a->x, h, 0) && a->dec(a->x, ss, &n, ct, cl) ? 1 : fail();
}
#endif
static int keygen(A *a, B s, uint8_t *pk, uint8_t *sk) {
  K *h = gen(a, s);
  if (!h)
    return 0;
  OSSL_PARAM q[] = {OCT("pub", pk, a->pk), OCT("priv", sk, a->sk), OSSL_PARAM_END};
  int r = get(a, h, q);
  kfree(a, h);
  return r;
}
static int pkof(A *a, K *h, uint8_t *pk) {
  OSSL_PARAM q[] = {OCT("pub", pk, a->pk), OSSL_PARAM_END};
  return get(a, h, q);
}
#define DSX(S)                                                                                                         \
  int keygen##S(B s, uint8_t *p, uint8_t *k) { return keygen(up(&D##S), s, p, k); }                                    \
  void *fromseed##S(B s) { return gen(up(&D##S), s); }                                                                 \
  void *import##S(B p, size_t l) { return imp(up(&D##S), 1, p, l); }                                                   \
  void free##S(void *h) { kfree(&D##S, h); }                                                                           \
  void pkof##S(void *h, uint8_t *p) { pkof(&D##S, h, p); }                                                             \
  int sign##S(void *h, B m, size_t ml, B c, size_t cl, B r, uint8_t *o) {                                              \
    return dsign(&D##S, h, m, ml, c, cl, r, o);                                                                        \
  }                                                                                                                    \
  void *prep##S(B p, size_t l) { return imp(up(&D##S), 0, p, l); }                                                     \
  void prepfree##S(void *h) { kfree(&D##S, h); }                                                                       \
  int prepverify##S(void *h, B m, size_t ml, B c, size_t cl, B s, size_t sl) {                                         \
    return dver(&D##S, h, m, ml, c, cl, s, sl);                                                                        \
  }                                                                                                                    \
  int verify##S(B p, size_t l, B m, size_t ml, B c, size_t cl, B s, size_t sl) {                                       \
    K *h = imp(up(&D##S), 0, p, l);                                                                                    \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    int r = dver(&D##S, h, m, ml, c, cl, s, sl);                                                                       \
    kfree(&D##S, h);                                                                                                   \
    return r;                                                                                                          \
  }
DSX(44)
DSX(65) DSX(87)
#define KEX(S)                                                                                                         \
  int kem_keygen##S(B s, uint8_t *p, uint8_t *k) { return keygen(up(&K##S), s, p, k); }                                \
  void *kem_ek##S(B p, size_t l) { return imp(up(&K##S), 0, p, l); }                                                   \
  void kem_ekfree##S(void *h) { kfree(&K##S, h); }                                                                     \
  int kem_enc##S(void *h, B m, uint8_t *c, uint8_t *s) { return kenc(&K##S, h, m, c, s); }                             \
  void *kem_prep##S(B p, size_t l) { return imp(up(&K##S), 0, p, l); }                                                 \
  void kem_pfree##S(void *h) { kfree(&K##S, h); }                                                                      \
  int kem_penc##S(void *h, B m, uint8_t *c, uint8_t *s) { return kenc(&K##S, h, m, c, s); }                            \
  void *kem_dk##S(B p, size_t l) { return imp(up(&K##S), 1, p, l); }                                                   \
  void kem_dkfree##S(void *h) { kfree(&K##S, h); }                                                                     \
  int kem_dec##S(void *h, B c, size_t l, uint8_t *s) { return kdec(&K##S, h, c, l, s); }                               \
  int kem_kgdec##S(B d, uint8_t *e, B c, size_t l, uint8_t *s) {                                                       \
    K *h = gen(up(&K##S), d);                                                                                          \
    if (!h)                                                                                                            \
      return 0;                                                                                                        \
    int r = pkof(&K##S, h, e) && kdec(&K##S, h, c, l, s);                                                              \
    kfree(&K##S, h);                                                                                                   \
    return r;                                                                                                          \
  }
    KEX(512) KEX(768) KEX(1024)
