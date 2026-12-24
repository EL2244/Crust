/* OpenSSL (3.5 or later) at the set SET of the environment, behind lines of hex: keygen SEED | sign SEED M' RND | pure SEED CTX M RND | det SEED CTX M
   | signmu SEED MU RND | signsk SK M' RND | vpure PK CTX M SIG. "-" is the empty string; a failure prints "-". With the argument N: the checksums of ../many.c. */
#include <openssl/evp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { unsigned char *p; size_t n; } B;
static B hex(const char *s) { B b = {malloc(strlen(s) / 2 + 1), 0}; if (strcmp(s, "-")) for (; s[0] && s[1]; s += 2) { unsigned v; sscanf(s, "%2x", &v); b.p[b.n++] = (unsigned char)v; } return b; }
static void out(const unsigned char *p, size_t n) { if (!n) putchar('-'); for (size_t i = 0; i < n; i++) printf("%02x", p[i]); }
static char ALG[16];
static EVP_PKEY *key(const char *name, B b, int sel) { EVP_PKEY *k = 0; EVP_PKEY_CTX *c = EVP_PKEY_CTX_new_from_name(0, ALG, 0);
  OSSL_PARAM p[] = {OSSL_PARAM_construct_octet_string(name, b.p, b.n), OSSL_PARAM_END};
  if (EVP_PKEY_fromdata_init(c) <= 0 || EVP_PKEY_fromdata(c, &k, sel, p) <= 0) k = 0;
  EVP_PKEY_CTX_free(c); return k; }
static EVP_SIGNATURE *alg;
static int zero = 0, one = 1;
/* mode 0: raw M', 1: with a context, 2: mu; an empty rnd: deterministic */
static size_t sign(EVP_PKEY *k, int mode, B ctx, B m, B rnd, unsigned char *s) { OSSL_PARAM p[5], *q = p; size_t n = 4627;
  if (mode == 0) *q++ = OSSL_PARAM_construct_int("message-encoding", &zero);
  if (mode == 1) *q++ = OSSL_PARAM_construct_octet_string("context-string", ctx.p, ctx.n);
  if (mode == 2) *q++ = OSSL_PARAM_construct_int("mu", &one);
  if (rnd.n) *q++ = OSSL_PARAM_construct_octet_string("test-entropy", rnd.p, rnd.n); else *q++ = OSSL_PARAM_construct_int("deterministic", &one);
  *q = OSSL_PARAM_construct_end();
  EVP_PKEY_CTX *c = EVP_PKEY_CTX_new_from_pkey(0, k, 0);
  if (EVP_PKEY_sign_message_init(c, alg, p) <= 0 || EVP_PKEY_sign(c, s, &n, m.p, m.n) <= 0) n = 0;
  EVP_PKEY_CTX_free(c); return n; }
static int verify(EVP_PKEY *k, B ctx, B m, B s) { OSSL_PARAM p[2] = {OSSL_PARAM_construct_octet_string("context-string", ctx.p, ctx.n), OSSL_PARAM_END};
  EVP_PKEY_CTX *c = EVP_PKEY_CTX_new_from_pkey(0, k, 0);
  int r = EVP_PKEY_verify_message_init(c, alg, p) > 0 && EVP_PKEY_verify(c, s.p, s.n, m.p, m.n) == 1; EVP_PKEY_CTX_free(c); return r; }
int main(int ac, char **av) { snprintf(ALG, 16, "ML-DSA-%s", getenv("SET")); alg = EVP_SIGNATURE_fetch(0, ALG, 0); static unsigned char s[4627], pk[2592], sk[4896]; B e = {(unsigned char *)"", 0};
  if (ac > 1) { unsigned char x[32] = {0}, m[32] = {0}; B X = {x, 32}, M = {m, 32}; EVP_PKEY *k = 0;
    for (int i = 0; i < atoi(av[1]); i++) { memcpy(m, &i, sizeof i); if (i % 20 == 0) { EVP_PKEY_free(k); memcpy(x, &i, sizeof i); k = key("seed", X, EVP_PKEY_KEYPAIR); }
      size_t n = sign(k, 1, e, M, e, s); unsigned long long h = 14695981039346656037u; for (size_t j = 0; j < n; j++) h = (h ^ s[j]) * 1099511628211u;
      printf("%016llx\n", h); }
    return 0; }
  char *l = 0; size_t cap = 0;
  while (getline(&l, &cap, stdin) > 0) { char *f[6] = {0}; int n = 0; for (char *t = strtok(l, " \n"); t && n < 6; t = strtok(0, " \n")) f[n++] = t;
    B a[5]; for (int i = 1; i < n; i++) a[i - 1] = hex(f[i]);
    int v = f[0][0] == 'v'; EVP_PKEY *k = key(v ? "pub" : !strcmp(f[0], "signsk") ? "priv" : "seed", a[0], v ? EVP_PKEY_PUBLIC_KEY : EVP_PKEY_KEYPAIR);
    if (!k) putchar(v ? '0' : '-');
    else if (!strcmp(f[0], "keygen")) { size_t x, y; EVP_PKEY_get_octet_string_param(k, "pub", pk, 2592, &x); EVP_PKEY_get_octet_string_param(k, "priv", sk, 4896, &y);
      out(pk, x); putchar(' '); out(sk, y); }
    else if (!strcmp(f[0], "sign") || !strcmp(f[0], "signsk")) out(s, sign(k, 0, e, a[1], a[2], s));
    else if (!strcmp(f[0], "pure")) out(s, sign(k, 1, a[1], a[2], a[3], s));
    else if (!strcmp(f[0], "det")) out(s, sign(k, 1, a[1], a[2], e, s));
    else if (!strcmp(f[0], "signmu")) out(s, sign(k, 2, e, a[1], a[2], s));
    else printf("%d", verify(k, a[1], a[2], a[3]));
    putchar('\n'); fflush(stdout); EVP_PKEY_free(k); for (int i = 1; i < n; i++) free(a[i - 1].p); }
  return 0; }
