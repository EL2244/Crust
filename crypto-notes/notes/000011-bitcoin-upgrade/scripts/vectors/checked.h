// In builds of verify.c under sanitizers, which do not look inside OpenSSL, each hashed byte is also read here,
// and each digest is written here.
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>

static void checked_update(SHA256_CTX *c, const volatile unsigned char *in, size_t n) {
  for (size_t i = 0; i < n; i++) in[i];
  SHA256_Update(c, (const void *)in, n);
}

static void checked_final(volatile unsigned char *out, SHA256_CTX *c) {
  unsigned char digest[32];
  SHA256_Final(digest, c);
  for (int i = 0; i < 32; i++) out[i] = digest[i];
}

#define SHA256_Update checked_update
#define SHA256_Final checked_final
