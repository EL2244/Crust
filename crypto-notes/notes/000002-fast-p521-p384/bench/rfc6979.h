#include <openssl/crypto.h>
#include <openssl/digest.h>
#include <openssl/hmac.h>
#include <stdint.h>
#include <string.h>

/* The first candidate of RFC 6979 (section 3.2), by AWS-LC's HMAC.  The digest has the length of the hash;
 * one that is not below the order (P-384, never at random) would have to be reduced first. */
static int rfc6979(uint8_t *k, const uint8_t *d, const uint8_t *digest, size_t len)
{
    size_t H = len == 66 ? 64 : 48;
    const EVP_MD *md = len == 66 ? EVP_sha512() : EVP_sha384();
    uint8_t key[64] = {0}, v[64], z[66] = {0}, t[128];
    HMAC_CTX c;
    memset(v, 1, H), memcpy(z + len - H, digest, H);
    HMAC_CTX_init(&c), HMAC_Init_ex(&c, key, H, md, NULL);
    for (uint8_t round = 0; round < 2; round++) {
        HMAC_Update(&c, v, H), HMAC_Update(&c, &round, 1), HMAC_Update(&c, d, len), HMAC_Update(&c, z, len);
        HMAC_Final(&c, key, NULL);
        HMAC_Init_ex(&c, key, H, md, NULL), HMAC_Update(&c, v, H), HMAC_Final(&c, v, NULL);
        HMAC_Init_ex(&c, NULL, 0, NULL, NULL);
    }
    HMAC_Update(&c, v, H), HMAC_Final(&c, t, NULL);
    if (len == 66) { /* the first 521 bits of two blocks */
        HMAC_Init_ex(&c, NULL, 0, NULL, NULL), HMAC_Update(&c, t, H), HMAC_Final(&c, t + H, NULL);
        k[0] = t[0] >> 7;
        for (size_t i = 1; i < len; i++)
            k[i] = t[i - 1] << 1 | t[i] >> 7;
    } else {
        memcpy(k, t, len);
    }
    HMAC_CTX_cleanup(&c);
    explicit_bzero(key, H), explicit_bzero(v, H), explicit_bzero(t, sizeof t);
    return 0;
}
