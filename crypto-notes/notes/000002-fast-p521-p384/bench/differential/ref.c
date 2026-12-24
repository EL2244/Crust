/* The reference calls, on AWS-LC. 0 is success. */
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/ecdh.h>
#include <openssl/ecdsa.h>
#include <openssl/err.h>
#include <openssl/obj_mac.h>
#include <string.h>
#define API __attribute__((visibility("default")))
static EC_GROUP *groups[2];
static BN_CTX *ctx;
#define G \
    const EC_GROUP *g = group(bits); \
    int size = (bits + 7) / 8; \
    (void)size
static const EC_GROUP *group(int bits) {
    if (!ctx) ctx = BN_CTX_new(), groups[0] = EC_GROUP_new_by_curve_name(NID_secp384r1), groups[1] = EC_GROUP_new_by_curve_name(NID_secp521r1);
    return groups[bits == 521];
}
API const char *ref_version(void) { return OpenSSL_version(OPENSSL_VERSION); }
static EC_KEY *private(int bits, const uint8_t *d) {
    G;
    BIGNUM *x = BN_bin2bn(d, size, 0);
    EC_KEY *k = EC_KEY_new();
    int ok = EC_KEY_set_group(k, g);
    ok = ok && EC_KEY_set_private_key(k, x);
    BN_free(x);
    if (!ok) EC_KEY_free(k), ERR_clear_error();
    return ok ? k : 0;
}
static EC_POINT *point(int bits, const uint8_t *xy) {
    G;
    uint8_t b[133] = {4};
    memcpy(b + 1, xy, 2 * size);
    EC_POINT *q = EC_POINT_new(g);
    if (EC_POINT_oct2point(g, q, b, 1 + 2 * size, ctx)) return q;
    EC_POINT_free(q), ERR_clear_error();
    return 0;
}
API int ref_point(int bits, const uint8_t *xy) {
    EC_POINT *q = point(bits, xy);
    EC_POINT_free(q);
    return !q;
}
API int ref_public(int bits, uint8_t *out, const uint8_t *d) {
    G;
    EC_KEY *k = private(bits, d);
    if (!k) return 1;
    uint8_t b[133];
    EC_POINT *q = EC_POINT_new(g);
    int ok = EC_POINT_mul(g, q, EC_KEY_get0_private_key(k), 0, 0, ctx) &&
             EC_POINT_point2oct(g, q, POINT_CONVERSION_UNCOMPRESSED, b, 133, ctx) == (size_t)(1 + 2 * size);
    if (ok) memcpy(out, b + 1, 2 * size);
    EC_POINT_free(q), EC_KEY_free(k);
    return !ok;
}
API int ref_ecdh(int bits, uint8_t *out, const uint8_t *d, const uint8_t *xy) {
    G;
    EC_KEY *k = private(bits, d);
    EC_POINT *q = point(bits, xy);
    int ok = k && q && ECDH_compute_key(out, size, q, k, 0) == size;
    EC_POINT_free(q), EC_KEY_free(k), ERR_clear_error();
    return !ok;
}
API int ref_sign(int bits, uint8_t *out, const uint8_t *d, const uint8_t *nonce, const uint8_t *e, size_t length) {
    G;
    EC_KEY *k = private(bits, d);
    if (!k) return 1;
    ECDSA_SIG *s = 0;
    s = ECDSA_sign_with_nonce_and_leak_private_key_for_testing(e, length, k, nonce, size);
    if (s) BN_bn2binpad(ECDSA_SIG_get0_r(s), out, size), BN_bn2binpad(ECDSA_SIG_get0_s(s), out + size, size);
    ECDSA_SIG_free(s), EC_KEY_free(k), ERR_clear_error();
    return !s;
}
API int ref_verify(int bits, const uint8_t *xy, const uint8_t *e, size_t length, const uint8_t *rs) {
    G;
    EC_POINT *q = point(bits, xy);
    EC_KEY *k = EC_KEY_new();
    ECDSA_SIG *s = ECDSA_SIG_new();
    ECDSA_SIG_set0(s, BN_bin2bn(rs, size, 0), BN_bin2bn(rs + size, size, 0));
    int ok = q && EC_KEY_set_group(k, g) && EC_KEY_set_public_key(k, q) && ECDSA_do_verify(e, length, s, k) == 1;
    ECDSA_SIG_free(s), EC_KEY_free(k), EC_POINT_free(q), ERR_clear_error();
    return !ok;
}

static int out_point(int bits, uint8_t *out, EC_POINT *q) {
    G;
    uint8_t b[133];
    int ok = EC_POINT_point2oct(g, q, POINT_CONVERSION_UNCOMPRESSED, b, 133, ctx) == (size_t)(1 + 2 * size);
    if (ok) memcpy(out, b + 1, 2 * size);
    ERR_clear_error();
    return !ok;
}
API int ref_mul(int bits, uint8_t *out, const uint8_t *d, const uint8_t *xy) {
    G;
    EC_KEY *k = private(bits, d);
    EC_POINT *q = point(bits, xy), *r = EC_POINT_new(g);
    int bad = !(k && q && EC_POINT_mul(g, r, 0, q, EC_KEY_get0_private_key(k), ctx)) || out_point(bits, out, r);
    EC_POINT_free(q), EC_POINT_free(r), EC_KEY_free(k), ERR_clear_error();
    return bad;
}
API int ref_lift(int bits, uint8_t *out, const uint8_t *c) {
    G;
    if (c[0] != 2 && c[0] != 3) return 1;
    EC_POINT *q = EC_POINT_new(g);
    int bad = !EC_POINT_oct2point(g, q, c, 1 + size, ctx) || out_point(bits, out, q);
    EC_POINT_free(q), ERR_clear_error();
    return bad;
}
API int ref_claim(int bits, const uint8_t *c) {
    G;
    EC_POINT *A = point(bits, c), *R = point(bits, c + 2 * size), *l = EC_POINT_new(g), *r = EC_POINT_new(g);
    BIGNUM *s = BN_bin2bn(c + 4 * size, size, 0), *h = BN_bin2bn(c + 5 * size, size, 0);
    const BIGNUM *n = EC_GROUP_get0_order(g);
    int ok = A && R && BN_cmp(s, n) < 0 && BN_cmp(h, n) < 0;
    if (ok) {
        BN_sub(h, n, h);
        BN_nnmod(h, h, n, ctx);
        ok = EC_POINT_mul(g, l, s, 0, 0, ctx) && EC_POINT_mul(g, r, 0, A, h, ctx) && EC_POINT_add(g, l, l, r, ctx) && !EC_POINT_cmp(g, l, R, ctx);
    }
    EC_POINT_free(A), EC_POINT_free(R), EC_POINT_free(l), EC_POINT_free(r), BN_free(s), BN_free(h), ERR_clear_error();
    return !ok;
}
