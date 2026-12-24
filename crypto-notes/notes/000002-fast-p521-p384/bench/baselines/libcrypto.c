/* Adapter for the libraries with OpenSSL's interface: AWS-LC, BoringSSL, OpenSSL.
 * It uses the EC_KEY level calls, which all three have and which add least
 * overhead.  Built once per library, with -DNAME and -DOPTIONS. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <openssl/ec.h>
#include <openssl/ecdh.h>
#include <openssl/ecdsa.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../adapter.h"

#ifdef OPENSSL_IS_AWSLC
#include <openssl/curve25519.h>
#include "crypto/fipsmodule/ec/internal.h"
#include "third_party/s2n-bignum/s2n-bignum_aws-lc.h"
#endif

struct item { BIGNUM *k, *a, *b; EC_POINT *P; EC_KEY *d_key, *k_key, *Q_key; ECDSA_SIG *sig; };
struct state {
    const struct bench_input *in;
    size_t n, len, out_len;
    unsigned chain;
    EC_GROUP *group;
    BN_CTX *ctx;
    EC_POINT *R;
    struct item *item;
    ECDSA_SIG *sig;
    EC_KEY *key;
    uint64_t (*fe)[2][9], x[9];
    uint8_t out[1 + 3 * BENCH_MAX];
};

static EC_KEY *key(struct state *s, const uint8_t *secret, const uint8_t *point)
{
    EC_KEY *key = EC_KEY_new();
    EC_KEY_set_group(key, s->group);
    if (secret) {
        BIGNUM *d = BN_bin2bn(secret, s->len, NULL);
        EC_KEY_set_private_key(key, d);
        BN_free(d);
    }
    if (point && point[0] && EC_POINT_oct2point(s->group, s->R, point, 1 + 2 * s->len, s->ctx))
        EC_KEY_set_public_key(key, s->R);
    return key;
}

static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    struct state *s = calloc(1, sizeof *s);
    s->in = in, s->len = in->len, s->chain = op->chain;
    if (!strcmp(op->curve, "25519"))
        return s;
    s->n = n;
    s->group = EC_GROUP_new_by_curve_name(s->len == 32 ? NID_X9_62_prime256v1 : s->len == 48 ? NID_secp384r1 : NID_secp521r1);
    s->ctx = BN_CTX_new(), s->R = EC_POINT_new(s->group), s->item = calloc(n, sizeof *s->item);
    for (size_t i = 0; i < n; i++) {
        struct item *t = &s->item[i];
        t->k = BN_bin2bn(in[i].k, s->len, NULL), t->a = BN_bin2bn(in[i].a, s->len, NULL);
        t->b = BN_bin2bn(in[i].b, s->len, NULL), t->P = EC_POINT_new(s->group);
        if (in[i].P[0]) /* empty while the benchmark program is still making the inputs */
            EC_POINT_oct2point(s->group, t->P, in[i].P, 1 + 2 * s->len, s->ctx);
        t->d_key = key(s, in[i].d, in[i].Q), t->k_key = key(s, in[i].k, NULL), t->Q_key = key(s, NULL, in[i].Q);
        t->sig = ECDSA_SIG_new();
        ECDSA_SIG_set0(t->sig, BN_bin2bn(in[i].sig, s->len, NULL), BN_bin2bn(in[i].sig + s->len, s->len, NULL));
    }
    return s;
}

static void release(void *state)
{
    struct state *s = state;
    for (size_t i = 0; i < s->n; i++) {
        struct item *t = &s->item[i];
        BN_free(t->k), BN_free(t->a), BN_free(t->b), EC_POINT_free(t->P), ECDSA_SIG_free(t->sig);
        EC_KEY_free(t->d_key), EC_KEY_free(t->k_key), EC_KEY_free(t->Q_key);
    }
    ECDSA_SIG_free(s->sig), EC_KEY_free(s->key), EC_POINT_free(s->R), BN_CTX_free(s->ctx), EC_GROUP_free(s->group);
    free(s->item), free(s->fe), free(s);
}

static int encode(struct state *s)
{
    s->out_len = EC_POINT_point2oct(s->group, s->R, POINT_CONVERSION_UNCOMPRESSED, s->out, sizeof s->out, s->ctx);
    return !s->out_len;
}

static int mul_base(void *state, size_t i)
{
    struct state *s = state;
    return !EC_POINT_mul(s->group, s->R, s->item[i].k, NULL, NULL, s->ctx) || encode(s);
}

static int mul(void *state, size_t i)
{
    struct state *s = state;
    return !EC_POINT_mul(s->group, s->R, NULL, s->item[i].P, s->item[i].k, s->ctx) || encode(s);
}

static int ecdh(void *state, size_t i)
{
    struct state *s = state;
    s->out_len = s->len;
    return !EC_POINT_oct2point(s->group, s->R, s->in[i].P, 1 + 2 * s->len, s->ctx) ||
           ECDH_compute_key(s->out, s->len, s->R, s->item[i].k_key, NULL) != (int)s->len;
}

static int mul2(void *state, size_t i)
{
    struct state *s = state;
    return !EC_POINT_mul(s->group, s->R, s->item[i].a, s->item[i].P, s->item[i].b, s->ctx) || encode(s);
}

#ifdef OPENSSL_IS_AWSLC /* the public call is constant time; verification uses this internal one */
static int mul2_vt(void *state, size_t i)
{
    struct state *s = state;
    EC_SCALAR a, b;
    return !ec_bignum_to_scalar(s->group, &a, s->item[i].a) || !ec_bignum_to_scalar(s->group, &b, s->item[i].b) ||
           !ec_point_mul_scalar_public(s->group, &s->R->raw, &a, &s->item[i].P->raw, &b) || encode(s);
}
#endif

static int sign(void *state, size_t i)
{
    struct state *s = state;
    ECDSA_SIG_free(s->sig);
    return !(s->sig = ECDSA_do_sign(s->in[i].digest, s->in[i].digest_len, s->item[i].d_key));
}

static int verify(void *state, size_t i)
{
    struct state *s = state;
    s->out[0] = ECDSA_do_verify(s->in[i].digest, s->in[i].digest_len, s->item[i].sig, s->item[i].Q_key) == 1;
    s->out_len = 1;
    return 0;
}

static int keygen(void *state, size_t i)
{
    struct state *s = state;
    (void)i;
    EC_KEY_free(s->key);
    s->key = EC_KEY_new();
    return !EC_KEY_set_group(s->key, s->group) || !EC_KEY_generate_key(s->key) ||
           !EC_POINT_point2oct(s->group, EC_KEY_get0_public_key(s->key), POINT_CONVERSION_UNCOMPRESSED,
                               s->out + s->len, 1 + 2 * s->len, s->ctx);
}

static int ecdhe(void *state, size_t i)
{
    struct state *s = state;
    return keygen(state, i) || !EC_POINT_oct2point(s->group, s->R, s->in[i].P, 1 + 2 * s->len, s->ctx) ||
           ECDH_compute_key(s->out, s->out_len = s->len, s->R, s->key, NULL) != (int)s->len;
}

static int hash(void *state, size_t i)
{
    struct state *s = state;
    s->out_len = s->in[i].digest_len;
    return !(s->out_len == 32 ? SHA256 : s->out_len == 48 ? SHA384 : SHA512)(s->in[i].msg, 32, s->out);
}

static size_t result(void *state, size_t j, uint8_t *out)
{
    struct state *s = state;
    (void)j;
    if (s->sig) {
        BN_bn2binpad(ECDSA_SIG_get0_r(s->sig), s->out, s->len);
        BN_bn2binpad(ECDSA_SIG_get0_s(s->sig), s->out + s->len, s->len);
        s->out_len = 2 * s->len;
    } else if (s->key) {
        if (!s->out_len) /* keygen; after ecdhe, x is already there */
            BN_bn2binpad(EC_KEY_get0_private_key(s->key), s->out, s->len);
        return memcpy(out, s->out, 1 + 3 * s->len), 1 + 3 * s->len;
    }
    memcpy(out, s->out, s->out_len);
    return s->out_len;
}

#ifdef OPENSSL_IS_AWSLC
/* Field arithmetic: the s2n-bignum functions that AWS-LC calls on this processor. */
#define PICK(f) (alt ? f##_alt : f)
static void *fe_prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    struct state *s = calloc(1, sizeof *s);
    s->len = in->len, s->chain = op->chain, s->fe = calloc(n, sizeof *s->fe);
    for (size_t i = 0; i < n; i++)
        for (int w = 0; w < 2; w++) {
            for (size_t j = 0; j < s->len; j++)
                ((uint8_t *)s->fe[i][w])[j] = (w ? in[i].y : in[i].x)[s->len - 1 - j];
            if (s->len == 48)
                bignum_tomont_p384_selector(s->fe[i][w], s->fe[i][w]);
        }
    return s;
}
static size_t fe_result(void *state, size_t j, uint8_t *out)
{
    struct state *s = state;
    if (s->len == 48)
        bignum_deamont_p384_selector(s->x, s->x);
    for (j = 0; j < s->len; j++)
        out[j] = ((uint8_t *)s->x)[s->len - 1 - j];
    return s->len;
}
#define CHAIN(fn, step)                                 \
    static int fn(void *state, size_t i)                \
    {                                                   \
        struct state *s = state;                        \
        uint64_t *x = s->x, *y = s->fe[i][1], t[9];     \
        int alt = use_s2n_bignum_alt();                 \
        memcpy(x, s->fe[i][0], sizeof s->x);            \
        for (unsigned c = 0; c < s->chain; c++)         \
            step;                                       \
        return (void)y, (void)t, (void)alt, 0;          \
    }
CHAIN(mul384, PICK(bignum_montmul_p384)(x, x, y))
CHAIN(sqr384, PICK(bignum_montsqr_p384)(x, x))
CHAIN(inv384, (bignum_montinv_p384(t, x), bignum_add_p384(x, t, y)))
CHAIN(mul521, PICK(bignum_mul_p521)(x, x, y))
CHAIN(sqr521, PICK(bignum_sqr_p521)(x, x))
CHAIN(inv521, (bignum_inv_p521(t, x), bignum_add_p521(x, t, y)))

static int x25519_base(void *state, size_t i)
{
    struct state *s = state;
    X25519_public_from_private(s->out, s->in[i].k);
    return s->out_len = 32, 0;
}
static int x25519(void *state, size_t i)
{
    struct state *s = state;
    return s->out_len = 32, !X25519(s->out, s->in[i].k, s->in[i].P);
}
static void *ed_prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    struct state *s = prepare(op, in, n);
    uint8_t pub[32];
    s->fe = calloc(n, sizeof *s->fe); /* holds seed || public key */
    for (size_t i = 0; i < n; i++)
        ED25519_keypair_from_seed(pub, (uint8_t *)s->fe[i], in[i].d);
    return s;
}
static int ed_sign(void *state, size_t i)
{
    struct state *s = state;
    return s->out_len = 64, !ED25519_sign(s->out, s->in[i].digest, 32, (uint8_t *)s->fe[i]);
}
static int ed_verify(void *state, size_t i)
{
    struct state *s = state;
    s->out[0] = ED25519_verify(s->in[i].digest, 32, s->in[i].sig, (uint8_t *)s->fe[i] + 32);
    return s->out_len = 1, 0;
}
#define MUL2(c) OP(c, "mul2_vt", mul2_vt, "ec_point_mul_scalar_public (internal), EC_POINT_point2oct"), \
                OP(c, "mul2", mul2, "EC_POINT_mul, EC_POINT_point2oct")
#elif defined(OPENSSL_IS_BORINGSSL)
#define MUL2(c) OP(c, "mul2", mul2, "EC_POINT_mul, EC_POINT_point2oct")
#else
#define MUL2(c) OP(c, "mul2_vt", mul2, "EC_POINT_mul, as in verification; EC_POINT_point2oct")
#endif

#define OP(curve, name, fn, note) {curve, name, "", note, 1, 1, prepare, fn, result, release, NULL}
#define CURVE(c)                                                                                          \
    OP(c, "mul_base", mul_base, "EC_POINT_mul, EC_POINT_point2oct"),                                      \
    OP(c, "mul", mul, "EC_POINT_mul, EC_POINT_point2oct"),                                                \
    OP(c, "ecdh", ecdh, "EC_POINT_oct2point, ECDH_compute_key"), MUL2(c),                                 \
    OP(c, "sign", sign, "ECDSA_SIG_free, ECDSA_do_sign; the EC_KEY holds the scalar, nothing precomputed"),               \
    OP(c, "verify", verify, "ECDSA_do_verify; the EC_KEY holds the point, no table"),                     \
    OP(c, "keygen", keygen, "EC_KEY_free, _new, _set_group, _generate_key, EC_POINT_point2oct"),                      \
    OP(c, "ecdhe", ecdhe, "keygen and ecdh as above"), OP(c, "hash", hash, "SHA256/384/512")
#define FE(c, name, fn, chain, note) {c, name, "", note, 1, chain, fe_prepare, fn, fe_result, release, NULL}

static const struct bench_op ops[] = {
    CURVE("P-256"), CURVE("P-384"), CURVE("P-521"),
#ifdef OPENSSL_IS_AWSLC
    FE("P-384", "fe_mul", mul384, 1000, "bignum_montmul_p384"), FE("P-384", "fe_sqr", sqr384, 1000, "bignum_montsqr_p384"),
    FE("P-384", "fe_inv", inv384, 10, "bignum_montinv_p384, bignum_add_p384"),
    FE("P-521", "fe_mul", mul521, 1000, "bignum_mul_p521"), FE("P-521", "fe_sqr", sqr521, 1000, "bignum_sqr_p521"),
    FE("P-521", "fe_inv", inv521, 10, "bignum_inv_p521, bignum_add_p521"),
    OP("25519", "mul_base", x25519_base, "X25519_public_from_private"), OP("25519", "ecdh", x25519, "X25519"),
    OP("25519", "hash", hash, "SHA256"),
    {"25519", "sign", "", "ED25519_sign, 32-byte message", 1, 1, ed_prepare, ed_sign, result, release, NULL},
    {"25519", "verify", "", "ED25519_verify; decodes the key", 1, 1, ed_prepare, ed_verify, result, release, NULL},
#endif
};

const struct bench_lib *bench_open(const char *arg)
{
    static char version[256];
    static struct bench_lib lib = {BENCH_ABI, NAME, version, sizeof ops / sizeof *ops, ops};
    (void)arg;
    snprintf(version, sizeof version, "%s; %s", OpenSSL_version(OPENSSL_VERSION), OPTIONS);
    return &lib;
}
