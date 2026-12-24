/* Costs of the parts of ECDH and [k]G in AWS-LC and in the C implementation, taken in one process.
 *     waterfall [SECONDS]     timings
 *     waterfall count         the word multiplications of our field and scalar multiplications, for counts.py */
#include "timer.h"
#include <immintrin.h>
#include <openssl/bn.h>
#include <openssl/ecdh.h>
#include <openssl/ec_key.h>
#include <openssl/nid.h>
#include "crypto/fipsmodule/ec/internal.h"
#include "crypto/fipsmodule/ec/ec_nistp.h"
#include "ours.h"
#include "steps.h"
typedef uint64_t u64;
typedef const uint64_t cu64;
void bignum_montmul_p384(u64 *, cu64 *, cu64 *), bignum_montsqr_p384(u64 *, cu64 *);
void bignum_mul_p521(u64 *, cu64 *, cu64 *), bignum_sqr_p521(u64 *, cu64 *);
void p384_montjdouble(u64 *, cu64 *), p384_montjadd(u64 *, cu64 *, cu64 *), p384_montjscalarmul(u64 *, cu64 *, cu64 *);
void p384_montjmixadd(u64 *, cu64 *, cu64 *), p521_jmixadd(u64 *, cu64 *, cu64 *);
void p521_jdouble(u64 *, cu64 *), p521_jadd(u64 *, cu64 *, cu64 *), p521_jscalarmul(u64 *, cu64 *, cu64 *);

static struct curve {
    EC_GROUP *g; EC_POINT *R; EC_KEY *key[256]; BIGNUM *p, *k[256]; EC_SCALAR s[256]; EC_JACOBIAN J;
    uint8_t kb[256][66], pb[256][133], ecdh[256][66], base[256][133], out[133];
    u64 kw[256][9], P[256][3][10], jac[256][27], r[36], q[36];
} c384, c521;
static struct ours mulx384, mulx521, ifma384, ifma521;
static const uint8_t seed[32] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32};
static struct { _Alignas(32) u64 a[12], d[12], b[12], e[12], c[12], g[12]; } f[4];   /* operands of the chains a, b and d, e */
static unsigned at;
#define I (++at & 255)
#define CHAIN(name, C, mul, sqr) \
    static void name##_mul(void) { for (int i = 0; i < 200; i++) { mul(C.b, C.a, C.c); mul(C.a, C.b, C.c); } } \
    static void name##_sqr(void) { for (int i = 0; i < 200; i++) { sqr(C.b, C.a); sqr(C.a, C.b); } }
#define CHAINS(name, C, mul, sqr) CHAIN(name, C, mul, sqr) \
    static void name##_mul2(void) { for (int i = 0; i < 100; i++) { mul(C.b, C.a, C.c); mul(C.e, C.d, C.g); mul(C.a, C.b, C.c); mul(C.d, C.e, C.g); } } \
    static void name##_sqr2(void) { for (int i = 0; i < 100; i++) { sqr(C.b, C.a); sqr(C.e, C.d); sqr(C.a, C.b); sqr(C.d, C.e); } }
CHAINS(aws384, f[0], bignum_montmul_p384, bignum_montsqr_p384) CHAINS(our384, f[1], mul384, sqr384)
CHAINS(aws521, f[2], bignum_mul_p521, bignum_sqr_p521)
#define MUL521(d, a, b) mul521(d, a, b, 1)
#define SQR521(d, a) sqr521(d, a, 1)
CHAIN(our521, f[3], MUL521, SQR521)
/* A multiplication on P-521 ends inside the next one, so two chains share a call. */
static void our521_mul2(void) { for (int i = 0; i < 100; i++) { mul521(f[3].b, f[3].a, f[3].c, 2); mul521(f[3].a, f[3].b, f[3].c, 2); } }
static void our521_sqr2(void) { for (int i = 0; i < 100; i++) { sqr521(f[3].b, f[3].a, 2); sqr521(f[3].a, f[3].b, 2); } }
/* Eight independent multiplications on P-521, ours in one call. */
static struct { _Alignas(32) u64 a[8][12], b[8][12], d[8][12]; } eight[2];
static void aws521_mul8(void) { for (int i = 0; i < 400; i++) bignum_mul_p521(eight[0].d[i & 7], eight[0].a[i & 7], eight[0].b[i & 7]); }
static void aws521_sqr8(void) { for (int i = 0; i < 400; i++) bignum_sqr_p521(eight[0].d[i & 7], eight[0].a[i & 7]); }
static void our521_mul8(void) { for (int i = 0; i < 50; i++) mul521(eight[1].d[0], eight[1].a[0], eight[1].b[0], 8); }
static void our521_sqr8(void) { for (int i = 0; i < 50; i++) sqr521(eight[1].d[0], eight[1].a[0], 8); }
#define AWS(n, L, W, dbl, add, madd, smul) \
    static void aws##n##_madd_c(void) { u64 *r = c##n.r; for (int i = 0; i < 100; i++) \
        p##n##_methods()->point_add(r, r + W, r + 2 * W, r, r + W, r + 2 * W, 1, c##n.jac[i], c##n.jac[i] + W, c##n.jac[i] + 2 * W); } \
    static void aws##n##_madd(void) { for (int i = 0; i < 50; i++) { madd(c##n.q, c##n.r, c##n.jac[i]); madd(c##n.r, c##n.q, c##n.jac[i + 50]); } } \
    static void aws##n##_dbl(void) { for (int i = 0; i < 50; i++) { dbl(c##n.q, c##n.r); dbl(c##n.r, c##n.q); } } \
    static void aws##n##_add(void) { for (int i = 0; i < 50; i++) { add(c##n.q, c##n.r, c##n.jac[i]); add(c##n.r, c##n.q, c##n.jac[i + 50]); } } \
    static void aws##n##_core_mul(void) { int i = I; smul(c##n.r, c##n.kw[i], c##n.jac[i]); } \
    static void aws##n##_core_base(void) { c##n.g->meth->mul_base(c##n.g, &c##n.J, &c##n.s[I]); } \
    static void aws##n##_ecdh(void) { int i = I; EC_POINT_oct2point(c##n.g, c##n.R, c##n.pb[i], 1 + 2 * L, NULL); \
                                      ECDH_compute_key(c##n.out, L, c##n.R, c##n.key[i], NULL); } \
    static void aws##n##_base(void) { EC_POINT_mul(c##n.g, c##n.R, c##n.k[I], NULL, NULL, NULL); \
                                      EC_POINT_point2oct(c##n.g, c##n.R, POINT_CONVERSION_UNCOMPRESSED, c##n.out, 133, NULL); }
AWS(384, 48, 6, p384_montjdouble, p384_montjadd, p384_montjmixadd, p384_montjscalarmul)
AWS(521, 66, 9, p521_jdouble, p521_jadd, p521_jmixadd, p521_jscalarmul)
#define CALLS(B, n) \
    static void B##n##_ecdh(void) { int i = I; if (fastp_ecdh(&B##n.curve, &B##n.work, c##n.out, c##n.kb[i], c##n.pb[i] + 1, seed)) abort(); } \
    static void B##n##_base(void) { if (fastp_public_key(&B##n.curve, &B##n.work, c##n.out + 1, c##n.kb[I])) abort(); }
#define CORES(n) \
    static void mulx##n##_core_mul(void) { int i = I; if (core_mul(&mulx##n, c##n.kb[i], c##n.P[i])) abort(); } \
    static void mulx##n##_core_base(void) { if (core_base(&mulx##n, c##n.kb[I])) abort(); }
CALLS(mulx, 384) CALLS(mulx, 521) CALLS(ifma, 384) CALLS(ifma, 521) CORES(384) CORES(521)

static void prepare(struct curve *c, int nid, int L, int W)
{
    c->g = EC_GROUP_new_by_curve_name(nid); c->R = EC_POINT_new(c->g);
    BN_CTX *ctx = BN_CTX_new();
    BIGNUM *p = c->p = BN_new();
    EC_GROUP_get_curve_GFp(c->g, p, NULL, NULL, ctx);
    for (int i = 0; i < 256; i++) {
        EC_KEY *other = EC_KEY_new_by_curve_name(nid);
        c->key[i] = EC_KEY_new_by_curve_name(nid);
        if (!EC_KEY_generate_key(other) || !EC_KEY_generate_key(c->key[i])) abort();
        c->k[i] = BN_dup(EC_KEY_get0_private_key(c->key[i]));
        BN_bn2binpad(c->k[i], c->kb[i], L); BN_bn2le_padded((uint8_t *)c->kw[i], 8 * W, c->k[i]);
        ec_bignum_to_scalar(c->g, &c->s[i], c->k[i]);
        const EC_POINT *P = EC_KEY_get0_public_key(other);
        EC_POINT_point2oct(c->g, P, POINT_CONVERSION_UNCOMPRESSED, c->pb[i], 133, NULL);
        EC_POINT_oct2point(c->g, c->R, c->pb[i], 1 + 2 * L, NULL);
        memcpy(c->jac[i], c->R->raw.X.words, 8 * W); memcpy(c->jac[i] + W, c->R->raw.Y.words, 8 * W); memcpy(c->jac[i] + 2 * W, c->R->raw.Z.words, 8 * W);
        ECDH_compute_key(c->ecdh[i], L, P, c->key[i], NULL);
        EC_POINT_point2oct(c->g, EC_KEY_get0_public_key(c->key[i]), POINT_CONVERSION_UNCOMPRESSED, c->base[i], 133, NULL);
        BIGNUM *x = BN_bin2bn(c->pb[i] + 1, L, NULL), *y = BN_bin2bn(c->pb[i] + 1 + L, L, NULL), *z = c->k[i];   /* at a scale z, as in a call */
        for (int j = 0; j < 3; j++) BN_mod_mul(y, y, z, p, ctx), j && BN_mod_mul(x, x, z, p, ctx);
        BN_bn2le_padded((uint8_t *)c->P[i][0], 72, x), BN_bn2le_padded((uint8_t *)c->P[i][1], 72, y), BN_bn2le_padded((uint8_t *)c->P[i][2], 72, z);
    }
    memcpy(c->r, c->jac[200], sizeof c->jac[0]);
}

/* The number in six words, or in nine limbs as ours.h lays them out. */
static BIGNUM *number(cu64 *w, int limbs)
{
    if (!limbs) return BN_le2bn((const uint8_t *)w, 48, NULL);
    BIGNUM *x = BN_new();
    for (int i = 8; i >= 0; i--) BN_lshift(x, x, 58), BN_add_word(x, w[4 * (i % 3) + i / 3]);
    return x;
}
static int unequal(const struct curve *c, BIGNUM *d, BIGNUM *a, BIGNUM *b)   /* d = ab modulo p? */
{
    static BN_CTX *ctx;
    if (!ctx) ctx = BN_CTX_new();
    return !BN_mod_mul(a, a, b, c->p, ctx) || !BN_nnmod(d, d, c->p, ctx) || BN_cmp(a, d);
}
static int fields_wrong(void)
{
    int wrong = 0;
    for (int i = 0; i < 256; i++) {
        mul384(f[1].b, f[1].a, f[1].c); wrong += unequal(&c384, number(f[1].b, 0), number(f[1].a, 0), number(f[1].c, 0));
        sqr384(f[1].a, f[1].b); wrong += unequal(&c384, number(f[1].a, 0), number(f[1].b, 0), number(f[1].b, 0));
        mul521(f[3].b, f[3].a, f[3].c, 2); wrong += unequal(&c521, number(f[3].b, 1), number(f[3].a, 1), number(f[3].c, 1));
        wrong += unequal(&c521, number(f[3].e, 1), number(f[3].d, 1), number(f[3].g, 1));
        sqr521(f[3].a, f[3].b, 2); wrong += unequal(&c521, number(f[3].d, 1), number(f[3].e, 1), number(f[3].e, 1));
        wrong += unequal(&c521, number(f[3].a, 1), number(f[3].b, 1), number(f[3].b, 1));
        mul521(f[3].b, f[3].a, f[3].c, 1); wrong += unequal(&c521, number(f[3].b, 1), number(f[3].a, 1), number(f[3].c, 1));
        sqr521(f[3].a, f[3].b, 1); wrong += unequal(&c521, number(f[3].a, 1), number(f[3].b, 1), number(f[3].b, 1));
    }
    our521_mul8();
    for (int i = 0; i < 8; i++) wrong += unequal(&c521, number(eight[1].d[i], 1), number(eight[1].a[i], 1), number(eight[1].b[i], 1));
    our521_sqr8();
    for (int i = 0; i < 8; i++) wrong += unequal(&c521, number(eight[1].d[i], 1), number(eight[1].a[i], 1), number(eight[1].a[i], 1));
    return wrong;
}
/* After a core: X = x·Z², or x·F² from the comb. */
static int core_wrong(const struct curve *c, const struct ours *o, const uint8_t *x, int L, int comb)
{
    BIGNUM *z = BN_le2bn((const uint8_t *)o->z, 72, NULL), *y = BN_bin2bn(x, L, NULL);
    if (!comb) { BN_CTX *ctx = BN_CTX_new(); BN_mul(y, y, z, ctx); BN_CTX_free(ctx); }
    return unequal(c, BN_le2bn((const uint8_t *)o->x, 72, NULL), y, z);
}
#define ROW(f, per) {#f, f, per},
#define FIELD(x) ROW(x##_mul, 400) ROW(x##_sqr, 400) ROW(x##_mul2, 400) ROW(x##_sqr2, 400)
#define CALL(x) ROW(x##_ecdh, 1) ROW(x##_base, 1)
#define WHOLE(x) ROW(x##_core_mul, 1) ROW(x##_core_base, 1) CALL(x)
extern char Lfastp384_times_adx_window[], Lfastp384_times_adx_end[], Lfastp521_times_adx_window[], Lfastp521_times_adx_result[];
int main(int argc, char **argv)
{
    unsigned cpu = fastp_cpu(), ifma = cpu & FASTP_IFMA;
    if (!(cpu & FASTP_MULX)) return puts("# needs BMI2, ADX and AVX2"), 1;
    _mm_setcsr(0x1fbf);   /* as the shared assembly sets it, for the entries of fields.S */
    prepare(&c384, NID_secp384r1, 48, 6); prepare(&c521, NID_secp521r1, 66, 9);
    if (open_curve(&mulx384, 384, FASTP_MULX | FASTP_TUNED) || open_curve(&mulx521, 521, FASTP_MULX | FASTP_TUNED)) return 1;
    if (ifma && (open_curve(&ifma384, 384, cpu) || open_curve(&ifma521, 521, cpu))) return 1;
    for (int j = 0; j < 4; j++)   /* small words suit every format */
        for (int i = 0; i < (j == 3 ? 12 : 8); i++)
            f[j].a[i] = c521.kw[i][0] >> 7, f[j].c[i] = c521.kw[i][1] >> 7, f[j].d[i] = c521.kw[i][2] >> 7, f[j].g[i] = c521.kw[i][3] >> 7;
    for (int j = 0; j < 16; j++)
        for (int i = 0; i < (j & 1 ? 12 : 8); i++) eight[j & 1].a[j / 2][i] = c521.kw[20 + i][j / 2] >> 7, eight[j & 1].b[j / 2][i] = c521.kw[40 + i][j / 2] >> 7;
    int wrong = fields_wrong(), cases = 8 * 256 + 16;
#define SAME(B, n) \
    for (int i = 0, L = (n + 7) / 8; i < 256; i++, cases += 2) { \
        at = i - 1; B##n##_ecdh(); wrong += memcmp(c##n.out, c##n.ecdh[i], L) != 0; \
        at = i - 1; B##n##_base(); wrong += memcmp(c##n.out + 1, c##n.base[i] + 1, 2 * L) != 0; \
    }
#define CORE(n) \
    for (int i = 0, L = (n + 7) / 8; i < 256; i++, cases += 2) { \
        at = i - 1; mulx##n##_core_mul(); wrong += core_wrong(&c##n, &mulx##n, c##n.ecdh[i], L, 0); \
        EC_POINT_oct2point(c##n.g, c##n.R, c##n.base[i], 1 + 2 * L, NULL); \
        if (mulx##n.comb) EC_POINT_dbl(c##n.g, c##n.R, c##n.R, NULL); \
        EC_POINT_point2oct(c##n.g, c##n.R, POINT_CONVERSION_UNCOMPRESSED, c##n.out, 133, NULL); \
        at = i - 1; mulx##n##_core_base(); wrong += core_wrong(&c##n, &mulx##n, c##n.out + 1, L, mulx##n.comb); \
    }
    SAME(mulx, 384) SAME(mulx, 521) CORE(384) CORE(521)
    if (ifma) { SAME(ifma, 384) SAME(ifma, 521) }
    printf("# %d results compared, %d unequal\n", cases, wrong);
    if (wrong) return 1;
    if (argc > 1 && !strcmp(argv[1], "count")) {
#define COUNT(f, a, b) count(#f, f, a, b);
        COUNT(our384_mul, 0, 0) COUNT(our384_sqr, 0, 0) COUNT(our521_mul, 0, 0) COUNT(our521_sqr, 0, 0)
        COUNT(mulx384_core_mul, Lfastp384_times_adx_window, Lfastp384_times_adx_end) COUNT(mulx384_core_base, 0, 0)
        COUNT(mulx521_core_mul, Lfastp521_times_adx_window, Lfastp521_times_adx_result) COUNT(mulx521_core_base, 0, 0)
        printf("comb521,%d,%d,%d\n", mulx521.columns, mulx521.tables, mulx521.bytes);
        return 0;
    }
    const struct candidate c[] = {
        ROW(control, 1) FIELD(aws384) FIELD(our384) ROW(aws384_dbl, 100) ROW(aws384_add, 100) ROW(aws384_madd, 100) ROW(aws384_madd_c, 100) WHOLE(aws384)
        FIELD(aws521) FIELD(our521) ROW(aws521_dbl, 100) ROW(aws521_add, 100) ROW(aws521_madd, 100) ROW(aws521_madd_c, 100) WHOLE(aws521)
        ROW(aws521_mul8, 400) ROW(aws521_sqr8, 400) ROW(our521_mul8, 400) ROW(our521_sqr8, 400)
        WHOLE(mulx384) WHOLE(mulx521) CALL(ifma384) CALL(ifma521)
    };
    take_turns(c, sizeof c / sizeof *c - (ifma ? 0 : 4), argc > 1 ? atof(argv[1]) : 30);
}
