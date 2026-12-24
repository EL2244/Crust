/* adapter.h: what a library has to provide to be measured by bench.c.
 *
 * Each library is wrapped in one shared object that exports bench_open and
 * binds its other symbols to itself, so that libraries with clashing symbol
 * names can be timed in one process.  The benchmark program loads "path.so" or
 * "path.so:arg" and passes arg (or "") on, which lets one shared object offer
 * several backends.
 */
#ifndef BENCH_ADAPTER_H
#define BENCH_ADAPTER_H
#include <stddef.h>
#include <stdint.h>

#define BENCH_ABI 2
#define BENCH_MAX 66 /* bytes of the largest scalar or coordinate (P-521) */

/* One set of inputs.  All integers are big-endian and take exactly "len" bytes
 * (32, 48 or 66); points are SEC1 uncompressed, 1 + 2 len bytes.  All values
 * are uniformly random and valid.  For curve "25519", k is an X25519 secret,
 * P an X25519 public key, d an Ed25519 seed (Q is not used), digest the signed
 * message, and the encodings are those of RFC 7748 and RFC 8032. */
struct bench_input {
    size_t len, digest_len;          /* digest: 32, 48, 64 bytes (SHA-256, -384, -512) */
    uint8_t d[BENCH_MAX];            /* long-term secret key, in [1, n-1] */
    uint8_t k[BENCH_MAX];            /* ephemeral secret scalar, in [1, n-1] */
    uint8_t a[BENCH_MAX], b[BENCH_MAX]; /* public scalars, in [1, n-1] */
    uint8_t x[BENCH_MAX], y[BENCH_MAX]; /* field elements, in [1, p-1] */
    uint8_t Q[1 + 2 * BENCH_MAX];    /* [d]G, the public key of d */
    uint8_t P[1 + 2 * BENCH_MAX];    /* a peer's point */
    uint8_t msg[32];                 /* for libraries that insist on hashing */
    uint8_t digest[64];              /* SHA-256, -384 or -512 of msg */
    uint8_t sig[2 * BENCH_MAX];      /* r || s, valid for (Q, digest) */
};

/* Operations, what is timed, and the canonical result:
 *
 *   "mul_base"  [k]G, to affine              SEC1 uncompressed
 *   "mul"       [k]P, P parsed, to affine    SEC1 uncompressed
 *   "ecdh"      decode and validate P,       x([k]P), len bytes
 *               multiply, give x; k parsed
 *   "mul2_vt"   [a]G + [b]P, variable time,  SEC1 uncompressed
 *               P parsed, to affine
 *   "mul2"      the same in constant time    SEC1 uncompressed
 *   "sign"      ECDSA of digest, d parsed    r || s
 *   "verify"    ECDSA, Q parsed              one byte, 1 if accepted
 *   "keygen"    fresh secret and its point   secret || SEC1 uncompressed
 *   "ecdhe"     keygen, then ecdh with the   x || own point, SEC1 uncompressed
 *               fresh secret
 *   "hash"      SHA-2 of msg                 digest_len bytes
 *   "fe_mul"    chain times: x = x y         x, len bytes
 *   "fe_sqr"    chain times: x = x^2         x, len bytes
 *   "fe_inv"    chain times: x = 1/x + y     x, len bytes
 *
 * Any other name is timed too, and compared only between adapters that use
 * the same name and chain. */
struct bench_op {
    const char *curve;   /* "P-256", "P-384", "P-521" or "25519" */
    const char *name;    /* see above */
    const char *variant; /* "" or a short label without commas */
    const char *note;    /* the functions called, and what parsed objects cache */
    unsigned batch;      /* inputs consumed by one run, at least 1 */
    unsigned chain;      /* dependent repetitions in one run, at least 1 */
    /* Not timed.  Parses pool[0..n-1] into the library's own objects; n is a
     * multiple of batch and the pool outlives the state.  NULL on failure. */
    void *(*prepare)(const struct bench_op *op, const struct bench_input *pool, size_t n);
    /* Timed.  Works on inputs i .. i+batch-1 (i is a multiple of batch) and
     * keeps the results in the state.  0 on success. */
    int (*run)(void *state, size_t i);
    /* Not timed.  Writes result j (j < batch) of the latest run in canonical
     * form and returns its length, at most 1 + 3 BENCH_MAX. */
    size_t (*result)(void *state, size_t j, uint8_t *out);
    void (*release)(void *state);
    const void *priv;    /* the adapter's own */
};

struct bench_lib {
    unsigned abi;        /* BENCH_ABI */
    const char *name;    /* short, without commas, e.g. "aws-lc" */
    const char *version; /* version and build options */
    size_t n_ops;
    const struct bench_op *ops;
};

/* NULL if this processor or this arg is not supported. */
__attribute__((visibility("default"))) const struct bench_lib *bench_open(const char *arg);

#endif
