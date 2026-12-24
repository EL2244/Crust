/* Adapter for ../code/small (the C, or the crate through ct/small_shim.rs), which is linked into the same shared object, with the HMAC of AWS-LC for nonces.
 * One object holds one curve (-DBITS=384 or 521), so that flushing it flushes no more than it uses.
 * -DKEEP masks the answer of fastp_cpu: all bits by default, ~FASTP_IFMA without IFMA, FASTP_DIT|FASTP_SB for the
 * portable code.  An object does not load if its mask takes nothing away, or only FASTP_TUNED where it names other bits too.
 * -DWITH adds bits (and lifts that rule), and with -DNEEDS the object loads only where the answer has that bit.  -DMETHOD is passed to fastp_init_with.  -DNAME names the rows, and the
 * version ends with the bits passed to fastp_init.  Load each object once in a process.
 *
 * Operations beside those of adapter.h:
 *   "verify_one"    verification under one prepared key, over and over (signatures made here)
 *   "verify_table"  the same with a prepared key for each input (256 keys, on the heap), and EACH signatures under each key in turn,
 *                   so that a key's calls do not read the same entries again
 *   "ecdh_one"      ECDH with one prepared peer */
#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/random.h>

#include "adapter.h"
#include "fastp.h"
#include "rfc6979.h"

#define LEN ((BITS + 7) / 8)
#define EACH 32
#define TEXT(x) #x
#define CURVE(x) "P-" TEXT(x)

/* Static data is flushed in cold-mem; the work area and the 256 keys are on the heap and are flushed with -H only. */
static __attribute__((aligned(64))) fastp_curve curve;
static __attribute__((aligned(64))) fastp_key one_key;
static __attribute__((aligned(64))) struct { fastp_peer peer; char room[256]; } one_peer; /* room for the header of the crate */
static fastp_work *work;
static void *lines(size_t n) { return aligned_alloc(64, (n + 63) & ~(size_t)63); }

struct state {
    const struct bench_input *in;
    fastp_key *keys;
    uint8_t (*sig)[2 * LEN];
    uint8_t one[LEN], two[2 * LEN]; /* results of one and of two numbers */
    uint8_t seed[32];
    size_t n, turn;
    int has_one, has_two, is_point, status;
};

static void release(void *state)
{
    struct state *s = state;
    free(s->keys), free(s->sig), free(s);
}

/* The calls with stored tables may have no other library to compare with: sig passes for digest i and for no other. */
static int decides(const fastp_key *key, const struct bench_input *in, size_t n, size_t i, const uint8_t *sig)
{
    const struct bench_input *other = &in[(i + 1) % n];
    return !fastp_verify_prepared(&curve, work, key, in[i].digest, in[i].digest_len, sig) &&
           (n == 1 || fastp_verify_prepared(&curve, work, key, other->digest, other->digest_len, sig));
}

static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    struct state *s = calloc(1, sizeof *s);
    int bad = 0;
    s->in = in, s->n = n;
    if (!strcmp(op->name, "verify_table")) {
        s->keys = lines(n * sizeof *s->keys);
        s->sig = calloc(n * EACH, sizeof *s->sig);
        for (size_t i = 0; i < n; i++) {
            bad |= fastp_prepare_key(&curve, work, &s->keys[i], in[i].Q + 1);
            for (size_t j = 0, m; m = (i + j) % n, j < EACH; j++)
                bad |= fastp_sign(&curve, work, s->sig[i * EACH + j], in[i].d, in[m].k, in[m].digest, in[m].digest_len) || !decides(&s->keys[i], in, n, m, s->sig[i * EACH + j]);
        }
    } else if (!strcmp(op->name, "verify_one")) {
        s->sig = calloc(n, sizeof *s->sig);
        bad |= fastp_prepare_key(&curve, work, &one_key, in[0].Q + 1);
        for (size_t i = 0; i < n; i++)
            bad |= fastp_sign(&curve, work, s->sig[i], in[0].d, in[i].k, in[i].digest, in[i].digest_len) || !decides(&one_key, in, n, i, s->sig[i]);
    } else if (!strcmp(op->name, "ecdh_one")) {
        bad |= fastp_prepare_peer(&curve, work, &one_peer.peer, in[0].P + 1, in[0].a);
        for (size_t i = 0; i < n; i++)
            bad |= fastp_ecdh_prepared(&curve, work, s->one, in[i].k, &one_peer.peer) || fastp_ecdh(&curve, work, s->two, in[i].k, in[0].P + 1, in[i].a) ||
                   memcmp(s->one, s->two, LEN);
    }
    return bad ? release(s), NULL : s;
}

static size_t result(void *state, size_t j, uint8_t *out)
{
    struct state *s = state;
    size_t n = 0;
    (void)j;
    if (s->has_one)
        memcpy(out, s->one, LEN), n += LEN;
    if (s->is_point)
        out[n++] = 4;
    if (s->has_two)
        memcpy(out + n, s->two, 2 * LEN), n += 2 * LEN;
    if (!n)
        out[n++] = !s->status;
    return n;
}

static int draw(uint8_t *k)
{
    if (getrandom(k, LEN, 0) != LEN)
        return 1;
    k[0] &= BITS == 521 ? 1 : 255;
    return 0;
}

#define RUN(name, one_, point_, two_, ...) \
    static int name(void *state, size_t i) \
    { \
        struct state *s = state; \
        const struct bench_input *x = s->in + i; \
        uint8_t k[LEN]; \
        s->has_one = one_, s->is_point = point_, s->has_two = two_; \
        int failed = ((void)x, __VA_ARGS__); \
        explicit_bzero(k, sizeof k); \
        return failed; \
    }
RUN(mul_base, 0, 1, 1, fastp_public_key(&curve, work, s->two, x->k))
RUN(ecdh, 1, 0, 0, getrandom(k, 32, 0) != 32 || fastp_ecdh(&curve, work, s->one, x->k, x->P + 1, k))
RUN(ecdh_one, 1, 0, 0, fastp_ecdh_prepared(&curve, work, s->one, x->k, &one_peer.peer))
RUN(sign, 0, 0, 1, rfc6979(k, x->d, x->digest, LEN) || fastp_sign(&curve, work, s->two, x->d, k, x->digest, x->digest_len))
RUN(verify, 0, 0, 0, s->status = fastp_verify(&curve, work, x->Q + 1, x->digest, x->digest_len, x->sig), 0)
RUN(verify_one, 0, 0, 0, s->status = fastp_verify_prepared(&curve, work, &one_key, x->digest, x->digest_len, s->sig[i]), 0)
RUN(verify_table, 0, 0, 0, s->turn = (s->turn + 1) % EACH, x = s->in + (i + s->turn) % s->n,
    s->status = fastp_verify_prepared(&curve, work, &s->keys[i], x->digest, x->digest_len, s->sig[i * EACH + s->turn]), 0)
RUN(keygen, 1, 1, 1, draw(s->one) || fastp_public_key(&curve, work, s->two, s->one))
RUN(ecdhe, 1, 1, 1, draw(k) || fastp_public_key(&curve, work, s->two, k) || getrandom(s->seed, 32, 0) != 32 ||
                    fastp_ecdh(&curve, work, s->one, k, x->P + 1, s->seed))

#define OP(name, note) {CURVE(BITS), #name, "", note, 1, 1, prepare, name, result, release, NULL}
static const struct bench_op ops[] = {
    OP(mul_base, "fastp_public_key"),
    OP(ecdh, "getrandom for the seed, fastp_ecdh; decodes and validates the point"),
    OP(sign, "RFC 6979 by AWS-LC's HMAC, fastp_sign; nothing cached"),
    OP(verify, "fastp_verify; decodes and validates the key"),
    OP(keygen, "getrandom, fastp_public_key"),
    OP(ecdhe, "keygen and ecdh as above"),
    OP(verify_one, "fastp_verify_prepared; one key"),
    OP(verify_table, "fastp_verify_prepared; a key for each input, 32 signatures under each"),
    OP(ecdh_one, "fastp_ecdh_prepared; one peer"),
};

const struct bench_lib *bench_open(const char *arg)
{
    static char version[64];
    static const struct bench_lib lib = {BENCH_ABI, NAME, version, sizeof ops / sizeof *ops, ops};
    unsigned cpu = fastp_cpu();
    (void)arg;
#ifdef NEEDS
    if (!(cpu & NEEDS))
        return NULL;
#endif
#ifdef KEEP
    unsigned gone = cpu & ~(KEEP);
#ifndef WITH
    if (!gone || (gone == FASTP_TUNED && (KEEP) != ~FASTP_TUNED))
        return NULL;
#endif
    cpu &= ~gone;
#endif
#ifdef WITH
    cpu |= WITH;
#endif
    snprintf(version, sizeof version, "%s; cpu %u", SOURCE, cpu);
    CRYPTO_library_init();
    work = lines(2 * sizeof *work);
#ifdef METHOD
    return fastp_init_with(&curve, work, BITS, cpu, METHOD) ? NULL : &lib;
#else
    return fastp_init(&curve, work, BITS, cpu) ? NULL : &lib;
#endif
}
