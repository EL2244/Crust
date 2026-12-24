/* Adapter for the C implementation: both curves, no system call inside a call, and a failed call ends the run.  MORE_BITS are added to the detected feature word. */
#include <stdlib.h>
#include "adapter.h"
#include "fastp.h"
#ifndef MORE_BITS
#define MORE_BITS 0
#endif

static __attribute__((aligned(64))) fastp_curve curves[2];
static __attribute__((aligned(64))) fastp_key keys[2];
static fastp_work *work;
struct state { const struct bench_input *in; int w; uint8_t (*sig)[132], out[140]; };

static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    struct state *s = calloc(1, sizeof *s);
    (void)op, s->in = in, s->w = in->len == 66, s->sig = calloc(n, 132);
    if (fastp_prepare_key(&curves[s->w], work, &keys[s->w], in->Q + 1)) abort();
    for (size_t i = 0; i < n; i++)
        if (fastp_sign(&curves[s->w], work, s->sig[i], in->d, in[i].k, in[i].digest, in->digest_len)) abort();
    return s;
}

#define RUN(name, ...) \
    static int name(void *p, size_t i) { struct state *s = p; const struct bench_input *x = s->in + i; return __VA_ARGS__; }
#define C &curves[s->w], work
RUN(keygen, fastp_public_key(C, s->out, x->k))
RUN(sign, fastp_sign(C, s->out, x->d, x->k, x->digest, x->digest_len))
RUN(ecdh, fastp_ecdh(C, s->out, x->k, x->P + 1, x->digest))
RUN(verify, fastp_verify(C, x->Q + 1, x->digest, x->digest_len, x->sig))
RUN(verify_one, fastp_verify_prepared(C, &keys[s->w], x->digest, x->digest_len, s->sig[i]))

#define OP(c, name) {c, #name, "", "", 1, 1, prepare, name, 0, free, 0}
#define OPS(c) OP(c, keygen), OP(c, sign), OP(c, ecdh), OP(c, verify), OP(c, verify_one)
static const struct bench_op ops[] = {OPS("P-384"), OPS("P-521")};

const struct bench_lib *bench_open(const char *arg)
{
    static const struct bench_lib lib = {BENCH_ABI, "small", "", sizeof ops / sizeof *ops, ops};
    (void)arg;
    if (work) return &lib;
    work = aligned_alloc(64, (2 * sizeof *work + 63) & ~63ul);
    if (fastp_init(&curves[0], work, 384, fastp_cpu() | MORE_BITS) || fastp_init(&curves[1], work, 521, fastp_cpu() | MORE_BITS)) abort();
    return &lib;
}
