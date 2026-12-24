/* The C side of the Go adapter: the table of operations. */
#include <string.h>
#include "_cgo_export.h"

static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    return (void *)goPrepare((char *)op->name, (struct bench_input *)in, n);
}
static int run(void *s, size_t i) { return goRun((uintptr_t)s, i); }
static size_t result(void *s, size_t j, uint8_t *out) { return (void)j, goResult((uintptr_t)s, out); }
static void release(void *s) { goRelease((uintptr_t)s); }

#define OP(c, name, note) {c, name, "", note, 1, 1, prepare, run, result, release, NULL}
#define CURVE(c)                                                                                   \
    OP(c, "mul_base", "nistec ScalarBaseMult, Bytes"), OP(c, "mul", "nistec ScalarMult, Bytes"),   \
    OP(c, "ecdh", "crypto/ecdh NewPublicKey, ECDH"),                                               \
    OP(c, "mul2", "nistec ScalarBaseMult, ScalarMult, Add, Bytes"), OP(c, "nothing", "the way into Go and back"), \
    OP(c, "sign", "crypto/ecdsa SignASN1 (hedged nonce); the parsed key is cached"),               \
    OP(c, "verify", "crypto/ecdsa VerifyASN1; decodes the key again"),                             \
    OP(c, "keygen", "crypto/ecdh GenerateKey"), OP(c, "ecdhe", "crypto/ecdh GenerateKey, NewPublicKey, ECDH")
static const struct bench_op ops[] = {CURVE("P-256"), CURVE("P-384"), CURVE("P-521")};

const struct bench_lib *bench_open(const char *arg)
{
    static struct bench_lib lib = {BENCH_ABI, "go", NULL, sizeof ops / sizeof *ops, ops};
    (void)arg;
    lib.version = goVersion();
    return &lib;
}
