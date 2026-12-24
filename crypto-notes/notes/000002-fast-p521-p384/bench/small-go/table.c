/* The C side of the Go adapter: the table of operations.  Loaded as small-go.so:around, the package disables speculative store bypass
 * around its work on secrets; as small-go.so:thread, the bypass is disabled once for the thread that makes the calls of all libraries. */
#include <string.h>
#include <sys/prctl.h>
#include "_cgo_export.h"

static void *prepare(const struct bench_op *op, const struct bench_input *in, size_t n)
{
    return (void *)goPrepare((char *)op->name, (struct bench_input *)in, n);
}
static int run(void *s, size_t i) { return goRun((uintptr_t)s, i); }
static size_t result(void *s, size_t j, uint8_t *out) { return (void)j, goResult((uintptr_t)s, out); }
static void release(void *s) { goRelease((uintptr_t)s); }

#define OP(c, name, note) {c, name, "", note, 1, 1, prepare, run, result, release, NULL}
#define CURVE(c) \
    OP(c, "ecdh", "ECDHBytes; decodes and validates the point"), OP(c, "ecdh_one", "ECDHWith; one peer"), \
    OP(c, "sign", "SignRaw; the parsed key is cached"), OP(c, "verify", "VerifyBytes; decodes and validates the key"), \
    OP(c, "verify_one", "PublicKey.VerifyRaw; one key"), OP(c, "verify_table", "the same; a key for each input"), \
    OP(c, "prepare_key", "NewPublicKey"), OP(c, "prepare_peer", "NewPeer"), \
    OP(c, "keygen", "GenerateKey, PublicKeyBytes"), OP(c, "nothing", "the cost of the call into Go")
static const struct bench_op ops[] = {CURVE("P-384"), CURVE("P-521")};

const struct bench_lib *bench_open(const char *arg)
{
    static struct bench_lib lib = {BENCH_ABI, "small-go", NULL, sizeof ops / sizeof *ops, ops};
    int around = arg && !strcmp(arg, "around"), thread = arg && !strcmp(arg, "thread");
    if ((around || thread) && prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, thread ? PR_SPEC_DISABLE : PR_SPEC_ENABLE, 0, 0))
        return NULL;
    if (around)
        goAround();
    lib.version = goVersion();
    return &lib;
}
