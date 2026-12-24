/* Seals one record of n bytes with AWS-LC's AES-128-GCM, as the load "tls". */
#include <openssl/aead.h>
#include <stdlib.h>
#include "adapter.h"

static uint8_t in[17000], out[17100], key[16], nonce[12];
static void *prepare(const struct bench_op *op, const struct bench_input *pool, size_t n)
{
    return (void)op, (void)pool, (void)n, EVP_AEAD_CTX_new(EVP_aead_aes_128_gcm(), key, 16, 16);
}
static int run(void *ctx, size_t n)
{
    size_t length;
    nonce[0]++;
    return !EVP_AEAD_CTX_seal(ctx, out, &length, sizeof out, nonce, 12, in, n, key, 5);
}
static const struct bench_op op = {"gcm", "gcm", "", "", 1, 1, prepare, run, 0, free, 0};
static const struct bench_lib lib = {BENCH_ABI, "gcm", "", 1, &op};
const struct bench_lib *bench_open(const char *arg) { return (void)arg, &lib; }
