/* adapter_small.c: ../../../code/small for the taint tools, linked with its C or with ../small_shim.rs.  The seed is an input, and work area and peer
 * lie on the stack, where the tools follow them.  Argument: the bits of cpu (fastp.h). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "ops.h"
#include "fastp.h"

static fastp_curve curves[2] __attribute__((aligned(64)));
static fastp_extra extra[2] __attribute__((aligned(64)));
static struct { fastp_peer p; char room[1024]; } kept[2] __attribute__((aligned(64)));
#define C (curves + op->len / 66)
#define E (extra + op->len / 66)
#define L op->len
#define AREA char area[2][21 * 4096] __attribute__((aligned(64))); fastp_work *w = (fastp_work *)area[0]; fastp_peer *peer = (fastp_peer *)area[1]; (void)peer
static int base(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_public_key(C, w, out, in); }
static int ecdh(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_ecdh(C, w, out, in, in + L, in + 3 * L); }
static int ecdh_peer(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
    AREA;
    return fastp_prepare_peer(C, w, peer, in + L, in + 3 * L) ? 1 : fastp_ecdh_prepared(C, w, out, in, peer);
}
static int prepare(const struct ct_op *op, uint8_t *out, const uint8_t *in) { /* one byte of output, so that the run counts */
    AREA;
    out[0] = in[2 * L + 40];
    return fastp_prepare_peer(C, w, peer, in, in + 2 * L);
}
static int ecdh_with(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_ecdh_prepared(C, w, out, in, &kept[L / 66].p); }
static int sign(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_sign(C, w, out, in, in + L, in + 2 * L, L == 48 ? 48 : 64); }
static int multiply(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_multiply(C, E, w, out, in, in + L, in + 3 * L); }
static int keys8(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_public_keys8(C, E, w, out, in); }
static int sign8(const struct ct_op *op, uint8_t *out, const uint8_t *in) { AREA; return fastp_sign8(C, E, w, out, in, in + 8 * L, in + 16 * L, L == 48 ? 48 : 64); }
#define OPS(c, l) {c, "mul_base", "N", 0, 0, base, 0, l}, {c, "ecdh", "NpE", 0, 0, ecdh, 0, l}, {c, "ecdh_peer", "NpE", 0, 0, ecdh_peer, 0, l}, \
    {c, "prepare_peer", "pE", 0, 0, prepare, 0, l}, {c, "ecdh_with", "N", 0, 0, ecdh_with, 0, l}, {c, "ecdsa_sign", "NNE", 0, 0, sign, 0, l}, \
    {c, "multiply", "NpE", 0, 0, multiply, 0, l}, {c, "keys8", "8N", 0, 0, keys8, 0, l}, {c, "sign8", "8N8N8E", 0, 0, sign8, 0, l}
static const struct ct_op ops[] = {OPS("P-384", 48), OPS("P-521", 66)};
static char name[64];
static const struct ct_lib lib = {CT_ABI, name, sizeof ops / sizeof *ops, ops};

const struct ct_lib *ct_open(const char *arg) {
    static fastp_work w[2] __attribute__((aligned(64)));
    snprintf(name, sizeof name, NAME "-%s", arg);
    for (int i = 0; i < 2; i++) {
        uint8_t d[66] = {0}, q[132];
        for (int j = 1; j < 48 + 18 * i; j++) d[j] = (uint8_t)(37 * j + 11);
        if (fastp_init(curves + i, w, i ? 521 : 384, (unsigned)atoi(arg)) || fastp_public_key(curves + i, w, q, d) || fastp_prepare_peer(curves + i, w, &kept[i].p, q, d + 3)
            || fastp_extend(curves + i, extra + i)) return NULL;
    }
    return &lib;
}
