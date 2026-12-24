/* adapter.c: the calls on secrets of ../../code/small for the shared tools (ct.h), linked with its C or with small_shim.rs.
 * Argument: a backend of backend.h.  With -DKEYED (make keyed) ECDH is timed from the first use of the key.
 * With -DPROBE (make aim, count) keys8 and sign8 take one input, for the first of the eight places. */
#include <stdio.h>
#include <unistd.h>
#include <sys/mman.h>
#include <sys/random.h>
#include "ct.h"
#include "fastp.h"
#include "backend.h"

static fastp_curve curves[2] __attribute__((aligned(64)));
static fastp_extra extra[2] __attribute__((aligned(64)));
static fastp_work work[2] __attribute__((aligned(64))); /* room for the crate's */
static uint8_t fixed[2][132];
enum { SLOT_BYTES = 84 * 1024, PLACES = 16 };           /* a peer, and before it the crate's header */
static uint8_t *pool, used[PLACES];
static fastp_peer *kept[2];
#define C (curves + op->len / 66)
#define E (extra + op->len / 66)
#define L op->len
static fastp_peer *slot(void) { /* the two fixed peers lie at other places in each process */
    uint16_t i;
    do if (getentropy(&i, 2)) abort(); while (used[i % PLACES]);
    used[i % PLACES] = 1;
    return (fastp_peer *)(pool + (size_t)(i % PLACES) * SLOT_BYTES);
}
static uint64_t st[2], fresh[4];
static const uint8_t *seed(void) { /* new for each call, whatever the class */
    for (int i = 0; i < 4; i++) { uint64_t a = st[0], b = st[1]; st[0] = b; a ^= a << 23; st[1] = a ^ b ^ a >> 17 ^ b >> 26; fresh[i] = st[1] + b; }
    return (const uint8_t *)fresh;
}
#define OP(name) static __attribute__((unused)) int name(const struct ct_op *op, uint8_t *out, const uint8_t *in)
OP(sign) { return fastp_sign(C, work, out, in, in + L, in + 2 * L, L == 48 ? 48 : 64); }
OP(base) { return fastp_public_key(C, work, out, in); }
OP(ecdh_with) { return fastp_ecdh_prepared(C, work, out, in, kept[L / 66]); }
OP(ecdh_fixed) { return fastp_ecdh(C, work, out, in, fixed[L / 66], seed()); }
OP(ecdh) { return fastp_ecdh(C, work, out, in, in + L, seed()); }
OP(multiply) { return fastp_multiply(C, E, work, out, in, fixed[L / 66], seed()); }
OP(keys8) { return fastp_public_keys8(C, E, work, out, in); }
OP(sign8) { return fastp_sign8(C, E, work, out, in, in + 8 * L, in + 16 * L, 64); }
#ifdef PROBE
static uint8_t eight[2][3][528], all[1056];
#define IN(i) eight[L / 66][i]
OP(keys1) { memcpy(IN(0), in, L); int r = keys8(op, all, IN(0)); memcpy(out, all, 2 * L); return r; }
OP(sign1) {
    size_t n = L == 48 ? 48 : 64;
    memcpy(IN(0), in, L), memcpy(IN(1), in + L, L), memcpy(IN(2), in + 2 * L, n);
    int r = fastp_sign8(C, E, work, all, IN(0), IN(1), IN(2), n);
    memcpy(out, all, 2 * L);
    return r;
}
#define EIGHT(c, l, digest, eight) {c, "sign8", "Key:" #l ",Nonce:" #l ",digest:" #digest, 2 * l, 0, 0, 0, sign1, 0, l}, {c, "keys8", "Key:" #l, 2 * l, 0, 0, 0, keys1, 0, l}
#else
#define EIGHT(c, l, digest, eight) \
    {c, "sign8", "Signers:" #eight ",Nonces:" #eight ",digest:512", 16 * l, 0, 0, 0, sign8, 0, l}, {c, "keys8", "Keys:" #eight, 16 * l, 0, 0, 0, keys8, 0, l}
#endif
#ifdef KEYED
#define FROM "_key"
#else
#define FROM ""
#endif
#define OPS(c, l, twice, digest, eight) \
    {c, "ecdsa_sign", "Key:" #l ",Nonce:" #l ",digest:" #digest, 2 * l, 0, 0, 0, sign, 0, l}, {c, "mul_base", "Key:" #l, 2 * l, 0, 0, 0, base, 0, l}, \
    {c, "ecdh_with", "Key:" #l, l, 0, 0, 0, ecdh_with, 0, l}, {c, "ecdh_fixed" FROM, "Key:" #l, l, 0, 0, 0, ecdh_fixed, 0, l}, \
    {c, "ecdh" FROM, "Key:" #l ",point:" #twice, l, CT_VARIES, 0, 0, ecdh, 0, l}, {c, "multiply", "Key:" #l, 2 * l, 0, 0, 0, multiply, 0, l}, \
    EIGHT(c, l, digest, eight)
static const struct ct_op ops[] = {OPS("P-384", 48, 96, 48, 384), OPS("P-521", 66, 132, 64, 528)};
static char name[64];
static const struct ct_lib lib = {CT_ABI, name, sizeof ops / sizeof *ops, ops};

const struct ct_lib *ct_open(const char *arg) {
    unsigned cpu;
    if (backend(arg, &cpu) || getentropy(st, 16)) return NULL;
    snprintf(name, sizeof name, NAME "-%s", arg);
    pool = mmap(0, (size_t)PLACES * SLOT_BYTES, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    memset(pool, 0, (size_t)PLACES * SLOT_BYTES);
    for (int i = 0; i < 2; i++) {
        uint8_t d[66] = {0};
        for (int j = 1; j < 48 + 18 * i; j++) d[j] = (uint8_t)(37 * j + 11);
#ifdef PROBE
        for (int j = 0; j < 3 * 528; j++) ((uint8_t *)eight[i])[j] = j % 528 % (48 + 18 * i) ? *seed() : 0;
#endif
        if (fastp_init(curves + i, work, i ? 521 : 384, cpu) || fastp_public_key(curves + i, work, fixed[i], d)
            || fastp_prepare_peer(curves + i, work, kept[i] = slot(), fixed[i], seed()) || fastp_extend(curves + i, extra + i)) return NULL;
    }
    return &lib;
}
