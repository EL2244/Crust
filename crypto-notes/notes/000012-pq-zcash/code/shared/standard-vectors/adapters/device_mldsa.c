// Image. Input: the words of head, then the key, the context, the message (or mu) and the randomness or the signature.
#include "mldsa.h"
enum { KEYGEN, SIGN_SEED, SIGN_KEY, VERIFY };
static const struct {
    u32 op, is_mu, key, ctx, msg;
} *const head = (const void *)HOST;
static mldsa x;

static void matrix(void) {
#if MATRIX == 2
    for (int i = 0; i < K * L; i++) entry(&x, i / L, i % L, x.p), pack(x.a + 768 * i, x.p, 24);
#endif
}
// skDecode, into the form that the layout with expanded secrets keeps
static void load_key(const u8 *sk) {
#if KEEP_S
    enum { BITS = ETA == 2 ? 3 : 4 };
    copy(x.rho, sk, 32), copy(x.key, sk + 32, 32), copy(x.tr, sk + 64, 64), matrix();
    for (int j = 0; j < K + L; j++) {
        u32 *b = (u32 *)x.p;
        for (int n = 0; n < 256; n++) ((u8 *)b)[n] = 2 * ETA - field(sk + 128 + 32 * BITS * j, n, BITS);
        for (int i = 0; i < 32; i++) x.s[32 * j + i] = b[i] | b[i + 32] << 4;
    }
    copy(x.t0, sk + 128 + 32 * BITS * (K + L), 416 * K);
#endif
}
static void load_public(const u8 *pk) {
#if KEEP_T
    copy(x.rho, pk, 32), copy(x.t1, pk + 32, 320 * K), shake256(x.tr, 64, pk, PK_BYTES), matrix();
#endif
}

void _start(void) {
    const u8 *key = (const u8 *)(head + 1), *ctx = key + head->key, *msg = ctx + head->ctx, *last = msg + head->msg;
    if (head->op == VERIFY)
        load_public(key), copy(x.w, last, SIG_BYTES);
    else if (head->op == SIGN_KEY)
        load_key(key);
    else
        ml_keygen(&x, key);
    if (head->is_mu)
        copy(x.mu, msg, 64);
    else
        ml_message(&x, ctx, head->ctx, msg, head->msg);
    if (head->op == VERIFY)
        COUNT(ml_verify(&x));
    else if (head->op == KEYGEN) {
        port_send(x.rho, 32);
        for (int i = 0; i < K; i++) port_send(t1_row(&x, i), 320);
    } else if (ml_hedge(&x, last), ml_sign(&x))
        port_send(x.w, SIG_BYTES);
    else
        COUNT(1);
    MARK(99);
}
