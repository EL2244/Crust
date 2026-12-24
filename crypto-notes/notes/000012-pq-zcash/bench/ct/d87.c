/* delivery/lwe-diversified-addresses/d87.h */
#include "adapter.h"
#include "d87.h"

typedef struct { Key k; u8 name[48], ek[EK], mu[32], ad[32], c[CT + 4]; } Trial;
static void address(Trial *w, const u8 *dt) {
    static Table x;
    d87_key(&w->k, dt), d87_tag(w->name, &w->k), d87_table(&x, w->name), d87_addr(w->ek, &w->k, &x, w->name);
}
PREPARE(payment) { /* Case, Key, coins */
    WORK(Trial);
    u8 r[112], d[16], mu[32];
    xof(&P.H, r, sizeof r, in + 33, 8);
    memcpy(w->name, r, 16), memcpy(w->mu, r + 16, 30), memcpy(w->ad, r + 48, 32);
    address(w, in[0] == 2 ? r + 80 : in + 1), d87_enc(w->c, w->name, w->ek, w->mu, w->ad), d87_key(&w->k, in + 1);
    if (in[0] == 1) xof(&P.G, w->c, CT, r, 32);
    if (in[0] == 3 || in[0] == 4) memset(w->c, 3 - in[0], CT);
    w->c[0] ^= in[0] == 5, w->c[CU] ^= in[0] == 6, w->c[CT - 1] ^= in[0] == 7;
    if (in[0] == 8) { /* u as near to zero as its rounding allows */
        List y;
        i32 j[LEN + 1];
        for (int p = 0; p < N; p++) y[p] = cp(all(BU), P.T[p], all(0));
        from_list(j, y), pack(w->c, j, BU, LEN);
    }
    EXPECT(d87_dec(d, mu, &w->k, w->c, w->ad) == (in[0] == 0));
    SECRET(k), SECRET(c);
}
RUN(dec) { WORK(const Trial); out[48] = d87_dec(out, out + 16, &w->k, w->c, w->ad); return 0; }
PREPARE(payee) { /* Mu, D, Key */
    WORK(Trial);
    SEED(mu, in), memcpy(w->name, in + 32, 16);
    address(w, in + 48);
    SECRET(k), SECRET(name); /* Enc tests the public key */
}
RUN(enc) { WORK(const Trial); return !d87_enc(out, w->name, w->ek, w->mu, w->ad); }
RUN(addr) { static Table x; WORK(const Trial); d87_table(&x, w->name), d87_addr(out, &w->k, &x, w->name); return 0; }
RUN(key) { (void)op; d87_key((Key *)out, work); return 0; }
/* The sampler's input is long, so the classes give its first part and its pool, and prepare repeats the first part
 * without the words that escape to the pool. */
PREPARE(words) {
    (void)op;
    for (int i = 0; i < 18; i++) memcpy(work + 4 * LEN * i, in, 4 * LEN);
    for (u32 *x = (u32 *)work + LEN; x < (u32 *)work + NG; x++) *x ^= (*x >> 1 == 0x7fffffff) << 1;
    memcpy(work + 4 * NG, in + 4 * LEN, 384), memset(secret, 1, 4 * NG + 384);
}
RUN(sampler) { (void)op; sample((i32 *)out, (const u32 *)work); return 0; }
RUN(decoder) { (void)op; decode(out, (const i32 *)work); return 0; }

static const struct ct_op ops[] = {
    {SET, "decode", "Lam:1024", 32, 0, 0, 0, decoder},
    {SET, "key", "Key:32", sizeof(Key), 0, 0, 0, key},
    {SET, "sample", "Words:7552", 4 * NG, 0, 4 * NG + 384, words, sampler},
    {SET, "addr", "mu:32,D:16,Key:32", EK, 0, sizeof(Trial), payee, addr},
    {SET, "enc", "Mu:32,d:16,key:32", CT, 0, sizeof(Trial), payee, enc},
    {SET, "dec", "Case:valid|filler|other|zeros|ones|u|v|x|u-zero,Key:32,coins:8", 49, 0, sizeof(Trial), payment, dec},
};
LIBRARY("d87", d87_init())
