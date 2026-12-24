/* delivery/delivery-and-authority/many-key-kem/fast.c, with 64 keys. */
#include "adapter.h"
#include "fast.c"

enum { G = 64 };
static params shared;
typedef struct { group keys[G / KEYS]; u32 order[G], dt[8], sd[8]; address a; u8 ct[BATCH][CT_BYTES], ad[BATCH][32], d[16], mu[32]; } Trial;
static void keep(Trial *w, API(wallet) *k) {
    memcpy(w->keys, k->keys, sizeof w->keys), memcpy(w->order, k->order, sizeof w->order), memcpy(w->dt, k->dt, 32), memcpy(w->sd, k->sd, 32);
}
static API(wallet) kept(const Trial *w) {
    API(wallet) k = {G, {0}, {0}, (group *)w->keys, (u32 *)w->order};
    memcpy(k.dt, w->dt, 32), memcpy(k.sd, w->sd, 32);
    return k;
}
PREPARE(payments) { /* Case, Key, coins */
    WORK(Trial);
    API(wallet) *k = API(open)(in + 1, G), to = *k;
    for (u8 i = 0; i < BATCH; i++) {
        u8 r[112], *c = w->ct[i];
        address a;
        opened o;
        keyed(r, sizeof r, in + 33, &i, 1), memcpy(w->ad[i], r + 48, 32), seed_canonical(r + 16);
        if (in[0] == 2) memcpy(to.dt, r + 80, 32), kem_seed((u8 *)to.sd, r + 80);
        API(addr)(&a, &to, r);
        if (in[0] == 8) a.sg[0] ^= 1;
        API(enc)(c, &a, r + 16, w->ad[i]);
        if (in[0] == 1) API(fill)(c, r + 80);
        if (in[0] == 3 || in[0] == 4) memset(c, 3 - in[0], CT_BYTES);
        c[0] ^= in[0] == 5, c[U_BYTES] ^= in[0] == 6, c[CT_BYTES - 1] ^= in[0] == 7;
        API(dec)(&o, 0, k, c, w->ad[i], 1);
        EXPECT(o.ok == (in[0] == 0));
    }
    keep(w, k), API(close)(k);
    SECRET(keys), SECRET(dt), SECRET(sd), SECRET(ct);
}
RUN(dec) { WORK(const Trial); API(wallet) k = kept(w); API(dec)((opened *)out, 0, &k, w->ct[0], w->ad[0], op->len); return 0; }
typedef struct { API(wallet) k; address a; u8 mu[32], ad[32]; } Payee;
PREPARE(payee) { /* Mu, D, Key */
    WORK(Payee);
    w->k.g = G, memcpy(w->k.dt, in + 48, 32), kem_seed((u8 *)w->k.sd, in + 48);
    memcpy(w->mu, in, 32), seed_canonical(w->mu), API(addr)(&w->a, &w->k, in + 32);
    SECRET(k.dt), SECRET(k.sd), SECRET(mu), SECRET(a);
}
RUN(enc) { WORK(const Payee); API(enc)(out, &w->a, w->mu, w->ad); return 0; }
RUN(addr) { WORK(const Payee); API(addr)((address *)out, &w->k, w->a.d); return 0; }
RUN(fill) { (void)op; API(fill)(out, work); return 0; }
RUN(table) { API(wallet) *k = API(open)(work, G); memcpy(out, k->keys, op->out_len), API(close)(k); return 0; }

#define CASES "Case:valid|filler|other|zeros|ones|u|v|x|tag,Key:32,coins:32"
static const struct ct_op ops[] = {
    {SET, "addr", "mu:32,D:16,Key:32", sizeof(address), 0, sizeof(Payee), payee, addr},
    {SET, "fill", "Key:32", CT_BYTES, 0, 0, 0, fill},
    {SET, "enc", "Mu:32,d:16,key:32", CT_BYTES, 0, sizeof(Payee), payee, enc},
    {SET, "dec", CASES, sizeof(opened), 0, sizeof(Trial), payments, dec, 0, 1},
    {SET, "dec-four", CASES, BATCH * sizeof(opened), 0, sizeof(Trial), payments, dec, 0, BATCH},
    {SET, "table", "Key:32", 64, 0, 0, 0, table},
};
LIBRARY("many-key", (params_init(&shared, (const u8[32]){2}), API(setup)(&shared)))
