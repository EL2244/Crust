/* delivery/diversified-kem/kem.c and the readers of delivery/one-key-kem-wallets/memo.c, which includes it.
 * NK counts calls of Keccak.  It is reset so that the public state of two runs is equal. */
#include "adapter.h"
#include "memo_common.h"

static void context(u8 *w, const u8 *d) { O(tT, w, 32, d, 16); }
static void reseed(const u8 *coins) { memcpy(&ct, coins, 8); }

typedef struct { Key k; u8 a[1584], c[LC], d[16], mu[32], ad[32]; } Trial;
PREPARE(payment) { /* Case, Key, coins */
    WORK(Trial);
    u8 P[144], o[80];
    reseed(in + 33), R(w->d, 16), R(w->mu, 30), R(w->ad, 32);
    if (in[0] == 2) R(o, 32);
    dk_key(&w->k, in[0] == 2 ? o : in + 1), dk_addr(w->a, &w->k, w->d), dk_enc(w->c, P, w->a, w->mu, w->ad), dk_key(&w->k, in + 1);
    if (in[0] == 1) R(w->c, LC);
    if (in[0] == 3 || in[0] == 4) memset(w->c, 3 - in[0], LC);
    w->c[0] ^= in[0] == 5, w->c[LU] ^= in[0] == 6, w->c[LC - 1] ^= in[0] == 7;
    if (in[0] == 8) { /* u as near to zero as its rounding allows */
        u32 u[M];
        for (int i = 0; i < M; i++) u[i] = Tu[i] >> 21;
        pk(w->c, u, 11, M);
    }
    EXPECT(dk_open(o, &w->k, w->c, w->ad, context) == (in[0] == 0));
    SECRET(k), SECRET(c);
}
RUN(open_op) { WORK(const Trial); NK = 0; out[80] = dk_open(out, &w->k, w->c, w->ad, context); return 0; }
PREPARE(address_of) { /* Mu, D, Key */
    WORK(Trial);
    SEED(mu, in), memcpy(w->d, in + 32, 16);
    dk_key(&w->k, in + 48), dk_addr(w->a, &w->k, w->d);
    SECRET(k), SECRET(d), SECRET(a);
}
RUN(seal_op) { WORK(const Trial); NK = 0; return !dk_seal(out + 32, out, w->a, w->mu, w->ad, w->ad); }
RUN(addr_op) { WORK(const Trial); NK = 0; dk_addr(out, &w->k, w->d); return 0; }
RUN(key_op) { (void)op; NK = 0; dk_key((Key *)out, work); return 0; }
RUN(narrow_op) { (void)op; nar((i32 *)out, (const u32 *)work); return 0; }
RUN(wide_op) { (void)op; wide((u32 *)out, (const u32 *)work, M); return 0; }
RUN(decode_op) { (void)op; decode(out, (const i32 *)work); return 0; }

typedef struct { Wallet w; Pay p; } Entry;
PREPARE(entry_of) { /* Case, Key, coins */
    WORK(Entry);
    Account other;
    Found f;
    reseed(in + 1), fresh(&w->w), account(&other, RW(), RW());
    reseed(in + 33), pay(&w->p, in[0] == 4 ? &other : w->w.a + (in[0] == 1 ? 0 : in[0] == 2 ? 7 : 3));
    u8 *e = (u8 *)w->p.e;
    if (in[0] == 3) R(e, sizeof w->p.e);
    if (in[0] == 5) memset(e, 0, sizeof w->p.e);
    e[16] ^= in[0] == 6, e[96] ^= in[0] == 7, e[256] ^= in[0] == 8;
    shared_trial(&f, &w->w, w->p.e, w->p.ad, w->p.pairs, 4, 1, 0);
    EXPECT(!f.ok == (in[0] > 2));
    SECRET(w), SECRET(p.e), SECRET(p.pairs);
}
RUN(shared_op) { WORK(const Entry); NK = 0; shared_trial((Found *)out, &w->w, w->p.e, w->p.ad, w->p.pairs, 4, op->len, 0); return 0; }
RUN(full_op) { WORK(const Entry); NK = 0; full_trials((Found *)out, &w->w, w->p.e, w->p.ad, w->p.pairs, 4); return 0; }

#define ENTRIES "Case:fourth|first|last|filler|other|zeros|position|owner|u,Key:32,coins:8"
static const struct ct_op ops[] = {
    {SET, "narrow", "Words:4480", 4 * M, 0, 0, 0, narrow_op},
    {SET, "wide", "Words:16768", 4 * M, 0, 0, 0, wide_op},
    {SET, "decode", "Lam:1024", 32, 0, 0, 0, decode_op},
    {SET, "key", "Key:32", sizeof(Key), 0, 0, 0, key_op},
    {SET, "addr", "mu:32,D:16,Key:32", 1584, 0, sizeof(Trial), address_of, addr_op},
    {SET, "seal", "Mu:32,d:16,key:32", 32 + LC, 0, sizeof(Trial), address_of, seal_op},
    {SET, "open", "Case:valid|filler|other|zeros|ones|u|v|x|u-zero,Key:32,coins:8", 81, 0, sizeof(Trial), payment, open_op},
    {SET, "shared", ENTRIES, sizeof(Found), 0, sizeof(Entry), entry_of, shared_op, 0, 0},
    {SET, "shared-owner", ENTRIES, sizeof(Found), 0, sizeof(Entry), entry_of, shared_op, 0, 1},
    {SET, "full", ENTRIES, NA * sizeof(Found), 0, sizeof(Entry), entry_of, full_op},
};
LIBRARY("diversified", memo_init(1, byte(7)))
