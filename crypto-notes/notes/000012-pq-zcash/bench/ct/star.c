/* delivery/lwe-diversified-addresses/check_field.c: the two-stage trial over 32 keys, and the loading of the keys. */
#include "adapter.h"
#define main test_main
#include "check_field.c"
#undef name

enum { KEYS = 32 };
static Wallet *list(const u8 *key, int equal) { /* equal: the key that is listed twice, or 0 */
    memcpy(&counter, key, 8);
    Wallet *w = wallets(KEYS + 1);
    if (equal) w[equal] = w[3];
    return w;
}
typedef struct { Group g[KEYS / 16]; u8 c[CT + 32], ad[32]; } Trial;
PREPARE(trial) { /* Case, Key, coins */
    WORK(Trial);
    static const int payee[] = {3, 0, 31, 3, 3, KEYS};
    Wallet *keys = list(in + 1, in[0] == 3 ? 20 : 0);
    Group *g = load_keys(keys, KEYS);
    memcpy(&counter, in + 33, 8), payment(keys + (in[0] < 6 ? payee[in[0]] : 20));
    if (in[0] == 4) rnd(c, CT);
    if (in[0] == 6 || in[0] == 7) memset(c, 6 - in[0], CT);
    c[0] ^= in[0] == 8, c[LU] ^= in[0] == 9, c[LC] ^= in[0] == 10, ad[0] ^= in[0] == 11;
    u64x8 accept[KEYS / 8], any = {0};
    dec_star(accept, d1, m1, g, KEYS, c, ad, 2);
    for (int i = 0; i < KEYS; i++) any[0] |= accept[i / 8][i % 8];
    EXPECT(!any[0] == (in[0] > 3));
    memcpy(w->g, g, sizeof w->g), memcpy(w->c, c, CT), memcpy(w->ad, ad, 32), free(g), free(keys);
    SECRET(g), SECRET(c);
}
RUN(star) { WORK(const Trial); dec_star((u64x8 *)out, out + 8 * KEYS, out + 8 * KEYS + 16, w->g, KEYS, w->c, w->ad, 2); return 0; }
PREPARE(keys) {
    Wallet *w = list(in + 1, in[0] * 10);
    memcpy(work, w, op->work_len), memset(secret, 1, op->work_len), free(w);
}
RUN(load) {
    Group *g = load_keys((const Wallet *)work, KEYS);
    for (int i = 0; i < KEYS / 16; i++) memcpy(out + i * sizeof g->live, g[i].live, sizeof g->live);
    memcpy(out + 8 * KEYS, g->sd, 64), free(g);
    return (void)op, 0;
}

static const struct ct_op ops[] = {
    {SET, "load", "Case:distinct|equal-near|equal-far|equal-late,Key:32", 8 * KEYS + 64, 0, KEYS * sizeof(Wallet), keys, load},
    {SET, "star", "Case:fourth|first|last|twice|filler|other|zeros|ones|u|v|field|label,Key:32,coins:8", 8 * KEYS + 48, 0, sizeof(Trial), trial, star},
};
LIBRARY("check-field", init(1))
