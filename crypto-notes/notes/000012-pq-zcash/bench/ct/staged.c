/* sets/cell-light-clients/trial.c: both trials for an account of eight keys. */
#include "adapter.h"
#define TRIALS_ONLY
#include "trial.c"

typedef struct { Account w; u8 c[C], ad[32]; } Trial;
PREPARE(cell) { /* Case, Key, coins; the first six cases are the kinds of trial.c */
    WORK(Trial);
    static Account other;
    u8 out[48], own[32], dt[32];
    unsigned seed;
    memcpy(&seed, in + 33, 4), srand(seed), fill(dt, 32);
    memcpy(own, in + 1, 32);
    while (in[0] == 5 && scope(own, (u8[16]){0})) own[0]++; /* as in trial.c, only the pass bit refuses the dummy's ciphertext */
    account(&w->w, own), account(&other, dt);
    sample(w->c, w->ad, &w->w, &other, in[0]);
    if (in[0] > 5) memset(w->c, 6 - in[0], C);
    EXPECT(!staged(out, &w->w, w->c, w->ad) == (in[0] != 0));
    SECRET(w), SECRET(c);
}
RUN(two) { WORK(const Trial); out[48] = staged(out, &w->w, w->c, w->ad); return 0; }
RUN(one) { WORK(const Trial); out[48] = dec(out, &w->w, w->c, w->ad); return 0; }

#define CASES "Case:valid|ct|wrap|other-key|other|dummy|zeros|ones,Key:32,coins:4"
static const struct ct_op ops[] = {
    {SET, "staged", CASES, 49, 0, sizeof(Trial), cell, two},
    {SET, "dec", CASES, 49, 0, sizeof(Trial), cell, one},
};
LIBRARY("light", tables())
