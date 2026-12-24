// test_cuts FILE LN CUTS K: planted faults. test_cuts FILE LN 1 K BITS: K runs of a prover that fills the slots with
// false cells, against a round of BITS bits
#include "params.h"
#include "outer.h"
#include "block.h"
#include "shapes.h"
#include "front.h"
static u64 rs = 88172645463325252ULL;
static u64 rn() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs * 0x2545F4914F6CDD1DULL;
}
static int n, R, cuts;
static u8 *fl, *pf, *cut, *live, fresh[32];
static const u8 **rec;
static size_t w, len, m;
#define IDX(i) (*(u32 *)rec[i])
#define CELLS(i) (*(u32 *)(rec[i] + 4))
static int load() {
    int bad = 0;
    for (int i = 0; i < R; i++) bad += !!fr_admit(i, rec[i], rec[i] + pk->nrec);
    fr_seal(R);
    return bad;
}
static void prove() { len = fr_prove(fresh, pf, 1 << 20); }
static int check() {
    m = cuts ? fr_cut(live, cut) : 0;
    return fr_verify(R, live, rec, cut, m, pf, len) == 1;
}
static void only(int a, int b) {
    memset(live, 0, n);
    live[a] = 1;
    if (b >= 0) live[b] = 1;
}
static int find(int c, int from) {
    while (CELLS(from) != c || IDX(from)) from++;
    return from;
}
static u8 *spoil(int i) {
    u8 *p = (u8 *)rec[i] + pk->nrec + 440 + 8 * (i % 500);
    *p ^= 1;
    return p;
} // a coefficient of the cell proof's second message
int main(int c, char **a) {
    int LN = atoi(a[2]), K = atoi(a[4]);
    n = R = 1 << LN;
    cuts = atoi(a[3]);
    static u8 tb[32768];
    FILE *f = fopen(a[1], "rb");
    fread(tb, 1, 32768, f);
    f_init();
    shape(LN, cuts);
    if (c > 5) ks.g = ks.b = ks.bh = 0;
    fr_init(SET, tb, LN, cuts, 1);
    w = pk->nrec + pk->nbody;
    fl = big(w * n);
    pf = big(1 << 20);
    cut = big(96 * n);
    live = malloc(n);
    rec = malloc(8 * n);
    fread(fl, w, n, f);
    for (int i = 0; i < n; i++) rec[i] = fl + w * i;
    while (IDX(R - 1) + 1 < CELLS(R - 1)) R--;
    if (c > 5) {
        fr_small = atoi(a[5]);
        fr_aim = malloc(8 * n);
        fr_lucky = malloc(n);
        int s = 0, win = 0, hit = 0;
        for (int i = 0; i < R; i++) {
            spoil(i);
            fr_aim[2 * i] = CELLS(i) > 1 ? 1 << 30 : s,
                       fr_aim[2 * i + 1] = CELLS(i) > 1 ? 1 << 29 : s + (1 << fr_small - 1);
            s += CELLS(i) == 1;
        }
        int bad = load();
        for (int k = 0; k < K; k++) {
            *(u64 *)fresh = rn();
            prove();
            int j = 0;
            while (j < R && !fr_lucky[j]) j++;
            hit += j < R;
            only(j < R ? j : 0, -1);
            win += check();
        }
        printf(
            "%d false cells, %d of them alone in their versions, each betting on 2 of %d values: a false cell shown and accepted in %d of %d runs (%d bets won), law %.1f\n",
            bad, s, 1 << fr_small, win, K, hit, K * 2. * s / (1 << fr_small));
        return 0;
    }
    memset(live, 1, n);
    int bad = load(), acc = 0;
    prove();
    printf("cuts %d, %d cells: refused by Check %d, accepted %d\n", cuts, R, bad, check());
    u8 *p2 = big(1 << 20);
    memcpy(p2, pf, len);
    prove();
    printf("a second run gives the same bytes: %d\n", !memcmp(p2, pf, len));
    for (int k = 0; k < 8 * K; k++) {
        size_t i = k & 1 ? rn() % len : rn() % (fr_sz[0] + kb_sz[0]);
        u8 b = 1 << rn() % 8;
        pf[i] ^= b;
        acc += check();
        pf[i] ^= b;
    }
    printf("flipped bits of the proof accepted %d/%d; shortened %d, extended %d\n", acc, 8 * K,
           fr_verify(R, live, rec, cut, 0, pf, len - 1) == 1, fr_verify(R, live, rec, cut, 0, pf, len + 1) == 1);
    acc = 0;
    for (int k = 0; k < 2 * K; k++) {
        u8 *p = (u8 *)rec[rn() % R] + rn() % pk->nrec, b = 1 << rn() % 8;
        *p ^= b;
        acc += check();
        *p ^= b;
    }
    printf("flipped bits of a record accepted %d/%d\n", acc, 2 * K);
    load();
    if (cuts) {
        prove();
        for (int i = 0, v = -1; i < R; i++) v += !IDX(i), live[i] = v % 3 == 0 && i < R / 2;
        int ok = check();
        acc = 0;
        for (int k = 0; k < 2 * K; k++) {
            size_t i = rn() % m;
            u8 b = 1 << rn() % 8;
            cut[i] ^= b;
            acc += fr_verify(R, live, rec, cut, m, pf, len) == 1;
            cut[i] ^= b;
        }
        printf("a cut of %zu bytes accepted %d, with a flipped bit %d/%d\n", m, ok, acc, 2 * K);
        int j = find(2, 0);
        only(j, -1);
        printf("half a version accepted %d\n", check());
        memset(live, 1, n);
    }
    acc = 0;
    int t = 0;
    for (fr_lie = 0; fr_lie < 66; fr_lie++)
        if (cuts ? fr_lie < 23 || (fr_lie >= 40 && fr_lie < 40 + LN) || fr_lie >= 60
                 : (fr_lie < 16 && fr_lie % 10 < 6 && (fr_lie > 9 || fr_lie < 3)) ||
                       (fr_lie >= 20 && fr_lie < 40 && fr_lie % 10 < 3) || (fr_lie >= 40 && fr_lie < 40 + LN) ||
                       (fr_lie >= 60 && fr_lie < 65)) {
            prove();
            acc += check();
            t++;
        }
    fr_lie = -1;
    printf("one false message of the front end accepted %d/%d\n", acc, t);
    acc = bad = 0;
    for (int k = 0; k < 2 * K; k++) {
        u8 *p = (u8 *)rec[rn() % R] + pk->nrec + (k & 1 ? rn() % pk->nbody : rn() % 440), b = 1 << rn() % 8;
        *p ^= b;
        bad += load();
        prove();
        acc += check();
        *p ^= b;
    }
    printf("changed bodies forced in: refused by Check %d, accepted %d/%d\n", bad, acc, 2 * K);
    acc = 0;
    for (int k = 0; k < 4 * K; k++) {
        load();
        int i = rn() % n, cl = rn() % (pk->calls - 1), l = k % 4 == 0 ? 16 : k % 4 == 1 ? 17 + rn() % 8 : rn() % 25;
        V *p = fr_in + ((long)(i >> 3) * CH * 64 + cl) * 25, *o = fr_out + (p - fr_in);
        ((u64 *)(p + l))[i & 7] ^= 1ULL << (k % 4 == 0 ? 48 + rn() % 16 : rn() % 64);
        if (k % 8 != 7) memcpy(o, p, 1600), kp8(o, HR);
        prove();
        acc += check();
    }
    printf("one bit of the table changed, accepted %d/%d\n", acc, 4 * K);
    {
        int j = find(2, 0), k = find(2, j + 1);
        const u8 *x = rec[j + 1];
        rec[j + 1] = rec[k + 1];
        rec[k + 1] = x;
        load();
        prove();
        printf("second cells of two versions exchanged: accepted %d\n", check());
        rec[k + 1] = rec[j + 1];
        rec[j + 1] = x;
        if (cuts) {
            load();
            u64 *cp = (u64 *)(fr_in + ((long)((j + 1) >> 3) * CH * 64 + pk->cp / 136) * 25) + ((j + 1) & 7);
            V *q = (V *)(cp - ((j + 1) & 7)), *o = fr_out + (q - fr_in);
            *cp ^= 1;
            memcpy(o, q, 1600);
            kp8(o, HR);
            prove();
            only(0, -1);
            printf("a false copy of a link in a dead slot: accepted %d\n", check());
            // slots: first cell of one version, then both cells of another; the middle one is cut
            const u8 *s[3] = {rec[j], rec[j + 1], rec[j + 2]};
            rec[j + 1] = rec[k];
            rec[j + 2] = rec[k + 1];
            load();
            for (fr_drop = 0; fr_drop < 3; fr_drop += 2) {
                prove();
                only(j, j + 2);
                printf("two versions spliced over a dead slot, %s: accepted %d\n",
                       fr_drop ? "rule dropped" : "rule kept", check());
            }
            fr_drop = 0;
            memcpy(rec + j, s, 24);
            fr_false = 0;
            fr_helper = find(1, 1);
            u8 *p = spoil(0);
            load();
            for (fr_drop = 0; fr_drop < 2; fr_drop++) {
                prove();
                only(0, -1);
                printf("a false cell cancelled by the weight of a dead slot, %s: accepted %d\n",
                       fr_drop ? "summed before a is absorbed" : "a absorbed first", check());
            }
            fr_drop = 0;
            fr_false = -1;
            *p ^= 1;
        }
    }
    memset(live, 1, n);
    R -= 11;
    while (IDX(R - 1) + 1 < CELLS(R - 1)) R--;
    load();
    prove();
    printf("%d cells and %d pads accepted %d", R, n - R, check());
    if (cuts) {
        only(find(1, R - 9), -1);
        int ok = check();
        printf(", cut to one cell %d (%zu bytes)", ok, m);
    }
    puts("");
}
