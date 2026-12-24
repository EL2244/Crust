// test_forgeries FILE CUTS, on the file of "wallets SET false": each forgery is refused, and passes once its check is
// left out. Then a census of the bytes of a slot: which are body, which are fixed, which are tied by weights.
#include "params.h"
#include "outer.h"
#include "block.h"
#include "shapes.h"
#include "front.h"
enum { LN = 6, n = 64 };
static int cuts, fail;
static u8 *fl, *pf, live[n], fresh[32];
static const u8 *rec[n];
static size_t w;
static void load(int k) {
    for (int i = 0; i < n; i++) rec[i] = fl + w * i;
    const u8 *p = fl + w * n + (w + 132) * (k < 0 ? 0 : k);
    int s = k < 0 ? -1 : *(u32 *)p;
    if (k >= 0) rec[s] = p + 4;
    for (int i = 0; i < n; i++) {
        pk_keys = i == s ? p + 4 + w : 0;
        fr_admit(i, rec[i], rec[i] + pk->nrec);
    }
    pk_keys = 0;
    fr_seal(n);
}
static int run() {
    size_t len = fr_prove(fresh, pf, 1 << 20);
    return fr_verify(n, live, rec, pf, 0, pf, len) == 1;
}
static void both(const char *s, int drop, int pd, int (*skip)(const Fix *)) {
    int a = run();
    fr_drop = drop;
    pk_drop = pd;
    fr_skip = skip;
    if (fr_shift) fr_shift = 1, run(), fr_shift = 2;
    int b = run();
    fr_drop = pk_drop = fr_shift = fr_swap = 0;
    fr_skip = 0;
    fr_mend = -1;
    printf("%s: accepted %d, with the check left out %d\n", s, a, b);
    fail |= a || !b;
}
// flips a bit of a call of slot 0, and recomputes its output
static void flip(int c, int lane) {
    V *p = fr_in + c * 25, *o = fr_out + c * 25;
    *(u64 *)(p + lane) ^= 1;
    memcpy(o, p, 1600);
    kp8(o, HR);
}
static int t1(const Fix *f) { return f->rec >= 0 && f->a / 200 >= pk->calls - 3; }
static int stub(const Fix *f) { return f->rec >= 0 && !t1(f); }
static int t2(const Fix *f) { return f->sa == ABS && f->sb == ABS && f->b >= 0 && f->a / 136 < pk->calls - 3; }
static int capacity(const Fix *f) { return f->sa == IN_; }
static int pad(const Fix *f) { return f->sa == ABS && f->b < 0 && f->a % 136 == 128; }
static void census() {
    int C = pk->calls, N = 136 * C, cnt[5] = {0}, out = 0, cap = 0;
    u8 *cl = calloc(N, 1), *rd = calloc(C, 1), *cp = calloc(200, C), *ab = big(8L * (136 * 64 * CH + 64)),
       *ob = big(8L * 200 * 64 * CH), *b0 = big(pk->nbody), *b1 = big(pk->nbody);
    load(-1);
    fr_words(0, ab, ob);
    void *h = fr_handle(0);
    pk_body(ab, h, b0);
    for (int i = 0; i < N; i++) {
        ab[i] ^= 255;
        pk_body(ab, h, b1);
        ab[i] ^= 255;
        cl[i] = !!memcmp(b0, b1, pk->nbody);
    }
    for (int s = 0; s < pk->nfix; s++) {
        const Fix *f = pk->fix + s;
        for (int j = 0; j < f->len; j++) {
            if (f->sa == ABS) cl[f->a + j] += cl[f->a + j] ? 8 : 2;
            if (f->sa == IN_) cp[f->a + j] = (f->b < 0) == !pk->chained[f->a / 200] && (f->b < 0 || f->b == f->a - 200);
        }
        if (f->sa == OUT_) rd[f->a / 200] = 1;
        if (f->b >= 0 && f->sb == OUT_) rd[f->b / 200] = 1;
    }
    for (int k = 0; k < NTY; k++) {
        static Run r[256];
        F c[512], *W = big(16L * pk->ne[k]);
        u64 x = k + 1;
        for (int i = 0; i < 1024; i++) ((u64 *)c)[i] = x = x * 0x9E3779B97F4A7C15ULL + 1;
        pk_coins(k, c);
        int m = pk_views(k, c, r);
        pk_weights(k, h, c[0], c[1], c[2], 1, W);
        for (int i = 0; i < m; i++)
            for (int j = 0; j < r[i].n; j++)
                if (!fz(W[r[i].e + r[i].es * j])) {
                    int a = r[i].at + r[i].stride * j;
                    if (r[i].src == OUT_)
                        rd[a / 200] = 1;
                    else
                        for (int b = 0; b < abs(r[i].len); b++)
                            if (!cl[a + b]) cl[a + b] = 3;
                }
    }
    for (int i = 0; i < N; i++) cnt[cl[i] > 3 ? 4 : cl[i]]++;
    for (int c = 0; c < C; c++) {
        out += !rd[c];
        for (int j = 136; j < 200; j++) cap += !cp[200 * c + j];
    }
    printf(
        "absorbed bytes of a slot %d: body %d of %d, fixed %d, tied by weights %d, counted twice %d, left %d (the copied link); free bytes of capacities %d; calls whose output is not read %d (the copy's)\n",
        N, cnt[1], pk->nbody, cnt[2], cnt[3], cnt[4], cnt[0], cap, out);
    fail |= cnt[1] != pk->nbody || cnt[0] != 64 || cnt[4] || cap || out != 1;
}
int main(int c, char **a) {
    cuts = atoi(a[2]);
    static u8 tb[32768];
    FILE *f = fopen(a[1], "rb");
    fread(tb, 1, 32768, f);
    f_init();
    shape(LN, cuts);
    fr_init(SET, tb, LN, cuts, 1);
    w = pk->nrec + pk->nbody;
    fl = big(w * n + (w + 132) * 6);
    pf = big(1 << 20);
    fread(fl, 1, w * n + (w + 132) * 6, f);
    memset(live, 1, n);
    load(-1);
    printf("cuts %d, honest cells accepted %d\n", cuts, run());
    load(0);
    both("a note outside the tree, against (V0)", 0, 2, 0);
    both("the same, against the check after the sum over slots", 8, 0, 0);
    for (int u = 0; u < 6 - !cuts; u++) {
        char s[64];
        sprintf(s, "the same, hidden in end %d", u);
        fr_mend = u;
        both(s, 16, 0, 0);
    }
    fr_shift = 1;
    run();
    fr_shift = 2;
    both("the same, moved to the products", 32, 0, 0);
    if (cuts) fr_swap = 1, both("the same, with another weight than the absorbed one", 64, 0, 0);
    load(1);
    both("a nullifier that is not the hash of its port (T1)", 0, 0, t1);
    load(5);
    both("a key proof for another key (T2)", 0, 0, t2);
    load(2);
    both("an output worth one more (T3)", 4, 0, 0);
    load(3);
    both("a false message g, against the identities at columns", 0, 1, 0);
    load(4);
    both("a cell signed for another transaction", 128, 0, 0);
    int chain = 0, top = pk->lk_in / 136 - 2;
    for (int s = 0; s < pk->nfix; s++)
        if (stub(pk->fix + s))
            chain = pk->fix[s].a / 200; // the last call of the last chain; the ports lie two to a call
    load(-1);
    flip(chain, 16);
    both("another nonce in the last call of a chain, against the stub", 0, 0, stub);
    load(-1);
    flip(top - 1, 0);
    both("a path that is broken at its last node", 0, 4, 0);
    load(-1);
    flip(pk->calls - 1, 20);
    both("a capacity that is not zero", 0, 0, capacity);
    load(-1);
    flip(pk->calls - 1, 16);
    both("a false last lane", 0, 0, pad);
    if (cuts) census();
    return fail;
}
