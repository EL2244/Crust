// test_keel LN K: the back end on a random table and a random linear claim
#include "params.h"
#include "outer.h"
#include "block.h"
#include "shapes.h"
extern size_t ob_sz[8];
extern int ob_calls[2];
void pp_info();
static u64 rs = 88172645463325252ULL;
static u64 rn() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs * 0x2545F4914F6CDD1DULL;
}
enum { NT = CH * 64 * 1600 };
static V *IN, *OUT;
static F *S[2], *U0[2], *U[2], rcl[24], v;
static u8 *pf;
static size_t np;
static int run(int ver) {
    Tr t;
    tr_init(&t, pf, ver ? np : 8 << 20, ver);
    kb_header(&t);
    kb_commit(&t, IN);
    tr_ch(&t, 0);
    kb_keel(&t, IN);
    if (!ver) {
        sb_fold(IN, OUT, rcl, S[0], S[1]);
        v = fx(fdot(S[0], U0[0], NT), fdot(S[1], U0[1], NT));
    }
    for (int k = 0; k < 2; k++) memcpy(U[k], U0[k], 16L * NT);
    int ok = kb_finish(&t, IN, rcl, S[0], S[1], U[0], U[1], v);
    if (!ver) np = t.n;
    free(t.buf - 64);
    return ok && t.n == np;
}
static int st;
static void lie(int s, void *p) {
    if (s == st) ((u8 *)p)[rn() % 6] ^= 1 << rn() % 8, st = -1;
}
// forgeries that only one check stops: guessed tags, a false last word, tags of false symbols, a false fingerprint
static int lv, sent;
static u8 *jt;
static F *kw;
static int all(int i, u32 y) { return i == lv; }
static void junk(int i, u32 y, const u64 *s) {
    u64 z[17];
    memcpy(z, s, 136);
    z[0] ^= 1;
    if (i == lv) jt[y] = kl_tag(i, y, z);
}
static void word(int s, void *p) {
    if (s == 2) kw = p;
    if (s == 2 || (s == 1 && !sent++)) *(u8 *)kw ^= 1;
}
static void tagged(int s, void *p) {
    if (s == 100 + lv) memcpy(p, jt, kl_N[lv]);
    if (lv == 1 ? s == 4 : s == 1 && sent++ < ks.t[2]) *(u8 *)p ^= 1;
}
static void both(const char *w, int d) {
    int r[2];
    for (int k = 0; k < 2; k++) {
        kl_drop = k * d;
        sent = 0;
        st = 201;
        run(0);
        r[k] = run(1);
    }
    kl_drop = 0;
    kl_skip = 0;
    kl_log = 0;
    kl_hook = 0;
    printf("%s: accepted %d, with the check left out %d\n", w, r[0], r[1]);
}
int main(int c, char **a) {
    int LN = atoi(a[1]), K = atoi(a[2]);
    f_init();
    shape(LN, 0);
    kb_init(LN);
    pp_info();
    size_t ng = (size_t)CH * 64 << (LN - 3);
    IN = big(ng * 1600 + 65536);
    OUT = big(ng * 1600 + 65536);
    pf = big(8 << 20);
    for (int k = 0; k < 2; k++) {
        S[k] = big(16L * NT);
        U[k] = big(16L * NT + 4096);
        U0[k] = big(16L * NT + 4096);
        for (size_t i = 0; i < 2L * NT; i++) ((u64 *)U0[k])[i] = rn();
    }
    for (size_t i = 0; i < ng * 200; i++) ((u64 *)IN)[i] = rn();
    for (int i = 0; i < 48; i++) ((u64 *)rcl)[i] = rn();
    memcpy(OUT, IN, ng * 1600);
    for (size_t g = 0; g < ng; g++) kp8(OUT + 25 * g, HR);
    run(0);
    run(0);
    printf(
        "n %d accepted %d | bytes: keel %zu+%zu, calls and layers %zu, opening %zu, outer %zu (%zu %zu %zu %zu), total %zu | outer calls %d+%d, keel %d\n",
        1 << LN, run(1), kb_sz[0], kb_sz[1], kb_sz[2], kb_sz[3], kb_sz[4], ob_sz[1], ob_sz[2], ob_sz[3], ob_sz[4], np,
        ob_calls[0], ob_calls[1], kb_calls);
    fprintf(stderr, "why %d ms: commit %.0f tags %.0f tie %.0f layers %.0f open %.0f outer %.0f\n", kb_why, kb_tm[0],
            kb_tm[1], kb_tm[2], kb_tm[3], kb_tm[4], kb_tm[5]);
    if (!K) return 0;
    int acc = 0;
    for (int k = 0; k < 8 * K; k++) {
        size_t i = rn() % np;
        u8 m = 1 << rn() % 8;
        pf[i] ^= m;
        acc += run(1);
        pf[i] ^= m;
    }
    printf("proof flips accepted %d/%d\n", acc, 8 * K);
    kl_hook = lie;
    int ss[] = {1, 2, 3, 4, 201, 202};
    for (int k = 0; k < 6; k++) {
        st = ss[k];
        run(0);
        printf("lie at step %d accepted %d\n", ss[k], run(1));
    }
    jt = big(kl_N[1] > kl_N[2] ? kl_N[1] : kl_N[2]);
    for (lv = 1; lv < 3; lv++) {
        kl_hook = 0;
        kl_skip = all;
        both(lv < 2 ? "no tag of level 1 asked" : "no tag of level 2 asked", 1);
        kl_log = junk;
        kl_hook = tagged;
        both(lv < 2 ? "false symbols of level 1 with their tags" : "false symbols of level 2 with their tags", 4 * lv);
    }
    kl_hook = word;
    both("a false last word", 2);
    kl_hook = lie;
    both("a false fingerprint of level 1", 16);
    run(0);
    printf("honest %d\n", run(1));
}
