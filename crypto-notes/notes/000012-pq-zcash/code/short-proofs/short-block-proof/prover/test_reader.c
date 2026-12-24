// test_reader LN: the reader on logs with withheld queries, junk and wrong survivors. test_reader LN K: acceptance of a
// prover that withholds tag queries, K trials
#include "params.h"
#include "outer.h"
#include "block.h"
#include "shapes.h"
#include "reader.h"
#include <math.h>
static u64 rs = 88172645463325252ULL;
static u64 rn() {
    rs ^= rs << 13;
    rs ^= rs >> 7;
    rs ^= rs << 17;
    return rs * 0x2545F4914F6CDD1DULL;
}
enum { NT = CH * 64 * 1600 };
static V *IN, *OUT, *T;
static F *S[2], *U0[2], *U[2], rcl[24], v;
static u8 *pf;
static size_t np;
static u64 *rate;
static int LN;
static int run(int ver) {
    Tr t;
    tr_init(&t, pf, ver ? np : 8 << 20, ver);
    kb_header(&t);
    tr_pub(&t, rcl, 16);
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
static double keep[9];
static int junk, e1, e2, lv;
AI int kept(int i, u32 y) { return (y * 0x9E3779B97F4A7C15ULL >> 40) * 0x9E3779B1u % 1000003 < keep[i] * 1000003; }
static void lg(int i, u32 y, const u64 *s) {
    if (kept(i, y)) rd_log(i, y, s);
    if (junk) {
        u64 z[17];
        memcpy(z, s, 136);
        z[rn() % 16] ^= 1ULL << rn() % 48;
        rd_log(i, y, z);
    }
}
static int skp(int i, u32 y) { return i == lv && !kept(i, y); }
static int osk(u32 x) { return x % 5; }
static void oed(u32 x, u8 *p) {
    if (x >= 8192 && x % 64 == 3 || x >> 13 == 1) p[x % 7] ^= 1;
}
static void one(const char *w) {
    int em[9];
    rd_reset();
    ro_watch();
    kl_log = lg;
    run(0);
    kl_log = 0;
    ro_log();
    int ok = run(1);
    for (int i = 1; i <= ks.l; i++) {
        em[i] = e1 + e2 + 8;
        int a = 0, b = 0;
        for (u32 y = 0; a < e1 || b < e2; y++) {
            int k = kept(i, y);
            if (k ? a < e1 : b < e2) {
                u64 s[17] = {0}, d[17];
                rd_symbol(i, y, s);
                rd_kernel(i, y % 12, d);
                for (int l = 0; l < 17; l++) s[l] ^= d[l];
                rd_log(i, y, s);
                k ? a++ : b++;
            }
        }
    }
    long n = ro_read(T);
    int rd = n > 0 && rd_read(T, em, rate);
    long bad = 0;
    if (rd)
        for (long s = 0; s < 1 << LN; s++)
            for (int c = 0; c < 64 * CH; c++)
                for (int l = 0; l < 17; l++)
                    bad += rate[17 * rd_column(s, c) + l] != ((u64 *)(IN + ((s >> 3) * CH * 64 + c) * 25 + l))[s & 7];
    printf("%s: accepted %d, outer table read %d, levels read %d, wrong lanes %ld;", w, ok,
           n > 0 && !memcmp(T, ob_table(), 200L << ks.lay[0]), rd, bad);
    for (int i = ks.l; i; i--)
        printf(" level %d: %ld of %ld kept for %ld, %ld filtered, %ld doubled, %ld errors;", i, rd_stat[i][1], kl_N[i],
               kl_k[i], rd_stat[i][0], rd_stat[i][2], rd_stat[i][3]);
    puts("");
}
int main(int c, char **a) {
    LN = atoi(a[1]);
    f_init();
    shape(LN, 0);
    int K = c > 2 ? atoi(a[2]) : 0;
    if (K)
        for (int i = 1; i <= ks.l; i++) ks.t[i] = 1, ks.g = ks.b = ks.bh = 0;
    kb_init(LN);
    size_t ng = (size_t)CH * 64 << (LN - 3);
    IN = big(ng * 1600 + 65536);
    OUT = big(ng * 1600 + 65536);
    pf = big(8 << 20);
    T = big(200L << ks.lay[0]);
    rate = big(136L * kl_k[1]);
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
    if (K) {
        kl_skip = skp;
        for (lv = 1; lv <= 2; lv++) {
            int acc = 0;
            keep[lv] = .25;
            for (int k = 0; k < K; k++) {
                ((u64 *)rcl)[0] = rn();
                run(0);
                acc += run(1);
            }
            printf("a quarter of the tags of level %d asked, one position: accepted %d/%d, law %.1f\n", lv, acc, K,
                   K * (.25 + .75 / 256));
        }
        return 0;
    }
    for (int i = 1; i <= ks.l; i++) keep[i] = 1;
    one("honest log");
    junk = 1;
    ro_skip = osk;
    for (int i = 1; i <= ks.l; i++) keep[i] = 1.01 * kl_k[i] / kl_N[i] + .002;
    one("few true symbols, junk at every position, a fifth of the outer leaves");
    e1 = 100;
    e2 = 150;
    ro_skip = 0;
    ro_edit = oed;
    for (int i = 1; i <= ks.l; i++) keep[i] = 1.01 * kl_k[i] / kl_N[i] + .004;
    one("250 wrong survivors, outer columns off the code");
    ro_edit = 0;
    e1 = e2 = 0;
    keep[1] = .99 * kl_k[1] / kl_N[1];
    one("too few true symbols in the log at level 1");
}
