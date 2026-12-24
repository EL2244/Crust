// test_bodies FILE LN CUTS: the reader recovers the bodies of all cells from the log of queries and the proof
#include "params.h"
#include "outer.h"
#include "block.h"
#include "shapes.h"
#include "front.h"
#include "reader.h"
static double keep;
static void lg(int i, u32 y, const u64 *s) {
    if ((y * 0x9E3779B97F4A7C15ULL >> 40) * 0x9E3779B1u % 1000003 < (keep * kl_k[i] / kl_N[i] + .002) * 1000003)
        rd_log(i, y, s);
    u64 z[17];
    memcpy(z, s, 136);
    z[y % 16] ^= 1ULL << y % 48;
    rd_log(i, y, z);
}
int main(int c, char **a) {
    int LN = atoi(a[2]), n = 1 << LN, cuts = atoi(a[3]), R = n, em[9] = {0};
    static u8 tb[32768], fresh[32];
    FILE *f = fopen(a[1], "rb");
    fread(tb, 1, 32768, f);
    f_init();
    shape(LN, cuts);
    fr_init(SET, tb, LN, cuts, 1);
    size_t w = pk->nrec + pk->nbody;
    u8 *fl = big(w * n), *pf = big(1 << 20), *live = malloc(n), *ab = big(136 * 64 * CH + 64), *body = big(pk->nbody),
       cut[4096];
    const u8 **rec = malloc(8 * n);
    fread(fl, w, n, f);
    for (int i = 0; i < n; i++) rec[i] = fl + w * i;
    V *T = big(200L << ks.lay[0]);
    u64 *rate = big(136L * kl_k[1]), *in = big(200 * 64 * CH);
    for (keep = 64; keep > 1; keep = keep > 2 ? 1.01 : 0) {
        for (int i = 0; i < R; i++) fr_admit(i, rec[i], rec[i] + pk->nrec);
        fr_seal(R);
        rd_reset();
        ro_watch();
        kl_log = lg;
        size_t len = fr_prove(fresh, pf, 1 << 20);
        kl_log = 0;
        ro_log();
        memset(live, 1, n);
        int ok = fr_verify(R, live, rec, cut, 0, pf, len), same = 0, pass = 0;
        double t = now();
        int rd = ro_read(T) > 0 && rd_read(T, em, rate);
        t = now() - t;
        void *h = pk_new();
        Place pl;
        for (int i = 0; i < R && rd; i++) {
            u64 s[25];
            for (int c = 0; c < pk->calls; c++) {
                const u64 *r = rate + 17 * rd_column(i, c);
                if (!pk->chained[c]) memset(s, 0, 200);
                for (int l = 0; l < 17; l++) ((u64 *)(ab + 136 * c))[l] = r[l] ^ s[l], s[l] = r[l];
                kp(s, HR);
            }
            pk_derive(h, rec[i], &pl, 1);
            pk_body(ab, h, body);
            pass += !pk_check(h, body, in);
            same += !memcmp(body, rec[i] + pk->nrec, pk->nbody);
        }
        printf(
            "%s and junk at every position: accepted %d, read %d, bodies that pass Check %d/%d, equal to the wallets' %d\n",
            keep > 2 ? "all tag queries" : "1.01 k tag queries a level", ok, rd, pass, R, same);
        fprintf(stderr, "reader %.1f s\n", t / 1e3);
    }
}
