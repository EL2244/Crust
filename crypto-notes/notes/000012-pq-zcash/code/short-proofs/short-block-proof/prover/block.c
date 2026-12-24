// block FILE LN CUTS [REAL [REPS]]: admits the cells of a file of wallets, proves, and verifies the whole block and
// some cuts
#include "params.h"
#include "outer.h"
#include "block.h"
#include "shapes.h"
#include "front.h"
extern size_t ob_sz[8];
extern int ob_calls[2];
extern double g_t, g_n, g_e;
void pp_info();
static int cmp(const void *a, const void *b) {
    double x = *(double *)a, y = *(double *)b;
    return x < y ? -1 : x > y;
}
int main(int c, char **a) {
    int LN = atoi(a[2]), n = 1 << LN, cuts = atoi(a[3]), R = c > 4 ? atoi(a[4]) : n, reps = c > 5 ? atoi(a[5]) : 1;
    static u8 tb[32768], fresh[32] = {1};
    FILE *f = fopen(a[1], "rb");
    fread(tb, 1, 32768, f);
    f_init();
    shape(LN, cuts);
    fr_init(SET, tb, LN, cuts, 1);
    pp_info();
    size_t w = pk->nrec + pk->nbody, len;
    u8 *F_ = big(w * n), *pf = big(1 << 20), *cut = big(96 * n), *live = malloc(n);
    const u8 **rec = malloc(8 * n);
    if (fread(F_, w, R, f) != R) return 9;
    for (int i = 0; i < R; i++) rec[i] = F_ + w * i;
    double tp[64][20], tv[64][13], *s = tp[reps / 2] + 1, *sv = tv[reps / 2] + 1;
    int bad, ok;
    for (int k = 0; k < reps; k++) {
        memset(fr_tm, 0, 96);
        g_t = g_n = g_e = 0;
        double t = now();
        bad = 0;
        for (int i = 0; i < R; i++) bad += !!fr_admit(i, rec[i], rec[i] + pk->nrec);
        fr_seal(R);
        len = fr_prove(fresh, pf, 1 << 20);
        tp[k][0] = now() - t - g_t + g_t * g_e / g_n;
        memcpy(tp[k] + 1, fr_tm, 96);
        memcpy(tp[k] + 13, kb_tm + 1, 40);
        tp[k][18] = g_t * g_e / g_n;
        memset(live, 1, n);
        memset(fr_tm, 0, 96);
        t = now();
        ok = fr_verify(R, live, rec, cut, 0, pf, len);
        tv[k][0] = now() - t;
        memcpy(tv[k] + 1, fr_tm, 96);
    }
    qsort(tp, reps, 160, cmp);
    qsort(tv, reps, 104, cmp);
    printf(
        "set %d, round error 2^-%d, %d slots, %d cells, cuts %d, keel %d: calls %d, entries %d+%d+%d, fixed %d, refused %d, accepted %d\n",
        SET, LAM, n, R, cuts, ks.l, pk->calls, pk->ne[0], pk->ne[1], pk->ne[2], pk->nfix, bad, ok);
    printf(
        "bytes %zu: front %zu, keel %zu+%zu, calls and layers %zu, opening %zu, outer %zu; outer calls %d+%d, of the keel %d\n",
        len, fr_sz[0], kb_sz[0], kb_sz[1], kb_sz[2], kb_sz[3], kb_sz[4], ob_calls[0], ob_calls[1], kb_calls);
    fprintf(
        stderr,
        "ms per cell %.3f (grinding at its mean), check %.0f ms, medians of %d | us per cell: derive %.0f check %.0f commit %.0f keel %.0f (tie %.0f) products %.0f first %.0f rounds %.0f a %.0f U %.0f fold %.0f back %.0f (layers %.0f open %.0f outer %.0f) grind %.0f | check ms: derive %.0f weights %.0f U %.0f back %.0f\n",
        s[-1] / R, sv[-1], reps, s[0] * 1e3 / R, s[1] * 1e3 / R, s[2] * 1e3 / R, s[3] * 1e3 / R, s[13] * 1e3 / R,
        s[4] * 1e3 / R, s[5] * 1e3 / R, s[6] * 1e3 / R, s[10] * 1e3 / R, s[7] * 1e3 / R, s[8] * 1e3 / R, s[9] * 1e3 / R,
        s[14] * 1e3 / R, s[15] * 1e3 / R, s[16] * 1e3 / R, s[17] * 1e3 / R, sv[0], sv[1], sv[7], sv[9]);
    if (cuts)
        for (int k = 0; k < 3; k++) {
            for (int i = 0, v = -1; i < R; i++) {
                v += !*(u32 *)rec[i];
                live[i] = k == 0   ? v % 2
                          : k == 1 ? v == 7
                                   : i < R / 2 && i + *(u32 *)(rec[i] + 4) - *(u32 *)rec[i] <= R / 2;
            }
            size_t m = fr_cut(live, cut);
            int l = 0;
            for (int i = 0; i < R; i++) l += live[i];
            printf("cut to %d cells: %zu bytes, accepted %d\n", l, m, fr_verify(R, live, rec, cut, m, pf, len));
        }
}
