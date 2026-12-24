// single-core CPU time per entry in microseconds, median and minimum of 101 x 20 calls; eight accounts, four actions
#include "memo_common.h"
#include <time.h>
static double now() {
    struct timespec t;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}
static int cmp(const void *a, const void *b) {
    double x = *(double *)a - *(double *)b;
    return x < 0 ? -1 : x > 0;
}
int main() {
    memo_init(1, byte(7));
    static Wallet w;
    static Pay b[20];
    static double t[6][101];
    Found f[NA];
    int ok = 0;
    fresh(&w);
    for (int r = 0; r < 101; r++) {
        for (int i = 0; i < 20; i++) {
            pay(b + i, w.a + i % NA);
            if (i % 2) R(b[i].e, sizeof b[i].e);
        }
        for (int h = 0; h < 6; h++) {
            double x = now();
            for (int i = 0; i < 20; i++) {
                Pay *p = b + i;
                switch (h) {
                case 0:
                    full_trials(f, &w, p->e, p->ad, p->pairs, 4);
                    ok += f[i % NA].ok & 1;
                    break;
                case 1:
                case 2:
                    shared_trial(f, &w, p->e, p->ad, p->pairs, 4, h - 1, 0);
                    ok += f->ok & 1;
                    break;
                case 3: entry(p->e, p->ovk, p->ad, &p->y, p->r, p->v, p->text, p->pairs[p->p].cm, p->p); break;
                case 4: address(&p->y, w.a, p->y.j); break;
                case 5:
                    for (int l = 0; l < 100; l++) p->r = key(w.a[0].ik, 12, p->r);
                }
            }
            t[h][r] = (now() - x) / 20;
        }
    }
    printf("ok %d/3030;", ok);
    for (int j = 0; j < 6; j++)
        qsort(t[j], 101, 8, cmp),
            printf(" %s %.1f/%.1f",
                   (char *[]){"full trials", "shared trial", "with pk test", "entry", "address", "100 keyed hashes"}[j],
                   t[j][50], t[j][0]);
    printf(" us (median/min); address %d B, entry %d B\n", 32 * ADDRESS, 32 * ENTRY);
}
