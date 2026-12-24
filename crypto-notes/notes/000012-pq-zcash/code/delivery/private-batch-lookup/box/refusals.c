// refusals, and a test that what is sent is a function of w mod q
#include "files.h"
#include <sys/wait.h>
#include <unistd.h>
static int c1(void *a, int i, const u8 *x) { return 1; }
int main() {
    u32 seed[8] = {1}, sd[8] = {9}, z[8] = {1, 2, 3, 4, 5};
    Par *p = par(seed);
    static Sec S;
    u8 *ku = al(b_key(4)), *b = al(1 << 18), *X = al(1 << 18);
    Tab *t = tab(p, seed, 0, 3000, 8192, N, 4, 4, 3, 0);
    double sf = sfl(beta(5e10, 384, 4));
    long d = 0;
    for (int i = 0; i < 1 << 24; i++) {
        i64 x = Q / 2 + rnd() % DL;
        d += sw(x, 38) != sw(x - Q, 38) | mq(x) != mq(x - Q);
    }
    printf("x and x - q sent apart: %ld of 2^24\n", d);
    keys(p, &S, sd, 4, ku);
    Need n = needp(t, z, 2, 2), m = needp(t, z, 5, 5);
    printf("U > G %d", ask(t, &S, &m, b));
    printf(", first %d", ask(t, &S, &n, b));
    printf(", again %d", ask(t, &S, &n, b));
    t->seg = -14;
    printf(", seg < 0 %d", ask(t, &S, &n, b));
    t->seg = 4;
    t->k = 2;
    printf(", other k %d", ask(t, &S, &n, b));
    t->k = 4;
    t->K = 369;
    printf(", block 385 %d", ask(t, &S, &n, b));
    t->K = 16;
    int v = 1;
    for (; ask(t, &S, &n, b); t->seg++) v++;
    printf(", views %d\n", v);
    fflush(0);
    for (int j = 0; j < 5; j++) {
        t->seg = j == 1 ? 77 : 3;
        printf("%s: ",
               (char *[]){"honest", "segment not asked", "g = 1, then 2", "flood 10% short", "g = 2, then 4"}[j]);
        fflush(0);
        if (!fork()) {
            decode(t, &S, &n, j == 2 ? 1 : 2, j == 3 ? sf * .9 : sf, b, b, X, c1, 0);
            decode(t, &S, &n, j == 4 ? 4 : 2, sf, b, b, X, c1, 0);
            puts("decoded twice at one g");
            return 0;
        }
        wait(0);
    }
}
