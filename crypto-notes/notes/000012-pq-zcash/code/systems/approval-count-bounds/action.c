// action.c: time that a device, run on a host's core, spends on one more action of a request: an encapsulation to a new
// ML-KEM-1024 key, four long calls of H (key, fingerprint, dg, memo part), 20 short ones, and two long and six short
// calls of G.
#include "../logged-design/chain/hash.c"
#include <stdlib.h>
#include <time.h>
static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static int cmp(const void *a, const void *b) {
    double x = *(double *)a, y = *(double *)b;
    return (x > y) - (x < y);
}

int main(void) {
    static u8 seed[64], ek[1568], ct[2048], out[128];
    double t[9];
    gen("ML-KEM-1024", seed, 64, ek, sizeof ek);
    for (int r = 0; r < 9; r++) {
        double a = now();
        for (int i = 0; i < 2000; i++) {
            memcpy(seed, &i, 4), enc("ML-KEM-1024", ek, sizeof ek, seed, ct, 1568, out);
            for (int j = 0; j < 4; j++) hl(ct, 1702, j, out, 64);
            for (int j = 0; j < 20; j++) h2(out, 64, ct, 64, j, out);
            for (int j = 0; j < 2; j++) go(1, "long", ct, 2040, out, 1);
            for (int j = 0; j < 6; j++) go(1, "short", ct, 64, out, 1);
        }
        t[r] = (now() - a) / 2000;
    }
    qsort(t, 9, 8, cmp);
    printf("one more action of a request: %.1f us\n", 1e6 * t[4]);
}
