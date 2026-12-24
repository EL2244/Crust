// scan.c N: time of trying one payee's memo part under an account's eight ML-KEM-1024 keys, as Scan does: for each key a
// decapsulation, the mask of the locator and the locator's keys; then twice the tail (address, key of the part, pad, note).
// Built on the chain's hash.c. The parts belong to someone else, as nearly all do.
#include "../chain/hash.c"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
enum { EK = 1568, CT = 1568, KEYS = 8 };
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }
static int cmp(const void *a, const void *b) { double x = *(double *)a, y = *(double *)b; return (x > y) - (x < y); }

static void tail(const u8 *ct, const u8 *key) {
    u8 w[8][64] = {{0}}, in[32 + CT + 32 + 64 + 16] = {0}, keys[128];
    go(1, "c.ad", key, 56, keys, 2);                       // (beta, nk, sa, i) from the locator
    h2(keys, 32, w[0], 64, 3, w[1]);                       // the address key: ak, nk, pk
    h2(keys + 32, 32, w[0], 31, 4, w[2]);
    h2(w[1], 64, w[2], 64, 5, w[3]);
    memcpy(in + 32, ct, CT);
    hl(in, sizeof in, 17, w[4], 64);                       // gamma
    go(1, "c.k1", w[4], 104, w[5], 1);                     // kappa
    h2(w[5], 64, w[0], 0, 19, w[6]);                       // pad
    hl(ct, CT + 50, 31, w[7], 32);                         // mu, the digest of the part
    h2(w[5], 64, w[7], 32, 18, w[6]);                      // rcm, ow, cm
    h2(w[6], 32, w[3], 64, 6, w[7]);
    h2(w[7], 64, w[0], 64, 7, w[6]);
}

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 2000;
    if (n < 1) return fputs("usage: scan [N], with N at least 1\n", stderr), 1;
    u8 seed[64] = {0}, ek[EK], ss[32], mask[64], keys[128];
    void *dk[KEYS];
    for (int i = 0; i < KEYS; i++) seed[0] = i, dk[i] = gen("ML-KEM-1024", seed, 64, ek, EK);
    seed[0] = 99, gen("ML-KEM-1024", seed, 64, ek, EK);    // a stranger's key
    u8(*ct)[CT + 64] = calloc(n, CT + 64);
    if (!ct) return 1;
    for (int j = 0; j < n; j++) memcpy(seed, &j, 4), enc("ML-KEM-1024", ek, EK, seed, ct[j], CT, ss);
    double all[9], kem[9];
    for (int r = 0; r < 9; r++) {
        double t = now();
        for (int j = 0; j < n; j++) for (int i = 0; i < KEYS; i++) dec(dk[i], ct[j], CT, ss);
        kem[r] = (now() - t) / n, t = now();
        for (int j = 0; j < n; j++) {
            for (int i = 0; i < KEYS; i++) {
                u8 q[112] = {0};
                dec(dk[i], ct[j], CT, q);
                go(1, "c.hd", q, sizeof q, mask, 1);
                go(1, "c.ad", mask, 56, keys, 2);
            }
            tail(ct[j], mask), tail(ct[j], keys);
        }
        all[r] = (now() - t) / n;
    }
    qsort(all, 9, 8, cmp), qsort(kem, 9, 8, cmp);
    printf("%.1f %.1f\n", 1e6 * all[4], 1e6 * kem[4]);    // microseconds a part: all, decapsulations alone (medians of nine)
}
