// replay n rounds full d seed: dump a proof; replay n rounds full v|f: verify the .test files, with hashed or forced
// coins
#include "harness.h"
static void wr(const char *n, void *p, size_t s) {
    FILE *f = fopen(n, "wb");
    fwrite(p, 1, s, f);
    fclose(f);
}
static size_t rd(const char *n, void *p, size_t s) {
    FILE *f = fopen(n, "rb");
    size_t r = fread(p, 1, s, f);
    fclose(f);
    return r;
}
int main(int c, char **v) {
    NE = atoi(v[1]);
    NR = atoi(v[2]);
    SP = 3;
    FULL = atoi(v[3]);
    f_init();
    k_init();
    size_t J = (size_t)512 << NE;
    int no = FULL ? 25 : 4;
    if (v[4][0] == 'd') rs ^= atoi(v[5]) * 0x9E3779B97F4A7C15ULL;
    cx = mk();
    if (v[4][0] == 'd') {
        prove();
        wr("pf", PF, 16 * NP);
        wr("coin", COIN, 16 * NC);
        wr("in", IN, J * 168);
        wr("out", OUT, J * 8 * no);
        F k[17];
        for (int i = 0; i < 9; i++) k[i] = CB[i];
        for (int i = 0; i < 4; i++) {
            k[9 + i] = IO[rv[i]];
            k[13 + i] = IO[th[i]];
        }
        wr("const", k, sizeof k);
        return 0;
    }
    FORCE = v[4][0] == 'f';
    rd("pf.test", PF, 1 << 20);
    rd("coin.test", COIN, sizeof COIN);
    rd("in.test", IN, J * 168);
    rd("out.test", OUT, J * 8 * no);
    printf("%d\n", verify());
}
