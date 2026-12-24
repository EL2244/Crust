// cc -O2 hint_check.c -o hint_check : compares two circuit forms of the ML-DSA hint relation with UseHint on all
// residues.
// The integer form is exact. The two-flag form is sound, and is narrower than UseHint by three pairs (r,h), which are
// listed.
#include <stdio.h>
#define Q 8380417
#define G 261888
static void dec(long r, long *r1, long *r0) {
    long a = r % (2 * G);
    if (a > G) a -= 2 * G;
    if (r - a == Q - 1) {
        *r1 = 0;
        *r0 = a - 1;
    } else {
        *r1 = (r - a) / (2 * G);
        *r0 = a;
    }
}
static long uh(int h, long r) {
    long r1, r0;
    dec(r, &r1, &r0);
    if (h && r0 > 0) return (r1 + 1) % 16;
    if (h) return (r1 + 15) % 16;
    return r1;
}
int main() {
    long bad = 0, n = 0, miss = 0, uns = 0;
    for (long E = -Q + 1; E <= Q; E++) { /* r = E/16 mod q, 1/16 = -2G */
        long r = ((-(E % Q) * (2L * G)) % Q + Q) % Q;
        int h = (E > (Q - 1) / 2 || E < -(Q - 1) / 2);
        long w = ((-E) % 16 + 16) % 16;
        if (uh(h, r) != w) bad++;
        n++;
    }
    for (long w = 0; w < 16; w++)
        for (long u = -G + 1; u <= G; u++)
            for (int p = 0; p < 2; p++)
                for (int m = 0; m < 2; m++) {
                    long e = u + G * (p - m);
                    long r = ((2 * G * w + e) % Q + Q) % Q;
                    int f = p ^ m;
                    int ok0 = uh(0, r) == w, ok1 = uh(1, r) == w;
                    if (!(ok0 || (f && ok1))) uns++;
                }
    for (long r = 0; r < Q; r++)
        for (int h = 0; h < 2; h++) {
            long w = uh(h, r);
            long e = ((r - 2 * G * w) % Q + Q) % Q;
            if (e > Q / 2) e -= Q;
            int in = h ? (e > -2 * G && e <= 2 * G) : (e > -G && e <= G);
            if (!in) {
                miss++;
                printf("not in the two-flag form: r=%ld h=%d w=%ld e=%ld\n", r, h, w, e);
            }
        }
    printf("integer form: %ld values, %ld differ from UseHint; two-flag form: %ld unsound, %ld pairs not covered\n", n,
           bad, uns, miss);
}
