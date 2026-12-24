// gcc -O3 -shared -fPIC minplus.c -o minplus.so
#include <stdint.h>
void mp(int64_t *F0, int64_t *F1, int64_t *a0, int64_t *a1, int64_t *R0, int64_t *R1, int G) {
    int64_t I = 1LL << 60;
    for (int i = 0; i < G; i++) R0[i] = R1[i] = I;
    for (int l = 0; l < G; l++) {
        if (a0[l] >= I) continue;
        int64_t a = a0[l], b = a1[l];
        for (int i = l; i < G; i++) {
            int64_t x = F0[i - l] + a, y = F1[i - l] + a, z = F0[i - l] + b;
            if (x < R0[i]) R0[i] = x;
            if (z < y) y = z;
            if (y < R1[i]) R1[i] = y;
        }
    }
}
