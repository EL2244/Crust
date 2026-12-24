// plain rounds: the time to compute Keccak calls, eight at a time, from 21 input lanes to 4 output lanes held in cache
#include "field.h"
typedef u64 v8 __attribute__((vector_size(64)));
#define U5 _Pragma("GCC unroll 5")
AI V rot(V x, int r) { return r ? (V)((v8)x << r | (v8)x >> (64 - r)) : x; }
AI void round8(const V *a, V *e, u64 rc) {
    V c[5], d[5];
    U5 for (int x = 0; x < 5; x++) c[x] = vx3(vx3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]),
                                   d[x] = rot(c[x], 1);
    U5 for (int y = 0; y < 5; y++) {
        V b[5];
        U5 for (int x = 0; x < 5; x++) {
            int i = (x + 3 * y) % 5;
            b[x] = rot(vx3(a[i + 5 * x], c[(i + 4) % 5], d[(i + 1) % 5]), RHO[i + 5 * x]);
        }
        U5 for (int x = 0; x < 5; x++) e[5 * y + x] =
            _mm512_ternarylogic_epi64(b[x], b[(x + 1) % 5], b[(x + 2) % 5], 0xd2);
    }
    e[0] = vx(e[0], _mm512_set1_epi64(rc));
}
int main(int c, char **v) {
    int nr = c > 1 ? atoi(v[1]) : 0, n = 64;
    if (nr < 2 || nr > 24 || nr % 2) return puts("plain rounds : an even number from 2 to 24"), 2;
    static V in[64][21], out[64][4];
    double best = 1e9;
    for (int i = 0; i < n * 21 * 8; i++) ((u64 *)in)[i] = i * 0x9E3779B97F4A7C15ULL;
    for (int r = 0; r < 20000; r++) {
        in[r % n][0] = out[r * 7 % n][1];
        double t = nanos();
        for (int i = 0; i < n; i++) {
            V a[25], e[25];
            for (int l = 0; l < 25; l++) a[l] = l < 21 ? in[i][l] : _mm512_setzero_si512();
            for (int k = 24 - nr; k < 24; k += 2) round8(a, e, RC[k]), round8(e, a, RC[k + 1]);
            memcpy(out[i], a, 256);
        }
        t = nanos() - t;
        if (t < best) best = t;
    }
    u64 s[25] = {0};
    for (int l = 0; l < 21; l++) s[l] = ((u64 *)(in[n - 1] + l))[3];
    kp(s, nr);
    int ok = s[2] == ((u64 *)(out[n - 1] + 2))[3];
    printf("plain Keccak, %d rounds: ok=%d, %.4f us/call\n", nr, ok, best / 1e3 / (8 * n));
    return !ok;
}
