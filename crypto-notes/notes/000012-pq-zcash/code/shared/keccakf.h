/* Keccak-f[1600], FIPS 202 sections 3.2 to 3.4. Lane (x, y) is a[x + 5*y]. */
#ifndef KECCAKF_H
#define KECCAKF_H
#include <stdint.h>

#define KECCAK_EACH(i) _Pragma("GCC unroll 5") for (int i = 0; i < 5; i++)

static const unsigned char keccak_rho[5][5] = { /* [y][x] */
    { 0,  1, 62, 28, 27},
    {36, 44,  6, 55, 20},
    { 3, 10, 43, 25, 39},
    {41, 45, 15, 21,  8},
    {18,  2, 61, 56, 14},
};

static const uint64_t keccak_rc[24] = {
    0x0000000000000001u, 0x0000000000008082u, 0x800000000000808au,
    0x8000000080008000u, 0x000000000000808bu, 0x0000000080000001u,
    0x8000000080008081u, 0x8000000000008009u, 0x000000000000008au,
    0x0000000000000088u, 0x0000000080008009u, 0x000000008000000au,
    0x000000008000808bu, 0x800000000000008bu, 0x8000000000008089u,
    0x8000000000008003u, 0x8000000000008002u, 0x8000000000000080u,
    0x000000000000800au, 0x800000008000000au, 0x8000000080008081u,
    0x8000000000008080u, 0x0000000080000001u, 0x8000000080008008u,
};

static inline uint64_t keccak_rot(uint64_t v, unsigned n) { return v << n | v >> (-n & 63); }

/* Rounds first, ..., first + n - 1, all within 0, ..., 23. */
static void keccak_rounds(uint64_t a[25], int first, int n) {
    for (int i = first; i < first + n; i++) {
        uint64_t b[25], c[5], d[5];
        KECCAK_EACH(x) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        KECCAK_EACH(x) d[x] = c[(x + 4) % 5] ^ keccak_rot(c[(x + 1) % 5], 1);
        KECCAK_EACH(y) KECCAK_EACH(x) { /* theta, rho, pi */
            int u = (x + 3 * y) % 5;
            b[x + 5 * y] = keccak_rot(a[u + 5 * x] ^ d[u], keccak_rho[x][u]);
        }
        KECCAK_EACH(y) KECCAK_EACH(x) /* chi */
            a[x + 5 * y] = b[x + 5 * y] ^ (~b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
        a[0] ^= keccak_rc[i]; /* iota */
    }
}

static inline void keccak_f1600(uint64_t a[25]) { keccak_rounds(a, 0, 24); }

#undef KECCAK_EACH
#endif
