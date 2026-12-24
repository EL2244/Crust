// sponge.c: the Keccak sponge with a rate of 136 bytes, written from FIPS 202; built by second.py.
// nr = 12 gives TurboSHAKE256 and nr = 24 gives SHAKE256. At most one block is squeezed.
#include <stdint.h>

static uint64_t rot(uint64_t v, int n) { return v << n | v >> (-n & 63); }

static int offset[5][5];
static uint64_t round_constant[24];

// The offsets of rho (Algorithm 2) and the constants of iota (Algorithms 5 and 6).
__attribute__((constructor)) static void constants(void) {
    for (int t = 0, x = 1, y = 0; t < 24; t++) {
        offset[x][y] = (t + 1) * (t + 2) / 2 % 64;
        int next = (2 * x + 3 * y) % 5;
        x = y;
        y = next;
    }
    for (int t = 0, r = 1; t < 7 * 24; t++) {
        round_constant[t / 7] |= (uint64_t)(r & 1) << ((1 << t % 7) - 1);
        r = r << 1 ^ (r & 0x80 ? 0x171 : 0);
    }
}

#define LANES for (int x = 0; x < 5; x++) for (int y = 0; y < 5; y++)

// Keccak-p[1600, nr] (Algorithm 7).
static void permute(uint64_t A[5][5], int nr) {
    for (int i = 24 - nr; i < 24; i++) {
        uint64_t C[5] = {0}, B[5][5];
        LANES C[x] ^= A[x][y];
        LANES A[x][y] = rot(A[x][y] ^ C[(x + 4) % 5] ^ rot(C[(x + 1) % 5], 1), offset[x][y]); // theta, rho
        LANES B[x][y] = A[(x + 3 * y) % 5][x];                                                // pi
        LANES A[x][y] = B[x][y] ^ (~B[(x + 1) % 5][y] & B[(x + 2) % 5][y]);                   // chi
        A[0][0] ^= round_constant[i];                                                         // iota
    }
}

static void add_byte(uint64_t A[5][5], int i, uint8_t b) { A[i / 8 % 5][i / 40] ^= (uint64_t)b << 8 * (i % 8); }

void sponge(const uint8_t *in, int len, uint8_t domain, uint8_t *out, int outlen, int nr) {
    uint64_t A[5][5] = {{0}};
    int at = 0;
    for (int i = 0; i < len; i++) {
        add_byte(A, at++, in[i]);
        if (at == 136) { permute(A, nr); at = 0; }
    }
    add_byte(A, at, domain);
    add_byte(A, 135, 0x80);
    permute(A, nr);
    for (int i = 0; i < outlen; i++) out[i] = A[i / 8 % 5][i / 40] >> 8 * (i % 8);
}
