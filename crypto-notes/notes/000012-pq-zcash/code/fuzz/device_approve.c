// The logged design's device on this processor, up to the screen: device-approve SEED_AND_BUILD REQUEST.. prints the
// refusal word and the screen of each request. The kernels store as many words in a pass as the assembly does.
#define _GNU_SOURCE
#include <sanitizer/asan_interface.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>

static void keccak(uint32_t *o, const uint32_t *s, int first) {
    static const uint8_t rho[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                                    25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
    uint64_t a[25], b[25], c[5];
    memcpy(a, s, 200);
    for (unsigned n = 0, r = 1; n < 24; n++) {
        uint64_t constant = 0;
        for (int j = 0; j < 7; j++) constant ^= (uint64_t)(r & 1) << ((1 << j) - 1), r = r << 1 ^ (r >> 7) * 0x171;
        if (n < first) continue;
        for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        for (int i = 0; i < 25; i++) {
            uint64_t d = c[(i + 1) % 5], t = a[i] ^ c[(i + 4) % 5] ^ (d << 1 | d >> 63);
            b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = t << rho[i] | t >> (-rho[i] & 63);
        }
        for (int i = 0; i < 25; i++) a[i] = b[i] ^ (~b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
        a[0] ^= constant;
    }
    memcpy(o, a, 200);
}
#define kfo(o, s, n) keccak(o, s, 12)
#define kf24(o, s, n) keccak(o, s, 0)
#define kfa(s) kfo(s, s, 25)
static void il(uint32_t *s, const uint32_t *m, int n) {
    for (int i = 0; i < 2 * n; i++) s[i] ^= m[i];
}
static void is(uint32_t *s, const uint32_t *m, int n) { memmove(s, m, 8 * n); }
static void ul(uint32_t *o, const uint32_t *s, int n) { memmove(o, s, 8 * n); }

static uint64_t work[4096];
static uint8_t screen[2048];
#define WORK work
#define SCREEN screen
#define SCRATCH kt
#define _start static unused
#include "approve.c"

void zap(void *p, int n) { memset(p, 0, n > 0 ? n + 7 & -8 : 8); }
void cp8(void *d, const void *s, int n) { memmove(d, s, 4 * (n + 7 & -8)); }
void xr(void *x, const void *y, int n) {
    for (int i = 0; i < (n + 3 & -4); i++) ((u32 *)x)[i] ^= ((const u32 *)y)[i];
}
static void mix(u64 *v, int a, int b, int c, int d, u64 x, u64 y) {
#define RIGHT(x, n) ((x) >> (n) | (x) << (64 - (n)))
    v[a] += v[b] + x, v[d] = RIGHT(v[d] ^ v[a], 32), v[c] += v[d], v[b] = RIGHT(v[b] ^ v[c], 24);
    v[a] += v[b] + y, v[d] = RIGHT(v[d] ^ v[a], 16), v[c] += v[d], v[b] = RIGHT(v[b] ^ v[c], 63);
}
void b2r(u64 *v, const u64 *m) {
    static const char order[10][17] = {"0123456789abcdef", "ea489fd61c02b753", "b8c052fdae367194", "7931dcbe265a40f8",
                                       "905724afe1bc683d", "2c6a0b834d75fe19", "c51fed4a0763928b", "db7ec13950f4862a",
                                       "6fe9b308c2d714a5", "a2847615fb9e3cd0"};
    for (int r = 0; r < 12; r++) {
        u64 w[16];
        for (int i = 0; i < 16; i++) w[i] = m[order[r % 10][i] % 39 - 9];
        for (int i = 0; i < 4; i++) mix(v, i, 4 + i, 8 + i, 12 + i, w[2 * i], w[2 * i + 1]);
        for (int i = 0; i < 4; i++)
            mix(v, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, w[8 + 2 * i], w[9 + 2 * i]);
    }
}

static u32 answer(const u8 *request, size_t bytes) {
    u8 *port = (u8 *)RQ_;
    size_t room = bytes < 0xff00 ? bytes : 0;
    ASAN_UNPOISON_MEMORY_REGION(port, 0x10000);
    memcpy(port + 40, &bytes, 4), memcpy(port + 64, request, room);
    ASAN_POISON_MEMORY_REGION(port + 64 + room, 0x10000 - 64 - room);
    memset(screen, 0, sizeof screen);
    return frontA();
}

int main(int count, char **names) {
    static u8 request[0x10000];
    for (long at = 0x40000000; at <= (long)RQ_; at += (long)RQ_ - 0x40000000)
        if (mmap((void *)at, 0x10000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) ==
            MAP_FAILED)
            return 1;
    for (int i = 1; i < count; i++) {
        FILE *f = fopen(names[i], "rb");
        if (!f) return 1;
        size_t n = fread(request, 1, sizeof request, f);
        fclose(f);
        if (i == 1) {
            if (n < 64) return 1;
            memcpy((u8 *)RQ_, request, 32), memcpy(bid, request + 32, 32);
            continue;
        }
        u32 refused = answer(request, n);
        printf("%x ", refused);
        for (int j = 0; !refused && j < sizeof screen && screen[j]; j++) printf("%02x", screen[j]);
        puts("");
    }
}
