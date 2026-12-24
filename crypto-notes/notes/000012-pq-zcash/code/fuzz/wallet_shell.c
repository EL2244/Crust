// The wallet shell on this processor, around the toy signers: wallet-shell SEED REQUEST.. prints the refusal code of
// each request.
#define _GNU_SOURCE
#include <sanitizer/asan_interface.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#define index shell_index
#include "shell.h"

#include "sha2_k.h"

struct cell cell;
static word seed;
static u32 length, code;
static jmp_buf off;

static u32 right(u32 x, int n) { return x >> n | x << (32 - n); }
static void mix(u32 *v, int a, int b, int c, int d, u32 x, u32 y) {
    v[a] += v[b] + x, v[d] = right(v[d] ^ v[a], 16), v[c] += v[d], v[b] = right(v[b] ^ v[c], 12);
    v[a] += v[b] + y, v[d] = right(v[d] ^ v[a], 8), v[c] += v[d], v[b] = right(v[b] ^ v[c], 7);
}
void b3_compress(u32 *out, const u32 cv[8], const u32 m[16], u32 low, u32 high, u32 flags) {
    static const u8 next[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    u32 v[16], w[16], t[16], h[8];
    copy(h, cv, 32), copy(v, cv, 32), copy(v + 8, B3_IV, 16), copy(w, m, 64);
    v[12] = low, v[13] = high, v[14] = flags & 255, v[15] = flags >> 8 & 255;
    for (int r = 0; r < 7; r++) {
        for (int i = 0; i < 4; i++) mix(v, i, 4 + i, 8 + i, 12 + i, w[2 * i], w[2 * i + 1]);
        for (int i = 0; i < 4; i++)
            mix(v, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, w[8 + 2 * i], w[9 + 2 * i]);
        for (int i = 0; i < 16; i++) t[i] = w[next[i]];
        copy(w, t, 64);
    }
    for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[i + 8];
    for (int i = 0; i < 8 && flags & B3_WIDE; i++) out[i + 8] = v[i + 8] ^ h[i];
}
void b3_short(u32 *out, const u32 cv[8], const u32 m[16], u32 low, u32 flags) {
    b3_compress(out, cv, m, low, 0, flags);
}
void sha256_block(u32 *out, const u32 *in, const u32 *m) {
    u32 w[64], s[8];
    copy(w, m, 64), copy(s, in, 32);
    for (int i = 16; i < 64; i++)
        w[i] = w[i - 16] + (right(w[i - 15], 7) ^ right(w[i - 15], 18) ^ w[i - 15] >> 3) + w[i - 7] +
               (right(w[i - 2], 17) ^ right(w[i - 2], 19) ^ w[i - 2] >> 10);
    for (int i = 0; i < 64; i++) {
        u32 a = s[7] + (right(s[4], 6) ^ right(s[4], 11) ^ right(s[4], 25)) + (s[4] & s[5] ^ ~s[4] & s[6]) +
                (u32)(K512[i] >> 32) + w[i];
        u32 b = (right(s[0], 2) ^ right(s[0], 13) ^ right(s[0], 22)) + (s[0] & s[1] ^ s[0] & s[2] ^ s[1] & s[2]);
        for (int j = 7; j; j--) s[j] = s[j - 1];
        s[4] += a, s[0] = a + b;
    }
    for (int i = 0; i < 8; i++) out[i] = in[i] + s[i];
}

static volatile u8 sink;
u32 board_press(void) { return 1; }
u32 board_length(void) { return length; }
void board_hold(const word pool, const word lane) {}
void board_draw(u32 byte) { sink = byte; }
void board_shown(void) {}
void port_send(const void *p, u32 n) {
    for (u32 i = 0; i < n; i++) sink = ((const u8 *)p)[i];
}
void refuse(u32 why) { code = why, longjmp(off, 1); }

static u32 answer(const u8 *request, size_t bytes) {
    static kem_work kem;
    static pager p;
    static session s;
    length = bytes < 0xff00 ? bytes : 0;
    ASAN_UNPOISON_MEMORY_REGION(HOST, 0x10000);
    copy((u8 *)HOST, request, length);
    ASAN_POISON_MEMORY_REGION(HOST + length, 0x10000 - length);
    wipe(&cell, sizeof cell), wipe(&s, sizeof s);
    if (setjmp(off)) return code;
    pager_open(&p);
    copy(s.seed, seed, 32), L(s.core, 87, 1, s.seed), L(s.eo, 91, 1, s.seed);
    s.kem = &kem;
    serve(&s);
    port_send(HOST + cell.aux, cell.aux_len); // what a signer may read
    return 0;
}

int main(int count, char **names) {
    static u8 request[0x10000];
    for (long at = 0x40000000; at <= (long)HOST; at += (long)HOST - 0x40000000)
        if (mmap((void *)at, 0x10000, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0) ==
            MAP_FAILED)
            return 1;
    for (int i = 1; i < count; i++) {
        FILE *f = fopen(names[i], "rb");
        if (!f) return 1;
        size_t n = fread(request, 1, sizeof request, f);
        fclose(f);
        if (i == 1 && n < 32) return 1;
        if (i == 1)
            copy(seed, request, 32);
        else
            printf("%u\n", answer(request, n));
    }
}
