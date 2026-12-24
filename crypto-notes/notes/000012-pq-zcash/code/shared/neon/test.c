// Compares the routines of blake3.s and additive_fft.s with plain C on random inputs, checking all of memory and the
// registers that a call must preserve. ../assembly_test.py builds and runs it.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef uint32_t u32;
typedef uint64_t u64;
typedef void routine(void);
routine b3_half, b3_full, b3_fifteen, fft_pass1, fft_pass2, fft_pass3, fft_bottom, fft_bottom_twice, fft_bottom_hash,
    fft_bottom_twice_hash;

// call(f, a): fills x19 to x29 and d8 to d15, calls f on ten arguments, and returns 0 if these and sp come back.
long call(routine *f, const u64 a[10]);
asm(".bss\n"
    ".p2align 4\n"
    "saved: .space 176\n"
    ".macro all op\n"
    "\\op x19,x20,[x9]\n"
    "\\op x21,x22,[x9,#16]\n"
    "\\op x23,x24,[x9,#32]\n"
    "\\op x25,x26,[x9,#48]\n"
    "\\op x27,x28,[x9,#64]\n"
    "\\op x29,x30,[x9,#80]\n"
    "\\op d8,d9,[x9,#96]\n"
    "\\op d10,d11,[x9,#112]\n"
    "\\op d12,d13,[x9,#128]\n"
    "\\op d14,d15,[x9,#144]\n"
    ".endm\n"
    ".macro pattern to,r\n"
    "mov \\to,#(\\r * 1001)\n"
    "movk \\to,#\\r,lsl #48\n"
    ".endm\n"
    ".macro differ a,b\n"
    "eor \\a,\\a,\\b\n"
    "orr x0,x0,\\a\n"
    ".endm\n"
    ".text\n"
    "call:\n"
    "adrp x9,saved\n"
    "add x9,x9,:lo12:saved\n"
    "all stp\n"
    "mov x10,sp\n"
    "str x10,[x9,#160]\n"
    "ldp x10,x11,[x1,#64]\n"
    "stp x10,x11,[sp,#-32]!\n"
    "stp x10,x11,[sp,#16]\n"
    ".irp r,19,20,21,22,23,24,25,26,27,28,29\n"
    "pattern x\\r,\\r\n"
    ".endr\n"
    ".irp r,8,9,10,11,12,13,14,15\n"
    "pattern x9,\\r\n"
    "fmov d\\r,x9\n"
    ".endr\n"
    "mov x16,x0\n"
    "ldp x2,x3,[x1,#16]\n"
    "ldp x4,x5,[x1,#32]\n"
    "ldp x6,x7,[x1,#48]\n"
    "ldp x0,x1,[x1]\n"
    "blr x16\n"
    "mov x0,#0\n"
    ".irp r,19,20,21,22,23,24,25,26,27,28,29\n"
    "pattern x9,\\r\n"
    "differ x9,x\\r\n"
    ".endr\n"
    ".irp r,8,9,10,11,12,13,14,15\n"
    "pattern x9,\\r\n"
    "fmov x10,d\\r\n"
    "differ x9,x10\n"
    ".endr\n"
    "adrp x9,saved\n"
    "add x9,x9,:lo12:saved\n"
    "ldr x10,[x9,#160]\n"
    "add x11,sp,#32\n"
    "differ x11,x10\n"
    "mov sp,x10\n"
    "ldp x10,x11,[sp,#-32]\n"
    "ldp x12,x13,[sp,#-16]\n"
    "differ x10,x12\n"
    "differ x11,x13\n"
    "all ldp\n"
    "ret\n");

typedef u32 row[16];
static struct memory {
    row gap0, out[16], gap1, key[8], gap2, message[16], gap3, counter[2], gap4, low[8], gap5, high[8], gap6;
    u64 data[2048], source[2048], even[64][2], base[3][2], job[3];
} __attribute__((aligned(64))) got, want;
#define AT(field) ((u64)(got.field))

static u64 next(void) {
    static u64 x = 88172645463325252;
    return x ^= x << 13, x ^= x >> 7, x ^= x << 17;
}
static u64 times(u64 a, u64 b) {
    u64 r = 0;
    for (int i = 0; i < 64; i++, a = a << 1 ^ (a >> 63) * 27) r ^= (b >> i & 1) * a;
    return r;
}
static void factor(u64 *f) { f[1] = f[0] ^ f[0] >> 60 ^ f[0] >> 61 ^ f[0] >> 63; }
static void fresh(void) {
    for (u64 *p = (u64 *)&got; p < (u64 *)(&got + 1); p++) *p = next();
    for (int i = 0; i < 64; i++) factor(got.even[i]);
    for (int i = 0; i < 3; i++) factor(got.base[i]);
    got.job[0] = AT(key), got.job[1] = AT(message), want = got;
}
static void compare(const char *name, routine *f, const u64 a[10]) {
    printf("%s %s\n", name, !call(f, a) && !memcmp(&got, &want, sizeof got) ? "True" : "False");
}

static void compress(row *out, int rows, int lane, u32 low, u32 high, u32 length, u32 flags) {
    static const int order[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    u32 v[16] = {[8] = 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, low, high, length, flags}, m[16], t[16];
    for (int i = 0; i < 16; i++) m[i] = got.message[i][lane], v[i] = i < 8 ? got.key[i][lane] : v[i];
    for (int round = 0; round < 7; round++) {
        for (int i = 0; i < 16; i++) {
            int g = i / 2, d = g / 4, r = i % 2 ? 8 : 16, s = i % 2 ? 7 : 12;
            u32 *a = v + g % 4, *b = v + 4 + (g + d) % 4, *c = v + 8 + (g + 2 * d) % 4, *e = v + 12 + (g + 3 * d) % 4;
            *a += *b + m[i], *e ^= *a, *e = *e >> r | *e << (32 - r);
            *c += *e, *b ^= *c, *b = *b >> s | *b << (32 - s);
        }
        for (int i = 0; i < 16; i++) t[i] = m[order[i]];
        memcpy(m, t, 64);
    }
    for (int i = 0; i < rows; i++) out[i][lane] = v[i] ^ (i < 8 ? v[i + 8] : got.key[i - 8][lane]);
}
static void hashes(const char *name, routine *f, int rows, int lanes, int over_key) {
    fresh();
    u32 length = next(), flags = next();
    for (int j = 0; j < lanes; j++)
        compress(over_key ? want.key : want.out, rows, j, got.counter[0][j], got.counter[1][j], length, flags);
    compare(name, f, (u64[10]){over_key ? AT(key) : AT(out), AT(key), AT(message), AT(counter), length, flags});
}

// k layers on the words p[0], p[step], .. of group g
static void layers(int k, u64 *p, long step, long g) {
    for (int l = 0; l < k; l++)
        for (int i = 0, half = 1 << (k - 1 - l); i < 1 << k; i++)
            if (!(i & half)) {
                u64 *low = p + i * step, *high = low + half * step;
                *low ^= times(*high, got.base[l][0] ^ got.even[(g << l) + (i >> (k - l))][0]), *high ^= *low;
            }
}
static void pass(const char *name, routine *f, int k, long apart, long words, long groups, long skip, int moved) {
    fresh();
    long g = 1 + next() % 4;
    for (long n = 0; n < groups; n++)
        for (long w = 16 + n * (words + skip); w < 16 + n * (words + skip) + words; w++) {
            for (int i = 0; moved && i < 1 << k; i++) want.data[w + i * apart] = got.source[w + i * apart];
            layers(k, want.data + w, apart, g + n);
        }
    compare(name, f,
            (u64[10]){AT(data + 16), 8 * apart, 8 * words, groups, AT(even), g, AT(base),
                      moved ? AT(source) - AT(data) : 0, 8 * skip, AT(source)});
}
static void bottom(const char *name, routine *f, int twice, int hash) {
    fresh();
    long g = 1 + next() % 4;
    u64 points[16][8];
    memcpy(points, got.data + 16, sizeof points);
    for (int h = 0; h < 2; h++)
        for (int w = 0; w < 8; w++) layers(3, points[8 * h] + w, 8, g + h);
    for (int i = 0; i < 16; i++)
        for (int j = 0; j < 16; j++) (i < 8 ? want.low : want.high)[i % 8][j] = points[j >> twice][i / 2] >> i % 2 * 32;
    if (hash) compress(want.key, 8, 15, got.job[2], got.job[2] >> 32, 64, 27);
    compare(name, f, (u64[10]){AT(data + 16), AT(low), AT(high), AT(job), AT(even), g, AT(base)});
}

#define NAMED(f) #f, f
int main(void) {
    for (int n = 0, i = 0; n < 12; n++, i ^= 1) {
        hashes(NAMED(b3_half), 8, 16, i), hashes(NAMED(b3_fifteen), 8, 15, i), hashes(NAMED(b3_full), 16, 16, 0);
        pass(NAMED(fft_pass1), 1, 200, 16, 3, 8 * i, i), pass(NAMED(fft_pass1), 1, 72, 8, 1, 0, !i);
        pass(NAMED(fft_pass2), 2, 200, 16, 3, 8 * i, i), pass(NAMED(fft_pass2), 2, 72, 8, 1, 0, !i);
        pass(NAMED(fft_pass3), 3, 200, 16, 3, 8 * i, i), pass(NAMED(fft_pass3), 3, 72, 8, 1, 0, !i);
        bottom(NAMED(fft_bottom), 0, 0), bottom(NAMED(fft_bottom_twice), 1, 0);
        bottom(NAMED(fft_bottom_hash), 0, 1), bottom(NAMED(fft_bottom_twice_hash), 1, 1);
    }
}
