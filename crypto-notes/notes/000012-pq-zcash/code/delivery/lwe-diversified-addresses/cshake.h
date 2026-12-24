// cSHAKE256 (SP 800-185) with an empty function name, on one input or on several inputs of equal length in vector lanes.
#include <stdint.h>
#include <string.h>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64; typedef int32_t i32; typedef int64_t i64;
typedef u64 u64x4 __attribute__((vector_size(32)));
typedef u64 u64x8 __attribute__((vector_size(64)));
#define RATE 136

static const u64 KECCAK_RC[24] = {
    0x1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009,
    0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080,
    0x80000001, 0x8000000080008008};
static const int KECCAK_ROT[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
#define ROL(x, n) ((n) ? (x) << (n) | (x) >> (64 - (n)) : (x))
#define KECCAK(name, T) static void name(T *a) { \
    for (int r = 0; r < 24; r++) { \
        T c[5], d[5], b[25]; \
        _Pragma("GCC unroll 5") for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]; \
        _Pragma("GCC unroll 5") for (int x = 0; x < 5; x++) d[x] = c[(x + 4) % 5] ^ ROL(c[(x + 1) % 5], 1); \
        _Pragma("GCC unroll 25") for (int i = 0; i < 25; i++) { \
            T t = a[i] ^ d[i % 5]; b[i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)] = ROL(t, KECCAK_ROT[i]); } \
        _Pragma("GCC unroll 25") for (int i = 0; i < 25; i++) \
            a[i] = b[i] ^ (~b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5]); \
        a[0] ^= KECCAK_RC[r]; } }
KECCAK(keccak1, u64)
KECCAK(keccak4, u64x4)
KECCAK(keccak8, u64x8)

// An oracle is the sponge state after the block that holds the customization string.
typedef struct { u64 s[25]; } Oracle;

static Oracle oracle(const char *prefix, const u8 *id) { // the string is prefix, then 32 bytes of id if given
    u8 b[RATE] = {1, RATE, 1, 0}; int n = strlen(prefix), bits = 8 * (n + (id ? 32 : 0)), p = 4;
    if (bits < 256) b[p++] = 1; else b[p++] = 2, b[p++] = bits >> 8;
    b[p++] = bits; memcpy(b + p, prefix, n); if (id) memcpy(b + p + n, id, 32);
    Oracle o = {0}; memcpy(o.s, b, RATE); keccak1(o.s); return o;
}

static void xof(const Oracle *o, void *out, int n, const void *in, int len) {
    u64 s[25], w[17]; memcpy(s, o->s, sizeof s); const u8 *x = in; u8 *y = out;
    for (;; x += RATE, len -= RATE) {
        memset(w, 0, RATE); memcpy(w, x, len < RATE ? len : RATE);
        if (len < RATE) ((u8 *)w)[len] = 4, w[16] |= 1ull << 63;
        for (int i = 0; i < 17; i++) s[i] ^= w[i];
        keccak1(s);
        if (len < RATE) break;
    }
    for (;; y += RATE, n -= RATE) { memcpy(y, s, n < RATE ? n : RATE); if (n <= RATE) break; keccak1(s); }
}

// The four calls on (byte i, in) for i < 4, absorbed together. len < 271.
static void absorb4(u64x4 *s, const Oracle *o, const void *in, int len) {
    u64 w[34] = {0}; int blocks = (len + 1) / RATE + 1;
    memcpy((u8 *)w + 1, in, len); ((u8 *)w)[len + 1] = 4; w[17 * blocks - 1] |= 1ull << 63;
    for (int i = 0; i < 25; i++) s[i] = (u64x4){0} + o->s[i];
    s[0] ^= (u64x4){0, 1, 2, 3};
    for (int j = 0; j < blocks; j++) { if (j) keccak4(s); for (int i = 0; i < 17; i++) s[i] ^= w[17 * j + i]; }
}

// n bytes, with the 64-bit words of the four outputs interleaved
static void xof4_interleaved(const Oracle *o, void *out, int n, const void *in, int len) {
    u64x4 s[25]; absorb4(s, o, in, len);
    for (u8 *y = out; n > 0; y += 4 * RATE, n -= 4 * RATE) { keccak4(s); memcpy(y, s, n < 4 * RATE ? n : 4 * RATE); }
}

// n bytes, with the four outputs concatenated
static void xof4_concatenated(const Oracle *o, void *out, int n, const void *in, int len) {
    u64x4 s[25]; absorb4(s, o, in, len); u64 *y = out; int m = n / 32;
    for (int p = 0; p < m; p += 17) { keccak4(s); for (int i = 0; i < 17 && p + i < m; i++) for (int l = 0; l < 4; l++) { u64 t = s[i][l]; memcpy(y + l * m + p + i, &t, 8); } }
}
