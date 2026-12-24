// hash.h: BLAKE3's compression function on one input or sixteen, and a round of Keccak-p[1600] on eight states.
#pragma once
#include "field.h"

// Families of the proof's hash, in the flags word above BLAKE3's own seven flags.
enum { LEAF = 0x100, COS = 0x200, NODE = 0x300, ABS = 0x400, CH = 0x500, INDEX = 0x600,
       RQ = 0x700, G1 = 0x800, G2 = 0x900, X1 = 0xa00, X2 = 0xb00, XOUT = 0xc00, TABLES = 0xd00 };
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static const u8 SCHED[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
static const u8 QUAD[8][4] = {{0, 4, 8, 12}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 11, 15},
                              {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}};
typedef struct { u32 w[8]; } Digest;

#define ROUNDS(ADD, XROR)                                                                     \
    UNROLL for (int r = 0; r < 7; r++) UNROLL for (int g = 0; g < 8; g++) {                   \
        int a = QUAD[g][0], b = QUAD[g][1], c = QUAD[g][2], d = QUAD[g][3];                   \
        v[a] = ADD(ADD(v[a], m[SCHED[r][2 * g]]), v[b]), v[d] = XROR(v[d], v[a], 16);         \
        v[c] = ADD(v[c], v[d]), v[b] = XROR(v[b], v[c], 12);                                  \
        v[a] = ADD(ADD(v[a], m[SCHED[r][2 * g + 1]]), v[b]), v[d] = XROR(v[d], v[a], 8);      \
        v[c] = ADD(v[c], v[d]), v[b] = XROR(v[b], v[c], 7);                                   \
    }
#define ADD1(a, b) ((a) + (b))
#define XROR1(a, b, k) (((a) ^ (b)) >> (k) | ((a) ^ (b)) << (32 - (k)))
#define XROR16(a, b, k) _mm512_ror_epi32(vx(a, b), k)
static void compress_len(u32 *out, int words, const u32 *cv, const void *blk, u64 ctr, u32 len, u32 flags) {
    u32 v[16] = {cv[0], cv[1], cv[2], cv[3], cv[4], cv[5], cv[6], cv[7], IV[0], IV[1], IV[2], IV[3], ctr, ctr >> 32, len, flags};
    u32 m[16], h[8];
    memcpy(m, blk, 64), memcpy(h, cv, 32);
    ROUNDS(ADD1, XROR1)
    for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[i + 8];
    for (int i = 8; i < words; i++) out[i] = v[i] ^ h[i - 8];
}
static Digest compress(Digest cv, const void *blk, u64 ctr, u32 flags) {
    compress_len(cv.w, 8, cv.w, blk, ctr, 64, flags);
    return cv;
}
AI void compress16(V *out, V *hi, const V *cv, const V *m, V ctr0, V ctr1, u32 flags) {
    V v[16];
    UNROLL for (int i = 0; i < 8; i++) v[i] = cv[i];
    UNROLL for (int i = 0; i < 4; i++) v[8 + i] = _mm512_set1_epi32(IV[i]);
    v[12] = ctr0, v[13] = ctr1, v[14] = _mm512_set1_epi32(64), v[15] = _mm512_set1_epi32(flags);
    ROUNDS(_mm512_add_epi32, XROR16)
    if (hi) UNROLL for (int i = 0; i < 8; i++) hi[i] = vx(v[8 + i], cv[i]);
    UNROLL for (int i = 0; i < 8; i++) out[i] = vx(v[i], v[8 + i]);
}
static __attribute__((noinline)) void hash16(V *out, const V *cv, const V *m, V ctr0, u32 ctr1, u32 flags) {
    compress16(out, 0, cv, m, ctr0, _mm512_set1_epi32(ctr1), flags);
}
AI V iota(u32 base) { return _mm512_add_epi32(_mm512_set1_epi32(base), _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)); }
AI void spread(V *o, Digest d) { UNROLL for (int i = 0; i < 8; i++) o[i] = _mm512_set1_epi32(d.w[i]); }
static Digest chain(Digest cv, const void *p, size_t n, u32 flags) {   // the length goes in a last block
    u8 last[64] = {0};
    u64 c = 0;
    for (; 64 * (c + 1) <= n; c++) cv = compress(cv, (const u8 *)p + 64 * c, c, flags);
    if (n % 64) memcpy(last, (const u8 *)p + 64 * c, n % 64), cv = compress(cv, last, c++, flags);
    memset(last, 0, 64), memcpy(last, &n, 8);
    return compress(cv, last, c | 1ull << 63, flags);
}
static Digest chain16(Digest cv, const void *p, size_t n, u32 flags) {   // sixteen chains side by side, for long inputs
    V s[8], m[16];
    size_t i = 0;
    spread(s, cv);
    for (; i + 1024 <= n; i += 1024) {
        for (int j = 0; j < 16; j++) m[j] = vld((const u8 *)p + i + 64 * j);
        hash16(s, s, m, iota(i / 64), 1, flags);
    }
    return chain(chain(cv, s, sizeof s, flags), (const u8 *)p + i, n - i, flags);
}

// ---- Keccak. Lane x + 5y; the linear layer sends lane i, rotated by ROT[i], to lane DST[i].
static const u8 ROT[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
static const u8 DST[25] = {0, 10, 20, 5, 15, 16, 1, 11, 21, 6, 7, 17, 2, 12, 22, 23, 8, 18, 3, 13, 14, 24, 9, 19, 4};
static const u64 RC[24] = {
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
AI void keccak_linear(V *b, const V *a) {
    V c[5];
    UNROLL for (int x = 0; x < 5; x++) c[x] = vx3(vx3(a[x], a[x + 5], a[x + 10]), a[x + 15], a[x + 20]);
    UNROLL for (int i = 0; i < 25; i++)
        b[DST[i]] = _mm512_rolv_epi64(vx3(a[i], c[(i + 4) % 5], _mm512_rol_epi64(c[(i + 1) % 5], 1)), vq(ROT[i]));
}
AI void keccak_chi(V *a, const V *b, u64 rc) {
    UNROLL for (int i = 0; i < 25; i++)
        a[i] = _mm512_ternarylogic_epi64(b[i], b[i / 5 * 5 + (i + 1) % 5], b[i / 5 * 5 + (i + 2) % 5], 0xd2);
    a[0] = vx(a[0], vq(rc));
}
// The transpose of the linear layer on a vector of 1,600 weights.
static void keccak_linear_transpose(K *o, const K *u) {
    K e[5][68];
    for (int x = 0; x < 5; x++) memset(e[x], 0, sizeof e[x]);
    for (int i = 0; i < 25; i++) {
        const K *s = u + 64 * DST[i];
        memcpy(o + 64 * i, s + ROT[i], 16 * (64 - ROT[i])), memcpy(o + 64 * i + 64 - ROT[i], s, 16 * ROT[i]);
        for (int z = 0; z < 64; z += 4) vst(e[i % 5] + z, vx(vld(e[i % 5] + z), vld(o + 64 * i + z)));
    }
    for (int x = 0; x < 5; x++) e[x][64] = e[x][0];
    for (int i = 0; i < 25; i++)
        for (int z = 0; z < 64; z += 4)
            vst(o + 64 * i + z, vx3(vld(o + 64 * i + z), vld(e[(i + 1) % 5] + z), vld(e[(i + 4) % 5] + z + 1)));
}
