// The oracle G (SHAKE256 with a domain byte) and the hash h (BLAKE3).
#pragma once
#include "params.h"

__attribute__((optimize("no-tree-vectorize"))) static void keccak(u64 *state) {
    static const u64 RC[24] = {0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
                               0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
                               0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
                               0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
                               0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
                               0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
    static const int ROT[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                                25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};
    u64 a[25], b[25], c[5];
    memcpy(a, state, 200);
    for (int r = 0; r < 24; r++) {
        U25 for (int x = 0; x < 5; x++) c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        U25 for (int i = 0; i < 25; i++) {
            int x = i % 5, y = i / 5;
            u64 t = c[(x + 1) % 5], v = a[i] ^ c[(x + 4) % 5] ^ (t << 1 | t >> 63);
            b[y + 5 * ((2 * x + 3 * y) % 5)] = ROT[i] ? v << ROT[i] | v >> (64 - ROT[i]) : v;
        }
        U25 for (int i = 0; i < 25; i++) {
            int x = i % 5, y = i - x;
            a[i] = b[i] ^ (~b[y + (x + 1) % 5] & b[y + (x + 2) % 5]);
        }
        a[0] ^= RC[r];
    }
    memcpy(state, a, 200);
}

enum Domain { MATRICES, QUERY1, QUERY2, QUERY3, LINK, DUMMY, IDENTIFIER };
constexpr int RATE = 136;

struct Oracle {
    u64 s[25] = {0};
    int at = 0;
    bool squeezing = false;

    explicit Oracle(Domain d) { byte(d); }
    Oracle &byte(u8 b) { return absorb(&b, 1); }
    Oracle &word(i64 w) { return absorb(&w, 8); }
    Oracle &absorb(const void *p, size_t n) {
        const u8 *in = (const u8 *)p;
        while (n) {
            size_t t = min(n, (size_t)RATE - at);
            for (size_t i = 0; i < t; i++) ((u8 *)s)[at + i] ^= in[i];
            at += t, in += t, n -= t;
            if (at == RATE) keccak(s), at = 0;
        }
        return *this;
    }
    void squeeze(void *p, size_t n) {
        if (!squeezing) {
            ((u8 *)s)[at] ^= 0x1f;
            ((u8 *)s)[RATE - 1] ^= 0x80;
            squeezing = true;
            at = RATE;
        }
        u8 *out = (u8 *)p;
        while (n) {
            if (at == RATE) keccak(s), at = 0;
            size_t t = min(n, (size_t)RATE - at);
            memcpy(out, (u8 *)s + at, t);
            out += t, n -= t, at += t;
        }
    }
    u64 field() { // uniform modulo q, by rejection
        for (;;) {
            u64 v = 0;
            squeeze(&v, 6);
            if (v < q) return v;
        }
    }
    K element() {
        u64 a = field(), b = field(), c = field();
        return K(a, b, c);
    }
};

// A long answer is cut into streams: stream i is SHAKE256 of the whole query followed by the
// byte i. This runs streams first, ..., first + 7 side by side. Word w of stream first + t is
// lane t of the w-th vector.
struct Streams8 {
    static constexpr int WORDS = RATE / 8;
    Z s[25];

    Streams8(const Oracle &query, int first) {
        for (int i = 0; i < 25; i++) s[i] = BC(query.s[i]);
        int at = query.at;
        Z index = AD(BC(first), IX(0, 1, 2, 3, 4, 5, 6, 7));
        s[at / 8] ^= _mm512_slli_epi64(index, 8 * (at % 8));
        if (++at == RATE) kf8(s), at = 0;
        s[at / 8] ^= BC(0x1fULL << 8 * (at % 8));
        s[WORDS - 1] ^= BC(1ULL << 63);
    }
    void next(Z *out) {
        kf8(s);
        memcpy(out, s, WORDS * sizeof(Z));
    }
};

// ---- BLAKE3

static const u32 B3_IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                             0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
static const int B3_PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
static const int B3_G[8][4] = {{0, 4, 8, 12},  {1, 5, 9, 13},  {2, 6, 10, 14}, {3, 7, 11, 15},
                               {0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13},  {3, 4, 9, 14}};
constexpr u32 B3_START = 1, B3_END_ROOT = 2 | 8;

static inline u32 rotr(u32 x, int n) { return n & 31 ? x >> (n & 31) | x << (32 - (n & 31)) : x; }

static void blake3_compress(const u32 *cv, const u32 *block, u32 len, u32 flags, u32 *out) {
    u32 v[16], m[16], t[16];
    memcpy(v, cv, 32);
    memcpy(v + 8, B3_IV, 16);
    v[12] = v[13] = 0, v[14] = len, v[15] = flags;
    memcpy(m, block, 64);
    for (int r = 0; r < 7; r++) {
        for (int g = 0; g < 8; g++) {
            u32 &a = v[B3_G[g][0]], &b = v[B3_G[g][1]], &c = v[B3_G[g][2]], &d = v[B3_G[g][3]];
            a += b + m[2 * g], d = rotr(d ^ a, 16), c += d, b = rotr(b ^ c, 12);
            a += b + m[2 * g + 1], d = rotr(d ^ a, 8), c += d, b = rotr(b ^ c, 7);
        }
        for (int i = 0; i < 16; i++) t[i] = m[B3_PERM[i]];
        memcpy(m, t, 64);
    }
    for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[i + 8];
}

// BLAKE3 of 128 bytes; h is its first 21 bytes.
static void blake3_128(const u8 *in, u8 *out) {
    u32 block[32], a[8], b[8];
    memcpy(block, in, 128);
    blake3_compress(B3_IV, block, 64, B3_START, a);
    blake3_compress(a, block + 16, 64, B3_END_ROOT, b);
    memcpy(out, b, 32);
}

// Known answers for SHAKE256 and BLAKE3, and the streams against the sponge.
static void test_oracle() {
    Oracle empty(MATRICES);
    empty.s[0] = 0, empty.at = 0;
    u64 first;
    empty.squeeze(&first, 8);
    assert(first == 0x138da80b2bddb946);
    Oracle long_input(QUERY1); // the bytes 1, 0, 1, 2, ..., 301 in all
    for (int i = 0; i < 300; i++) long_input.byte(i);
    u64 long_output[25];
    long_input.squeeze(long_output, 200);
    assert(long_output[24] == 0x0228351b9d174178);
    u8 counting[128];
    u64 digest[4];
    for (int i = 0; i < 128; i++) counting[i] = i;
    blake3_128(counting, (u8 *)digest);
    assert(digest[0] == 0x7865b26405577ef1 && digest[3] == 0xef454bc448d5ac30);
    for (int len : {5, 134, 135, 300}) {
        Oracle g(QUERY1);
        for (int i = 0; i < len; i++) g.byte(i);
        Z words[2 * Streams8::WORDS];
        Streams8 streams(g, 1);
        streams.next(words), streams.next(words + Streams8::WORDS);
        u64 plain[2 * Streams8::WORDS];
        g.byte(4).squeeze(plain, sizeof plain);
        for (int w = 0; w < 2 * Streams8::WORDS; w++) assert((u64)words[w][3] == plain[w]);
    }
}
