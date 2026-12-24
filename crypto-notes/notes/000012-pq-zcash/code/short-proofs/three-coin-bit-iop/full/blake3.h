// BLAKE3 in keyed mode: one input of any length, or 16 inputs of at most two chunks. Every compression is counted.
#pragma once
#include "field.h"
inline u64 compressions = 0;
constexpr u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
constexpr int PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
constexpr int IDX[2][4][4] = {{{0, 4, 8, 12}, {1, 5, 9, 13}, {2, 6, 10, 14}, {3, 7, 11, 15}},
                              {{0, 5, 10, 15}, {1, 6, 11, 12}, {2, 7, 8, 13}, {3, 4, 9, 14}}};
struct Schedule {
    int v[7][16];
    constexpr Schedule() : v() {
        for (int i = 0; i < 16; i++) v[0][i] = i;
        for (int r = 1; r < 7; r++)
            for (int i = 0; i < 16; i++) v[r][i] = v[r - 1][PERM[i]];
    }
};
constexpr Schedule SCHED;
enum : u32 { START = 1, END = 2, PARENT = 4, ROOT = 8, KEYED = 16 };
inline u32 add(u32 a, u32 b) { return a + b; }
inline Z add(Z a, Z b) { return _mm512_add_epi32(a, b); }
template <int n> inline u32 ror(u32 a) { return a >> n | a << (32 - n); }
template <int n> inline Z ror(Z a) { return _mm512_ror_epi32(a, n); }
inline Z bc(u32 x) { return _mm512_set1_epi32(x); }
template <class W> inline void rounds(W *v, const W *m) {
#pragma GCC unroll 14
    for (int h = 0; h < 14; h++)
#pragma GCC unroll 4
        for (int g = 0; g < 4; g++) {
            W &a = v[IDX[h % 2][g][0]], &b = v[IDX[h % 2][g][1]], &x = v[IDX[h % 2][g][2]], &d = v[IDX[h % 2][g][3]];
            a = add(add(a, b), m[SCHED.v[h / 2][h % 2 * 8 + 2 * g]]);
            d = ror<16>(d ^ a);
            x = add(x, d);
            b = ror<12>(b ^ x);
            a = add(add(a, b), m[SCHED.v[h / 2][h % 2 * 8 + 2 * g + 1]]);
            d = ror<8>(d ^ a);
            x = add(x, d);
            b = ror<7>(b ^ x);
        }
}
inline void compress(u32 *o, const u32 *cv, const u32 *m, u64 ctr, u32 len, u32 fl) { // 16 words out
    compressions++;
    u32 v[16] = {cv[0], cv[1], cv[2], cv[3], cv[4], cv[5],    cv[6],
                 cv[7], IV[0], IV[1], IV[2], IV[3], (u32)ctr, (u32)(ctr >> 32),
                 len,   fl};
    rounds(v, m);
    for (int i = 0; i < 8; i++) {
        u32 hi = v[i + 8] ^ cv[i];
        o[i] = v[i] ^ v[i + 8];
        o[i + 8] = hi;
    }
}
inline void compress16(Z *o, const Z *cv, const Z *m, Z lo, Z hi, u32 len, u32 fl, bool wide = false) {
    compressions += 16;
    Z v[16];
    for (int i = 0; i < 8; i++) v[i] = cv[i];
    for (int i = 0; i < 4; i++) v[8 + i] = bc(IV[i]);
    v[12] = lo;
    v[13] = hi;
    v[14] = bc(len);
    v[15] = bc(fl);
    rounds(v, m);
    if (wide)
        for (int i = 0; i < 8; i++) o[i + 8] = v[i + 8] ^ cv[i];
    for (int i = 0; i < 8; i++) o[i] = v[i] ^ v[i + 8];
}
inline void transpose(Z *r) { // a 16 x 16 matrix of words
    Z t[16];
    for (int i = 0; i < 16; i += 2)
        t[i] = _mm512_unpacklo_epi32(r[i], r[i + 1]), t[i + 1] = _mm512_unpackhi_epi32(r[i], r[i + 1]);
    for (int i = 0; i < 16; i += 4)
        for (int j = 0; j < 2; j++)
            r[i + 2 * j] = _mm512_unpacklo_epi64(t[i + j], t[i + j + 2]),
                      r[i + 2 * j + 1] = _mm512_unpackhi_epi64(t[i + j], t[i + j + 2]);
    for (int i = 0; i < 16; i += 8)
        for (int j = 0; j < 4; j++)
            t[i + j] = _mm512_shuffle_i32x4(r[i + j], r[i + j + 4], 0x88),
                  t[i + j + 4] = _mm512_shuffle_i32x4(r[i + j], r[i + j + 4], 0xdd);
    for (int j = 0; j < 8; j++)
        r[j] = _mm512_shuffle_i32x4(t[j], t[j + 8], 0x88), r[j + 8] = _mm512_shuffle_i32x4(t[j], t[j + 8], 0xdd);
}
struct Key {
    u32 w[8];
};
struct Hash {
    u8 b[32];
    bool operator==(const Hash &o) const { return !memcmp(b, o.b, 32); }
};

// The last compression of a hash, which gives 64 bytes of output for each value of the counter.
struct Xof {
    u32 cv[8], m[16], len, fl;
    void block(u64 i, void *out) const {
        u32 o[16];
        compress(o, cv, m, i, len, fl | ROOT);
        memcpy(out, o, 64);
    }
    void block16(Z *o, Z lo, u32 hi) const { // word j of 16 blocks in o[j]
        Z a[8], b[16];
        for (int i = 0; i < 8; i++) a[i] = bc(cv[i]);
        for (int i = 0; i < 16; i++) b[i] = bc(m[i]);
        compress16(o, a, b, lo, bc(hi), len, fl | ROOT, true);
    }
    Hash hash() const {
        u8 o[64];
        block(0, o);
        Hash h;
        memcpy(h.b, o, 32);
        return h;
    }
    void chain(u32 *out, u64 ctr) const {
        u32 o[16];
        compress(o, cv, m, ctr, len, fl);
        memcpy(out, o, 32);
    }
};
inline Xof subtree(const Key &k, const u8 *p, size_t n, u64 ctr) {
    Xof x;
    if (n <= 1024) {
        memcpy(x.cv, k.w, 32);
        x.fl = KEYED | START;
        for (; n > 64; p += 64, n -= 64) {
            memcpy(x.m, p, 64);
            x.len = 64;
            x.chain(x.cv, ctr);
            x.fl = KEYED;
        }
        memset(x.m, 0, 64);
        if (n) memcpy(x.m, p, n);
        x.len = n;
        x.fl |= END;
        return x;
    }
    size_t l = 1024;
    while (2 * l < n) l *= 2;
    Xof a = subtree(k, p, l, ctr), b = subtree(k, p + l, n - l, ctr + l / 1024);
    a.chain(x.m, a.fl & PARENT ? 0 : ctr);
    b.chain(x.m + 8, b.fl & PARENT ? 0 : ctr + l / 1024);
    memcpy(x.cv, k.w, 32);
    x.len = 64;
    x.fl = KEYED | PARENT;
    return x;
}
inline Xof xof(const Key &k, const void *p, size_t n) { return subtree(k, (const u8 *)p, n, 0); }
inline Hash b3(const Key &k, const void *p, size_t n) { return xof(k, p, n).hash(); }

// Hashes 16 inputs under 16 keys. Input j is column j of first (64 bytes, if given) and then n bytes at p + j stride,
// zero-padded to a block.
inline void hash16(Z *out, const Z *key, const Z *first, const u8 *p, size_t stride, int n) {
    int total = n + (first ? 64 : 0), nb = (total + 63) / 64;
    assert(nb <= 32);
    Z cv[8], m[16], left[8] = {}, zero = bc(0);
    for (int i = 0; i < 8; i++) cv[i] = key[i];
    for (int b = 0; b < nb; b++) {
        if (first && !b)
            for (int i = 0; i < 16; i++) m[i] = first[i];
        else {
            for (int i = 0; i < 16; i++) m[i] = ld(p + i * stride + 64 * (b - !!first));
            transpose(m);
        }
        bool last = b == nb - 1;
        u32 fl = KEYED | (b % 16 ? 0 : START) | (last || b == 15 ? END : 0) | (last && nb <= 16 ? ROOT : 0);
        compress16(cv, cv, m, bc(b / 16), zero, last ? total - 64 * b : 64, fl);
        if (b == 15 && !last)
            for (int i = 0; i < 8; i++) left[i] = cv[i], cv[i] = key[i];
    }
    if (nb > 16) {
        for (int i = 0; i < 8; i++) m[i] = left[i], m[i + 8] = cv[i];
        compress16(cv, key, m, zero, zero, 64, KEYED | PARENT | ROOT);
    }
    for (int i = 0; i < 8; i++) out[i] = cv[i];
}
inline void store16(Hash *d, const Z *h, int from, int to) { // lanes from, ..., to - 1, into d[lane]
    Z m[16];
    for (int i = 0; i < 8; i++) m[i] = h[i], m[i + 8] = bc(0);
    transpose(m);
    for (int i = from < 0 ? 0 : from; i < to && i < 16; i++)
        _mm256_storeu_si256((__m256i *)(d + i), _mm512_castsi512_si256(m[i]));
}
