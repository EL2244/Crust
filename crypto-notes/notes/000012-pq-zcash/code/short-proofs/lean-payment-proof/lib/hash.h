// The oracle H: keyed BLAKE3 on whole inputs, with long output. Also the Fiat-Shamir transcript.
#pragma once
#include <functional>
#include "field.h"

namespace lp {
struct Digest {
    u32 w[8];
    bool operator==(const Digest &o) const { return !memcmp(w, o.w, 32); }
};
inline u64 compressions = 0;
enum { START = 1, END = 2, PARENT = 4, ROOT = 8, KEYED = 16 };
constexpr u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
constexpr u8 ORDER[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
using W16 = u32 __attribute__((vector_size(64))); // one word of 16 compressions

// One compression (W = u32) or 16 side by side (W = W16). out has 16 words, and may overlap cv.
template <class W>
inline __attribute__((always_inline)) void compress(const W *cv, const W *m, W counter, u32 len, u32 flags, W *out) {
    W v[16], h[8], zero = {};
#pragma GCC unroll 8
    for (int i = 0; i < 8; i++) v[i] = h[i] = cv[i];
#pragma GCC unroll 4
    for (int i = 0; i < 4; i++) v[8 + i] = zero + IV[i];
    v[12] = counter;
    v[13] = zero;
    v[14] = zero + len;
    v[15] = zero + flags;
    auto g = [&](int a, int b, int c, int d, W x, W y) __attribute__((always_inline)) {
        v[a] += v[b] + x;
        v[d] ^= v[a];
        v[d] = v[d] >> 16 | v[d] << 16;
        v[c] += v[d];
        v[b] ^= v[c];
        v[b] = v[b] >> 12 | v[b] << 20;
        v[a] += v[b] + y;
        v[d] ^= v[a];
        v[d] = v[d] >> 8 | v[d] << 24;
        v[c] += v[d];
        v[b] ^= v[c];
        v[b] = v[b] >> 7 | v[b] << 25;
    };
#pragma GCC unroll 7
    for (int r = 0; r < 7; r++) {
        const u8 *s = ORDER[r];
        g(0, 4, 8, 12, m[s[0]], m[s[1]]);
        g(1, 5, 9, 13, m[s[2]], m[s[3]]);
        g(2, 6, 10, 14, m[s[4]], m[s[5]]);
        g(3, 7, 11, 15, m[s[6]], m[s[7]]);
        g(0, 5, 10, 15, m[s[8]], m[s[9]]);
        g(1, 6, 11, 12, m[s[10]], m[s[11]]);
        g(2, 7, 8, 13, m[s[12]], m[s[13]]);
        g(3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
#pragma GCC unroll 8
    for (int i = 0; i < 8; i++) out[i] = v[i] ^ v[8 + i], out[8 + i] = v[8 + i] ^ h[i];
    compressions += sizeof(W) / 4;
}
inline __attribute__((noinline)) void compress1(const u32 *cv, const u32 *m, u32 c, u32 len, u32 fl, u32 *out) {
    compress<u32>(cv, m, c, len, fl, out);
}
inline __attribute__((noinline)) void compress16(const W16 *cv, const W16 *m, W16 c, u32 len, u32 fl, W16 *out) {
    compress<W16>(cv, m, c, len, fl, out);
}
inline const W16 IOTA = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
inline void spread_words(const u32 *w, int n, W16 *out) {
    for (int i = 0; i < n; i++) out[i] = W16{} + w[i];
}
// Word i of 16 blocks that lie 'stride' bytes apart goes to out[i], and back.
inline void gather_blocks(const void *src, size_t stride, V *o) {
    V a[16], b[16];
    for (int i = 0; i < 8; i++) {
        V x = load((const u8 *)src + 2 * i * stride), y = load((const u8 *)src + (2 * i + 1) * stride);
        a[2 * i] = _mm512_unpacklo_epi32(x, y);
        a[2 * i + 1] = _mm512_unpackhi_epi32(x, y);
    }
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 2; j++)
            b[4 * i + 2 * j] = _mm512_unpacklo_epi64(a[4 * i + j], a[4 * i + 2 + j]),
                          b[4 * i + 2 * j + 1] = _mm512_unpackhi_epi64(a[4 * i + j], a[4 * i + 2 + j]);
    for (int j = 0; j < 4; j++) {
        V p = _mm512_shuffle_i32x4(b[j], b[4 + j], 0x88), q = _mm512_shuffle_i32x4(b[j], b[4 + j], 0xdd);
        V r = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0x88), u = _mm512_shuffle_i32x4(b[8 + j], b[12 + j], 0xdd);
        o[j] = _mm512_shuffle_i32x4(p, r, 0x88);
        o[4 + j] = _mm512_shuffle_i32x4(q, u, 0x88);
        o[8 + j] = _mm512_shuffle_i32x4(p, r, 0xdd);
        o[12 + j] = _mm512_shuffle_i32x4(q, u, 0xdd);
    }
}
inline void scatter_digests(const W16 *words, Digest *out) { // words[0..7] of lane l -> out[l]
    V t[16];
    gather_blocks(words, 64, t);
    for (int l = 0; l < 16; l++) _mm256_storeu_si256((__m256i *)&out[l], _mm512_castsi512_si256(t[l]));
}

// The last compression of a keyed hash, before its output is read.
struct Node {
    u32 cv[8], block[16] = {}, counter = 0, len = 0, flags = 0;
    void chaining(u32 *out) const {
        u32 t[16];
        compress1(cv, block, counter, len, flags, t);
        memcpy(out, t, 32);
    }
    void output(void *out, size_t n) const {
        u8 *o = (u8 *)out;
        u32 c = 0;
        if (n >= 512) {
            W16 k[8], m[16], r[16];
            V t[16];
            spread_words(cv, 8, k);
            spread_words(block, 16, m);
            for (; n >= 512; c += 16) {
                compress16(k, m, IOTA + c, len, flags | ROOT, r);
                gather_blocks(r, 64, t);
                size_t take = n < 1024 ? n : 1024;
                memcpy(o, t, take);
                o += take;
                n -= take;
            }
        }
        for (u32 t[16]; n; c++) {
            compress1(cv, block, c, len, flags | ROOT, t);
            size_t take = n < 64 ? n : 64;
            memcpy(o, t, take);
            o += take;
            n -= take;
        }
    }
};
inline Node hash_node(const Digest &key, const u8 *in, size_t n, u32 chunk = 0) {
    Node o;
    memcpy(o.cv, key.w, 32);
    if (n > 1024) {
        size_t left = 1024;
        while (2 * left < n) left *= 2;
        hash_node(key, in, left, chunk).chaining(o.block);
        hash_node(key, in + left, n - left, chunk + left / 1024).chaining(o.block + 8);
        o.len = 64;
        o.flags = KEYED | PARENT;
        return o;
    }
    o.counter = chunk;
    o.flags = KEYED | START;
    for (; n > 64; in += 64, n -= 64) {
        memcpy(o.block, in, 64);
        o.len = 64;
        o.chaining(o.cv);
        o.flags = KEYED;
    }
    memset(o.block, 0, 64);
    if (n) memcpy(o.block, in, n);
    o.len = n;
    o.flags |= END;
    return o;
}
inline void hash(const Digest &key, const void *in, size_t n, void *out, size_t outlen) {
    hash_node(key, (const u8 *)in, n).output(out, outlen);
}
inline Digest hash(const Digest &key, const void *in, size_t n) {
    Digest d;
    hash(key, in, n, &d, 32);
    return d;
}
inline Digest tag_key(const char *name,
                      u32 index = 0) { // a public key that names one use of H, from 28 letters at most
    Digest d = {};
    strncpy((char *)d.w, name, 28);
    d.w[7] = index;
    return d;
}

// Each query is keyed by the label of the one before. Its answer is a label, then the challenge.
// In a round with a nonce, the answer is a label, four bytes for grinding, then the challenge.
struct Transcript {
    Digest label;
    Bytes *out = nullptr;                   // the prover writes here
    const u8 *in = nullptr, *end = nullptr; // the verifier reads here
    bool failed = false;
    bool rescan = false;         // the prover's check before release: each nonce read must be the least
    static inline int skip = -1; // for tests of faults: the prover passes over a nonce in its search number 'skip'
    static inline std::function<void(int, void *)>
        answer;                  // for tests of decoding: rewrites the challenge of a search, and the prover takes it
    static inline u64 bound = 0; // for tests of the format: the bytes of messages that have entered the chain
    int search = 0;
    bool searches() const { return out || rescan; }
    bool fixed = false; // for tests of hiding: the challenges ignore the messages
    u32 round = 0;
    Bytes pending = Bytes(4);
    void known(const void *p, size_t n) {
        bound += n;
        pending.insert(pending.end(), (const u8 *)p, (const u8 *)p + n);
    }
    void raw(void *p, size_t n) { // moves bytes to or from the proof string, without hashing them
        if (!n) return;
        if (out)
            out->insert(out->end(), (u8 *)p, (u8 *)p + n);
        else if (n > size_t(end - in))
            failed = true, memset(p, 0, n);
        else
            memcpy(p, in, n), in += n;
    }
    void send(void *p, size_t n) {
        raw(p, n);
        known(p, n);
    }
    void draw(void *challenge, size_t n) {
        if (fixed) pending.resize(4);
        memcpy(pending.data(), &round, 4);
        Bytes o(32 + n);
        hash(label, pending.data(), pending.size(), o.data(), o.size());
        memcpy(&label, o.data(), 32);
        if (n) memcpy(challenge, o.data() + 32, n);
        pending.resize(4);
        round++;
    }
    L draw() {
        L c;
        draw(&c, 16);
        return c;
    }
    // The prover takes the least nonce that passes the grinding and its test; the verifier applies its own test.
    void draw_ground(int width, int bits, void *challenge, size_t n, const std::function<bool()> &test) {
        draw(nullptr, 0);
        Node q;
        memcpy(q.cv, label.w, 32);
        q.block[0] = round | 1u << 31;
        q.len = 8;
        q.flags = KEYED | START | END;
        Bytes o(36 + n);
        u32 mask = (1u << bits) - 1;
        auto passes = [&](u32 nonce) {
            q.block[1] = nonce;
            q.output(o.data(), 36);
            u32 g;
            memcpy(&g, o.data() + 32, 4);
            if (g & mask) return false;
            q.output(o.data(), o.size());
            memcpy(challenge, o.data() + 36, n);
            if (answer) answer(search, challenge);
            return test() || (answer && out);
        };
        u32 nonce = 0;
        if (searches()) {
            W16 k[8], m[16], r[16];
            spread_words(q.cv, 8, k);
            spread_words(q.block, 16, m);
            bool found = false;
            for (u64 base = 0; base >> 8 * width == 0 && !found; base += 16) {
                m[1] = IOTA + (u32)base;
                compress16(k, m, W16{}, 8, q.flags | ROOT, r);
                for (unsigned hit = _mm512_testn_epi32_mask((V)r[8], _mm512_set1_epi32(mask)); hit && !found;
                     hit &= hit - 1)
                    found = passes(nonce = base + __builtin_ctz(hit)) && !(out && skip-- == 0);
            }
            u32 sent = out ? nonce : 0;
            raw(&sent, width);
            failed |= !found || sent != nonce;
        } else {
            raw(&nonce, width);
            if (failed || !passes(nonce)) failed = true;
        }
        memcpy(&label, o.data(), 32);
        round++;
        search++;
    }
};

// The prover's randomness, expanded from a key.
struct Tape {
    Digest key;
    u32 uses = 0;
    const u8 *given = nullptr; // for tests of hiding: read these bytes instead
    void fill(void *p, size_t n) {
        if (given)
            memcpy(p, given, n), given += n;
        else
            hash(key, &uses, 4, p, n);
        uses++;
    }
};
} // namespace lp
