// The oracles, all from BLAKE3: hashes with a key for each domain, output streams, and Merkle trees.
#pragma once
#include <algorithm>
#include <array>
#include <string>
#include "field.h"
extern "C" {
#include "blake3_impl.h"
}

typedef std::array<u8, 32> Digest;
typedef std::vector<u8> Bytes;

struct Stream {                                      // the output of one oracle call, read in order
    blake3_hasher h; u64 at = 0; u32 buf[272]; int have = 0, used = 0;
    void read(void *out, size_t n) { blake3_hasher_finalize_seek(&h, at, (u8 *)out, n); at += n; }
    u32 word32() { if (used == have) { read(buf, 256); have = 64; used = 0; } return buf[used++]; }
    u64 word64() { u64 low = word32(); return low | (u64)word32() << 32; }
    u32 uniform() { for (;;) { u32 x = word32() >> 1; if (x < Q) return x; } }
    void uniform(u32 *out, size_t n) {               // n words of F_q, by rejection
        u32 tmp[16];
        while (n) {
            size_t k = std::min<size_t>(256, (n + n / 8 + 31) / 16 * 16);
            read(buf, 4 * k);
            for (size_t i = 0; i < k && n; i += 16) {
                V x = _mm512_srli_epi32(ld(buf + i), 1);
                __mmask16 ok = _mm512_cmplt_epu32_mask(x, bc(Q));
                size_t c = std::min<size_t>(n, __builtin_popcount(ok));
                x = _mm512_maskz_compress_epi32(ok, x);
                if (n >= 16) st(out, x); else { st(tmp, x); memcpy(out, tmp, 4 * c); }
                out += c; n -= c;
            }
        }
        have = used = 0;
    }
    void shorts(u32 *out, size_t n) {                // differences of two uniform bits; n a multiple of 16
        for (size_t i = 0; i < n; i += 4096) {
            size_t k = std::min<size_t>(4096, n - i);
            read(buf, k / 4);
            for (size_t j = 0; j < k / 16; j++) {
                __mmask16 a = buf[j] & 0xffff, b = buf[j] >> 16;
                st(out + i + 16 * j, _mm512_mask_mov_epi32(_mm512_maskz_mov_epi32(a & ~b, bc(1)), b & ~a, bc(Q - 1)));
            }
        }
        have = used = 0;
    }
    E element() { E r; for (u32 &x : r.c) x = uniform(); return r; }
    Point point(int k) { Point p(k); for (E &x : p) x = element(); return p; }
};

inline Digest domain_key(const char *name) {         // every domain names the parameter set
    std::string s = std::string("packed delivery, d=2048, q=15*2^27+1: ") + name;
    Digest k; blake3_hasher h;
    blake3_hasher_init(&h); blake3_hasher_update(&h, s.data(), s.size()); blake3_hasher_finalize(&h, k.data(), 32);
    return k;
}
#define DOMAIN(name) ([]() -> const Digest & { static const Digest k = domain_key(name); return k; }())

struct Oracle {                                      // each field is preceded by its length
    blake3_hasher h;
    explicit Oracle(const Digest &key) { blake3_hasher_init_keyed(&h, key.data()); }
    Oracle &put(const void *p, u64 n) { blake3_hasher_update(&h, &n, 8); blake3_hasher_update(&h, p, n); return *this; }
    Oracle &put(u64 x) { return put(&x, 8); }
    template <class T, size_t k> Oracle &put(const std::array<T, k> &a) { return put(a.data(), k * sizeof(T)); }
    template <class T> Oracle &put(const std::vector<T> &a) { return put(a.data(), a.size() * sizeof(T)); }
    Digest digest() { Digest d; blake3_hasher_finalize(&h, d.data(), 32); return d; }
    template <size_t k> std::array<u8, k> bytes() { std::array<u8, k> d; blake3_hasher_finalize(&h, d.data(), k); return d; }
    Stream stream() { Stream s; s.h = h; return s; }
};

// Keyed BLAKE3 of many inputs of one length, a multiple of 64 bytes.
inline void hash_many(const Digest &key, const u8 *in, size_t len, size_t count, u8 *out) {
    if (len > 1024) {
        for (size_t i = 0; i < count; i++) {
            blake3_hasher h;
            blake3_hasher_init_keyed(&h, key.data()); blake3_hasher_update(&h, in + i * len, len);
            blake3_hasher_finalize(&h, out + 32 * i, 32);
        }
        return;
    }
    u32 k[8]; memcpy(k, key.data(), 32);
    const u8 *p[64];
    for (size_t i = 0; i < count; i += 64) {
        size_t c = std::min<size_t>(64, count - i);
        for (size_t j = 0; j < c; j++) p[j] = in + (i + j) * len;
        blake3_hash_many(p, c, len / 64, k, 0, false, KEYED_HASH, CHUNK_START, CHUNK_END | ROOT, out + 32 * i);
    }
}

struct TreeKeys {                                    // derived from the transcript's state
    Digest leaf, node;
    explicit TreeKeys(const Digest &state)
        : leaf(Oracle(DOMAIN("leaf key")).put(state).digest()), node(Oracle(DOMAIN("node key")).put(state).digest()) {}
};
struct Merkle {
    Buf<u8> t; size_t n = 0;                         // node i has children 2i and 2i + 1; leaves start at n
    void build(const TreeKeys &k, const u8 *leaves, size_t len, size_t count) {
        n = count; t.resize(64 * n);
        hash_many(k.leaf, leaves, len, n, t.p + 32 * n);
        for (size_t m = n / 2; m; m /= 2) hash_many(k.node, t.p + 64 * m, 64, m, t.p + 32 * m);
    }
    Digest root() const { Digest d; memcpy(d.data(), t.p + 32, 32); return d; }
};
// Walk up from sorted, distinct positions. sibling(node, out) supplies each digest that cannot be computed.
template <class F> Digest climb(const TreeKeys &k, size_t n, std::vector<u32> at, std::vector<Digest> d, F sibling) {
    for (u32 &x : at) x += n;
    while (at[0] > 1) {
        std::vector<u32> up; std::vector<Digest> pairs;
        for (size_t i = 0; i < at.size(); i++) {
            Digest other;
            bool both = !(at[i] & 1) && i + 1 < at.size() && at[i + 1] == at[i] + 1;
            if (both) other = d[i + 1]; else sibling(at[i] ^ 1, other);
            if (at[i] & 1) { pairs.push_back(other); pairs.push_back(d[i]); }
            else { pairs.push_back(d[i]); pairs.push_back(other); }
            up.push_back(at[i] / 2);
            i += both;
        }
        d.resize(up.size());
        hash_many(k.node, pairs[0].data(), 64, up.size(), d[0].data());
        at = up;
    }
    return d[0];
}
