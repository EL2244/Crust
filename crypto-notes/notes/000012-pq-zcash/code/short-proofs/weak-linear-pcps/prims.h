// Hashing, streams, fields, samplers and bit packing for pcp.h. Needs AVX-512 and VAES. Not constant-time.
#pragma once
#include <immintrin.h>
#include <quadmath.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <string>
#include <vector>
#include "../../shared/keccakf.h"

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i32 = int32_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using i128 = __int128;
using Bytes = std::vector<u8>;
using Digest = std::array<u8, 32>;
template <class T> using Vec = std::vector<T>;

// ---- SHAKE256 ----
inline void keccak(u64 s[25]) { keccak_f1600(s); }

// H(label, parts...): the first 32 bytes of SHAKE256. Each part is prefixed by its length.
struct Hash {
    u64 s[25] = {};
    size_t at = 0;
    Hash() {}
    explicit Hash(const std::string &label) { add(label); }
    void raw(const void *p, size_t n) {
        for (size_t i = 0; i < n; i++) {
            ((u8 *)s)[at++] ^= ((const u8 *)p)[i];
            if (at == 136) keccak(s), at = 0;
        }
    }
    Hash &add(u64 x) {
        raw(&x, 8);
        return *this;
    }
    template <class C, class = decltype(C().data())> Hash &add(const C &c) {
        u64 n = c.size() * sizeof(c[0]);
        add(n), raw(c.data(), n);
        return *this;
    }
    Digest out() {
        ((u8 *)s)[at] ^= 0x1f, ((u8 *)s)[135] ^= 0x80;
        keccak(s);
        Digest d;
        memcpy(d.data(), s, 32);
        return d;
    }
};

// ---- AES-256 in counter mode: block i of stream (a, b) encrypts (i + 2^32 b, a) ----
struct Aes {
    __m512i k[15];
    explicit Aes(const Digest &key) {
        u32 w[60];
        memcpy(w, key.data(), 32);
        auto sub = [](u32 x) { return (u32)_mm_cvtsi128_si32(_mm_aeskeygenassist_si128(_mm_set1_epi32(x), 0)); };
        for (int i = 8, rc = 1; i < 60; i++) {
            u32 t = w[i - 1];
            if (i % 8 == 0)
                t = sub(t >> 8 | t << 24) ^ rc, rc <<= 1;
            else if (i % 8 == 4)
                t = sub(t);
            w[i] = w[i - 8] ^ t;
        }
        for (int i = 0; i < 15; i++) k[i] = _mm512_broadcast_i32x4(_mm_loadu_si128((__m128i *)(w + 4 * i)));
    }
    // Writes n bytes, rounded up to a multiple of 256, starting at block first.
    void fill(void *out, size_t n, u64 a, u32 b, u32 first = 0) const {
        u64 c = (u64)b << 32 | first;
        __m512i ctr = _mm512_set_epi64(a, c + 3, a, c + 2, a, c + 1, a, c),
                step = _mm512_set_epi64(0, 4, 0, 4, 0, 4, 0, 4);
        for (size_t i = 0; i < n; i += 256) {
            __m512i x[4];
            for (auto &v : x) v = _mm512_xor_si512(ctr, k[0]), ctr = _mm512_add_epi64(ctr, step);
            for (int r = 1; r < 14; r++)
                for (auto &v : x) v = _mm512_aesenc_epi128(v, k[r]);
            for (int j = 0; j < 4; j++)
                _mm512_storeu_si512((u8 *)out + i + 64 * j, _mm512_aesenclast_epi128(x[j], k[14]));
        }
    }
};

struct Rng {
    Aes aes;
    alignas(64) u8 buf[4096];
    size_t at = sizeof buf;
    u64 page = 0;
    explicit Rng(const Digest &key) : aes(key) {}
    template <class T> T get() {
        if (at + sizeof(T) > sizeof buf) aes.fill(buf, sizeof buf, page++, 0), at = 0;
        T x;
        memcpy(&x, buf + at, sizeof x);
        at += sizeof x;
        return x;
    }
    u64 below(u64 m) { // uniform in [0, m)
        u64 mask = ~0ull >> __builtin_clzll(m), x;
        do x = get<u64>() & mask;
        while (x >= m);
        return x;
    }
    int binomial(int eta) { // centered, variance eta / 2, for eta <= 8
        u32 x = get<u16>(), m = (1u << eta) - 1;
        return __builtin_popcount(x & m) - __builtin_popcount(x >> 8 & m);
    }
};

// ---- Discrete Gaussians: Pr[k] is proportional to exp(-pi (k - c)^2 / rho^2) ----
// Rejection from a tabulated half Gaussian. A comparison that double precision cannot settle is redone with 113 bits.
struct Gauss {
    __float128 top;
    Vec<u128> cdf; // 2^112 Pr[z <= i]
    explicit Gauss(__float128 rho_max) : top(rho_max) {
        Vec<__float128> w;
        __float128 sum = 0, run = 0;
        for (int i = 0; i < 7 * (int)top + 7; i++) w.push_back(expq(-M_PIq * i * i / (top * top))), sum += w.back();
        for (auto x : w) run += x, cdf.push_back((u128)ldexpq(run / sum, 112));
    }
    // An integer at parameter rho <= top, centered at num / den in [0, 1).
    i64 near(Rng &g, u64 num, u64 den, __float128 rho) const {
        double c = (double)num / den, a = M_PI / (double)(rho * rho), b = M_PI / (double)(top * top);
        for (;;) {
            u128 r = g.get<u128>(), u = g.get<u128>() >> 16;
            i64 z = 0, bit = r & 1;
            for (r >>= 16; z + 1 < (i64)cdf.size() && r >= cdf[z];) z++;
            i64 k = bit ? 1 + z : -z;
            double keep = exp(b * z * z - a * (k - c) * (k - c)), x = ldexp((double)(u64)(u >> 59), -53);
            if (fabs(keep - x) < 1e-11) {
                __float128 t = k - (__float128)num / den;
                if (ldexpq((__float128)u, -112) < expq(M_PIq * (z * z / (top * top) - t * t / (rho * rho)))) return k;
            } else if (x < keep)
                return k;
        }
    }
    // An element of res + m Z at parameter rho m, centered at 0.
    i64 coset(Rng &g, u64 res, u64 m, __float128 rho) const { return (i64)res - (i64)m * near(g, res, m, rho); }
    // An integer at a large parameter: a uniform residue modulo m, then an element of its coset.
    i64 wide(Rng &g, __float128 rho) const {
        u64 m = (u64)ceilq(rho / top);
        return coset(g, g.below(m), m, rho / m);
    }
};

// ---- The field F_p, and polynomials over it ----
constexpr u32 P = 0x7f000001;
inline u32 add(u32 a, u32 b) {
    u32 s = a + b;
    return s >= P ? s - P : s;
}
inline u32 sub(u32 a, u32 b) { return a >= b ? a - b : a + P - b; }
inline u32 mul(u32 a, u32 b) { return (u64)a * b % P; }
inline u32 power(u32 a, u64 e) {
    u32 r = 1;
    for (; e; e >>= 1, a = mul(a, a))
        if (e & 1) r = mul(r, a);
    return r;
}
inline u32 inv(u32 a) { return power(a, P - 2); }
inline u32 modp(i128 x) {
    x %= P;
    return x < 0 ? x + P : x;
}
inline u32 root_of_unity(size_t n) { return power(3, (P - 1) / n); }

// a[i] <- sum_j a[j] w^(ij), for w of order a.size()
inline void ntt(Vec<u32> &a, u32 w) {
    size_t n = a.size();
    for (size_t i = 1, j = 0; i < n; i++) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        if (i < (j ^= bit)) std::swap(a[i], a[j]);
    }
    Vec<u32> tw(n / 2, 1);
    for (size_t i = 1; i < n / 2; i++) tw[i] = mul(tw[i - 1], w);
    for (size_t h = 1; h < n; h *= 2)
        for (size_t i = 0; i < n; i += 2 * h)
            for (size_t j = 0; j < h; j++) {
                u32 x = a[i + j], y = mul(a[i + j + h], tw[j * (n / 2 / h)]);
                a[i + j] = add(x, y), a[i + j + h] = sub(x, y);
            }
}
inline void intt(Vec<u32> &a, u32 w) {
    ntt(a, inv(w));
    u32 s = inv(a.size());
    for (auto &x : a) x = mul(x, s);
}

// Solves sum_j x_j cols[j] = b for a square system. Returns false if the columns are dependent.
inline bool solve(Vec<Vec<u32>> cols, Vec<u32> b, Vec<u32> &x) {
    size_t d = b.size();
    cols.push_back(b);
    for (size_t i = 0; i < d; i++) {
        size_t r = i;
        while (r < d && !cols[i][r]) r++;
        if (r == d) return false;
        u32 s = inv(cols[i][r]);
        for (auto &c : cols) std::swap(c[i], c[r]), c[i] = mul(c[i], s);
        for (size_t k = 0; k < d; k++) {
            u32 f = cols[i][k];
            if (k != i && f)
                for (size_t c = i; c <= d; c++) cols[c][k] = sub(cols[c][k], mul(f, cols[c][i]));
        }
    }
    x = cols[d];
    return true;
}

// ---- The extension F_p[X] / (X^d - X - c), for the least c that makes it a field ----
constexpr int DMAX = 10;
using Ext = std::array<u32, DMAX>;
struct Field {
    int d;
    u32 c = 0;
    explicit Field(int degree) : d(degree) {
        do c++;
        while (!irreducible());
    }
    Ext of(u32 a) const {
        Ext r{};
        r[0] = a;
        return r;
    }
    Ext plus(Ext a, const Ext &b) const {
        for (int i = 0; i < d; i++) a[i] = add(a[i], b[i]);
        return a;
    }
    Ext minus(Ext a, const Ext &b) const {
        for (int i = 0; i < d; i++) a[i] = sub(a[i], b[i]);
        return a;
    }
    Ext scale(Ext a, u32 s) const {
        for (int i = 0; i < d; i++) a[i] = mul(a[i], s);
        return a;
    }
    Ext times(const Ext &a, const Ext &b) const {
        u128 t[2 * DMAX] = {};
        for (int i = 0; i < d; i++)
            for (int j = 0; j < d; j++) t[i + j] += (u64)a[i] * b[j];
        auto red = [](u128 x) { return (u32)(((u64)(x >> 32) % P * ((1ull << 32) % P) + (u32)x) % P); };
        for (int i = d; i < 2 * d - 1; i++) {
            u32 h = red(t[i]);
            t[i - d + 1] += h, t[i - d] += (u64)h * c;
        }
        Ext r{};
        for (int i = 0; i < d; i++) r[i] = red(t[i]);
        return r;
    }
    u32 dot(const Ext &a, const u32 *t) const {
        u128 s = 0;
        for (int i = 0; i < d; i++) s += (u64)a[i] * t[i];
        return ((u64)(s >> 32) % P * ((1ull << 32) % P) + (u32)s) % P;
    }
    Ext pow(Ext a, u64 e) const {
        Ext r = of(1);
        for (; e; e >>= 1, a = times(a, a))
            if (e & 1) r = times(r, a);
        return r;
    }
    Ext frobenius(Ext a, int k) const {
        while (k--) a = pow(a, P);
        return a;
    }
    Vec<u32> coords(const Ext &a) const { return Vec<u32>(a.begin(), a.begin() + d); }
    // Writes b as sum_j x_j a g^j. Returns false if these elements are not a basis.
    bool expand(const Ext &b, Ext a, const Ext &g, Ext &x) const {
        Vec<Vec<u32>> cols;
        for (int j = 0; j < d; j++) cols.push_back(coords(a)), a = times(a, g);
        Vec<u32> s;
        if (!solve(cols, coords(b), s)) return false;
        x = Ext{};
        std::copy(s.begin(), s.end(), x.begin());
        return true;
    }
    Ext gen() const {
        Ext x{};
        x[1] = 1;
        return x;
    }
    Ext inverse(const Ext &a) const {
        Ext x{};
        expand(of(1), a, gen(), x);
        return x;
    }
    bool in_subfield(const Ext &a) const {
        for (int k = 1; k < d; k++)
            if (d % k == 0 && frobenius(a, k) == a) return true;
        return false;
    }
    bool irreducible() const { // Rabin's test
        Ext x = gen(), y;
        for (int k = 1; k < d; k++)
            if (d % k == 0 && !expand(of(1), minus(frobenius(x, k), x), x, y)) return false;
        return frobenius(x, d) == x;
    }
};

// ---- Bit packing ----
struct BitWriter {
    Bytes out;
    u128 acc = 0;
    int n = 0;
    void put(u64 x, int bits) {
        acc |= (u128)x << n;
        for (n += bits; n >= 8; n -= 8) out.push_back((u8)acc), acc >>= 8;
    }
    Bytes done() {
        if (n) out.push_back((u8)acc);
        return std::move(out);
    }
};
struct BitReader {
    const Bytes &in;
    size_t at = 0;
    u128 acc = 0;
    int n = 0;
    explicit BitReader(const Bytes &b) : in(b) {}
    u64 get(int bits) {
        for (; n < bits; n += 8) acc |= (u128)in.at(at++) << n;
        u64 x = (u64)acc & (~0ull >> (64 - bits));
        acc >>= bits, n -= bits;
        return x;
    }
    bool finished() const { return at == in.size() && acc == 0; }
};
