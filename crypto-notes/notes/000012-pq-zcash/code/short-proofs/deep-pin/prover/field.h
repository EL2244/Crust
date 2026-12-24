// field.h: the small field F = GF(2^L), its extension K of degree D, and sparse irreducible polynomials over GF(2).
#pragma once
#include <immintrin.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using u128 = unsigned __int128;
using V = __m512i;
template <class T> using vec = std::vector<T>;

static inline u64 clmul(u64 a, u64 b) { // low 64 bits of the carry-less product
    return _mm_cvtsi128_si64(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0));
}

// ---- Polynomials over GF(2), as bit vectors. sparse_irreducible(n) gives the lower exponents of an irreducible
// ---- trinomial or pentanomial of degree n, found by a fixed search and Rabin's test.
namespace gf2 {
using P = vec<u64>;
inline int deg(const P &a) {
    for (int i = a.size() - 1; i >= 0; i--)
        if (a[i]) return 64 * i + 63 - __builtin_clzll(a[i]);
    return -1;
}
inline void xor_shift(P &a, const P &b, int s) { // a += b X^s
    int w = s >> 6, r = s & 63;
    for (size_t i = 0; i < b.size() && i + w < a.size(); i++) {
        a[i + w] ^= b[i] << r;
        if (r && i + w + 1 < a.size()) a[i + w + 1] ^= b[i] >> (64 - r);
    }
}
inline void reduce(P &a, int n, const vec<int> &low) {
    for (;;) {
        if (deg(a) < n) return;
        P h(a.size() - (n >> 6), 0);
        int w = n >> 6, r = n & 63;
        for (size_t i = 0; i < h.size(); i++)
            h[i] = (a[i + w] >> r) | (r && i + w + 1 < a.size() ? a[i + w + 1] << (64 - r) : 0);
        a[w] &= r ? (1ULL << r) - 1 : 0;
        for (size_t i = w + 1; i < a.size(); i++) a[i] = 0;
        for (int e : low) xor_shift(a, h, e);
    }
}
inline void square(P &a, int n, const vec<int> &low) {
    size_t w = a.size() / 2;
    for (int i = w - 1; i >= 0; i--) {
        u64 x = a[i];
        a[2 * i] = _pdep_u64(x, 0x5555555555555555ULL);
        a[2 * i + 1] = _pdep_u64(x >> 32, 0x5555555555555555ULL);
    }
    reduce(a, n, low);
}
inline bool coprime(P a, P b) {
    for (int da = deg(a), db = deg(b);; da = deg(a)) {
        if (da < db) std::swap(a, b), std::swap(da, db);
        if (db < 0) return da == 0;
        xor_shift(a, b, da - db);
    }
}
inline bool irreducible(int n, const vec<int> &low) {
    size_t w = 2 * (n / 64 + 1);
    P f(w, 0), x(w, 0);
    f[n >> 6] = 1ULL << (n & 63);
    for (int e : low) f[e >> 6] ^= 1ULL << (e & 63);
    x[0] = 2;
    vec<P> keep;
    for (int i = 1; i <= n; i++) {
        square(x, n, low);
        bool small = i <= 12 && 2 * i <= n, sub = i < n && n % i == 0;
        if (small || sub) {
            P y = x;
            y[0] ^= 2;
            if (small) {
                if (!coprime(y, f)) return false;
            } else
                keep.push_back(y);
        }
    }
    if (deg(x) != 1 || x[0] != 2) return false;
    for (auto &y : keep)
        if (!coprime(y, f)) return false;
    return true;
}
inline vec<int> sparse_irreducible(int n, int maxe) {
    for (int a = 1; a <= maxe; a++) {
        if (irreducible(n, {a, 0})) return {a, 0};
        for (int b = 2; b < a; b++)
            for (int c = 1; c < b; c++)
                if (irreducible(n, {a, b, c, 0})) return {a, b, c, 0};
    }
    fprintf(stderr, "no sparse irreducible of degree %d\n", n);
    exit(1);
}
} // namespace gf2

// ---- K = GF(2^kappa), kappa <= 128. An element is kept in the top kappa bits of 128, so that one reduction modulo
// ---- y^s P(y), s = 128 - kappa, serves every kappa. The stored value of a is y^s (a y^-s mod P).
struct K {
    __m128i v;
    K() : v(_mm_setzero_si128()) {}
    explicit K(__m128i x) : v(x) {}
    explicit K(u128 x) { memcpy(&v, &x, 16); }
    u128 raw() const {
        u128 x;
        memcpy(&x, &v, 16);
        return x;
    }
    bool zero() const { return _mm_testz_si128(v, v); }
    K operator+(K b) const { return K(_mm_xor_si128(v, b.v)); }
    K &operator+=(K b) {
        v = _mm_xor_si128(v, b.v);
        return *this;
    }
    bool operator==(K b) const { return (*this + b).zero(); }
};
inline __m128i k_low; // the low terms of y^s P(y)
struct KAcc {         // an unreduced sum of products
    __m128i l = _mm_setzero_si128(), m = l, h = l;
    void mac(K a, K b) {
        l = _mm_xor_si128(l, _mm_clmulepi64_si128(a.v, b.v, 0));
        h = _mm_xor_si128(h, _mm_clmulepi64_si128(a.v, b.v, 0x11));
        m = _mm_ternarylogic_epi64(m, _mm_clmulepi64_si128(a.v, b.v, 1), _mm_clmulepi64_si128(a.v, b.v, 0x10), 0x96);
    }
    K get() const {
        __m128i lo = _mm_xor_si128(l, _mm_slli_si128(m, 8)), hi = _mm_xor_si128(h, _mm_srli_si128(m, 8));
        __m128i t = _mm_clmulepi64_si128(hi, k_low, 1);
        hi = _mm_xor_si128(hi, _mm_srli_si128(t, 8));
        return K(_mm_ternarylogic_epi64(lo, _mm_slli_si128(t, 8), _mm_clmulepi64_si128(hi, k_low, 0), 0x96));
    }
};
inline K operator*(K a, K b) {
    KAcc c;
    c.mac(a, b);
    return c.get();
}

struct LinMap { // a GF(2)-linear map on 128 bits, by byte tables
    K t[16][256];
    void make(const K *col) {
        for (int b = 0; b < 16; b++) {
            t[b][0] = K();
            for (int k = 0; k < 8; k++)
                for (int i = 0; i < 1 << k; i++) t[b][(1 << k) + i] = t[b][i] + col[8 * b + k];
        }
    }
    K operator()(K a) const {
        alignas(16) u8 x[16];
        _mm_store_si128((__m128i *)x, a.v);
        K r = t[0][x[0]], s = t[1][x[1]];
        for (int b = 2; b < 16; b += 2) r += t[b][x[b]], s += t[b + 1][x[b + 1]];
        return r + s;
    }
};

// Solves the n x n system over GF(2): returns the inverse of the matrix whose rows are a[i].
inline vec<u128> invert_bits(vec<u128> a, int n) {
    vec<u128> b(n);
    for (int i = 0; i < n; i++) b[i] = (u128)1 << i;
    for (int c = 0; c < n; c++) {
        int p = c;
        while (p < n && !(a[p] >> c & 1)) p++;
        assert(p < n);
        std::swap(a[p], a[c]);
        std::swap(b[p], b[c]);
        for (int i = 0; i < n; i++)
            if (i != c && (a[i] >> c & 1)) a[i] ^= a[c], b[i] ^= b[c];
    }
    return b;
}

// The two fields. F is GF(2)[x]/(fpoly), embedded in K by x -> alpha. T has degree D over F, and the basis of K over
// GF(2) that packs the witness is eps[aL+u] = T^a alpha^u, so that an element of K is D symbols of F ("coordinates").
struct Fields {
    int L, D, kap, sh;
    u64 fpoly, fmu, fmask;
    K one, T;
    vec<K> eps, dual;
    LinMap *toK, *fromK;
    u32 red(u64 c) const { return (c ^ clmul(clmul(c >> L, fmu) >> L, fpoly)) & fmask; }
    u32 mul(u32 a, u32 b) const { return red(clmul(a, b)); }
    u32 inv(u32 a) const {
        u32 r = 1, s = a;
        for (int i = 1; i < L; i++) s = mul(s, s), r = mul(r, s);
        return r;
    }
    K frob(K a, int m) const {
        m = ((m % kap) + kap) % kap;
        while (m--) a = a * a;
        return a;
    }
    K kinv(K a) const {
        K r = one, s = a;
        for (int i = 1; i < kap; i++) s = s * s, r = r * s;
        return r;
    }
    K emb(u32 a) const {
        return toK->t[0][a & 255] + toK->t[1][a >> 8 & 255] + toK->t[2][a >> 16 & 255] + toK->t[3][a >> 24];
    }
    K from_coords(const u32 *s) const {
        u128 x = 0;
        for (int a = 0; a < D; a++) x |= (u128)s[a] << (a * L);
        return (*toK)(K(x));
    }
    void coords(K x, u32 *s) const {
        u128 y = (*fromK)(x).raw();
        for (int a = 0; a < D; a++) s[a] = (y >> (a * L)) & fmask;
    }
    bool full_degree(K z) const {
        K y = z;
        for (int i = 1; i < D; i++) {
            y = frob(y, L);
            if (D % i == 0 && y == z) return false;
        }
        return true;
    }
    K eval(const u32 *f, int n, K x) const {
        K r;
        for (int i = n - 1; i >= 0; i--) r = r * x + emb(f[i]);
        return r;
    }
    u32 eval(const u32 *f, int n, u32 x) const {
        u32 r = 0;
        for (int i = n - 1; i >= 0; i--) r = mul(r, x) ^ f[i];
        return r;
    }
    Fields(int L_, int D_) : L(L_), D(D_), kap(L_ * D_), sh(128 - L_ * D_) {
        assert(kap <= 128 && L <= 31 && L > 16);
        fmask = (1ULL << L) - 1;
        u64 low = 0;
        for (int e : gf2::sparse_irreducible(kap, 62 - sh)) low |= 1ULL << (e + sh);
        k_low = _mm_set_epi64x(0, low);
        K g((u128)3 << sh), s = g;
        one = g;
        for (int i = 1; i < kap; i++) s = s * s, one = one * s; // g^(2^kappa - 1)
        K alpha;
        vec<K> m;
        for (u128 c = 2;; c++) { // alpha is a norm to the subfield of 2^L elements, of degree L over GF(2)
            K y(c << sh);
            alpha = y;
            for (int i = 1; i < D; i++) y = frob(y, L), alpha = alpha * y;
            K z = alpha;
            bool ok = true;
            for (int i = 1; i < L; i++) {
                z = z * z;
                if (z == alpha) ok = false;
            }
            if (ok) break;
        }
        m = {one};
        K z = alpha;
        for (int i = 0; i < L; i++, z = z * z) {
            m.push_back(K());
            for (int j = i + 1; j >= 0; j--) m[j] = (j ? m[j - 1] : K()) + m[j] * z;
        }
        fpoly = 0;
        for (int j = 0; j <= L; j++) {
            assert(m[j].zero() || m[j] == one);
            if (!m[j].zero()) fpoly |= 1ULL << j;
        }
        u128 num = (u128)1 << (2 * L);
        fmu = 0;
        for (int i = L; i >= 0; i--)
            if (num >> (L + i) & 1) fmu |= 1ULL << i, num ^= (u128)fpoly << i;
        for (u128 c = 2;; c++) {
            T = K(c << sh);
            if (full_degree(T)) break;
        }
        eps.resize(128);
        K ta = one;
        for (int a = 0; a < D; a++, ta = ta * T) {
            K x = ta;
            for (int u = 0; u < L; u++, x = x * alpha) eps[a * L + u] = x;
        }
        toK = new LinMap;
        toK->make(eps.data());
        vec<u128> a(kap);
        for (int i = 0; i < kap; i++) a[i] = eps[i].raw() >> sh;
        vec<u128> b = invert_bits(a, kap);
        vec<K> col(128);
        for (int i = 0; i < kap; i++) col[sh + i] = K(b[i]);
        fromK = new LinMap;
        fromK->make(col.data());
        u128 tr = 0; // the trace as a mask on stored bits
        for (int i = 0; i < kap; i++) {
            K x((u128)1 << (sh + i)), t;
            for (int j = 0; j < kap; j++, x = x * x) t += x;
            if (!t.zero()) tr |= (u128)1 << (sh + i);
        }
        for (int i = 0; i < kap; i++) {
            a[i] = 0;
            for (int j = 0; j < kap; j++) {
                u128 p = (eps[i] * eps[j]).raw() & tr;
                a[i] |= (u128)((__builtin_popcountll(p) + __builtin_popcountll(p >> 64)) & 1) << j;
            }
        }
        b = invert_bits(a, kap);
        dual.resize(kap);
        for (int i = 0; i < kap; i++) dual[i] = (*toK)(K(b[i]));
    }
};
inline Fields *fl; // the fields in use

// Small polynomial helpers over F.
inline vec<u32> pmul(const vec<u32> &a, const vec<u32> &b) {
    if (a.empty() || b.empty()) return {};
    vec<u64> c(a.size() + b.size() - 1, 0);
    for (size_t i = 0; i < a.size(); i++)
        for (size_t j = 0; j < b.size(); j++) c[i + j] ^= clmul(a[i], b[j]);
    vec<u32> r(c.size());
    for (size_t i = 0; i < c.size(); i++) r[i] = fl->red(c[i]);
    return r;
}
inline vec<u32> pdiv(vec<u32> a, const vec<u32> &m) { // quotient by a monic polynomial
    int d = m.size() - 1;
    if ((int)a.size() <= d) return {};
    vec<u64> c(a.begin(), a.end());
    vec<u32> q(a.size() - d);
    for (int i = q.size() - 1; i >= 0; i--) {
        q[i] = fl->red(c[i + d]);
        for (int j = 0; j < d; j++) c[i + j] ^= clmul(q[i], m[j]);
    }
    return q;
}
inline vec<u32> vanishing(const vec<u32> &x) {
    vec<u32> z{1};
    for (u32 a : x) z = pmul(z, {a, 1});
    return z;
}
inline vec<u32> interpolate(const vec<u32> &x, const vec<u32> &y) { // degree below |x|
    vec<u32> z = vanishing(x), r(x.size(), 0);
    for (size_t i = 0; i < x.size(); i++) {
        vec<u32> l = pdiv(z, {x[i], 1});
        u32 c = fl->mul(y[i], fl->inv(fl->eval(l.data(), l.size(), x[i])));
        for (size_t j = 0; j < l.size(); j++) r[j] ^= fl->mul(c, l[j]);
    }
    return r;
}
inline void padd(vec<u32> &a, const vec<u32> &b) {
    if (a.size() < b.size()) a.resize(b.size(), 0);
    for (size_t i = 0; i < b.size(); i++) a[i] ^= b[i];
}
