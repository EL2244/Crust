// Arithmetic modulo q = 2^32 - 2^20 + 1, scalar and on eight lanes (AVX-512 IFMA); the fields K = F_q^4 and E = F_q^8;
// number-theoretic transforms; BLAKE3 as hash and as source of the reference string.
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <algorithm>
#include <chrono>
#include <vector>
using std::vector;
typedef uint8_t u8;
typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;
typedef int64_t i64;
typedef unsigned __int128 u128;
typedef __m512i V;
static const u64 Q = 0xFFF00001, NONRES = 17; // 17 is a non-square, so s^4 - 17 and t^2 - s define K and E
static inline double now() {
    return std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now().time_since_epoch()).count();
}
template <class T> static T *alloc(size_t n) {
    size_t b = (n * sizeof(T) + 63) / 64 * 64;
    void *p = aligned_alloc(64, b);
    memset(p, 0, b);
    return (T *)p;
}

// ---- the base field: u64 holds one value below q, V holds eight
static inline u64 add(u64 a, u64 b) {
    u64 s = a + b;
    return s >= Q ? s - Q : s;
}
static inline u64 sub(u64 a, u64 b) { return a >= b ? a - b : a + Q - b; }
static inline u64 mul(u64 a, u64 b) { return a * b % Q; }
static u64 power(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = mul(a, a))
        if (e & 1) r = mul(r, a);
    return r;
}
static inline u64 inverse(u64 a) { return power(a, Q - 2); }
static inline u64 from_int(i64 a) {
    a %= (i64)Q;
    return a < 0 ? a + Q : a;
}
#define BC(x) _mm512_set1_epi64(x)
#define LO _mm512_madd52lo_epu64
#define HI _mm512_madd52hi_epu64
static inline V below(V x) { return _mm512_min_epu64(x, x - BC(Q)); }
static inline V add(V a, V b) { return below(a + b); }
static inline V sub(V a, V b) {
    V d = a - b;
    return _mm512_min_epu64(d, d + BC(Q));
}
static inline V fold32(V x) {
    return LO(x & BC(0xFFFFFFFF), _mm512_srli_epi64(x, 32), BC((1 << 20) - 1));
} // 2^32 = 2^20 - 1
// hi * 2^52 + lo modulo q, for hi < 2^24; "wide" allows any lo below 2^63, otherwise lo < 2^55
static inline V reduce(V lo, V hi) {
    return below(below(fold32(fold32(LO(lo, hi, BC((1 << 28) - (1 << 20) - (1 << 8)))))));
}
static inline V reduce_wide(V lo, V hi) {
    return below(fold32(fold32(fold32(LO(lo, hi, BC((1 << 28) - (1 << 20) - (1 << 8)))))));
}
static inline V mul(V a, V b) {
    V z = BC(0);
    return reduce(LO(z, a, b), HI(z, a, b));
}
struct Shoup {
    u64 w, ws;
}; // a constant with floor(w 2^52 / q)
static inline Shoup shoup(u64 w) { return {w, (u64)(((u128)w << 52) / Q)}; }
static inline V mul(V a, Shoup c) {
    V z = BC(0);
    return below((LO(z, a, BC(c.w)) - LO(z, HI(z, a, BC(c.ws)), BC(Q))) & BC((1ULL << 52) - 1));
}
static inline u64 lane(const V &v, int i) { return ((const u64 *)&v)[i]; }
static inline u64 &lane(V &v, int i) { return ((u64 *)&v)[i]; }

// ---- K = F_q[s]/(s^4 - 17) and E = K[t]/(t^2 - s), over scalars or lanes
template <class T> struct Kt {
    T c[4];
};
template <class T> struct Et {
    Kt<T> a, b;
};
typedef Kt<u64> K;
typedef Et<u64> E;
typedef Kt<V> VK;
typedef Et<V> VE;
static u64 k_products = 0; // scalar products in K, counted for the verifier
template <class T> static inline Kt<T> operator+(const Kt<T> &x, const Kt<T> &y) {
    Kt<T> r;
    for (int i = 0; i < 4; i++) r.c[i] = add(x.c[i], y.c[i]);
    return r;
}
template <class T> static inline Kt<T> operator-(const Kt<T> &x, const Kt<T> &y) {
    Kt<T> r;
    for (int i = 0; i < 4; i++) r.c[i] = sub(x.c[i], y.c[i]);
    return r;
}
static inline K operator*(const K &x, const K &y) {
    k_products++;
    K r;
    for (int i = 0; i < 4; i++) {
        u128 s = 0;
        for (int j = 0; j < 4; j++) s += (u128)x.c[j] * (j <= i ? y.c[i - j] : NONRES * y.c[i - j + 4]);
        r.c[i] = ((u64)(s >> 52) * ((1 << 28) - (1 << 20) - (1 << 8)) + ((u64)s & ((1ULL << 52) - 1))) % Q;
    }
    return r;
}
static inline __attribute__((always_inline)) VK operator*(const VK &x, const VK &y) {
    V g[4];
    VK r;
    for (int i = 1; i < 4; i++) g[i] = _mm512_slli_epi64(y.c[i], 4) + y.c[i];
#pragma GCC unroll 4
    for (int i = 0; i < 4; i++) {
        V lo = BC(0), hi = lo;
#pragma GCC unroll 4
        for (int j = 0; j < 4; j++) {
            V b = j <= i ? y.c[i - j] : g[i - j + 4];
            lo = LO(lo, x.c[j], b);
            hi = HI(hi, x.c[j], b);
        }
        r.c[i] = reduce(lo, hi);
    }
    return r;
}
template <class T> static inline Kt<T> scale(const Kt<T> &x, T k) {
    Kt<T> r;
    for (int i = 0; i < 4; i++) r.c[i] = mul(x.c[i], k);
    return r;
}
static inline K times_s(const K &x) { return {{mul(x.c[3], NONRES), x.c[0], x.c[1], x.c[2]}}; }
static inline VK times_s(const VK &x) {
    return {{below(fold32(_mm512_slli_epi64(x.c[3], 4) + x.c[3])), x.c[0], x.c[1], x.c[2]}};
}
template <class T> static inline Et<T> operator+(const Et<T> &x, const Et<T> &y) { return {x.a + y.a, x.b + y.b}; }
template <class T> static inline Et<T> operator-(const Et<T> &x, const Et<T> &y) { return {x.a - y.a, x.b - y.b}; }
template <class T> static inline Et<T> operator*(const Et<T> &x, const Et<T> &y) {
    Kt<T> p = x.a * y.a, r = x.b * y.b;
    return {p + times_s(r), (x.a + x.b) * (y.a + y.b) - (p + r)};
}
template <class T> static inline Et<T> operator*(const Et<T> &x, const Kt<T> &k) { return {x.a * k, x.b * k}; }
template <class T> static inline Et<T> scale(const Et<T> &x, T k) { return {scale(x.a, k), scale(x.b, k)}; }
static const K K0 = {{0, 0, 0, 0}}, K1 = {{1, 0, 0, 0}};
static const E E0 = {K0, K0}, E1 = {K1, K0};
template <class X> static inline bool same(const X &x, const X &y) { return !memcmp(&x, &y, sizeof x); }
template <class X> static X power(X a, u64 e, X r) {
    for (; e; e >>= 1, a = a * a)
        if (e & 1) r = r * a;
    return r;
}
static K inverse(const K &a) {
    K f1 = power(a, Q, K1), f2 = power(f1, Q, K1), p = f1 * f2 * power(f2, Q, K1);
    return scale(p, inverse((p * a).c[0]));
}
static E inverse(const E &x) {
    K n = inverse(x.a * x.a - times_s(x.b * x.b));
    return {x.a * n, (K0 - x.b) * n};
}
// a table of values of X (K or E) is stored in blocks of eight, one lane each
template <class X> struct Lanes;
template <> struct Lanes<K> {
    typedef VK T;
};
template <> struct Lanes<E> {
    typedef VE T;
};
template <class W, class X> static inline void put(W *t, size_t i, const X &x) {
    for (size_t c = 0; c < sizeof x / 8; c++) lane(((V *)(t + i / 8))[c], i % 8) = ((const u64 *)&x)[c];
}
static inline K get(const VK *t, size_t i) {
    K x;
    for (int c = 0; c < 4; c++) x.c[c] = lane(t[i / 8].c[c], i % 8);
    return x;
}
static inline E get(const VE *t, size_t i) {
    E x;
    for (int c = 0; c < 8; c++) ((u64 *)&x)[c] = lane(((const V *)(t + i / 8))[c], i % 8);
    return x;
}
static inline VK broadcast(const K &x) { return {{BC(x.c[0]), BC(x.c[1]), BC(x.c[2]), BC(x.c[3])}}; }
static inline VE broadcast(const E &x) { return {broadcast(x.a), broadcast(x.b)}; }
static inline K total(const VK &x) {
    K r;
    for (int c = 0; c < 4; c++) r.c[c] = (u64)_mm512_reduce_add_epi64(x.c[c]) % Q;
    return r;
}
static inline E total(const VE &x) { return {total(x.a), total(x.b)}; }

// ---- cyclic transforms of length n on vectors of lanes; output of fwd in bit-reversed order, bwd unscaled
static vector<Shoup> TW, TI; // TW[h + j] = (root of order 2h)^j
static u64 root_of_unity(u64 n) { return power(NONRES, (Q - 1) / n); }
static void ntt_init(int most) {
    TW.resize(most);
    TI.resize(most);
    for (int h = 1; h < most; h *= 2) {
        u64 w = root_of_unity(2 * h), wi = inverse(w), a = 1, b = 1;
        for (int j = 0; j < h; j++) {
            TW[h + j] = shoup(a);
            TI[h + j] = shoup(b);
            a = mul(a, w);
            b = mul(b, wi);
        }
    }
}
static void fwd(V *a, int n) {
    for (int h = n / 2; h >= 1; h /= 2)
        for (int i = 0; i < n; i += 2 * h)
            for (int j = 0; j < h; j++) {
                V x = a[i + j], y = a[i + j + h];
                a[i + j] = add(x, y);
                a[i + j + h] = j ? mul(x - y + BC(Q), TW[h + j]) : sub(x, y);
            }
}
static void bwd(V *a, int n) {
    for (int h = 1; h < n; h *= 2)
        for (int i = 0; i < n; i += 2 * h)
            for (int j = 0; j < h; j++) {
                V x = a[i + j], y = j ? mul(a[i + j + h], TI[h + j]) : a[i + j + h];
                a[i + j] = add(x, y);
                a[i + j + h] = sub(x, y);
            }
}

// ---- BLAKE3
static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                          0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
typedef u32 W16 __attribute__((vector_size(64)));
template <class T> static inline void compress(const T *cv, const T *block, T c0, T c1, T len, T flags, T *out) {
    static const u8 PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    T m[16], v[16], z = c0 ^ c0;
    for (int i = 0; i < 16; i++) m[i] = block[i];
    for (int i = 0; i < 8; i++) v[i] = cv[i];
    for (int i = 0; i < 4; i++) v[8 + i] = z + IV[i];
    v[12] = c0;
    v[13] = c1;
    v[14] = len;
    v[15] = flags;
#define ROR(x, n) (((x) >> n) | ((x) << (32 - n)))
#define MIX(a, b, c, d, x, y)    \
    v[a] += v[b] + x;            \
    v[d] = ROR(v[d] ^ v[a], 16); \
    v[c] += v[d];                \
    v[b] = ROR(v[b] ^ v[c], 12); \
    v[a] += v[b] + y;            \
    v[d] = ROR(v[d] ^ v[a], 8);  \
    v[c] += v[d];                \
    v[b] = ROR(v[b] ^ v[c], 7);
#pragma GCC unroll 7
    for (int r = 0; r < 7; r++) {
        MIX(0, 4, 8, 12, m[0], m[1])
        MIX(1, 5, 9, 13, m[2], m[3])
        MIX(2, 6, 10, 14, m[4], m[5])
        MIX(3, 7, 11, 15, m[6], m[7])
        MIX(0, 5, 10, 15, m[8], m[9])
        MIX(1, 6, 11, 12, m[10], m[11]) MIX(2, 7, 8, 13, m[12], m[13]) MIX(3, 4, 9, 14, m[14], m[15]) T t[16];
        for (int i = 0; i < 16; i++) t[i] = m[PERM[i]];
        for (int i = 0; i < 16; i++) m[i] = t[i];
    }
    for (int i = 0; i < 8; i++) {
        T a = v[i] ^ v[i + 8], b = v[i + 8] ^ cv[i];
        out[i + 8] = b;
        out[i] = a;
    }
}
struct Hash {
    u32 w[8];
};
static Hash subtree(const u8 *p, size_t n, u64 ctr, bool root) {
    u32 o[16], m[16];
    Hash h;
    if (n <= 1024) {
        memcpy(h.w, IV, 32);
        size_t blocks = n ? (n + 63) / 64 : 1;
        for (size_t b = 0; b < blocks; b++) {
            size_t l = std::min((size_t)64, n - b * 64);
            memset(m, 0, 64);
            memcpy(m, p + b * 64, l);
            compress<u32>(h.w, m, ctr, ctr >> 32, l, (b == 0) | (b == blocks - 1 ? 2 | (root ? 8 : 0) : 0), o);
            memcpy(h.w, o, 32);
        }
        return h;
    }
    size_t l = 1024;
    while (2 * l < n) l *= 2;
    Hash a = subtree(p, l, ctr, 0), b = subtree(p + l, n - l, ctr + l / 1024, 0);
    memcpy(m, a.w, 32);
    memcpy(m + 8, b.w, 32);
    compress<u32>(IV, m, 0, 0, 64, 4 | (root ? 8 : 0), o);
    memcpy(h.w, o, 32);
    return h;
}
static Hash blake3(const void *p, size_t n) { return subtree((const u8 *)p, n, 0, 1); }
// the extended output of BLAKE3 on a key and a tag, sixteen blocks at a time
struct Xof {
    W16 m[16], o[16];
    u32 ctr = 0;
    int pos = 256;
    Xof(const Hash &k, u32 tag) {
        W16 z = {0};
        for (int i = 0; i < 16; i++) m[i] = z + (i < 8 ? k.w[i] : i == 8 ? tag : 0);
    }
    u32 word() {
        if (pos == 256) {
            W16 cv[8], z = {0}, c = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15};
            for (int i = 0; i < 8; i++) cv[i] = z + IV[i];
            compress<W16>(cv, m, c + ctr, z, z + 36, z + 11, o);
            ctr += 16;
            pos = 0;
        }
        return ((u32 *)o)[pos++];
    }
    u64 f() {
        u32 x;
        do x = word();
        while (x >= Q);
        return x;
    }
    K k() {
        K r;
        for (auto &c : r.c) c = f();
        return r;
    }
    E e() {
        K a = k();
        return {a, k()};
    }
};
