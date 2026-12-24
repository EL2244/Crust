// Arithmetic modulo q and in K = F_q[t] / (t^3 - 2), and the kernels on columns: portable.h, or
// with -DFAST kernels.h, which has the same functions with the same results.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <cmath>
#include <vector>
#include <chrono>
#include <cassert>
typedef unsigned long long u64;
typedef long long i64;
typedef unsigned __int128 U;
typedef unsigned char u8;
typedef short i16;

// The modulus, the rows and cells of a column, the rows of A and the weight of a challenge.
const u64 q = (1ULL << 48) - 3663;
const int M = 1296, D = 128, KA = 8, WT = 34;

// x modulo q, using 2^48 = 3663.
static inline u64 red(U x) {
    u64 m = (1ULL << 48) - 1;
    x = (x >> 48) * 3663 + (x & m);
    x = (x >> 48) * 3663 + (x & m);
    u64 y = (u64)(x >> 48) * 3663 + ((u64)x & m);
    return y >= q ? y - q : y;
}

// The same for x below 2^99.
static inline u64 re2(U x) {
    u64 m = (1ULL << 48) - 1, y = (u64)(x >> 48) * 3663 + ((u64)x & m);
    y = (y >> 48) * 3663 + (y & m);
    return y >= q ? y - q : y;
}

// Product, sum and difference modulo q.
static inline u64 mu(u64 a, u64 b) { return re2((U)a * b); }
static inline u64 ad(u64 a, u64 b) {
    a += b;
    return a >= q ? a - q : a;
}
static inline u64 sb(u64 a, u64 b) { return a >= b ? a - b : a + q - b; }

// From an integer to its residue, and from a residue to its centered value.
static inline u64 fq(i64 x) {
    x %= (i64)q;
    return x < 0 ? x + q : x;
}
static inline i64 ce(u64 x) { return x > q / 2 ? (i64)x - (i64)q : (i64)x; }

// Power and inverse. The inverse of 0 is 0.
static u64 pw(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = mu(a, a))
        if (e & 1) r = mu(r, a);
    return r;
}
static u64 inv(u64 a) { return pw(a, q - 2); }

// An element a[0] + a[1] t + a[2] t^2. s multiplies by a residue, and z tests for zero.
struct K {
    u64 a[3];
    K(u64 x = 0, u64 y = 0, u64 z = 0) {
        a[0] = x;
        a[1] = y;
        a[2] = z;
    }
    K operator+(const K &o) const { return K(ad(a[0], o.a[0]), ad(a[1], o.a[1]), ad(a[2], o.a[2])); }
    K operator-(const K &o) const { return K(sb(a[0], o.a[0]), sb(a[1], o.a[1]), sb(a[2], o.a[2])); }
    K operator*(const K &o) const {
        const u64 *b = o.a;
        u64 d = 2 * a[2];
        return K(re2((U)a[0] * b[0] + (U)(2 * a[1]) * b[2] + (U)d * b[1]),
                 re2((U)a[0] * b[1] + (U)a[1] * b[0] + (U)d * b[2]),
                 re2((U)a[0] * b[2] + (U)a[1] * b[1] + (U)a[2] * b[0]));
    }
    K s(u64 c) const { return K(mu(a[0], c), mu(a[1], c), mu(a[2], c)); }
    bool operator==(const K &o) const { return a[0] == o.a[0] && a[1] == o.a[1] && a[2] == o.a[2]; }
    bool z() const { return !(a[0] | a[1] | a[2]); }
    K &operator+=(const K &o) { return *this = *this + o; }
    K &operator-=(const K &o) { return *this = *this - o; }
    K &operator*=(const K &o) { return *this = *this * o; }
};
static K kpw(K a, u64 e) {
    K r(1);
    for (; e; e >>= 1, a = a * a)
        if (e & 1) r = r * a;
    return r;
}
static K kinv(const K &x) {
    u64 a = x.a[0], b = x.a[1], c = x.a[2];
    u64 A = sb(mu(a, a), mu(2, mu(b, c))), B = sb(mu(2, mu(c, c)), mu(a, b)), C = sb(mu(b, b), mu(a, c));
    u64 n = ad(mu(a, A), mu(2, ad(mu(b, C), mu(c, B))));
    return K(A, B, C).s(inv(n));
}
typedef std::vector<K> KV;
typedef std::vector<u64> FV;

// OM has order M, and om[i] = OM^i. The cosets of H by 1, GS and GS^2 are distinct.
static u64 OM, GS, om[M];
static void init0() {
    for (u64 g = 2;; g++) {
        OM = pw(g, (q - 1) / M);
        if (pw(OM, M / 2) != 1 && pw(OM, M / 3) != 1) break;
    }
    om[0] = 1;
    for (int i = 1; i < M; i++) om[i] = mu(om[i - 1], OM);
    GS = 5;
    assert(pw(GS, 2 * M) != 1);
}

// A challenge: the positions and signs of its nonzero coefficients.
struct Ch {
    u8 pos[WT];
    signed char sg[WT];
};
#ifndef FAST
#include "portable.h"
#else

// kernels.h has short names for its own use.
#define V V_k_
#define I I_k_
#define F F_k_
#include "kernels.h"
#undef V
#undef I
#undef F
#undef S1
#undef B1
#undef UN
#undef AN
#endif
