// portable reference (PCLMUL): Cantor points, monomial -> Cantor basis, coset FFT, fold, weights, reader
#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
namespace mt {
using namespace std;
typedef unsigned __int128 F;
typedef unsigned long long u64;
typedef vector<F> V;
inline F mul(F a, F b) {
    __m128i x = _mm_loadu_si128((__m128i *)&a), y = _mm_loadu_si128((__m128i *)&b), p = _mm_set_epi64x(0, 0x87),
            l = _mm_clmulepi64_si128(x, y, 0), h = _mm_clmulepi64_si128(x, y, 17),
            m = _mm_clmulepi64_si128(x, y, 1) ^ _mm_clmulepi64_si128(x, y, 16);
    m ^= _mm_clmulepi64_si128(h, p, 1);
    h ^= _mm_srli_si128(m, 8);
    l ^= _mm_slli_si128(m, 8);
    l ^= _mm_clmulepi64_si128(h, p, 0);
    F o;
    _mm_storeu_si128((__m128i *)&o, l);
    return o;
} // X^128 + X^7 + X^2 + X + 1
inline F inv(F a) {
    F r = 1;
    for (int i = 1; i < 128; i++) a = mul(a, a), r = mul(r, a);
    return r;
}
inline const V &cantor() {
    static V b;
    if (b.empty()) {
        F M[128], T[128];
        for (int i = 0; i < 128; i++) {
            T[i] = (F)1 << i;
            M[i] = mul(T[i], T[i]) ^ T[i];
        }
        int pv[128];
        fill(pv, pv + 128, -1); // solve x^2 + x = c, least solution has bit 0 clear
        for (int i = 1; i < 128; i++)
            for (int j = 127; j >= 0; j--)
                if (M[i] >> j & 1) {
                    if (pv[j] < 0) {
                        pv[j] = i;
                        break;
                    }
                    M[i] ^= M[pv[j]];
                    T[i] ^= T[pv[j]];
                }
        b = {1};
        while (b.size() < 32) {
            F c = b.back(), x = 0;
            for (int j = 127; j >= 0; j--)
                if (c >> j & 1) x ^= T[pv[j]], c ^= M[pv[j]];
            b.push_back(x);
        }
    }
    return b;
}
inline F om(u64 i) {
    F r = 0;
    for (int b = 0; i; i >>= 1, b++)
        if (i & 1) r ^= cantor()[b];
    return r;
}
inline F ev(const F *p, size_t n, F y) {
    F r = 0;
    while (n--) r = mul(r, y) ^ p[n];
    return r;
}
inline void taylor(F *f, size_t n, size_t s) {
    if (n <= 2) return;
    size_t q = n / 4;
    for (size_t i = 0; i < q; i++) f[(2 * q + i) * s] ^= f[(3 * q + i) * s];
    for (size_t i = 0; i < q; i++) f[(q + i) * s] ^= f[(2 * q + i) * s];
    taylor(f, n / 2, s);
    taylor(f + n / 2 * s, n / 2, s);
} // at X^2 + X
inline void novel(F *f, size_t n, size_t s = 1) {
    if (n <= 2) return;
    taylor(f, n, s);
    novel(f, n / 2, 2 * s);
    novel(f + s, n / 2, 2 * s);
} // n a power of 2
inline void fft(F *a, int l, u64 c) {
    for (int b = l; b--;)
        for (u64 i = 0; i < 1ULL << l; i += 2ULL << b) {
            F w = om((c << l | i) >> b);
            for (u64 j = i; j < i + (1ULL << b); j++) a[j] ^= mul(w, a[j + (1ULL << b)]), a[j + (1ULL << b)] ^= a[j];
        }
} // values at om(c 2^l + i)
struct Lv {
    int A, k, t, e, j, tail, R;
}; // A data rows, k with tails, tail = t + 1 or 0, R = 1: mask row first
inline vector<V> rows(const Lv &L, const V &f, const F *&pad) {
    int k0 = L.k - L.tail;
    vector<V> P;
    if (L.R) P.push_back(V(pad, pad + L.k + L.j - 1)), pad += L.k + L.j - 1;
    for (int a = 0; a < L.A; a++) {
        V p(L.k, 0);
        for (int i = 0; i < k0; i++)
            if ((size_t)L.A * i + a < f.size()) p[i] = f[L.A * i + a];
        for (int i = 0; i < L.tail; i++) p[k0 + i] = *pad++;
        P.push_back(p);
    }
    return P;
}
inline V fold(const Lv &L, const vector<V> &P, const F *u) {
    V f = P[0];
    f.resize(L.k + L.j - 1, 0);
    for (size_t a = 1; a < P.size(); a++)
        for (int e = 0; e < L.j; e++)
            for (int i = 0; i < L.k; i++) f[i + e] ^= mul(u[(a - 1) * L.j + e], P[a][i]);
    return f;
}
// c: weights on f_(i+1); ze[q rows + a]; returns weights on f_i (K words), pad weights in the order of rows()
inline V back(const Lv &L, const V &c, const F *u, const u64 *x, const F *ze, size_t K, V &pw) {
    int n = L.A + L.R, k0 = L.k - L.tail;
    vector<V> w(n);
    for (int a = 0; a < n; a++) {
        int m = !a && L.R ? L.k + L.j - 1 : L.k;
        w[a].assign(m, 0);
        for (int i = 0; i < m; i++)
            if (!a)
                w[a][i] = c[i];
            else
                for (int e = 0; e < L.j; e++) w[a][i] ^= mul(u[(a - 1) * L.j + e], c[i + e]);
        for (int q = 0; q < L.t; q++) {
            F y = om(x[q]), z = ze[q * n + a];
            for (int i = 0; i < m; i++, z = mul(z, y)) w[a][i] ^= z;
        }
    }
    V o(K);
    for (size_t i = 0; i < K; i++) o[i] = w[i % L.A + L.R][i / L.A];
    pw.clear();
    if (L.R) pw = w[0];
    for (int a = L.R; a < n; a++) pw.insert(pw.end(), w[a].begin() + k0, w[a].end());
    return o;
}
struct En {
    u64 x;
    array<F, 6> s;
    bool operator<(const En &b) const { return tie(x, s) < tie(b.x, b.s); }
    bool operator==(const En &b) const { return x == b.x && s == b.s; }
};
inline V bary(const V &y, V &Z) {
    size_t n = y.size();
    Z.assign(n + 1, 0);
    Z[0] = 1;
    for (size_t i = 0; i < n; i++) {
        for (size_t j = i + 1; j; j--) Z[j] = Z[j - 1] ^ mul(Z[j], y[i]);
        Z[0] = mul(Z[0], y[i]);
    }
    V D((n+1)/2), w(n);
    for (size_t j = 1; j <= n; j += 2) D[j / 2] = Z[j];
    for (size_t i = 0; i < n; i++) w[i] = inv(ev(&D[0], D.size(), mul(y[i], y[i])));
    return w;
}
// the tag reader, one level down. r: a random element of the reader
inline bool down(const Lv &L, const V &g, const F *u, vector<En> log, size_t K, F r, V &f) {
    int n = L.A + L.R;
    sort(log.begin(), log.end());
    log.erase(unique(log.begin(), log.end()), log.end());
    vector<En> s;
    u64 last = -1;
    F gy = 0;
    V uy(n);
    size_t cap = L.k + 2 * L.e;
    bool dup = 0;
    for (auto &z : log) {
        if (z.x >> 32) break; // not a point of the code; the log is sorted
        if (z.x != last) {
            if (dup) s.pop_back();
            dup = 0;
            if (s.size() >= cap) break;
            last = z.x;
            F y = om(z.x);
            gy = ev(&g[0], g.size(), y);
            for (int a = 1; a < n; a++) uy[a] = ev(u + (a - 1) * L.j, L.j, y);
        }
        F t = z.s[0];
        for (int a = 1; a < n; a++) t ^= mul(uy[a], z.s[a]);
        if (t != gy) continue;
        if (s.size() && s.back().x == z.x)
            dup = 1;
        else
            s.push_back(z);
    }
    if (dup) s.pop_back();
    if ((int)s.size() < L.k) return 0;
    size_t m = s.size(), d = m - L.k;
    V y(m), Z, S(d, 0);
    for (size_t i = 0; i < m; i++) y[i] = om(s[i].x);
    V w = bary(y, Z);
    for (size_t i = 0; i < m; i++) {
        F v = mul(w[i], ev(&s[i].s[L.R], L.A, r));
        for (size_t j = 0; j < d; j++, v = mul(v, y[i])) S[j] ^= v;
    }
    V C{1}, B{1};
    size_t l = 0, sh = 1;
    F b = 1;
    for (size_t i = 0; i < d; i++, sh++) {
        F e = 0;
        for (size_t j = 0; j < C.size() && j <= i; j++) e ^= mul(C[j], S[i - j]);
        if (!e) continue;
        V T = C;
        F c = mul(e, inv(b));
        C.resize(max(C.size(), B.size() + sh), 0);
        for (size_t j = 0; j < B.size(); j++) C[j + sh] ^= mul(c, B[j]);
        if (2 * l <= i) l = i + 1 - l, B = T, b = e, sh = 0;
    }
    if (2 * l > d) return 0;
    C.resize(l + 1, 0);
    reverse(C.begin(), C.end());
    vector<En> o;
    size_t er = 0;
    for (size_t i = 0; i < m; i++)
        if (!ev(&C[0], l + 1, y[i]))
            er++;
        else if ((int)o.size() < L.k)
            o.push_back(s[i]);
    if (er != l) return 0;
    y.resize(L.k);
    for (int i = 0; i < L.k; i++) y[i] = om(o[i].x);
    w = bary(y, Z);
    vector<V> P(L.A,V(L.k,0));
    for (int i = 0; i < L.k; i++) {
        F c[6], q = 0;
        for (int a = 0; a < L.A; a++) c[a] = mul(w[i], o[i].s[a + L.R]);
        for (int j = L.k; j--;) {
            q = mul(q, y[i]) ^ Z[j + 1];
            for (int a = 0; a < L.A; a++) P[a][j] ^= mul(c[a], q);
        }
    }
    f.resize(K);
    for (size_t i = 0; i < K; i++) f[i] = P[i % L.A][i / L.A];
    return 1;
}
}
