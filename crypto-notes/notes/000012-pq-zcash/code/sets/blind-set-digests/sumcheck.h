// Fiat-Shamir transcript and sumchecks of degree 2 and 3, with challenges from K.
#pragma once
#include "arith.h"
// The prover appends messages; the verifier reads them back. Words below q are sent in 32 bits.
// 'bad' marks messages that run out or hold a word of q or more. For the tests, 'unreduced' sends q in place of a
// first word 0.
static bool unreduced = false;
struct Transcript {
    vector<u32> data;
    size_t at = 0;
    bool bad = false;
    Hash state;
    int rounds = 0;
    Transcript(const Hash &h) : state(h) {}
    void absorb(const void *p, size_t n) {
        u8 b[64];
        Hash t = blake3(p, n);
        memcpy(b, state.w, 32);
        memcpy(b + 32, t.w, 32);
        state = blake3(b, 64);
    }
    template <class X> void send(const X *x, size_t n) {
        size_t start = data.size();
        for (size_t i = 0; i < n * sizeof(X) / 8; i++) data.push_back(((const u64 *)x)[i]);
        if (unreduced && start == 0 && data[0] == 0) data[0] = Q;
        absorb(&data[start], 4 * (data.size() - start));
    }
    template <class X> void receive(X *x, size_t n) {
        size_t words = n * sizeof(X) / 8;
        if (words > data.size() - at) {
            bad = true;
            memset((void *)x, 0, 8 * words);
            return;
        }
        for (size_t i = 0; i < words; i++) {
            bad |= data[at + i] >= Q;
            ((u64 *)x)[i] = data[at + i] % Q;
        }
        absorb(&data[at], 4 * words);
        at += words;
    }
    K coin() {
        absorb("c", 1);
        return Xof(state, 1).k();
    }
    void rewind(const Hash &h) {
        state = h;
        at = 0;
    }
    size_t bytes() const { return 4 * data.size(); }
};
typedef vector<K> Point;
// the value at r of the polynomial of degree below m with values e[0..m-1] at 0..m-1 (Newton's form)
template <class X> static X interpolate(X *e, int m, const K &r) {
    for (int j = 1; j < m; j++)
        for (int i = m - 1; i >= j; i--) e[i] = scale(e[i] - e[i - 1], inverse((u64)j));
    X s = e[m - 1];
    for (int i = m - 2; i >= 0; i--) s = s * (r - K{{(u64)i, 0, 0, 0}}) + e[i];
    return s;
}
// Prover for sum_i A_i B_i C_i (or A_i B_i if C is null) over n entries, top variable first, down to 'stop' entries.
// It sends the round polynomial at 0, 2 and 3 (at 0 and 2 if C is null); the value at 1 follows from the claim, which
// it keeps up to date.
template <class X>
static void prove_rounds(Transcript &t, typename Lanes<X>::T *A, typename Lanes<X>::T *Bt, VK *C, size_t n, size_t stop,
                         X &claim, Point &r) {
    typedef typename Lanes<X>::T W;
    const X zero = {};
    for (; n > stop; n /= 2) {
        size_t h = n / 2;
        X e[4] = {zero, zero, zero, zero};
        if (h >= 8) {
            W s0 = broadcast(zero), s2 = s0, s3 = s0;
            size_t g = h / 8;
            for (size_t i = 0; i < g; i++) {
                W a = A[i + g], b = Bt[i + g], da = a - A[i], db = b - Bt[i];
                a = a + da;
                b = b + db;
                if (!C) {
                    s0 = s0 + A[i] * Bt[i];
                    s2 = s2 + a * b;
                    continue;
                }
                VK c = C[i + g], dc = c - C[i];
                c = c + dc;
                s0 = s0 + A[i] * Bt[i] * C[i];
                s2 = s2 + a * b * c;
                s3 = s3 + (a + da) * (b + db) * (c + dc);
            }
            e[0] = total(s0);
            e[2] = total(s2);
            e[3] = total(s3);
        } else
            for (size_t i = 0; i < h; i++)
                for (u64 x : {0, 2, 3}) {
                    auto at = [&](auto *Z) { return get(Z, i) + scale(get(Z, i + h) - get(Z, i), x); };
                    e[x] = e[x] + (C ? at(A) * at(Bt) * at(C) : at(A) * at(Bt));
                }
        X m[3] = {e[0], e[2], e[3]};
        t.send(m, C ? 3 : 2);
        t.rounds++;
        K x = t.coin();
        r.push_back(x);
        e[1] = claim - e[0];
        claim = interpolate(e, C ? 4 : 3, x);
        auto bind = [&](auto *Z) {
            if (h >= 8) {
                VK z = broadcast(x);
                for (size_t i = 0; i < h / 8; i++) Z[i] = Z[i] + (Z[i + h / 8] - Z[i]) * z;
            } else
                for (size_t i = 0; i < h; i++) put(Z, i, get(Z, i) + (get(Z, i + h) - get(Z, i)) * x);
        };
        bind(A);
        if (Bt != A) bind(Bt);
        if (C) bind(C);
    }
}
template <class X> static void verify_rounds(Transcript &t, int rounds, int degree, X &claim, Point &r) {
    for (int i = 0; i < rounds; i++) {
        X m[3], e[4];
        t.receive(m, degree);
        K x = t.coin();
        r.push_back(x);
        e[0] = m[0];
        e[1] = claim - m[0];
        e[2] = m[1];
        e[3] = m[2];
        claim = interpolate(e, degree + 1, x);
    }
}
// the table of eq(r, i), with r[0] the top variable
static void eq_table(VK *C, const K *r, int vars) {
    put(C, 0, K1);
    size_t n = 1;
    for (int j = vars - 1; j >= 0; j--, n *= 2) {
        if (n < 8)
            for (size_t i = 0; i < n; i++) {
                K v = get(C, i), p = v * r[j];
                put(C, i + n, p);
                put(C, i, v - p);
            }
        else {
            VK z = broadcast(r[j]);
            for (size_t i = 0; i < n / 8; i++) {
                VK p = C[i] * z;
                C[i + n / 8] = p;
                C[i] = C[i] - p;
            }
        }
    }
}
static K eq(const K *a, const K *b, int vars) {
    K s = K1;
    for (int i = 0; i < vars; i++) {
        K p = a[i] * b[i];
        s = s * (K1 - a[i] - b[i] + p + p);
    }
    return s;
}
static vector<K> eq_small(const K *r, int vars) {
    vector<K> c = {K1};
    for (int j = vars - 1; j >= 0; j--) {
        size_t n = c.size();
        c.resize(2 * n);
        for (size_t i = 0; i < n; i++) {
            c[i + n] = c[i] * r[j];
            c[i] = c[i] - c[i + n];
        }
    }
    return c;
}
template <class W> static auto dot(const W *A, const VK *C, size_t n) {
    W s = A[0] * C[0];
    for (size_t i = 1; i < n / 8; i++) s = s + A[i] * C[i];
    return total(s);
}
