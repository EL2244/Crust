// Theorem 35 (uncommitted advice) and the relay check, run end to end on a random table and timed.
//
// A proof i has challenges kappa_i, features f_i and a claim v_i = sum_{c,s} T[c,s] e_c(kappa_i) f_{i,s},
// where e is the tensor eq(kappa_i, .). The index c splits as (b, c'), with b its top lb bits.
// lb = 0 is the merge with no advice. A proof's record holds a first digest, from which kappa_i is derived,
// the claim, and a hash of the features, which stands for the digests that bind the released values.
#include <immintrin.h>
#include <openssl/evp.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using std::vector;
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef __m512i V;

const int LC = 11, NC = 1 << LC;     // rows of the table
const int LS = 10, NS = 720;         // features, padded with zeros to 2^LS in the sumcheck
const int LP = 10, PROOFS = 1 << LP; // proofs in a batch
const int G = PROOFS / 8;            // eight proofs share a vector

// ---- F_q in Montgomery form with R = 2^52, and K = F_q[X]/(X^4 - 2)

const u64 Q = 67694954581ULL, NR = 2, M52 = (1ULL << 52) - 1;
constexpr u64 neg_inverse() {
    u64 x = 1;
    for (int i = 0; i < 6; i++) x *= 2 - Q * x;
    return (0 - x) & M52;
}
const u64 QINV = neg_inverse(), ONE = (1ULL << 52) % Q;

u64 reduce(u128 t) { // t / R mod q, for t < q R
    u64 m = ((u64)t * QINV) & M52, r = (u64)((t + (u128)m * Q) >> 52);
    return r >= Q ? r - Q : r;
}
struct K {
    u64 c[4];
    bool operator==(const K &o) const { return !memcmp(c, o.c, 32); }
};
const K K0 = {{0, 0, 0, 0}}, K1 = {{ONE, 0, 0, 0}};
K operator+(K a, const K &b) {
    for (int k = 0; k < 4; k++) {
        a.c[k] += b.c[k];
        if (a.c[k] >= Q) a.c[k] -= Q;
    }
    return a;
}
K operator-(K a, const K &b) {
    for (int k = 0; k < 4; k++) {
        a.c[k] += Q - b.c[k];
        if (a.c[k] >= Q) a.c[k] -= Q;
    }
    return a;
}
K operator*(const K &a, const K &b) {
    u128 t[4] = {0, 0, 0, 0};
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++) t[(i + j) & 3] += (u128)a.c[i] * (i + j < 4 ? b.c[j] : NR * b.c[j]);
    return {{reduce(t[0]), reduce(t[1]), reduce(t[2]), reduce(t[3])}};
}
K scale(const K &a, u64 x) {
    K r;
    for (int k = 0; k < 4; k++) r.c[k] = reduce((u128)a.c[k] * x);
    return r;
}
K power(K a, u64 e) {
    K r = K1;
    for (; e; e >>= 1, a = a * a)
        if (e & 1) r = r * a;
    return r;
}
K inverse(const K &a) { // the product of the three other conjugates, divided by the norm
    K p = power(a, Q), p2 = power(p, Q), t = p * p2 * power(p2, Q);
    return t * power(a * t, Q - 2);
}

// An element travels as 18 bytes: four coordinates of 36 bits, each below q.
typedef vector<uint8_t> Bytes;
const size_t KB = 18;
void put(Bytes &out, const K &a) {
    for (int k = 0; k < 4; k += 2) {
        u128 w = a.c[k] | (u128)a.c[k + 1] << 36;
        out.insert(out.end(), (const uint8_t *)&w, (const uint8_t *)&w + 9);
    }
}
bool get(const uint8_t *in, K &a) {
    for (int k = 0; k < 4; k += 2) {
        u64 low, high;
        memcpy(&low, in + 9 * k / 2, 8);
        memcpy(&high, in + 9 * k / 2 + 1, 8);
        a.c[k] = low & ((1ULL << 36) - 1);
        a.c[k + 1] = high >> 28;
    }
    return a.c[0] < Q && a.c[1] < Q && a.c[2] < Q && a.c[3] < Q;
}
Bytes encode(const vector<K> &v) {
    Bytes b;
    for (auto &a : v) put(b, a);
    return b;
}
bool decode(const Bytes &b, size_t n, vector<K> &v) { // refuses a wrong length or a coordinate of q or more
    if (b.size() != n * KB) return false;
    v.resize(n);
    bool ok = true;
    for (size_t i = 0; i < n; i++) ok &= get(&b[i * KB], v[i]);
    return ok;
}

// ---- Eight elements at a time. A sum of up to 4,095 products waits in two 64-bit halves.

struct Acc {
    V lo = _mm512_setzero_si512(), hi = _mm512_setzero_si512();
    void mac(V a, V b) {
        lo = _mm512_madd52lo_epu64(lo, a, b);
        hi = _mm512_madd52hi_epu64(hi, a, b);
    }
    V get() const {
        V q = _mm512_set1_epi64(Q), l = _mm512_and_si512(lo, _mm512_set1_epi64(M52));
        V m = _mm512_madd52lo_epu64(_mm512_setzero_si512(), l, _mm512_set1_epi64(QINV));
        V r = _mm512_madd52hi_epu64(_mm512_add_epi64(hi, _mm512_srli_epi64(lo, 52)), m, q);
        r = _mm512_mask_add_epi64(r, _mm512_test_epi64_mask(l, l), r, _mm512_set1_epi64(1));
        return _mm512_min_epu64(r, _mm512_sub_epi64(r, q));
    }
};
V bc(u64 x) { return _mm512_set1_epi64(x); }
V addq(V a, V b) {
    V r = _mm512_add_epi64(a, b);
    return _mm512_min_epu64(r, _mm512_sub_epi64(r, bc(Q)));
}
V subq(V a, V b) {
    V r = _mm512_sub_epi64(a, b);
    return _mm512_min_epu64(r, _mm512_add_epi64(r, bc(Q)));
}
struct W {
    V c[4];
};
W operator+(const W &a, const W &b) {
    W r;
    for (int k = 0; k < 4; k++) r.c[k] = addq(a.c[k], b.c[k]);
    return r;
}
W operator-(const W &a, const W &b) {
    W r;
    for (int k = 0; k < 4; k++) r.c[k] = subq(a.c[k], b.c[k]);
    return r;
}
W bc(const K &a) { return {{bc(a.c[0]), bc(a.c[1]), bc(a.c[2]), bc(a.c[3])}}; }
struct WAcc {
    Acc a[4];
    void mac(const W &x, const W &y) {
        for (int j = 0; j < 4; j++) {
            V twice = _mm512_add_epi64(y.c[j], y.c[j]);
            for (int i = 0; i < 4; i++) a[(i + j) & 3].mac(x.c[i], i + j < 4 ? y.c[j] : twice);
        }
    }
    W get() const { return {{a[0].get(), a[1].get(), a[2].get(), a[3].get()}}; }
};
W operator*(const W &x, const W &y) {
    WAcc t;
    t.mac(x, y);
    return t.get();
}
K lane(const W &w, int l) {
    K r;
    for (int k = 0; k < 4; k++) r.c[k] = ((const u64 *)&w.c[k])[l];
    return r;
}
void set_lane(W &w, int l, const K &x) {
    for (int k = 0; k < 4; k++) ((u64 *)&w.c[k])[l] = x.c[k];
}
K lanes(const W &w) {
    K r;
    for (int k = 0; k < 4; k++) r.c[k] = (u64)_mm512_reduce_add_epi64(w.c[k]) % Q;
    return r;
}
template <class T> T *alloc(size_t n) {
    T *p = (T *)aligned_alloc(64, (n * sizeof(T) + 63) & ~63ULL);
    memset((void *)p, 0, n * sizeof(T));
    return p;
}

// eq(x, .) over n variables, x[0] being the top bit of the index. Entry j goes to out[j * stride].
template <class T> void eq_table(const T *x, int n, const T &first, T *out, size_t stride = 1) {
    out[0] = first;
    for (int i = n - 1, m = 1; i >= 0; i--, m *= 2)
        for (int j = 0; j < m; j++) {
            T hi = out[j * stride] * x[i];
            out[(j + m) * stride] = hi;
            out[j * stride] = out[j * stride] - hi;
        }
}
vector<K> eq_table(const K *x, int n) {
    vector<K> e(1 << n);
    eq_table(x, n, K1, e.data());
    return e;
}
K eq_point(const K *x, const K *y, int n) {
    K r = K1;
    for (int i = 0; i < n; i++) {
        K p = x[i] * y[i];
        r = r * (K1 - x[i] - y[i] + p + p);
    }
    return r;
}

// ---- Transcript: a SHAKE256 chain. Test data comes from SplitMix64.

struct Transcript {
    uint8_t state[32] = {0};
    void hash(const void *p, size_t n, uint8_t *out, size_t len) {
        EVP_MD_CTX *c = EVP_MD_CTX_new();
        EVP_DigestInit_ex(c, EVP_shake256(), nullptr);
        EVP_DigestUpdate(c, state, 32);
        EVP_DigestUpdate(c, p, n);
        EVP_DigestFinalXOF(c, out, len);
        EVP_MD_CTX_free(c);
    }
    void absorb(const void *p, size_t n) { hash(p, n, state, 32); }
    void absorb(const Bytes &b) { absorb(b.data(), b.size()); }
    vector<K> draw(int n) { // 128 bits reduced modulo q for each coordinate
        vector<u128> w(4 * n + 2);
        hash("draw", 4, (uint8_t *)w.data(), 16 * w.size());
        memcpy(state, &w[4 * n], 32);
        vector<K> r(n);
        for (int i = 0; i < 4 * n; i++) r[i / 4].c[i % 4] = (u64)(w[i] % Q);
        return r;
    }
};
u64 seed = 1;
u64 rnd() {
    u64 z = seed += 0x9e3779b97f4a7c15ULL;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ z >> 27) * 0x94d049bb133111ebULL;
    return z ^ z >> 31;
}
K rnd_k() { return {{rnd() % Q, rnd() % Q, rnd() % Q, rnd() % Q}}; }
double now() {
    return std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

// ---- The table and its contractions

u64 *T;             // T[c][s]
u64 *T_panel;       // the same entries as [s / 3][c][s % 3]
struct Contracted { // T at a point beta of b, as [c'][coordinate][s], and regrouped for eight proofs at a time
    int n;
    u64 *rows, *by_s, *by_c;
    Contracted(const K *beta, int lb) : n(NC >> lb) {
        rows = alloc<u64>((size_t)n * 4 * NS);
        by_s = alloc<u64>((size_t)n * 7 * NS);
        by_c = alloc<u64>((size_t)n * 4 * NS);
        vector<K> e = eq_table(beta, lb);
        for (int c = 0; c < n; c++)
            for (int s = 0; s < NS; s += 8) {
                Acc a[4];
                for (int b = 0; b < 1 << lb; b++) {
                    V t = _mm512_load_si512(T + ((size_t)b * n + c) * NS + s);
                    for (int k = 0; k < 4; k++) a[k].mac(t, bc(e[b].c[k]));
                }
                for (int k = 0; k < 4; k++) _mm512_store_si512(rows + ((size_t)c * 4 + k) * NS + s, a[k].get());
            }
        for (int c = 0; c < n; c++)
            for (int s = 0; s < NS; s++)
                for (int k = 0; k < 4; k++) {
                    u64 x = rows[((size_t)c * 4 + k) * NS + s];
                    u64 *p = by_s + (((size_t)(s / 3) * n + c) * 3 + s % 3) * 7; // coordinates 1..3 times NR, then 0..3
                    p[3 + k] = x;
                    if (k) p[k - 1] = NR * x;
                    by_c[((size_t)c * NS + s) * 4 + k] = x;
                }
    }
    ~Contracted() {
        free(rows);
        free(by_s);
        free(by_c);
    }
};
u64 dot(const u64 *row, const u64 *f) { // sum_s row[s] f[s] over F_q
    Acc a, b;
    for (int s = 0; s < NS; s += 16) {
        a.mac(_mm512_load_si512(row + s), _mm512_load_si512(f + s));
        b.mac(_mm512_load_si512(row + s + 8), _mm512_load_si512(f + s + 8));
    }
    return (u64)_mm512_reduce_add_epi64(addq(a.get(), b.get())) % Q;
}

struct Record {
    uint8_t first[32];
    K v;
    uint8_t features[32];
};
struct Proof {
    Record rec;
    K kappa[LC];
    alignas(64) u64 f[NS];
    Bytes h;
}; // kappa is derived once, on arrival
// The transcript reads 36 bits of a claim's coordinate and the vector products 52 bits of a feature, while other
// steps read whole words. So every reader refuses a word of q or more.
bool ranges_checked = true; // false only in controls
bool in_range(const u64 *x, int n) {
    u64 top = 0;
    for (int i = 0; i < n; i++) top = std::max(top, x[i]);
    return top < Q || !ranges_checked;
}
bool in_range(const Proof &p) { return in_range(p.rec.v.c, 4) && in_range(p.f, NS); }
void challenge_word(const Record &r, K *kappa) {
    Transcript t;
    memcpy(t.state, r.first, 32);
    vector<K> k = t.draw(LC);
    std::copy(k.begin(), k.end(), kappa);
}
void hash_features(const u64 *f, uint8_t *out) { Transcript().hash(f, NS * sizeof(u64), out, 32); }

// The wallet's advice, h[b] = sum_{c',s} T[b,c',s] e'[c'] f_s. At lb = 0 it is the claim itself.
vector<K> advice(const Proof &p, int lb) {
    int n = NC >> lb;
    vector<K> e = eq_table(p.kappa + lb, LC - lb), h(1 << lb);
    for (int b = 0; b < 1 << lb; b++) {
        u128 t[4] = {0, 0, 0, 0};
        for (int c = 0; c < n; c++) {
            u64 y = dot(T + ((size_t)b * n + c) * NS, p.f);
            for (int k = 0; k < 4; k++) t[k] += (u128)e[c].c[k] * y;
        }
        for (int k = 0; k < 4; k++) h[b].c[k] = reduce(t[k]);
    }
    return h;
}
K inner(const vector<K> &a, const vector<K> &b) {
    K r = K0;
    for (size_t i = 0; i < a.size(); i++) r = r + a[i] * b[i];
    return r;
}

// A relay's check of one proof, with the table contracted at its private point.
struct Relay {
    int lb;
    vector<K> beta, eq_beta;
    Contracted *t = nullptr;
    explicit Relay(int lb) : lb(lb) {
        for (int i = 0; i < lb; i++) beta.push_back(rnd_k());
        eq_beta = eq_table(beta.data(), lb);
        if (lb) t = new Contracted(beta.data(), lb);
    }
    ~Relay() { delete t; }
    bool check(const Proof &p) const {
        if (!in_range(p)) return false;
        if (!lb) return advice(p, 0)[0] == p.rec.v;
        vector<K> h;
        if (!decode(p.h, 1 << lb, h) || !(inner(eq_table(p.kappa, lb), h) == p.rec.v)) return false;
        vector<K> e = eq_table(p.kappa + lb, LC - lb), y(t->n);
        for (int c = 0; c < t->n; c++)
            for (int k = 0; k < 4; k++) y[c].c[k] = dot(t->rows + ((size_t)c * 4 + k) * NS, p.f);
        return inner(e, y) == inner(eq_beta, h);
    }
};

// ---- Sumcheck of sum_{j,g} a[j][g] b[j][g] over the bits of j, top bit first. A round sends s(0) and s(2).

K next_claim(const K &claim, const K &s0, const K &s2, const K &r) {
    static const K half = {{(u64)((u128)ONE * ((Q + 1) / 2) % Q), 0, 0, 0}};
    K s1 = claim - s0, d = s1 - s0, dd = (s2 - s1 - d) * half;
    return s0 + r * (d + (r - K1) * dd);
}
vector<K> prove_rounds(W *a, W *b, int bits, size_t cols, Transcript &tr, Bytes &out) {
    vector<K> point;
    for (size_t m = cols << bits >> 1; bits > 0; bits--, m >>= 1) {
        W s0 = bc(K0), s2 = s0;
        for (size_t j0 = 0; j0 < m; j0 += 512) {
            WAcc x, y;
            for (size_t j = j0; j < std::min(m, j0 + 512); j++) {
                x.mac(a[j], b[j]);
                y.mac(a[j + m] + a[j + m] - a[j], b[j + m] + b[j + m] - b[j]);
            }
            s0 = s0 + x.get();
            s2 = s2 + y.get();
        }
        Bytes msg = encode({lanes(s0), lanes(s2)});
        out.insert(out.end(), msg.begin(), msg.end());
        tr.absorb(msg);
        K r = tr.draw(1)[0];
        point.push_back(r);
        W rw = bc(r);
        for (size_t j = 0; j < m; j++) {
            a[j] = a[j] + (a[j + m] - a[j]) * rw;
            b[j] = b[j] + (b[j + m] - b[j]) * rw;
        }
    }
    return point;
}
vector<K> verify_rounds(K &claim, int bits, Transcript &tr, const K *&msg) { // msg moves past the rounds read
    vector<K> point;
    for (int i = 0; i < bits; i++, msg += 2) {
        tr.absorb(encode({msg[0], msg[1]}));
        K r = tr.draw(1)[0];
        point.push_back(r);
        claim = next_claim(claim, msg[0], msg[1], r);
    }
    return point;
}

// ---- The absorber and the verifier

// A batch proof is the rounds over b, s and i, then w and the features' value at the end point, then the rounds over
// c'.
const int BATCH = 2 * (LC + LS + LP) + 2;
struct Cost {
    double table = 0, own = 0;
};
bool features_bound = true; // false only in one control
vector<K> batching_scalars(const vector<Record> &recs, int lb, Transcript &tr) {
    Bytes all(1, (uint8_t)lb);
    for (auto &r : recs) {
        all.insert(all.end(), r.first, r.first + 32);
        put(all, r.v);
        if (features_bound) all.insert(all.end(), r.features, r.features + 32);
    }
    tr.absorb(all);
    return tr.draw(PROOFS);
}
vector<Record> records(const vector<Proof> &ps) {
    vector<Record> r;
    for (auto &p : ps) r.push_back(p.rec);
    return r;
}

// u[s] = sum_c T[c][s] e[c] for eight proofs, written to u[s * G]
void weights_plain(const W *e, W *u) {
    for (int s = 0; s < NS; s += 3) {
        const u64 *t = T_panel + (size_t)s * NC;
        Acc a[3][4];
        for (int c = 0; c < NC; c++, t += 3)
            for (int i = 0; i < 3; i++)
                for (int k = 0; k < 4; k++) a[i][k].mac(e[c].c[k], bc(t[i]));
        for (int i = 0; i < 3; i++)
            for (int k = 0; k < 4; k++) u[(size_t)(s + i) * G].c[k] = a[i][k].get();
    }
}
void weights_contracted(const Contracted &tab, const W *e, W *u) {
    for (int s = 0; s < NS; s += 3) {
        const u64 *t = tab.by_s + (size_t)s * tab.n * 7;
        Acc a[3][4];
        for (int c = 0; c < tab.n; c++, t += 21)
            for (int i = 0; i < 3; i++)
                for (int k = 0; k < 4; k++)
                    for (int j = 0; j < 4; j++) a[i][k].mac(e[c].c[j], bc(t[7 * i + 3 + k - j]));
        for (int i = 0; i < 3; i++)
            for (int k = 0; k < 4; k++) u[(size_t)(s + i) * G].c[k] = a[i][k].get();
    }
}
// The relay check's sum over the contracted table, for eight proofs
W relay_sum(const Contracted &tab, const W *e, const V *f) {
    WAcc sum;
    for (int c = 0; c < tab.n; c += 2) {
        const u64 *t0 = tab.by_c + (size_t)c * NS * 4, *t1 = t0 + NS * 4;
        Acc a[2][4];
        for (int s = 0; s < NS; s++)
            for (int k = 0; k < 4; k++) {
                a[0][k].mac(f[s], bc(t0[4 * s + k]));
                a[1][k].mac(f[s], bc(t1[4 * s + k]));
            }
        for (int i = 0; i < 2; i++) sum.mac(e[c + i], W{{a[i][0].get(), a[i][1].get(), a[i][2].get(), a[i][3].get()}});
    }
    return sum.get();
}
bool same(const W &a, const W &b) { return !memcmp(&a, &b, sizeof a); }

// How a cheating absorber hides a false batch from the check at the end of step 2.
enum Lie { HONEST, FALSE_W, FALSE_F };

// Returns false if the check of the inputs refuses one of them. With check = false it absorbs whatever it is given.
bool absorb(const vector<Proof> &ps, int lb, const Relay &own, bool check, Bytes &out, Cost &cost, Lie lie = HONEST) {
    const int nb = 1 << lb, n = NC >> lb;
    static W *u = alloc<W>((size_t)G << LS), *f = alloc<W>((size_t)G << LS), *e = alloc<W>((size_t)G * NC),
             *eb = alloc<W>((size_t)G * NC), *h = alloc<W>((size_t)G * NC), *kappa = alloc<W>(G * LC), *v = alloc<W>(G),
             *alpha = alloc<W>(G);
    static V *f1 = alloc<V>((size_t)G * NS);
    memset((void *)u, 0, sizeof(W) * G << LS);
    memset((void *)f, 0, sizeof(W) * G << LS);
    Transcript tr;
    vector<K> al = batching_scalars(records(ps), lb, tr);
    for (int i = 0; i < PROOFS; i++) { // laying out the features and challenges, which is not timed
        int g = i / 8, l = i % 8;
        if (check && !in_range(ps[i])) return false;
        for (int j = 0; j < LC; j++) set_lane(kappa[g * LC + j], l, ps[i].kappa[j]);
        for (int s = 0; s < NS; s++)
            ((u64 *)&f[(size_t)s * G + g].c[0])[l] = ((u64 *)&f1[(size_t)g * NS + s])[l] = ps[i].f[s];
        set_lane(v[g], l, ps[i].rec.v);
        set_lane(alpha[g], l, al[i]);
    }
    double t0 = now();
    for (int i = 0; lb && i < PROOFS; i++)
        if (ps[i].h.size() != nb * KB) return false;
    for (int g = 0; lb && g < G; g++)
        for (int b = 0; b < nb; b++)
            for (int l = 0; l < 8; l++) {
                K x;
                if (!get(&ps[8 * g + l].h[b * KB], x)) return false;
                set_lane(h[(size_t)b * G + g], l, x);
            }
    for (int g = 0; g < G; g++) eq_table(kappa + g * LC + lb, LC - lb, bc(K1), e + (size_t)g * n);
    if (lb) {
        for (int g = 0; g < G; g++) {
            eq_table(kappa + g * LC, lb, bc(K1), eb + g, G);
            if (check) {
                WAcc claim, at_beta;
                for (int b = 0; b < nb; b++) {
                    claim.mac(eb[(size_t)b * G + g], h[(size_t)b * G + g]);
                    at_beta.mac(bc(own.eq_beta[b]), h[(size_t)b * G + g]);
                }
                if (!same(claim.get(), v[g]) ||
                    !same(at_beta.get(), relay_sum(*own.t, e + (size_t)g * n, f1 + (size_t)g * NS)))
                    return false;
            }
            for (int b = 0; b < nb; b++) eb[(size_t)b * G + g] = eb[(size_t)b * G + g] * alpha[g];
        }
    } else {
        for (int g = 0; g < G; g++) eb[g] = alpha[g];
    }
    vector<K> beta = prove_rounds(eb, h, lb, G, tr, out);             // step 1; eb[g] is now alpha_i e_i(beta)
    Contracted *tab = lb ? new Contracted(beta.data(), lb) : nullptr; // step 2
    for (int g = 0; g < G; g++) {
        if (lb)
            weights_contracted(*tab, e + (size_t)g * n, u + g);
        else
            weights_plain(e + (size_t)g * n, u + g);
        if (!lb && check) {
            Acc a[4];
            for (int s = 0; s < NS; s++)
                for (int k = 0; k < 4; k++) a[k].mac(u[(size_t)s * G + g].c[k], f1[(size_t)g * NS + s]);
            if (!same(W{{a[0].get(), a[1].get(), a[2].get(), a[3].get()}}, v[g])) return false;
        }
    }
    double t1 = now();
    for (int s = 0; s < NS; s++)
        for (int g = 0; g < G; g++) u[(size_t)s * G + g] = u[(size_t)s * G + g] * eb[g];
    vector<K> rho = prove_rounds(u, f, LS, G, tr, out); // the merge's own rounds, over s and then, in lane 0, over i
    W *a = alloc<W>(NC), *b = alloc<W>(NC);
    for (int i = 0; i < PROOFS; i++) {
        set_lane(a[i], 0, lane(u[i / 8], i % 8));
        set_lane(b[i], 0, lane(f[i / 8], i % 8));
    }
    vector<K> iota = prove_rounds(a, b, LP, 1, tr, out), ei = eq_table(iota.data(), LP);
    K w = lane(a[0], 0), f_end = lane(b[0], 0);
    if (lie != HONEST) { // replay the rounds to learn the verifier's claim, and make w f_end equal it
        Transcript replay;
        batching_scalars(records(ps), lb, replay);
        vector<K> sent;
        decode(out, out.size() / KB, sent);
        const K *msg = sent.data();
        K claim = K0;
        for (int i = 0; i < PROOFS; i++) claim = claim + al[i] * ps[i].rec.v;
        verify_rounds(claim, lb + LS + LP, replay, msg);
        if (lie == FALSE_W)
            w = claim * inverse(f_end);
        else
            f_end = claim * inverse(w);
    }
    put(out, w);
    put(out, f_end);
    tr.absorb(encode({w, f_end}));
    double t2 = now();
    vector<K> er = eq_table(rho.data(), LS); // step 3, in lane 0
    alignas(64) static u64 coord[4][NS];
    for (int s = 0; s < NS; s++)
        for (int k = 0; k < 4; k++) coord[k][s] = er[s].c[k];
    for (int i = 0; i < PROOFS; i++) set_lane(v[i / 8], i % 8, ei[i]);
    for (int g = 0; g < G; g++) eb[g] = eb[g] * v[g];
    for (int c = 0; c < n; c++) {
        K x = K0;
        for (int k = 0; k < (lb ? 4 : 1); k++) {
            const u64 *row = lb ? tab->rows + ((size_t)c * 4 + k) * NS : T + (size_t)c * NS;
            K y, unit = K0;
            unit.c[k] = ONE;
            for (int j = 0; j < 4; j++) y.c[j] = dot(row, coord[j]);
            x = x + y * unit;
        }
        WAcc sum;
        for (int g = 0; g < G; g++) sum.mac(eb[g], e[(size_t)g * n + c]);
        set_lane(a[c], 0, x);
        set_lane(b[c], 0, lanes(sum.get()));
    }
    prove_rounds(a, b, LC - lb, 1, tr, out);
    free(a);
    free(b);
    delete tab;
    cost.table = (t1 - t0 + now() - t2) / PROOFS;
    cost.own = (t2 - t1) / PROOFS;
    return true;
}

// The verifier reads the records and the batch proof, and no advice. It leaves one claim for the merge's fold to
// open: that the features under the records have the value f_end at the point (rho, iota).
struct Opening {
    vector<K> rho, iota;
    K f_end;
};
struct VerifierCost {
    double challenges, products, pass;
};
bool verify(const vector<Record> &recs, int lb, const Bytes &proof, Opening &left, VerifierCost *cost = nullptr) {
    double t0 = now();
    vector<K> sent, kappa((size_t)PROOFS * LC);
    if (recs.size() != PROOFS || !decode(proof, BATCH, sent)) return false;
    for (auto &r : recs)
        if (!in_range(r.v.c, 4)) return false;
    for (int i = 0; i < PROOFS; i++) challenge_word(recs[i], &kappa[(size_t)i * LC]);
    Transcript tr;
    vector<K> al = batching_scalars(recs, lb, tr);
    double t1 = now();
    K claim = K0;
    const K *msg = sent.data();
    for (int i = 0; i < PROOFS; i++) claim = claim + al[i] * recs[i].v;
    vector<K> x = verify_rounds(claim, lb, tr, msg); // step 1
    left.rho = verify_rounds(claim, LS, tr, msg);
    left.iota = verify_rounds(claim, LP, tr, msg); // step 2
    K w = msg[0];
    left.f_end = msg[1];
    msg += 2;
    bool ok = claim == w * left.f_end;
    tr.absorb(encode({w, left.f_end}));
    vector<K> y = verify_rounds(w, LC - lb, tr, msg), ei = eq_table(left.iota.data(), LP); // step 3
    x.insert(x.end(), y.begin(), y.end());
    K sum = K0; // step 4
    for (int i = 0; i < PROOFS; i++) sum = sum + ei[i] * al[i] * eq_point(&kappa[(size_t)i * LC], x.data(), LC);
    double t2 = now();
    vector<K> er = eq_table(left.rho.data(), LS), ec = eq_table(x.data(), LC);
    alignas(64) static u64 coord[4][NS];
    for (int s = 0; s < NS; s++)
        for (int k = 0; k < 4; k++) coord[k][s] = er[s].c[k];
    K t = K0;
    for (int c = 0; c < NC; c++) {
        K r;
        for (int k = 0; k < 4; k++) r.c[k] = dot(T + (size_t)c * NS, coord[k]);
        t = t + r * ec[c];
    }
    if (cost) *cost = {(t1 - t0) / PROOFS, (t2 - t1) / PROOFS, now() - t2};
    return ok && w == t * sum;
}
// In place of the fold: the features are hashed and evaluated directly.
bool opens(const vector<Proof> &ps, const Opening &o) {
    vector<K> er = eq_table(o.rho.data(), LS), ei = eq_table(o.iota.data(), LP);
    K sum = K0;
    for (int i = 0; i < PROOFS; i++) {
        uint8_t d[32];
        hash_features(ps[i].f, d);
        if (memcmp(d, ps[i].rec.features, 32) || !in_range(ps[i].f, NS)) return false;
        K r = K0;
        for (int s = 0; s < NS; s++) r = r + scale(er[s], ps[i].f[s]);
        sum = sum + ei[i] * r;
    }
    return sum == o.f_end;
}
const char *judge(const vector<Proof> &ps, int lb, const Bytes &proof) {
    Opening o;
    return !verify(records(ps), lb, proof, o) ? "refused" : !opens(ps, o) ? "refused at the opening" : "accepted";
}

// Changes features 1 to 4 of p so that its true value moves by d: four equations over F_q in four unknowns.
void shift_value(Proof &p, const K &d) {
    vector<K> e = eq_table(p.kappa, LC);
    K m[4][5]; // elements of F_q, held in the first coordinate
    for (int s = 0; s < 4; s++) {
        K u = K0;
        for (int c = 0; c < NC; c++) u = u + scale(e[c], T[(size_t)c * NS + s + 1]);
        for (int k = 0; k < 4; k++) m[k][s] = {{u.c[k], 0, 0, 0}};
    }
    for (int k = 0; k < 4; k++) m[k][4] = {{d.c[k], 0, 0, 0}};
    for (int k = 0; k < 4; k++) {
        K inv = power(m[k][k], Q - 2);
        for (int j = 0; j < 5; j++) m[k][j] = m[k][j] * inv;
        for (int r = 0; r < 4; r++) {
            K x = m[r][k];
            for (int j = 0; r != k && j < 5; j++) m[r][j] = m[r][j] - x * m[k][j];
        }
    }
    for (int s = 0; s < 4; s++) p.f[s + 1] = (p.f[s + 1] + m[s][4].c[0]) % Q;
}

// Adds multiples of 2^36 to coordinates 1 and 3 of the first six claims. The transcript does not see them, and their
// sum under the scalars is zero. The twelve multiples are a point near (2^16, ...) of a lattice of index q^4.
void unseen_bits(vector<Proof> &ps, const vector<K> &al) {
    const int n = 12;
    auto mul = [](u64 a, u64 b) { return (u64)((u128)a * b % Q); };
    u64 m[4][n];
    for (int t = 0; t < n; t++) {
        K d = K0;
        d.c[1 + 2 * (t % 2)] = (1ULL << 36) % Q;
        d = al[t / 2] * d;
        for (int k = 0; k < 4; k++) m[k][t] = d.c[k];
    }
    for (int k = 0; k < 4; k++) {
        u64 inv = 1;
        for (u64 e = Q - 2, x = m[k][k]; e; e >>= 1, x = mul(x, x))
            if (e & 1) inv = mul(inv, x);
        for (u64 &x : m[k]) x = mul(x, inv);
        for (int r = 0; r < 4; r++) {
            u64 x = m[r][k];
            for (int t = 0; r != k && t < n; t++) m[r][t] = (m[r][t] + Q - mul(x, m[k][t])) % Q;
        }
    }
    int64_t b[n + 1][n] = {}; // the basis, then the target
    for (int t = 0; t < n; t++) {
        b[t][t] = t < 4 ? Q : 1, b[n][t] = 1 << 16;
        for (int k = 0; t >= 4 && k < 4; k++) b[t][k] = Q - m[k][t];
    }
    long double g[n + 1][n], norm[n + 1], mu[n + 1][n];
    auto reduce_row = [&](int k) { // size reduction against the rows above, repeated until the rounding settles
        for (bool moved = true; moved;) {
            moved = false;
            for (int j = k - 1; j >= 0; j--) {
                long double x = 0;
                for (int t = 0; t < n; t++) x += b[k][t] * g[j][t];
                mu[k][j] = x / norm[j];
                if (std::fabs(mu[k][j]) <= 0.51L) continue;
                int64_t r = std::llround(mu[k][j]);
                moved = true;
                for (int t = 0; t < n; t++) b[k][t] -= r * b[j][t];
            }
        }
        norm[k] = 0;
        for (int t = 0; t < n; t++) {
            g[k][t] = b[k][t];
            for (int j = 0; j < k; j++) g[k][t] -= mu[k][j] * g[j][t];
            norm[k] += g[k][t] * g[k][t];
        }
    };
    reduce_row(0);
    for (int k = 1; k < n;) { // LLL
        reduce_row(k);
        if (norm[k] >= (0.75L - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]) {
            k++;
            continue;
        }
        std::swap(b[k], b[k - 1]);
        if (k == 1)
            reduce_row(0);
        else
            k--;
    }
    reduce_row(n); // what is left is the target less the nearest point
    for (int t = 0; t < n; t++) ps[t / 2].rec.v.c[1 + 2 * (t % 2)] += (u64)((1 << 16) - b[n][t]) << 36;
}

double median(vector<double> x) {
    std::sort(x.begin(), x.end());
    return x[x.size() / 2];
}
const char *verdict(bool b) { return b ? "accepted" : "refused"; }

int main(int argc, char **argv) {
    int reps = argc > 1 ? atoi(argv[1]) : 0; // with an argument, print medians of that many timed runs
    T = alloc<u64>((size_t)NC * NS);
    T_panel = alloc<u64>((size_t)NC * NS);
    for (int c = 0; c < NC; c++)
        for (int s = 0; s < NS; s++)
            T_panel[((size_t)(s / 3) * NC + c) * 3 + s % 3] = T[(size_t)c * NS + s] = rnd() % Q;
    vector<Proof> ps(PROOFS);
    for (auto &p : ps) {
        for (auto &x : p.rec.first) x = (uint8_t)rnd();
        challenge_word(p.rec, p.kappa);
        for (auto &x : p.f) x = rnd() % Q;
        p.f[0] = ONE;
        p.rec.v = advice(p, 0)[0];
        hash_features(p.f, p.rec.features);
    }
    { // the claim, by the definition and in plain arithmetic
        vector<K> e = eq_table(ps[0].kappa, LC);
        K v = K0;
        for (int c = 0; c < NC; c++)
            for (int s = 0; s < NS; s++) v = v + scale(scale(e[c], T[(size_t)c * NS + s]), ps[0].f[s]);
        printf("table of %d x %d = %d entries, %d proofs; claim by the definition %s\n", NC, NS, NC * NS, PROOFS,
               v == ps[0].rec.v ? "agrees" : "DIFFERS");
    }
    for (int lb : {0, 5, 8}) {
        vector<double> wallet, relay, table, own, vc, vp, vt;
        auto advise = [&](Proof &p) { p.h = lb ? encode(advice(p, lb)) : Bytes(); };
        for (auto &p : ps) {
            double t = now();
            advise(p);
            wallet.push_back(now() - t);
        }
        Relay r(lb);
        int passed = 0;
        for (auto &p : ps) {
            double t = now();
            passed += r.check(p);
            relay.push_back(now() - t);
        }
        Bytes b;
        Cost cost;
        bool in = absorb(ps, lb, r, true, b, cost);
        printf("advice of %d elements, %zu bytes; batch proof %zu bytes\n", lb ? 1 << lb : 0, ps[0].h.size(), b.size());
        printf("  honest proofs: relay passes %d of %d, inputs %s, batch %s\n", passed, PROOFS, verdict(in),
               judge(ps, lb, b));

        // A fault in proof 77, which is then absorbed with the check, without it, and by the two cheating absorbers.
        auto fault = [&](const char *name, auto change) {
            Proof keep = ps[77];
            change(ps[77]);
            hash_features(ps[77].f, ps[77].rec.features);
            Bytes x, y, yw, yf;
            Cost c;
            bool one = r.check(ps[77]), checked = absorb(ps, lb, r, true, x, c);
            absorb(ps, lb, r, false, y, c);
            absorb(ps, lb, r, false, yw, c, FALSE_W);
            absorb(ps, lb, r, false, yf, c, FALSE_F);
            printf("  %s: relay %s, inputs %s; unchecked batch %s, with a false w %s, with a false value of f %s\n",
                   name, verdict(one), verdict(checked), judge(ps, lb, y), judge(ps, lb, yw), judge(ps, lb, yf));
            ps[77] = keep;
        };
        auto edit = [&](Proof &p, auto change) {
            vector<K> h;
            decode(p.h, 1 << lb, h);
            change(h, eq_table(p.kappa, lb));
            p.h = encode(h);
        };
        fault("false claim", [&](Proof &p) { p.rec.v = p.rec.v + K1; });
        fault("altered feature", [&](Proof &p) { p.f[5] = (p.f[5] + 1) % Q; });
        if (lb) {
            fault("false advice, true claim", [&](Proof &p) { // moves weight between two entries and keeps <e, h>
                edit(p, [](vector<K> &h, const vector<K> &e) {
                    h[0] = h[0] + e[1];
                    h[1] = h[1] - e[0];
                });
            });
            fault("false claim with matching advice", [&](Proof &p) {
                edit(p, [&](vector<K> &h, const vector<K> &e) {
                    h[3] = h[3] + K1;
                    p.rec.v = p.rec.v + e[3];
                });
            });
            Proof p = ps[77];
            p.h.pop_back();
            bool cut = r.check(p);
            p = ps[77];
            memset(p.h.data(), 255, 5);
            printf("  advice one byte short: relay %s; with a coordinate above q: relay %s\n", verdict(cut),
                   verdict(r.check(p)));
        }

        // Two false proofs whose defects cancel under the batching scalars, chosen after seeing the scalars.
        for (bool bound : {true, false}) {
            features_bound = bound;
            Proof keep[2] = {ps[3], ps[4]};
            Transcript tr;
            vector<K> al = batching_scalars(records(ps), lb, tr);
            shift_value(ps[3], al[4]);
            shift_value(ps[4], K0 - al[3]);
            for (int i : {3, 4}) {
                hash_features(ps[i].f, ps[i].rec.features);
                advise(ps[i]);
            }
            Bytes x;
            Cost c;
            absorb(ps, lb, r, false, x, c);
            printf("  %s: relay %s, batch %s\n",
                   bound ? "defects that cancel" : "control, the same if the scalars do not hash the features",
                   verdict(r.check(ps[3]) || r.check(ps[4])), judge(ps, lb, x));
            ps[3] = keep[0];
            ps[4] = keep[1];
        }
        features_bound = true;

        // Six false claims under the honest batch proof, a feature with a bit that the vector products do not read, and
        // a feature in a second form.
        for (bool checked : {true, false}) {
            ranges_checked = checked;
            vector<Proof> forged = ps;
            Transcript tr;
            unseen_bits(forged, batching_scalars(records(ps), lb, tr));
            int wrong = 0;
            for (int i = 0; i < 6; i++) wrong += forged[i].rec.v.c[1] % Q != ps[i].rec.v.c[1];
            printf("  %s: %d false claims %s", checked ? "words of q or more" : "control, the same with no range check",
                   wrong, judge(forged, lb, b));
            Bytes x, y;
            Cost c;
            forged = ps;
            Proof &p = forged[77];
            p.f[5] += 1ULL << 52;
            hash_features(p.f, p.rec.features);
            printf("; false feature: relay %s, inputs %s", verdict(r.check(p)),
                   verdict(absorb(forged, lb, r, true, x, c)));
            p.f[5] += Q - (1ULL << 52);
            hash_features(p.f, p.rec.features);
            p.f[5] -= Q;
            absorb(forged, lb, r, false, y, c);
            p.f[5] += Q;
            printf("; feature plus q: batch %s\n", judge(forged, lb, y));
        }
        ranges_checked = true;

        int refused = 0;
        for (int i = 0; i < BATCH; i++) {
            Bytes x = b;
            x[i * KB] ^= 1;
            refused += strcmp(judge(ps, lb, x), "accepted") != 0;
        }
        Bytes cut(b.begin(), b.end() - 1), wide = b;
        memset(wide.data(), 255, 5);
        printf(
            "  one element of the batch proof altered: %d of %d refused; one byte short %s; a coordinate above q %s\n",
            refused, BATCH, judge(ps, lb, cut), judge(ps, lb, wide));

        for (int i = 0; i < reps; i++) {
            Bytes x;
            Cost c;
            Opening o;
            VerifierCost vcost;
            absorb(ps, lb, r, true, x, c);
            verify(records(ps), lb, x, o, &vcost);
            table.push_back(c.table);
            own.push_back(c.table + c.own);
            vc.push_back(vcost.challenges);
            vp.push_back(vcost.products);
            vt.push_back(vcost.pass);
        }
        if (reps)
            printf(
                "  us per proof: absorber on the table %.0f, with the merge's own rounds %.0f, relay %.0f, wallet's advice %.0f, "
                "verifier %.1f on challenges and %.1f on products, and one pass of %.0f\n",
                median(table), median(own), median(relay), median(wallet), median(vc), median(vp), median(vt));
    }
}
