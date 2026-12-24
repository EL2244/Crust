// Arithmetic modulo q = 15 * 2^27 + 1, its extension E = F_q[x]/(x^6 - 22), and eq tables, folds and inner products over E.
// Scalars and 16-lane AVX-512 vectors. mm(a, b) is the Montgomery product a * b / 2^32.
#pragma once
#include <immintrin.h>
#include <sys/mman.h>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m512i V;

constexpr u32 Q = 15u * (1u << 27) + 1;
constexpr u32 QINV = 0x88000001u;                    // q^-1 mod 2^32
constexpr u32 MONT1 = (u32)((1ull << 32) % Q);       // 1 in Montgomery form
constexpr u32 R2 = (u32)((u64)MONT1 * MONT1 % Q);
constexpr u64 Q32 = (u64)Q << 32;
static_assert((u32)(Q * QINV) == 1, "QINV");

inline u32 add(u32 a, u32 b) { u32 c = a + b; return c >= Q ? c - Q : c; }
inline u32 sub(u32 a, u32 b) { return a >= b ? a - b : a + Q - b; }
inline u32 neg(u32 a) { return a ? Q - a : 0; }
inline u32 redc(u64 p) {                             // p < q * 2^32
    u32 hi = p >> 32, m = ((u64)(u32)((u32)p * QINV) * Q) >> 32;
    return hi >= m ? hi - m : hi + Q - m;
}
inline u32 mm(u32 a, u32 b) { return redc((u64)a * b); }
inline u32 toM(u32 a) { return mm(a, R2); }
inline u32 fromM(u32 a) { return redc(a); }
inline u32 mul(u32 a, u32 b) { return (u64)a * b % Q; }    // plain product
inline u32 power(u32 a, u64 e) { u32 r = 1; for (; e; e >>= 1, a = mul(a, a)) if (e & 1) r = mul(r, a); return r; }
inline u32 inverse(u32 a) { return power(a, Q - 2); }
inline u32 root_of_unity(int bits) { return power(31, (Q - 1) >> bits); }    // 31 generates the units
inline u32 lift(int64_t x) { x %= (int64_t)Q; return x < 0 ? x + Q : x; }
inline int32_t centered(u32 a) { return a > Q / 2 ? (int32_t)a - (int32_t)Q : a; }

inline V ld(const u32 *p) { return _mm512_loadu_si512(p); }
inline void st(u32 *p, V a) { _mm512_storeu_si512(p, a); }
inline V bc(u32 a) { return _mm512_set1_epi32(a); }
inline V vadd(V a, V b) { V c = _mm512_add_epi32(a, b); return _mm512_min_epu32(c, _mm512_sub_epi32(c, bc(Q))); }
inline V vsub(V a, V b) { V c = _mm512_sub_epi32(a, b); return _mm512_min_epu32(c, _mm512_add_epi32(c, bc(Q))); }
inline V odd(V a) { return _mm512_castps_si512(_mm512_movehdup_ps(_mm512_castsi512_ps(a))); }
inline V m32(V a, V b) { return _mm512_mul_epu32(a, b); }
inline V a64(V a, V b) { return _mm512_add_epi64(a, b); }
inline V trim(V p) { return _mm512_min_epu64(p, _mm512_sub_epi64(p, _mm512_set1_epi64(Q32))); }   // below q * 2^32
inline V vredc(V e, V o) {                           // the products of the even and of the odd lanes
    V me = m32(m32(e, bc(QINV)), bc(Q)), mo = m32(m32(o, bc(QINV)), bc(Q));
    V hi = _mm512_mask_blend_epi32(0xAAAA, odd(e), o), m = _mm512_mask_blend_epi32(0xAAAA, odd(me), mo);
    return vsub(hi, m);
}
inline V vmm(V a, V b) { return vredc(m32(a, b), m32(odd(a), odd(b))); }
inline V vmc(V a, V c) { return vredc(m32(a, c), m32(odd(a), c)); }          // c is a broadcast constant
inline u32 hsum(V a) { u32 t[16]; st(t, a); u64 s = 0; for (u32 x : t) s += x; return s % Q; }

template <class T> struct Buf {                      // an aligned array that is not cleared
    T *p = nullptr; size_t n = 0;
    Buf() {}
    explicit Buf(size_t k) { resize(k); }
    Buf(Buf &&o) : p(o.p), n(o.n) { o.p = nullptr; o.n = 0; }
    Buf &operator=(Buf &&o) { std::swap(p, o.p); std::swap(n, o.n); return *this; }
    ~Buf() { free(p); }
    void resize(size_t k) {
        size_t bytes = k * sizeof(T) + 64, unit = bytes >> 22 ? 1 << 21 : 64;    // large arrays go on huge pages
        free(p); n = k; p = (T *)aligned_alloc(unit, (bytes + unit - 1) / unit * unit);
        if (unit > 64) madvise(p, bytes, MADV_HUGEPAGE);
    }
    void zero() { memset(p, 0, n * sizeof(T)); }
    void release() { free(p); p = nullptr; n = 0; }
    T &operator[](size_t i) { return p[i]; }
    const T &operator[](size_t i) const { return p[i]; }
};

// ---- The extension field. Coefficients are in Montgomery form. ----
struct E {
    u32 c[6];
    bool operator==(const E &o) const { return !memcmp(c, o.c, sizeof c); }
    bool operator!=(const E &o) const { return !(*this == o); }
    bool zero() const { return !(c[0] | c[1] | c[2] | c[3] | c[4] | c[5]); }
};
inline E embed(u32 mont) { return E{{mont, 0, 0, 0, 0, 0}}; }
inline E scalar(int64_t x) { return embed(toM(lift(x))); }
const E ZERO = embed(0), ONE = embed(MONT1);
inline E operator+(const E &a, const E &b) { E r; for (int i = 0; i < 6; i++) r.c[i] = add(a.c[i], b.c[i]); return r; }
inline E operator-(const E &a, const E &b) { E r; for (int i = 0; i < 6; i++) r.c[i] = sub(a.c[i], b.c[i]); return r; }
inline E operator*(const E &a, u32 mont) { E r; for (int i = 0; i < 6; i++) r.c[i] = mm(a.c[i], mont); return r; }
inline u64 trim(u64 p) { return p >= Q32 ? p - Q32 : p; }
inline E operator*(const E &a, const E &b) {
    u32 w[11];                                       // w[5 + k] multiplies a_i in coefficient i + k
    for (int i = 0; i < 6; i++) w[5 + i] = b.c[i];
    for (int i = 1; i < 6; i++) w[i - 1] = (u64)b.c[i] * 22 % Q;
    E r;
    for (int k = 0; k < 6; k++) {
        const u32 *v = w + 5 + k;
        u64 s = trim((u64)a.c[0] * v[0] + (u64)a.c[1] * v[-1] + (u64)a.c[2] * v[-2] + (u64)a.c[3] * v[-3]);
        r.c[k] = redc(trim(s + (u64)a.c[4] * v[-4] + (u64)a.c[5] * v[-5]));
    }
    return r;
}
inline E &operator+=(E &a, const E &b) { return a = a + b; }
inline E &operator-=(E &a, const E &b) { return a = a - b; }
inline E &operator*=(E &a, const E &b) { return a = a * b; }
inline E power(E a, u64 e) { E r = ONE; for (; e; e >>= 1, a = a * a) if (e & 1) r = r * a; return r; }
inline E inverse(const E &a) {                       // a^-1 = a^(q + ... + q^5) / norm; x^q = 22^((q-1)/6) x
    u32 f = toM(power(22u, (Q - 1) / 6));
    E conj = a, prod = ONE;
    for (int k = 1; k < 6; k++) {
        u32 s = MONT1;
        for (int i = 0; i < 6; i++) { conj.c[i] = mm(conj.c[i], s); s = mm(s, f); }
        prod = prod * conj;
    }
    return prod * toM(inverse(fromM((prod * a).c[0])));
}

struct EV { V c[6]; };                               // sixteen elements of E
struct EM { V w[11], o[11]; };                       // a multiplier, with the wrapped coefficients prepared
inline EV bc(const E &a) { EV r; for (int i = 0; i < 6; i++) r.c[i] = bc(a.c[i]); return r; }
inline EV vzero() { EV r; for (V &x : r.c) x = _mm512_setzero_si512(); return r; }
inline EV operator+(const EV &a, const EV &b) { EV r; for (int i = 0; i < 6; i++) r.c[i] = vadd(a.c[i], b.c[i]); return r; }
inline EV operator-(const EV &a, const EV &b) { EV r; for (int i = 0; i < 6; i++) r.c[i] = vsub(a.c[i], b.c[i]); return r; }
inline EV operator*(const EV &a, V f) { EV r; for (int i = 0; i < 6; i++) r.c[i] = vmm(a.c[i], f); return r; }
inline EM prepare(const EV &b) {
    EM m;
    V k = bc(toM(22));
    for (int i = 0; i < 6; i++) m.w[5 + i] = b.c[i];
    for (int i = 1; i < 6; i++) m.w[i - 1] = vmc(b.c[i], k);
    for (int i = 0; i < 11; i++) m.o[i] = odd(m.w[i]);
    return m;
}
inline V six(const V *a, const V *v) {
    V s = trim(a64(a64(m32(a[0], v[0]), m32(a[1], v[-1])), a64(m32(a[2], v[-2]), m32(a[3], v[-3]))));
    return trim(a64(s, a64(m32(a[4], v[-4]), m32(a[5], v[-5]))));
}
inline EV operator*(const EV &a, const EM &m) {
    V ao[6], e[6];
    EV r;
    for (int k = 0; k < 6; k++) e[k] = six(a.c, m.w + 5 + k);
    for (int i = 0; i < 6; i++) ao[i] = odd(a.c[i]);
    for (int k = 0; k < 6; k++) r.c[k] = vredc(e[k], six(ao, m.o + 5 + k));
    return r;
}
inline EV operator*(const EV &a, const EV &b) { return a * prepare(b); }
inline E hsum(const EV &a) { E r; for (int i = 0; i < 6; i++) r.c[i] = hsum(a.c[i]); return r; }

struct Table {                                       // a vector over E, one array for each coefficient
    Buf<u32> b; size_t n = 0, stride = 0;
    Table() {}
    explicit Table(size_t k) : b(6 * (k + 16)), n(k), stride(k + 16) {}
    u32 *c(int i) const { return b.p + i * stride; }
    void zero() { b.zero(); }
    E get(size_t j) const { E r; for (int i = 0; i < 6; i++) r.c[i] = c(i)[j]; return r; }
    void set(size_t j, const E &a) { for (int i = 0; i < 6; i++) c(i)[j] = a.c[i]; }
    EV load(size_t j) const { EV r; for (int i = 0; i < 6; i++) r.c[i] = ld(c(i) + j); return r; }
    void store(size_t j, const EV &a) { for (int i = 0; i < 6; i++) st(c(i) + j, a.c[i]); }
};
typedef std::vector<E> Point;

// The table of eq(r, .), times s. The first coordinate of r goes with the top bit of the index.
inline Table eq_table(const E *r, int k, E s = ONE) {
    Table t((size_t)1 << k);
    t.set(0, s);
    for (int j = k - 1, size = 1; j >= 0; j--, size *= 2) {
        if (size < 16) {
            for (int i = 0; i < size; i++) { E v = t.get(i), h = v * r[j]; t.set(i, v - h); t.set(size + i, h); }
            continue;
        }
        EM m = prepare(bc(r[j]));
        for (int i = 0; i < size; i += 16) { EV v = t.load(i), h = v * m; t.store(i, v - h); t.store(size + i, h); }
    }
    return t;
}
inline E eq_value(const E &a, const E &b) { E p = a * b; return ONE - a - b + p + p; }

// Replace the table by its fold on the top bit: t(x) <- t(0x) + r (t(1x) - t(0x)).
inline void fold(Table &t, const E &r) {
    size_t h = t.n / 2;
    if (h < 16) for (size_t i = 0; i < h; i++) { E a = t.get(i); t.set(i, a + (t.get(i + h) - a) * r); }
    else {
        EM m = prepare(bc(r));
        for (size_t i = 0; i < h; i += 16) { EV a = t.load(i); t.store(i, a + (t.load(i + h) - a) * m); }
    }
    t.n = h;
}
inline E dot(const Table &a, const Table &b) {
    E s = ZERO;
    if (a.n < 16) { for (size_t i = 0; i < a.n; i++) s += a.get(i) * b.get(i); return s; }
    EV v = vzero();
    for (size_t i = 0; i < a.n; i += 16) v = v + a.load(i) * b.load(i);
    return hsum(v);
}
// The inner product of n entries of t with words of F_q in Montgomery form. n is a multiple of 32.
inline E dot(const Table &t, size_t at, const u32 *f, size_t n) {
    V e[6], o[6];
    for (int k = 0; k < 6; k++) e[k] = o[k] = _mm512_setzero_si512();
    for (size_t i = 0; i < n; i += 32) {
        V a = ld(f + i), b = ld(f + i + 16), ao = odd(a), bo = odd(b);
        for (int k = 0; k < 6; k++) {
            V x = ld(t.c(k) + at + i), y = ld(t.c(k) + at + i + 16);
            e[k] = trim(a64(e[k], a64(m32(a, x), m32(b, y))));
            o[k] = trim(a64(o[k], a64(m32(ao, odd(x)), m32(bo, odd(y)))));
        }
    }
    E r;
    for (int k = 0; k < 6; k++) r.c[k] = hsum(vredc(e[k], o[k]));
    return r;
}
// out[at + i] = sum_j s[j] * rows[j][i] for i < n: words of F_q combined with weights in E. Adds if keep is set.
inline void combine(Table &out, size_t at, const std::vector<E> &s, const std::vector<const u32 *> &rows, size_t n, bool keep) {
    size_t m = rows.size();
    for (size_t i = 0; i < n; i += 16) {
        V e[6], o[6];
        for (int k = 0; k < 6; k++) e[k] = o[k] = _mm512_setzero_si512();
        for (size_t j = 0; j < m; j += 2) {
            size_t j2 = j + 1 < m ? j + 1 : j;
            V a = ld(rows[j] + i), b = j2 > j ? ld(rows[j2] + i) : _mm512_setzero_si512(), ao = odd(a), bo = odd(b);
            for (int k = 0; k < 6; k++) {
                V x = bc(s[j].c[k]), y = bc(s[j2].c[k]);
                e[k] = trim(a64(e[k], a64(m32(a, x), m32(b, y))));
                o[k] = trim(a64(o[k], a64(m32(ao, x), m32(bo, y))));
            }
        }
        for (int k = 0; k < 6; k++) {
            V r = vredc(e[k], o[k]);
            st(out.c(k) + at + i, keep ? vadd(r, ld(out.c(k) + at + i)) : r);
        }
    }
}
inline u32 reverse_bits(u32 x, int bits) { u32 r = 0; for (int i = 0; i < bits; i++) r |= (x >> i & 1) << (bits - 1 - i); return r; }
inline int log2i(size_t x) { return 63 - __builtin_clzll(x); }
