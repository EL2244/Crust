// The ring R = Z_q[X]/(X^2048 + 1), splits into digits, and Pack. Words here are plain integers below q.
#pragma once
#include "hash.h"

constexpr int D = 2048, LOGD = 11;
struct alignas(64) Poly : std::array<u32, D> {};

inline void transpose16(V *r) {
    V t[16];
    for (int i = 0; i < 16; i += 2) { t[i] = _mm512_unpacklo_epi32(r[i], r[i + 1]); t[i + 1] = _mm512_unpackhi_epi32(r[i], r[i + 1]); }
    for (int i = 0; i < 16; i += 4) for (int j = 0; j < 2; j++) {
        r[i + 2 * j] = _mm512_unpacklo_epi64(t[i + j], t[i + j + 2]); r[i + 2 * j + 1] = _mm512_unpackhi_epi64(t[i + j], t[i + j + 2]);
    }
    for (int i = 0; i < 16; i += 8) for (int j = 0; j < 4; j++) {
        t[i + j] = _mm512_shuffle_i32x4(r[i + j], r[i + j + 4], 0x88); t[i + j + 4] = _mm512_shuffle_i32x4(r[i + j], r[i + j + 4], 0xdd);
    }
    for (int j = 0; j < 8; j++) {
        r[j] = _mm512_shuffle_i32x4(t[j], t[j + 8], 0x88); r[j + 8] = _mm512_shuffle_i32x4(t[j], t[j + 8], 0xdd);
    }
}

// The negacyclic transform. Its output order is internal: only pointwise operations use it.
struct Twiddles {
    u32 top[128], itop[128];                         // the first seven levels
    alignas(64) u32 low[8][15][16], ilow[8][15][16]; // the last four, one lane for each block of sixteen words
    u32 scale;
    Twiddles() {
        u32 psi = root_of_unity(12);
        auto z = [&](u32 k) { return power(psi, reverse_bits(k, 11)); };
        for (int k = 1; k < 128; k++) { top[k] = toM(z(k)); itop[k] = toM(inverse(z(k))); }
        for (int g = 0; g < 8; g++) for (int l = 0; l < 4; l++) for (int s = 0; s < 1 << l; s++) for (int b = 0; b < 16; b++) {
            u32 w = z(((128 + 16 * g + b) << l) + s);
            low[g][(1 << l) - 1 + s][b] = toM(w); ilow[g][(1 << l) - 1 + s][b] = toM(inverse(w));
        }
        scale = toM(inverse(D));
    }
};
const Twiddles TW;

inline void up(V &x, V &y, V t) { V u = x; x = vadd(u, t); y = vsub(u, t); }
inline void ntt(u32 *a) {
    for (int j = 0; j < 256; j += 16) {              // levels 1 to 3
        V r[8];
        for (int i = 0; i < 8; i++) r[i] = ld(a + j + 256 * i);
#pragma GCC unroll 3
        for (int l = 0; l < 3; l++)
#pragma GCC unroll 8
            for (int i = 0; i < 8; i++) if (!(i & 4 >> l)) up(r[i], r[i + (4 >> l)], vmc(r[i + (4 >> l)], bc(TW.top[(1 << l) + (i >> (3 - l))])));
        for (int i = 0; i < 8; i++) st(a + j + 256 * i, r[i]);
    }
    for (int g = 0; g < 8; g++) {
        V r[16];
        for (int i = 0; i < 16; i++) r[i] = ld(a + 256 * g + 16 * i);
#pragma GCC unroll 4
        for (int l = 0; l < 4; l++)
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++) if (!(i & 8 >> l)) up(r[i], r[i + (8 >> l)], vmc(r[i + (8 >> l)], bc(TW.top[((8 + g) << l) + (i >> (4 - l))])));
        transpose16(r);
#pragma GCC unroll 4
        for (int l = 0; l < 4; l++)
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++) if (!(i & 8 >> l)) up(r[i], r[i + (8 >> l)], vmm(r[i + (8 >> l)], ld(TW.low[g][(1 << l) - 1 + (i >> (4 - l))])));
        for (int i = 0; i < 16; i++) st(a + 256 * g + 16 * i, r[i]);
    }
}
inline void intt(u32 *a) {
    for (int g = 0; g < 8; g++) {
        V r[16];
        for (int i = 0; i < 16; i++) r[i] = ld(a + 256 * g + 16 * i);
#pragma GCC unroll 4
        for (int l = 3; l >= 0; l--)
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++) if (!(i & 8 >> l)) { V &y = r[i + (8 >> l)]; up(r[i], y, y); y = vmm(y, ld(TW.ilow[g][(1 << l) - 1 + (i >> (4 - l))])); }
        transpose16(r);
#pragma GCC unroll 4
        for (int l = 3; l >= 0; l--)
#pragma GCC unroll 16
            for (int i = 0; i < 16; i++) if (!(i & 8 >> l)) { V &y = r[i + (8 >> l)]; up(r[i], y, y); y = vmc(y, bc(TW.itop[((8 + g) << l) + (i >> (4 - l))])); }
        for (int i = 0; i < 16; i++) st(a + 256 * g + 16 * i, r[i]);
    }
    V s = bc(TW.scale);
    for (int j = 0; j < 256; j += 16) {
        V r[8];
        for (int i = 0; i < 8; i++) r[i] = ld(a + j + 256 * i);
#pragma GCC unroll 3
        for (int l = 2; l >= 0; l--)
#pragma GCC unroll 8
            for (int i = 0; i < 8; i++) if (!(i & 4 >> l)) { V &y = r[i + (4 >> l)]; up(r[i], y, y); y = vmc(y, bc(TW.itop[(1 << l) + (i >> (3 - l))])); }
        for (int i = 0; i < 8; i++) st(a + j + 256 * i, vmc(r[i], s));
    }
}
// The coefficients at multiples of 64, from the transform alone. The sum of the 64 values above a root of
// Y^32 + 1 is 64 times the value there of sum_b x_(64 b) Y^b.
inline void bracket32(const u32 *a, u32 *out) {
    static const Buf<u32> back = [] {
        Buf<u32> m(1024); u32 psi = root_of_unity(12);
        for (int k = 0; k < 32; k++) {
            u32 z = power(psi, reverse_bits(16 + k / 2, 11)), root = inverse(k & 1 ? neg(z) : z);
            for (int b = 0; b < 32; b++) m[32 * k + b] = toM(mul(power(root, b), inverse(D)));
        }
        return m;
    }();
    V lo = _mm512_setzero_si512(), hi = lo; u32 t[16];
    for (int g = 0; g < 8; g++) {
        V s = ld(a + 256 * g);
        for (int i = 1; i < 16; i++) s = vadd(s, ld(a + 256 * g + 16 * i));
        st(t, s);
        for (int k = 0; k < 4; k++) {
            V x = bc(add(add(t[4 * k], t[4 * k + 1]), add(t[4 * k + 2], t[4 * k + 3])));
            lo = vadd(lo, vmc(ld(back.p + 32 * (4 * g + k)), x)); hi = vadd(hi, vmc(ld(back.p + 32 * (4 * g + k) + 16), x));
        }
    }
    st(out, lo); st(out + 16, hi);
}
inline void padd(u32 *r, const u32 *a, const u32 *b, size_t n = D) { for (size_t j = 0; j < n; j += 16) st(r + j, vadd(ld(a + j), ld(b + j))); }
inline void psub(u32 *r, const u32 *a, const u32 *b, size_t n = D) { for (size_t j = 0; j < n; j += 16) st(r + j, vsub(ld(a + j), ld(b + j))); }
inline void pscale(u32 *r, const u32 *a, u32 mont, size_t n = D) { V s = bc(mont); for (size_t j = 0; j < n; j += 16) st(r + j, vmc(ld(a + j), s)); }
inline void pmul(u32 *r, const u32 *a, const u32 *m) { for (int j = 0; j < D; j += 16) st(r + j, vmm(ld(a + j), ld(m + j))); }
inline void pmuladd(u32 *r, const u32 *a, const u32 *m) { for (int j = 0; j < D; j += 16) st(r + j, vadd(ld(r + j), vmm(ld(a + j), ld(m + j)))); }
inline Poly hat(const u32 *a) { Poly r; memcpy(r.data(), a, 4 * D); ntt(r.data()); return r; }
inline Poly multiplier(const u32 *a) { Poly r = hat(a); pscale(r.data(), r.data(), R2); return r; }    // for pmul
inline void ring_mul(u32 *r, const u32 *a, const Poly &m) { Poly t = hat(a); pmul(r, t.data(), m.data()); intt(r); }
inline void negate(u32 *r, const u32 *a, int n) {
    int j = 0;
    for (; j + 16 <= n; j += 16) st(r + j, vsub(_mm512_setzero_si512(), ld(a + j)));
    for (; j < n; j++) r[j] = neg(a[j]);
}
inline void rotate(u32 *r, const u32 *a, int p) {    // r = X^p a, with r and a distinct
    p = ((p % (2 * D)) + 2 * D) % (2 * D);
    if (p < D) { memcpy(r + p, a, 4 * (D - p)); negate(r, a + D - p, p); }
    else { p -= D; negate(r + p, a, D - p); memcpy(r, a + D - p, 4 * p); }
}
inline u32 coefficient(const u32 *a, int p) { p &= 2 * D - 1; return p < D ? a[p] : neg(a[p - D]); }    // of X^p, extended
inline void automorphism(u32 *r, const u32 *a, int g) {    // X -> X^g
    for (int m = 0, p = 0; m < D; m++, p = (p + g) & (2 * D - 1)) { if (p < D) r[p] = a[m]; else r[p - D] = neg(a[m]); }
}
inline void adjoint(u32 *r, const u32 *a) { r[0] = a[0]; for (int m = 1; m < D; m++) r[m] = neg(a[D - m]); }    // X -> X^-1
inline bool canonical(const u32 *a, size_t n) { for (size_t i = 0; i < n; i++) if (a[i] >= Q) return false; return true; }

// A split with radices (beta_0 | beta_1, ..., beta_l) whose product is q - 1. Digits are centered.
struct Split {
    int l; u32 beta[4], g[4], offset = 0;            // g[t] is the place value of digit t; digit 0 is the remainder
    Split(std::initializer_list<u32> r) {
        l = r.size() - 1; u64 p = 1; int t = 0;
        for (u32 b : r) { beta[t] = b; g[t++] = p; offset += p * (b / 2); p *= b; }
        if (p != Q - 1) abort();
    }
    // out[t][m] is digit t of a[m], as a word. False if a has the stop word.
    bool apply(const u32 *a, u32 *const *out) const {
        __mmask16 stop = 0;
        for (int m = 0; m < D; m += 16) {
            V v = vadd(ld(a + m), bc(offset));
            stop |= _mm512_cmpeq_epi32_mask(v, bc(Q - 1));
            for (int t = l; t >= 0; t--) {
                V digit = v;
                if (t) {                             // floor(v / g) in double precision, exact with the half added
                    __m512d inv = _mm512_set1_pd(1.0 / g[t]), h = _mm512_set1_pd(0.5);
                    __m256i lo = _mm512_cvttpd_epi32(_mm512_mul_pd(_mm512_add_pd(_mm512_cvtepi32_pd(_mm512_castsi512_si256(v)), h), inv));
                    __m256i hi = _mm512_cvttpd_epi32(_mm512_mul_pd(_mm512_add_pd(_mm512_cvtepi32_pd(_mm512_extracti64x4_epi64(v, 1)), h), inv));
                    digit = _mm512_inserti64x4(_mm512_castsi256_si512(lo), hi, 1);
                    v = _mm512_sub_epi32(v, _mm512_mullo_epi32(digit, bc(g[t])));
                }
                st(out[t] + m, vsub(digit, bc(beta[t] / 2)));
            }
        }
        return !stop;
    }
};
const Split SPLIT2{1024, 1536, 1280}, SPLIT3{256, 256, 192, 160};

// The shape of a packing: N slots, C = d / N kept coefficients, the split and the public vector w.
struct Shape {
    int N, C, logN, gamma, gamma_inv; const Split &split; int l;
    std::vector<int> k, where;                       // k_j, and the place of A_j in the output of the butterflies
    Poly a, w[3], ahat, what[3];
    Shape(int n, const Split &s) : N(n), C(D / n), logN(log2i(n)), gamma(1 + 2 * C), split(s), l(s.l), k(n), where(n) {
        for (gamma_inv = 1; gamma_inv * gamma % (2 * D) != 1; gamma_inv += 2) {}
        for (int j = 0, x = 1; j < N; j++, x = x * gamma_inv % (2 * D)) { k[j] = x; where[j] = reverse_bits((x - 1) / (2 * C), logN); }
        Stream g = Oracle(DOMAIN("public values")).put(N).stream();
        g.uniform(a.data(), D); ahat = multiplier(a.data());
        for (int t = 0; t < l; t++) { g.uniform(w[t].data(), D); what[t] = multiplier(w[t].data()); }
    }
    // Butterflies with powers of X^(2C) as roots of unity, from natural to reversed order or back.
    void butterflies(u32 *v, int sign, bool from_natural) const {
        alignas(64) u32 t[D];
        for (int s = 0; s < logN; s++) {
            int h = from_natural ? N >> (s + 1) : 1 << s, step = sign * 2 * C * (N / (2 * h));
            for (int b = 0; b < N; b += 2 * h) for (int x = 0; x < h; x++) {
                u32 *p = v + (size_t)(b + x) * D, *r = p + (size_t)h * D;
                if (from_natural) { psub(t, p, r); padd(p, p, r); rotate(r, t, step * x); }
                else { rotate(t, r, step * x); psub(r, p, t); padd(p, p, t); }
            }
        }
    }
    // out_j = sum_i X^(i k_j) in_i.
    void forward(const u32 *in, u32 *out) const {
        Buf<u32> v((size_t)N * D);
        for (int i = 0; i < N; i++) rotate(v.p + (size_t)i * D, in + (size_t)i * D, i);
        butterflies(v.p, 1, true);
        for (int j = 0; j < N; j++) memcpy(out + (size_t)j * D, v.p + (size_t)where[j] * D, 4 * D);
    }
    // out_i = sum_j X^(-i k_j) in_(j + shift), where in_N = 0.
    void backward(const u32 *in, u32 *out, int shift) const {
        Buf<u32> v((size_t)N * D);
        for (int j = 0; j < N; j++) {
            if (j + shift < N) memcpy(v.p + (size_t)where[j] * D, in + (size_t)(j + shift) * D, 4 * D);
            else memset(v.p + (size_t)where[j] * D, 0, 4 * D);
        }
        butterflies(v.p, -1, false);
        for (int i = 0; i < N; i++) rotate(out + (size_t)i * D, v.p + (size_t)i * D, -i);
    }
    // Pack on v_i = c u_i + eta_i. digits[t] receives x^j_t (t = 0: the remainder) at row j >= 1 of N rows.
    // eta_hat holds the transformed dithers. False on a stop word.
    bool pack(const u32 *u, const Poly &chat, const u32 *eta_hat, u32 *const *digits, u32 *B0) const {
        Buf<u32> A((size_t)N * D);
        forward(u, A.p);
        alignas(64) u32 B[D], t[D], acc[D] = {0};
        u32 scale = toM(inverse(N));
        bool ok = true;
        for (int j = N - 1;; j--) {                  // acc holds <w, x^(j+1)> in the transform's domain
            u32 *aj = A.p + (size_t)j * D;
            ntt(aj); pmul(aj, aj, chat.data()); pscale(aj, aj, scale);
            psub(B, aj, acc); intt(B); padd(B, B, eta_hat + (size_t)j * D);
            if (!j) break;
            automorphism(t, B, gamma);
            u32 *out[4];
            for (int s = 0; s <= l; s++) out[s] = digits[s] + (size_t)j * D;
            ok &= split.apply(t, out);
            for (int s = 0; s < l; s++) {
                memcpy(t, out[s + 1], 4 * D); ntt(t);
                if (s) pmuladd(acc, t, what[s].data()); else pmul(acc, t, what[s].data());
            }
        }
        memcpy(B0, B, 4 * D);
        return ok;
    }
    // z[a + N b] is the coefficient of Y^b in y_a, where y = sum_a X^-a y_a(Y) and Y = X^N.
    void regroup(const u32 *y, u32 *z) const {
        for (int b = 0; b < C; b++) for (int a = 0; a < N; a++) z[a + N * b] = coefficient(y, N * b - a);
    }
    // Adds [x y] into low, and the high half of the polynomial sum_a x_a(Y) y_a(Y) into high. z is y regrouped.
    void bracket(const u32 *x, const u32 *z, u32 *low, u32 *high) const {
        for (int s = 0; s < 2 * C - 1; s++) {
            V e = _mm512_setzero_si512(), o = e;
            for (int b = std::max(0, s - C + 1); b <= std::min(s, C - 1); b++) {
                const u32 *p = x + N * b, *r = z + N * (s - b);
                for (int a = 0; a < N; a += 32) {
                    V p0 = ld(p + a), p1 = ld(p + a + 16), r0 = ld(r + a), r1 = ld(r + a + 16);
                    e = trim(a64(e, a64(m32(p0, r0), m32(p1, r1))));
                    o = trim(a64(o, a64(m32(odd(p0), odd(r0)), m32(odd(p1), odd(r1)))));
                }
            }
            u32 f = toM(hsum(vredc(e, o)));
            if (s < C) low[s] = add(low[s], f);
            else { low[s - C] = sub(low[s - C], f); if (high) high[s - C] = add(high[s - C], f); }
        }
    }
};
