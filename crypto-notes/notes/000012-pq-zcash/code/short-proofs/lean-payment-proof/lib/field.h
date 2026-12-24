// The fields L = GF(2^128) and F = GF(2^16), GF(2)-linear maps of L, and bit transposes.
// Needs AVX-512 (VBMI, VL, BW), GFNI and VPCLMULQDQ. Not constant-time.
#pragma once
#include <immintrin.h>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace lp {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using u128 = unsigned __int128;
using Bytes = std::vector<u8>;
using std::vector;

// ---- L = GF(2)[beta]/(beta^128 + beta^7 + beta^2 + beta + 1) ----
struct L {
    __m128i v;
    L() : v(_mm_setzero_si128()) {}
    L(__m128i x) : v(x) {}
    explicit L(u128 w) { memcpy(&v, &w, 16); }
    u128 word() const {
        u128 w;
        memcpy(&w, &v, 16);
        return w;
    }
    bool zero() const { return _mm_testz_si128(v, v); }
};
inline L operator+(L a, L b) { return _mm_xor_si128(a.v, b.v); }
inline L &operator+=(L &a, L b) { return a = a + b; }
inline bool operator==(L a, L b) { return (a + b).zero(); }
inline L reduce(__m128i lo, __m128i mid, __m128i hi) {
    const __m128i p = _mm_set_epi64x(0, 0x87);
    lo = _mm_xor_si128(lo, _mm_slli_si128(mid, 8));
    hi = _mm_xor_si128(hi, _mm_srli_si128(mid, 8));
    __m128i t = _mm_clmulepi64_si128(hi, p, 0x01);
    hi = _mm_xor_si128(hi, _mm_srli_si128(t, 8));
    return _mm_ternarylogic_epi64(lo, _mm_slli_si128(t, 8), _mm_clmulepi64_si128(hi, p, 0), 0x96);
}
inline L operator*(L a, L b) {
    return reduce(_mm_clmulepi64_si128(a.v, b.v, 0),
                  _mm_xor_si128(_mm_clmulepi64_si128(a.v, b.v, 1), _mm_clmulepi64_si128(a.v, b.v, 0x10)),
                  _mm_clmulepi64_si128(a.v, b.v, 0x11));
}
inline L &operator*=(L &a, L b) { return a = a * b; }
inline const L ONE{(u128)1};
inline L frobenius(L a, int j) {
    while (j--) a = a * a;
    return a;
}
inline L inverse(L a) { // a^(2^128 - 2)
    L x2 = frobenius(a, 1) * a, x3 = frobenius(x2, 1) * a, x6 = frobenius(x3, 3) * x3, x12 = frobenius(x6, 6) * x6,
      x24 = frobenius(x12, 12) * x12, x48 = frobenius(x24, 24) * x24, x96 = frobenius(x48, 48) * x48,
      x120 = frobenius(x96, 24) * x24, x126 = frobenius(x120, 6) * x6;
    return frobenius(frobenius(x126, 1) * a, 1);
}
inline void invert_all(L *a, size_t n) { // all entries nonzero
    vector<L> prefix(n);
    L c = ONE;
    for (size_t i = 0; i < n; i++) prefix[i] = c, c *= a[i];
    c = inverse(c);
    for (size_t i = n; i--;) {
        L t = c * prefix[i];
        c *= a[i];
        a[i] = t;
    }
}

// ---- four elements of L at once ----
using V = __m512i;
inline V load(const void *p) { return _mm512_loadu_si512(p); }
inline void store(void *p, V x) { _mm512_storeu_si512(p, x); }
inline V vxor(V a, V b) { return _mm512_xor_si512(a, b); }
inline V vxor(V a, V b, V c) { return _mm512_ternarylogic_epi64(a, b, c, 0x96); }
inline V spread(L a) { return _mm512_broadcast_i32x4(a.v); }
struct Acc { // an unreduced sum of products
    V lo = _mm512_setzero_si512(), mid = lo, hi = lo;
    void add(V a, V b) {
        lo = vxor(lo, _mm512_clmulepi64_epi128(a, b, 0));
        hi = vxor(hi, _mm512_clmulepi64_epi128(a, b, 0x11));
        mid = vxor(mid, _mm512_clmulepi64_epi128(a, b, 1), _mm512_clmulepi64_epi128(a, b, 0x10));
    }
    V lanes() const {
        const V p = _mm512_set1_epi64(0x87);
        V l = vxor(lo, _mm512_bslli_epi128(mid, 8)), h = vxor(hi, _mm512_bsrli_epi128(mid, 8));
        V t = _mm512_clmulepi64_epi128(h, p, 0x01);
        h = vxor(h, _mm512_bsrli_epi128(t, 8));
        return vxor(l, _mm512_bslli_epi128(t, 8), _mm512_clmulepi64_epi128(h, p, 0));
    }
    L sum() const;
};
inline L lane_sum(V a) {
    __m256i t = _mm256_xor_si256(_mm512_castsi512_si256(a), _mm512_extracti64x4_epi64(a, 1));
    return _mm_xor_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256(t, 1));
}
inline L Acc::sum() const { return lane_sum(lanes()); }
inline V vmul(V a, V b) {
    Acc c;
    c.add(a, b);
    return c.lanes();
}
// Keeps element i of x where bit i of the nibble is set.
inline V keep(unsigned nibble, V x) { return _mm512_maskz_mov_epi64((__mmask8)(_pdep_u32(nibble, 0x55) * 3), x); }

inline L dot(const L *a, const L *b, size_t n) {
    Acc c;
    size_t i = 0;
    for (; i + 4 <= n; i += 4) c.add(load(a + i), load(b + i));
    L s = c.sum();
    for (; i < n; i++) s += a[i] * b[i];
    return s;
}
inline void scale(L *out, const L *a, L s, size_t n) {
    size_t i = 0;
    for (V t = spread(s); i + 4 <= n; i += 4) store(out + i, vmul(load(a + i), t));
    for (; i < n; i++) out[i] = a[i] * s;
}
inline void add_scaled(L *out, const L *a, L s, size_t n) {
    size_t i = 0;
    for (V t = spread(s); i + 4 <= n; i += 4) store(out + i, vxor(load(out + i), vmul(load(a + i), t)));
    for (; i < n; i++) out[i] += a[i] * s;
}
inline void add_to(L *out, const L *a, size_t n) {
    size_t i = 0;
    for (; i + 4 <= n; i += 4) store(out + i, vxor(load(out + i), load(a + i)));
    for (; i < n; i++) out[i] += a[i];
}
// The sum of w[i] over the set bits i of a 64-bit word.
inline L select_sum(const L *w, u64 bits) {
    V s = _mm512_setzero_si512();
    for (int i = 0; i < 64; i += 4) s = vxor(s, keep(bits >> i & 15, load(w + i)));
    return lane_sum(s);
}
// out[j] = first * eq(r, j), where bit i of j goes with r[i].
inline void eq_table(const L *r, int n, L first, L *out) {
    out[0] = first;
    for (int i = 0; i < n; i++) {
        size_t h = (size_t)1 << i;
        scale(out + h, out, r[i], h);
        add_to(out, out + h, h);
    }
}

// ---- bit transpose: bit l of in[u] becomes bit u of out[l] ----
inline V byte_gather(int base, bool reversed) { // qword q takes byte base + q of eight elements
    alignas(64) u8 ix[64];
    for (int q = 0; q < 8; q++)
        for (int k = 0; k < 8; k++) ix[8 * q + k] = 16 * (reversed ? 7 - k : k) + base + q;
    return load(ix);
}
inline void transpose(const L *in, L *out) {
    static const V g0 = byte_gather(0, true), g1 = byte_gather(8, true), unit = _mm512_set1_epi64(0x8040201008040201);
    V a[2][16], b[16];
    for (int r = 0; r < 16; r++) {
        V x = load(in + 8 * r), y = load(in + 8 * r + 4);
        a[0][r] = _mm512_gf2p8affine_epi64_epi8(unit, _mm512_permutex2var_epi8(x, g0, y), 0);
        a[1][r] = _mm512_gf2p8affine_epi64_epi8(unit, _mm512_permutex2var_epi8(x, g1, y), 0);
    }
    for (int h = 0; h < 2; h++) {
        V *s = a[h], *t = b;
        for (int round = 0; round < 4; round++) { // a 16 x 16 byte transpose in each 128-bit lane
            for (int i = 0; i < 8; i++)
                t[2 * i] = _mm512_unpacklo_epi8(s[i], s[i + 8]), t[2 * i + 1] = _mm512_unpackhi_epi8(s[i], s[i + 8]);
            V *u = s;
            s = t;
            t = u;
        }
        for (int j = 0; j < 16; j++) {
            L *o = out + 64 * h + j;
            o[0] = _mm512_castsi512_si128(s[j]);
            o[16] = _mm512_extracti32x4_epi32(s[j], 1);
            o[32] = _mm512_extracti32x4_epi32(s[j], 2);
            o[48] = _mm512_extracti32x4_epi32(s[j], 3);
        }
    }
}

// ---- GF(2)-linear maps of L, as 8 x 8 blocks for GFNI ----
struct LinearMap {
    V m[32];
    LinearMap() {}
    explicit LinearMap(const L *image) { // image[k] is the image of bit k
        L rows[128];
        transpose(image, rows);
        const u8 *r = (const u8 *)rows;
        for (int h = 0; h < 2; h++)
            for (int s = 0; s < 8; s++)
                for (int o = 0; o < 2; o++) {
                    u8 *d = (u8 *)&m[16 * h + 2 * s + o];
                    for (int q = 0; q < 8; q++)
                        for (int i = 0; i < 8; i++)
                            d[8 * q + 7 - i] = r[16 * (64 * o + 8 * q + i) + 8 * h + ((q + s) & 7)];
                }
    }
    template <int s> void step(V x, V y, V &l, V &h) const {
        V u = _mm512_alignr_epi64(x, x, s), w = _mm512_alignr_epi64(y, y, s);
        l = vxor(l, _mm512_gf2p8affine_epi64_epi8(u, m[2 * s], 0), _mm512_gf2p8affine_epi64_epi8(w, m[16 + 2 * s], 0));
        h = vxor(h, _mm512_gf2p8affine_epi64_epi8(u, m[2 * s + 1], 0),
                 _mm512_gf2p8affine_epi64_epi8(w, m[17 + 2 * s], 0));
    }
    static V scatter(int first) { // element k takes byte k of every qword
        alignas(64) u8 ix[64];
        for (int k = 0; k < 4; k++)
            for (int b = 0; b < 16; b++) ix[16 * k + b] = 8 * b + first + k;
        return load(ix);
    }
    void apply8(const L *in, L *out) const {
        static const V g0 = byte_gather(0, false), g1 = byte_gather(8, false), s0 = scatter(0), s1 = scatter(4);
        V a = load(in), b = load(in + 4), x = _mm512_permutex2var_epi8(a, g0, b),
          y = _mm512_permutex2var_epi8(a, g1, b);
        V l = _mm512_setzero_si512(), h = l;
        step<0>(x, y, l, h);
        step<1>(x, y, l, h);
        step<2>(x, y, l, h);
        step<3>(x, y, l, h);
        step<4>(x, y, l, h);
        step<5>(x, y, l, h);
        step<6>(x, y, l, h);
        step<7>(x, y, l, h);
        store(out, _mm512_permutex2var_epi8(l, s0, h));
        store(out + 4, _mm512_permutex2var_epi8(l, s1, h));
    }
    void apply(const L *in, L *out, size_t n) const {
        size_t i = 0;
        for (; i + 8 <= n; i += 8) apply8(in + i, out + i);
        if (i < n) {
            L t[8];
            memcpy(t, in + i, 16 * (n - i));
            apply8(t, t);
            memcpy(out + i, t, 16 * (n - i));
        }
    }
    L operator()(L a) const {
        apply(&a, &a, 1);
        return a;
    }
};
// Inverts the map with these images of the bits.
inline void invert_map(const L *image, L *inv) {
    u128 a[128], b[128];
    for (int k = 0; k < 128; k++) a[k] = image[k].word(), b[k] = (u128)1 << k;
    for (int c = 0; c < 128; c++) {
        int p = c;
        while (p < 128 && !(a[p] >> c & 1)) p++;
        if (p == 128) abort();
        std::swap(a[p], a[c]);
        std::swap(b[p], b[c]);
        for (int k = 0; k < 128; k++)
            if (k != c && (a[k] >> c & 1)) a[k] ^= a[c], b[k] ^= b[c];
    }
    for (int k = 0; k < 128; k++) inv[k] = L(b[k]);
}

// ---- F = GF(2)[x]/(x^16 + x^12 + x^3 + x + 1), and tables that depend on nothing else ----
struct Fields {
    u16 lg[65536], ex[131072], point[65536]; // point[p]: the sum of the Cantor basis elements named by p
    L emb[2][256];                           // F inside L, by bytes
    L power[128], dual[128];                 // beta^u, and the dual basis: Tr(beta^u dual[v]) = [u = v]
    LinearMap up[7], down[7];                // phi^(2^t) and its inverse
    LinearMap pack, unpack;                  // (f_0..f_7) in F^8 <-> sum f_i beta^i
    LinearMap to_element;                    // a 128-bit word -> sum of dual[u] over its bits
    __m256i mulmat[2][256];                  // GFNI blocks (lo<-lo, hi<-hi, lo<-hi, hi<-lo) of a product in F
    u16 mul(u16 a, u16 b) const { return a && b ? ex[lg[a] + lg[b]] : 0; }
    u16 inv(u16 a) const { return ex[65535 - lg[a]]; }
    L embed(u16 a) const { return emb[0][a & 255] + emb[1][a >> 8]; }
    u16 project(L a) const { return (u16)unpack(a).word(); } // the F-linear map tau: coordinate 0
    Fields() {
        u32 t = 1;
        for (int i = 0; i < 65535; i++) {
            ex[i] = ex[i + 65535] = t;
            lg[t] = i;
            t <<= 1;
            if (t >> 16) t ^= 0x1100B;
        }
        u16 cantor[16] = {1};
        for (int i = 1; i < 16; i++)
            for (u32 y = 2; y < 65536; y += 2)
                if ((mul(y, y) ^ y) == cantor[i - 1]) {
                    cantor[i] = y;
                    break;
                }
        point[0] = 0;
        for (u32 p = 1; p < 65536; p++) point[p] = point[p & (p - 1)] ^ cantor[__builtin_ctz(p)];
        for (int u = 0; u < 128; u++) power[u] = L((u128)1 << u);
        L w = ONE, c = power[1]; // the norm of beta generates F; find the power that is a root of F's modulus
        for (int i = 0; i < 8; i++) w *= c, c = frobenius(c, 16);
        L g = w;
        while (!(frobenius(g, 4) + frobenius(g, 3) * frobenius(g, 2) + g * g * g + g + ONE).zero()) {
            g *= w;
            if (g == w) abort();
        }
        L base[16] = {ONE};
        for (int i = 1; i < 16; i++) base[i] = base[i - 1] * g;
        for (int h = 0; h < 2; h++)
            for (int a = 1; a < 256; a++) emb[h][a] = emb[h][a & (a - 1)] + base[8 * h + __builtin_ctz(a)];
        L image[128], back[128];
        for (int k = 0; k < 128; k++) image[k] = base[k % 16] * power[k / 16];
        invert_map(image, back);
        pack = LinearMap(image);
        unpack = LinearMap(back);
        L b = inverse(power[6] + ONE), top = b; // dual[u] = (coefficient u of f(X)/(X + beta)) / f'(beta)
        for (int u = 127; u >= 0; u--) {
            dual[u] = b;
            b = b * power[1] + (0x87 >> (u & 7) & 1 && u < 8 ? top : L());
        }
        to_element = LinearMap(dual);
        for (int s = 0; s < 7; s++) {
            for (int k = 0; k < 128; k++) image[k] = frobenius(power[k], 1 << s);
            invert_map(image, back);
            up[s] = LinearMap(image);
            down[s] = LinearMap(back);
        }
        for (int h = 0; h < 2; h++)
            for (int a = 0; a < 256; a++) {
                u64 q[4] = {};
                for (int k = 0; k < 16; k++) {
                    u16 col = mul(a << 8 * h, 1 << k);
                    for (int i = 0; i < 16; i++)
                        if (col >> i & 1) q[i / 8 == k / 8 ? i / 8 : 2 + i / 8] |= 1ull << (8 * (7 - i % 8) + k % 8);
                }
                memcpy(&mulmat[h][a], q, 32);
            }
    }
};
inline const Fields &fields() {
    static const Fields *f = new Fields;
    return *f;
}
inline L element(u128 word) { return fields().to_element(L(word)); }

// ---- 32 elements of F in a block: 32 low bytes, then 32 high bytes ----
struct Scalar { // multiplication of a block by a constant of F
    V same, cross;
    explicit Scalar(u16 c) {
        const Fields &f = fields();
        V m = _mm512_castsi256_si512(_mm256_xor_si256(f.mulmat[0][c & 255], f.mulmat[1][c >> 8]));
        same = _mm512_permutexvar_epi64(_mm512_set_epi64(1, 1, 1, 1, 0, 0, 0, 0), m);
        cross = _mm512_permutexvar_epi64(_mm512_set_epi64(3, 3, 3, 3, 2, 2, 2, 2), m);
    }
    V add(V to, V x) const {
        return vxor(to, _mm512_gf2p8affine_epi64_epi8(x, same, 0),
                    _mm512_gf2p8affine_epi64_epi8(_mm512_shuffle_i64x2(x, x, 0x4e), cross, 0));
    }
};
inline u16 get_entry(const V *v, int i) {
    const u8 *p = (const u8 *)(v + i / 32) + i % 32;
    return p[0] | p[32] << 8;
}
inline void set_entry(V *v, int i, u16 a) {
    u8 *p = (u8 *)(v + i / 32) + i % 32;
    p[0] = a;
    p[32] = a >> 8;
}
} // namespace lp
