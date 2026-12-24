// Vector arithmetic on 16-bit lanes. Included once for each width, with
// V the vector type, N(x) the names to define and I(x), S(x) the intrinsics' names.

#define INLINE static inline __attribute__((always_inline))

INLINE V N(add)(V a, V b) { return I(add_epi16)(a, b); }
INLINE V N(sub)(V a, V b) { return I(sub_epi16)(a, b); }
INLINE V N(dup)(int x) { return I(set1_epi16)((i16)x); }
INLINE V N(dup32)(u32 x) { return I(set1_epi32)((i32)x); }

// a * z / 2^16 mod q, for a constant given as z and z / q mod 2^16: Seiler's signed Montgomery product (ePrint 2018/039)
INLINE V N(mulc)(V a, V z, V zq) {
    return N(sub)(I(mulhi_epi16)(a, z), I(mulhi_epi16)(I(mullo_epi16)(a, zq), N(dup)(Q)));
}
INLINE V N(mulk)(V a, const konst *k) { return N(mulc)(a, N(dup32)(k->z), N(dup32)(k->zq)); }

// the representative in [-(q-1)/2, (q-1)/2]
INLINE V N(center)(V a) {
    V t = I(mulhrs_epi16)(I(mulhi_epi16)(a, N(dup)(20159)), N(dup)(32));
    return N(sub)(a, I(mullo_epi16)(t, N(dup)(Q)));
}

// Low halves of the 32-bit lanes of a and b, interleaved; and likewise the high halves.
INLINE V N(lows)(V a, V b) { return BLEND_ODD(a, I(slli_epi32)(b, 16)); }
INLINE V N(highs)(V a, V b) { return BLEND_ODD(I(srli_epi32)(a, 16), b); }

// Montgomery reduction of 32-bit sums: a holds the even lanes of the result, b the odd ones
INLINE V N(reduce)(V a, V b) {
    V t = I(mullo_epi16)(N(lows)(a, b), N(dup)(QINV));
    return N(sub)(N(highs)(a, b), I(mulhi_epi16)(t, N(dup)(Q)));
}

#define CT(a, b, k) do { V t_ = N(mulk)(b, ZETA + (k)); b = N(sub)(a, t_); a = N(add)(a, t_); } while (0)
#define GS(a, b, k) do { V t_ = N(sub)(b, a); a = N(add)(a, b); b = N(mulk)(t_, ZETA + (k)); } while (0)

// Three layers on the eight rows r[0], r[s], ..., r[7s]; k numbers the block in its layer.
INLINE void N(forward8)(V *r, int s, int k) {
    V x[8];
    for (int i = 0; i < 8; i++) x[i] = r[i * s];
    for (int i = 0; i < 4; i++) CT(x[i], x[i + 4], k);
    for (int i = 0; i < 4; i++) CT(x[i / 2 * 4 + i % 2], x[i / 2 * 4 + i % 2 + 2], 2 * k + i / 2);
    for (int i = 0; i < 4; i++) CT(x[2 * i], x[2 * i + 1], 4 * k + i);
    for (int i = 0; i < 8; i++) r[i * s] = x[i];
}

// The inverse layers use the roots in the opposite order: a, b, c are the first at each layer.
INLINE void N(inverse8)(V *r, int s, int a, int b, int c, int shrink) {
    V x[8];
    for (int i = 0; i < 8; i++) x[i] = r[i * s];
    for (int i = 0; i < 4; i++) GS(x[2 * i], x[2 * i + 1], a - i);
    for (int i = 0; i < 4; i++) GS(x[i / 2 * 4 + i % 2], x[i / 2 * 4 + i % 2 + 2], b - i / 2);
    for (int i = 0; i < 4; i++) GS(x[i], x[i + 4], c);
    for (int i = 0; i < 8; i++) r[i * s] = shrink && i < 4 ? N(center)(x[i]) : x[i];
}

// The transform of Z_q[Y]/(Y^64+1) in every lane: the first six layers of FIPS 203's NTT.
INLINE void N(ntt)(V r[64]) {
    for (int i = 0; i < 8; i++) N(forward8)(r + i, 8, 1);
    for (int i = 0; i < 8; i++) N(forward8)(r + 8 * i, 1, 8 + i);
}

// 64 times the inverse. Inputs are below 4,096 in size, and outputs below 20,000.
INLINE void N(intt)(V r[64]) {
    for (int i = 0; i < 8; i++) N(inverse8)(r + 8 * i, 1, 63 - 4 * i, 31 - 2 * i, 15 - i, 1);
    for (int i = 0; i < 8; i++) N(inverse8)(r + i, 8, 7, 3, 1, 0);
}

#define G(a, b, c, d, x, y) do {                                                        \
    a = I(add_epi32)(I(add_epi32)(a, b), x); d = ROR16(S(xor)(d, a));                   \
    c = I(add_epi32)(c, d); b = ROR(S(xor)(b, c), 12);                                  \
    a = I(add_epi32)(I(add_epi32)(a, b), y); d = ROR8(S(xor)(d, a));                    \
    c = I(add_epi32)(c, d); b = ROR(S(xor)(b, c), 7); } while (0)

// One BLAKE3 root compression in each 32-bit lane. It writes the first n words, n = 8 or 16.
INLINE void N(blake3)(V *out, int n, const u32 cv[8], const V m[16], V counter, u32 len, u32 flags) {
    V v[16];
    for (int i = 0; i < 8; i++) v[i] = N(dup32)(cv[i]);
    for (int i = 0; i < 4; i++) v[8 + i] = N(dup32)(BLAKE_IV[i]);
    v[12] = counter, v[13] = N(dup32)(0), v[14] = N(dup32)(len), v[15] = N(dup32)(flags);
#pragma GCC unroll 7
    for (int r = 0; r < 7; r++) {
        const u8 *s = SCHEDULE[r];
        G(v[0], v[4], v[8], v[12], m[s[0]], m[s[1]]);
        G(v[1], v[5], v[9], v[13], m[s[2]], m[s[3]]);
        G(v[2], v[6], v[10], v[14], m[s[4]], m[s[5]]);
        G(v[3], v[7], v[11], v[15], m[s[6]], m[s[7]]);
        G(v[0], v[5], v[10], v[15], m[s[8]], m[s[9]]);
        G(v[1], v[6], v[11], v[12], m[s[10]], m[s[11]]);
        G(v[2], v[7], v[8], v[13], m[s[12]], m[s[13]]);
        G(v[3], v[4], v[9], v[14], m[s[14]], m[s[15]]);
    }
    for (int i = 0; i < 8; i++) out[i] = S(xor)(v[i], v[i + 8]);
    for (int i = 8; i < n; i++) out[i] = S(xor)(v[i], N(dup32)(cv[i - 8]));
}

#undef CT
#undef GS
#undef G
