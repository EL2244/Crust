// the oracle G(tag 8 B | cv 32 B | data 88 B) -> 64 B: BLAKE2b-512 of these 128 bytes, personal "pq-proof-tower-G"
enum { kCOL = 4, kNODE = 5 }; // the tower's kinds for column blocks and tree nodes
#define TG(kind, tree, ht, j, g, ix) \
    ((u64)(kind) | (tree) << 4 | (ht) << 8 | (j) << 16 | (u64)(g) << 24 | (u64)(ix) << 32)
static const u64 IV64[8] = {0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                            0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179};
#define G2(a, b, c, d, x, y)     \
    v[a] += v[b] + w[x];         \
    v[d] = RO_(v[d] ^ v[a], 32); \
    v[c] += v[d];                \
    v[b] = RO_(v[b] ^ v[c], 24); \
    v[a] += v[b] + w[y];         \
    v[d] = RO_(v[d] ^ v[a], 16); \
    v[c] += v[d];                \
    v[b] = RO_(v[b] ^ v[c], 63);
#define R2(a, b, c, d, e, f, g, h, i, j, k, l, n, o, p, q) \
    G2(0, 4, 8, 12, a, b)                                  \
    G2(1, 5, 9, 13, c, d)                                  \
    G2(2, 6, 10, 14, e, f)                                 \
    G2(3, 7, 11, 15, g, h) G2(0, 5, 10, 15, i, j) G2(1, 6, 11, 12, k, l) G2(2, 7, 8, 13, n, o) G2(3, 4, 9, 14, p, q)
#define RA \
    R2(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15) R2(14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3)
#define HB(i) (IV64[i] ^ (i == 0 ? 0x01010040 : i == 6 ? 0x666f6f72702d7170 : i == 7 ? 0x472d7265776f742d : 0))
#define HASH(T, C, X3)                                                                                           \
    T w[16], v[16];                                                                                              \
    _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) v[i] = C(HB(i)), v[8 + i] = C(IV64[i] ^ (i == 4   ? 128  \
                                                                                                 : i == 6 ? -1L  \
                                                                                                          : 0)); \
    _Pragma("GCC unroll 8") for (int i = 0; i < 4; i++) w[1 + i] = cv[i];                                        \
    w[0] = t0;                                                                                                   \
    _Pragma("GCC unroll 11") for (int i = 0; i < 11; i++) w[5 + i] = m[i];                                       \
    RA R2(11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4)                                                  \
        R2(7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8)                                                 \
            R2(9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13)                                             \
                R2(2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9)                                         \
                    R2(12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11)                                     \
                        R2(13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10)                                 \
                            R2(6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5)                             \
                                R2(10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0)                         \
                                    RA _Pragma("GCC unroll 8") for (int i = 0; i < 8; i++) if (i < n) o[i] =     \
                                        X3(v[i], v[8 + i], C(HB(i)));
#define sRO(x, k) ((x) >> (k) | (x) << 64 - (k))
#define sX3(a, b, c) ((a) ^ (b) ^ (c))
#define RO_ sRO
static __attribute__((noinline, unused)) void G1(u64 t0, const void *c_, const void *m_, int z, void *o_) {
    u64 m[11] = {0}, cv[4], o[8];
    const int n = 8;
    memcpy(m, m_, z);
    memcpy(cv, c_, 32);
    HASH(u64, (u64), sX3) memcpy(o_, o, 64);
}
#undef RO_
#ifdef __AVX512F__
#define vX3(a, b, c) _mm512_ternarylogic_epi64(a, b, c, 0x96)
#define RO_(x, k) (k == 32 ? _mm512_shuffle_epi32(x, 0xb1) : _mm512_ror_epi64(x, k))
// eight calls, word i of call l in lane l of m[i]; the first 4 or all 8 output words
static __attribute__((noinline, unused)) void G8(__m512i t0, const __m512i *cv, const __m512i *m, __m512i *o) {
    const int n = 4;
    HASH(__m512i, _mm512_set1_epi64, vX3)
}
static __attribute__((noinline, unused)) void G8f(__m512i t0, const __m512i *cv, const __m512i *m, __m512i *o) {
    const int n = 8;
    HASH(__m512i, _mm512_set1_epi64, vX3)
}
#define IX8(i) _mm512_slli_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7) + _mm512_set1_epi64(i), 32)
#endif
// one level of a digest tree: a node reads two children, cv = 0
static void glev(int tree, int ht, const u8 *p, long n, u8 *o) {
    long i = 0;
    static const u8 z[32];
#ifdef __AVX512F__
    __m512i m[15] = {0}, r[4], y = _mm512_setr_epi64(0, 32, 64, 96, 128, 160, 192, 224), x = y + y;
    for (; i + 8 <= n; i += 8) {
        for (int j = 0; j < 8; j++) m[j + 4] = _mm512_i64gather_epi64(x, p + 64 * i + 8 * j, 1);
        G8(IX8(i) | _mm512_set1_epi64(TG(kNODE, tree, ht, 0, 0, 0)), m, m + 4, r);
        for (int j = 0; j < 4; j++) _mm512_i64scatter_epi64(o + 32 * i + 8 * j, y, r[j], 1);
    }
#endif
    for (u8 r[64]; i < n; i++) G1(TG(kNODE, tree, ht, 0, 0, i), z, p + 64 * i, 64, r), memcpy(o + 32 * i, r, 32);
}
