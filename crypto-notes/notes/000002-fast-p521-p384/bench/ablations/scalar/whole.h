/* The parts of a whole call that all forms share: recoding, look-ups by byte planes, conversions, clearing.  W words an element. */
#include <alloca.h>
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef uint8_t u8; typedef unsigned long long ull;
#define EXPORT __attribute__((visibility("default")))
#define INLINE static inline __attribute__((always_inline))
typedef __m128i v;
#define LD(p) _mm_loadu_si128((const v *)(p))
#define ST(p, x) _mm_storeu_si128((v *)(p), x)

/* h = (K - 1)/2 + 2^(bits - 1) for the odd K of k and n - k, or for 2n - K where K is 'bad'; the mask of a changed sign */
INLINE u64 recode(u64 *h, const u64 *k, const u64 *n, const u64 *bad, const u64 *good, int W, int bits) {
    u64 even = (k[0] & 1) - 1, K[W + 1], same = 0; u8 c = 0; ull t;
    for (int i = 0; i < W; i++) { c = _subborrow_u64(c, n[i], k[i], &t); K[i] = k[i] ^ ((k[i] ^ t) & even); }
    K[W] = 0;
    if (bad) { for (int i = 0; i < W; i++) same |= K[i] ^ bad[i];
        same = ((same | -same) >> 63) - 1; for (int i = 0; i <= W; i++) K[i] ^= (K[i] ^ good[i]) & same; }
    for (int i = 0; i < W; i++) h[i] = K[i] >> 1 | K[i + 1] << 63;
    h[W] = K[W] >> 1; h[(bits - 1) / 64] |= 1ull << (bits - 1) % 64;
    return even ^ same;
}
/* the signed odd digit of w bits at 'at': index into the table of odd multiples, and the mask of a negative digit */
INLINE void digit(u8 *index, u8 *minus, const u64 *h, int at, int w) {
    u64 x = h[at / 64] >> at % 64; if (at % 64 + w > 64) x |= h[at / 64 + 1] << (64 - at % 64);
    u8 m = (x >> (w - 1) & 1) - 1; *index = (x ^ m) & ((1 << (w - 1)) - 1); *minus = m;
}
/* plane[word][group][byte]: that byte of sixteen entries */
INLINE void planes(v *pl, const u64 *table, int groups, int words, int stride) {
    for (int w = 0; w < words; w++) for (int g = 0; g < groups; g++, pl += 8) {
        const u64 *t = table + 16 * g * stride + w; v a[8], b[8];
        for (int j = 0; j < 8; j++) a[j] = _mm_unpacklo_epi8(_mm_loadl_epi64((const v *)(t + 2 * j * stride)), _mm_loadl_epi64((const v *)(t + (2 * j + 1) * stride)));
        for (int j = 0; j < 4; j++) b[j] = _mm_unpacklo_epi16(a[2 * j], a[2 * j + 1]), b[4 + j] = _mm_unpackhi_epi16(a[2 * j], a[2 * j + 1]);
        for (int j = 0; j < 4; j++) a[2 * j] = _mm_unpacklo_epi32(b[2 * j], b[2 * j + 1]), a[2 * j + 1] = _mm_unpackhi_epi32(b[2 * j], b[2 * j + 1]);
        for (int j = 0; j < 2; j++) for (int q = 0; q < 2; q++) pl[4 * j + 2 * q] = _mm_unpacklo_epi64(a[4 * j + q], a[4 * j + 2 + q]), pl[4 * j + 2 * q + 1] = _mm_unpackhi_epi64(a[4 * j + q], a[4 * j + 2 + q]);
    }
}
/* sixteen entries: word w of entry index[j] goes to out[j stride + w]; the words from 'turn' up to 'turn' + W are complemented under minus[j] */
INLINE void look(u64 *out, int stride, const v *pl, int groups, int words, const u8 *index, const u8 *minus, int turn, int W) {
    v c[8], i = LD(index), m = LD(minus), zero = _mm_setzero_si128();
    for (int g = 0; g < groups; g++) c[g] = _mm_adds_epu8(_mm_sub_epi8(i, _mm_set1_epi8(16 * g)), _mm_set1_epi8(0x70));
    for (int w = 0; w < words; w++, pl += 8 * groups) {
        v a[8], b[8], x = w >= turn && w < turn + W ? m : zero;
        for (int j = 0; j < 8; j++) { a[j] = _mm_xor_si128(x, _mm_shuffle_epi8(pl[j], c[0])); for (int g = 1; g < groups; g++) a[j] = _mm_xor_si128(a[j], _mm_shuffle_epi8(pl[8 * g + j], c[g])); }
        for (int j = 0; j < 4; j++) b[j] = _mm_unpacklo_epi8(a[2 * j], a[2 * j + 1]), b[4 + j] = _mm_unpackhi_epi8(a[2 * j], a[2 * j + 1]);
        for (int j = 0; j < 4; j++) a[2 * j] = _mm_unpacklo_epi16(b[2 * j], b[2 * j + 1]), a[2 * j + 1] = _mm_unpackhi_epi16(b[2 * j], b[2 * j + 1]);
        for (int j = 0; j < 2; j++) for (int q = 0; q < 2; q++) { v lo = _mm_unpacklo_epi32(a[4 * j + q], a[4 * j + 2 + q]), hi = _mm_unpackhi_epi32(a[4 * j + q], a[4 * j + 2 + q]); u64 *o = out + (8 * j + 4 * q) * stride + w;
            _mm_storel_epi64((v *)o, lo); _mm_storeh_pd((double *)(o + stride), _mm_castsi128_pd(lo)); _mm_storel_epi64((v *)(o + 2 * stride), hi); _mm_storeh_pd((double *)(o + 3 * stride), _mm_castsi128_pd(hi)); }
    }
}
/* after the complement: y = ~y + c under the mask, with carries (full words) or limb by limb */
INLINE void mend(u64 *y, int stride, int count, const u8 *minus, const u64 *c, int W, int carries) {
    for (int j = 0; j < count; j++, y += stride) { u64 m = -(u64)(minus[j] & 1); u8 k = 0; ull t;
        for (int i = 0; i < W; i++) if (carries) k = _addcarry_u64(k, y[i], c[i] & m, &t), y[i] = t; else y[i] += c[i] & m; }
}
/* limbs of 58 bits within their widths (P-521), so that p - y has no negative limb */
INLINE void narrow(u64 *y, int stride, int count) {
    for (int j = 0; j < count; j++, y += stride) { u64 c = y[8] >> 57, t = c, top = y[8] & ((1ull << 57) - 1);
        for (int i = 0; i < 8; i++) t = (y[i] + t) >> 58;
        c += (top + t) >> 57;
        for (int i = 0; i < 8; i++) c += y[i], y[i] = c & ((1ull << 58) - 1), c >>= 58;
        y[8] = (top + c) & ((1ull << 57) - 1); }
}
/* shell.c; between numbers of nine words below p and elements; the inverse of an element */
u64 shell_scalar(u64 *, const u8 *, int), shell_number(u64 *, const u8 *, int);
void shell_reduce(u64 *, int), shell_store(u8 *, const u64 *, u64, int), shell_invert(u64 *, int);
INLINE void element(u64 *e, const u64 *x, int W) {
    for (int i = 0; i < W; i++) e[i] = W == 6 ? x[i] : (x[58 * i / 64] >> 58 * i % 64 | x[58 * i / 64 + 1] << 1 << (63 - 58 * i % 64)) & ((1ull << 58) - 1);
}
INLINE void number(u64 *x, u64 *e, int W) {
    memset(x, 0, 72);
    if (W == 6) memcpy(x, e, 48);
    else { narrow(e, 0, 1); for (int i = 0; i < 9; i++) x[58 * i / 64] |= e[i] << 58 * i % 64, x[58 * i / 64 + 1] |= e[i] >> 1 >> (63 - 58 * i % 64); }
    shell_reduce(x, W == 9);
}
INLINE void invert(u64 *z, u64 *e, int W) { u64 x[9]; number(x, e, W); shell_invert(x, W == 9); element(z, x, W); }
static __attribute__((noinline)) void wipe(long bytes) { void *p = alloca(bytes); long n = bytes / 8; __asm__ volatile("rep stosq" : "+D"(p), "+c"(n) : "a"(0l) : "memory"); }
