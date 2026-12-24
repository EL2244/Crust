// GF(2^384) arithmetic
#include <immintrin.h>
#include <string.h>
typedef unsigned long long u;
void mul(const u *a, const u *b, u *o) {
    u c[13] = {0};
    for (int i = 0; i < 6; i++)
        for (int j = 0; j < 6; j++) {
            __m128i p = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a[i]), _mm_cvtsi64_si128(b[j]), 0);
            c[i + j] ^= _mm_cvtsi128_si64(p);
            c[i + j + 1] ^= _mm_extract_epi64(p, 1);
        }
    for (int i = 11; i >= 6; i--) {
        u h = c[i];
        c[i - 6] ^= h ^ h << 2 ^ h << 3 ^ h << 12;
        c[i - 5] ^= h >> 62 ^ h >> 61 ^ h >> 52;
    }
    memcpy(o, c, 48);
}
void fr(const u *a, int n, u *o) {
    u c[6];
    memcpy(c, a, 48);
    while (n--) mul(c, c, c);
    memcpy(o, c, 48);
}
void hor(const u *s, const u *w, u *o) {
    u a[6] = {0}, t[6];
    for (int j = 63; j >= 0; j--) {
        mul(a, a, a);
        mul(s + 6 * j, w, t);
        for (int k = 0; k < 6; k++) a[k] ^= t[k];
    }
    memcpy(o, a, 48);
}
