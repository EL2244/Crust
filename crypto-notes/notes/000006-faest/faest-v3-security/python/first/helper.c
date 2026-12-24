/* The inner loops of faest.py, which compiles this file on first use. */

#include <openssl/aes.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <wmmintrin.h>

/* The PRG of Figure 3.6: AES in counter mode, with the tweak added to the IV's last word. */
void prg(const uint8_t *key, int bits, const uint8_t *iv, uint32_t twk, int nblocks, uint8_t *out) {
  AES_KEY K;
  AES_set_encrypt_key(key, bits, &K);
  uint32_t w[4];
  memcpy(w, iv, 16);
  w[3] += twk;
  uint32_t c0 = w[0];
  for (int i = 0; i < nblocks; i++) {
    w[0] = c0 + i;
    AES_encrypt((uint8_t *)w, out + 16 * i, &K);
  }
}

/* out = a * b modulo x^(64 n) + tap, where a has na words and b and out have n. */
void gfmul(const uint64_t *a, int na, const uint64_t *b, int n, uint64_t tap, uint64_t *out) {
  uint64_t t[32];
  memset(t, 0, sizeof t);
  for (int i = 0; i < na; i++)
    for (int j = 0; j < n; j++) {
      __m128i r = _mm_clmulepi64_si128(_mm_set_epi64x(0, a[i]), _mm_set_epi64x(0, b[j]), 0);
      uint64_t v[2];
      _mm_storeu_si128((__m128i *)v, r);
      t[i + j] ^= v[0];
      t[i + j + 1] ^= v[1];
    }
  for (int i = na + n - 1; i >= n; i--) {
    uint64_t h = t[i];
    t[i] = 0;
    __m128i r = _mm_clmulepi64_si128(_mm_set_epi64x(0, h), _mm_set_epi64x(0, tap), 0);
    uint64_t v[2];
    _mm_storeu_si128((__m128i *)v, r);
    t[i - n] ^= v[0];
    t[i - n + 1] ^= v[1];
    if (i - n + 1 >= n && t[i - n + 1] && i - n + 1 >= i)
      i++;
  }
  memcpy(out, t, 8 * n);
}

/* A xorshift generator, for the estimate below only. */
static uint64_t s0, s1;
static inline uint64_t rnd() {
  uint64_t x = s0, y = s1;
  s0 = y;
  x ^= x << 23;
  s1 = x ^ y ^ (x >> 17) ^ (y >> 26);
  return s1 + y;
}

/* A histogram of the number of revealed nodes, over n random index vectors. */
void mc(int tau, int tau1, int k, long n, uint64_t seed, long *hist) {
  s0 = seed * 0x9E3779B97F4A7C15ULL + 1;
  s1 = seed ^ 0xD1B54A32D192ED03ULL;
  for (int i = 0; i < 20; i++)
    rnd();
  long L = (long)tau1 * (1L << k) + (long)(tau - tau1) * (1L << (k - 1));
  uint32_t *S = calloc(2 * L, 4);
  for (long t = 1; t <= n; t++) {
    int nh = 0;
    for (int i = 0; i < tau; i++) {
      int d = i < tau1 ? k : k - 1;
      long j = (rnd() >> 20) & ((1L << d) - 1);
      long a;
      if (j < (1L << (k - 1)))
        a = L - 1 + tau * j + i;
      else
        a = L - 1 + tau * (1L << (k - 1)) + tau1 * (j & ((1L << (k - 1)) - 1)) + i;
      S[a] = t;
      nh++;
      while (a > 0 && S[(a - 1) / 2] != t) {
        a = (a - 1) / 2;
        S[a] = t;
        nh++;
      }
    }
    hist[nh - 2 * tau + 1]++;
  }
  free(S);
}
