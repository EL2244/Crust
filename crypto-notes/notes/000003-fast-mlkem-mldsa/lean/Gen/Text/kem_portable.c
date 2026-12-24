#include <stddef.h>
#include <stdint.h>
#include <string.h>

static inline __attribute__((always_inline)) int opaque(int n) {
  __asm__("" : "+r"(n));
  return n;
}
void fastpq_keccak_seed4_72_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_136_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed4_168_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_72_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_seed8_136_portable(uint64_t *s, size_t mask, const uint8_t *seed, const uint64_t *tail); void fastpq_keccak_clear_portable(uint64_t *s, size_t mask); void fastpq_keccak_run1_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run2_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run3_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run4_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_run8_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count, size_t step); void fastpq_keccak_chain1_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, size_t count); void fastpq_keccak_chain2_portable(uint64_t *s, uint8_t *out, const uint8_t *in0, const uint8_t *in1, size_t count); void fastpq_keccak_one_portable(uint64_t s[25]); void fastpq_keccak_one136_portable(uint64_t s[25], const uint8_t *in, size_t count); void fastpq_keccak_one168_portable(uint64_t s[25], const uint8_t *in, size_t count);
typedef struct { __attribute__((aligned(64))) int16_t c[288]; } kem_poly;
typedef struct { __attribute__((aligned(64))) int16_t c[512]; } kem_factor;
size_t fastpq_kem_sample_portable(kem_poly *a, const uint8_t *bytes, size_t blocks, size_t count); void fastpq_kem_prepare_portable(kem_factor *b, const kem_poly *a); void fastpq_kem_pack12_portable(uint8_t bytes[384], const kem_poly *a); size_t fastpq_kem_unpack12_portable(kem_poly *a, const uint8_t bytes[384]); void fastpq_kem_noise_ntt2_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare2_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_ntt3_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_noise_prepare3_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt10_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare10_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_ntt11_portable(kem_poly *a, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_expand_prepare11_portable(kem_factor *b, const uint8_t *bytes, kem_poly *tmp); void fastpq_kem_key_row2_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select2_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u2_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v2_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt2_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row3_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select3_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u3_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v3_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt3_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp); void fastpq_kem_key_row4_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e); void fastpq_kem_select4_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2); void fastpq_kem_encrypt_u4_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp); void fastpq_kem_encrypt_v4_portable(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp); void fastpq_kem_decrypt4_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp);

enum { Q = 3329 };
typedef struct { int16_t z, scaled; } known;
static inline __attribute__((always_inline)) int16_t times(int16_t a, known k) { return (int16_t)(a * k.z - Q * ((a * k.scaled + 16384) >> 15)); }
static inline __attribute__((always_inline)) int16_t reduce(int16_t x) { return times(x, (known){1, (1 * 32768 + Q / 2) / Q}); }
static inline __attribute__((always_inline)) int16_t canonical(int16_t x) {
  int16_t r = reduce(x);
  return (int16_t)(r + (Q & (r >> opaque(15))));
}
static inline __attribute__((always_inline)) int16_t narrow(int32_t x) { return (int16_t)(x - Q * ((((x + 512) >> 10) * 20159 + 32768) >> 16)); }
static const known zeta[128] = {
    {1, (1 * 32768 + Q / 2) / Q}, {1729, (1729 * 32768 + Q / 2) / Q}, {2580, (2580 * 32768 + Q / 2) / Q}, {3289, (3289 * 32768 + Q / 2) / Q}, {2642, (2642 * 32768 + Q / 2) / Q}, {630, (630 * 32768 + Q / 2) / Q}, {1897, (1897 * 32768 + Q / 2) / Q}, {848, (848 * 32768 + Q / 2) / Q}, {1062, (1062 * 32768 + Q / 2) / Q}, {1919, (1919 * 32768 + Q / 2) / Q}, {193, (193 * 32768 + Q / 2) / Q}, {797, (797 * 32768 + Q / 2) / Q},
    {2786, (2786 * 32768 + Q / 2) / Q}, {3260, (3260 * 32768 + Q / 2) / Q}, {569, (569 * 32768 + Q / 2) / Q}, {1746, (1746 * 32768 + Q / 2) / Q}, {296, (296 * 32768 + Q / 2) / Q}, {2447, (2447 * 32768 + Q / 2) / Q}, {1339, (1339 * 32768 + Q / 2) / Q}, {1476, (1476 * 32768 + Q / 2) / Q}, {3046, (3046 * 32768 + Q / 2) / Q}, {56, (56 * 32768 + Q / 2) / Q}, {2240, (2240 * 32768 + Q / 2) / Q}, {1333, (1333 * 32768 + Q / 2) / Q},
    {1426, (1426 * 32768 + Q / 2) / Q}, {2094, (2094 * 32768 + Q / 2) / Q}, {535, (535 * 32768 + Q / 2) / Q}, {2882, (2882 * 32768 + Q / 2) / Q}, {2393, (2393 * 32768 + Q / 2) / Q}, {2879, (2879 * 32768 + Q / 2) / Q}, {1974, (1974 * 32768 + Q / 2) / Q}, {821, (821 * 32768 + Q / 2) / Q}, {289, (289 * 32768 + Q / 2) / Q}, {331, (331 * 32768 + Q / 2) / Q}, {3253, (3253 * 32768 + Q / 2) / Q}, {1756, (1756 * 32768 + Q / 2) / Q},
    {1197, (1197 * 32768 + Q / 2) / Q}, {2304, (2304 * 32768 + Q / 2) / Q}, {2277, (2277 * 32768 + Q / 2) / Q}, {2055, (2055 * 32768 + Q / 2) / Q}, {650, (650 * 32768 + Q / 2) / Q}, {1977, (1977 * 32768 + Q / 2) / Q}, {2513, (2513 * 32768 + Q / 2) / Q}, {632, (632 * 32768 + Q / 2) / Q}, {2865, (2865 * 32768 + Q / 2) / Q}, {33, (33 * 32768 + Q / 2) / Q}, {1320, (1320 * 32768 + Q / 2) / Q}, {1915, (1915 * 32768 + Q / 2) / Q},
    {2319, (2319 * 32768 + Q / 2) / Q}, {1435, (1435 * 32768 + Q / 2) / Q}, {807, (807 * 32768 + Q / 2) / Q}, {452, (452 * 32768 + Q / 2) / Q}, {1438, (1438 * 32768 + Q / 2) / Q}, {2868, (2868 * 32768 + Q / 2) / Q}, {1534, (1534 * 32768 + Q / 2) / Q}, {2402, (2402 * 32768 + Q / 2) / Q}, {2647, (2647 * 32768 + Q / 2) / Q}, {2617, (2617 * 32768 + Q / 2) / Q}, {1481, (1481 * 32768 + Q / 2) / Q}, {648, (648 * 32768 + Q / 2) / Q},
    {2474, (2474 * 32768 + Q / 2) / Q}, {3110, (3110 * 32768 + Q / 2) / Q}, {1227, (1227 * 32768 + Q / 2) / Q}, {910, (910 * 32768 + Q / 2) / Q}, {17, (17 * 32768 + Q / 2) / Q}, {2761, (2761 * 32768 + Q / 2) / Q}, {583, (583 * 32768 + Q / 2) / Q}, {2649, (2649 * 32768 + Q / 2) / Q}, {1637, (1637 * 32768 + Q / 2) / Q}, {723, (723 * 32768 + Q / 2) / Q}, {2288, (2288 * 32768 + Q / 2) / Q}, {1100, (1100 * 32768 + Q / 2) / Q},
    {1409, (1409 * 32768 + Q / 2) / Q}, {2662, (2662 * 32768 + Q / 2) / Q}, {3281, (3281 * 32768 + Q / 2) / Q}, {233, (233 * 32768 + Q / 2) / Q}, {756, (756 * 32768 + Q / 2) / Q}, {2156, (2156 * 32768 + Q / 2) / Q}, {3015, (3015 * 32768 + Q / 2) / Q}, {3050, (3050 * 32768 + Q / 2) / Q}, {1703, (1703 * 32768 + Q / 2) / Q}, {1651, (1651 * 32768 + Q / 2) / Q}, {2789, (2789 * 32768 + Q / 2) / Q}, {1789, (1789 * 32768 + Q / 2) / Q},
    {1847, (1847 * 32768 + Q / 2) / Q}, {952, (952 * 32768 + Q / 2) / Q}, {1461, (1461 * 32768 + Q / 2) / Q}, {2687, (2687 * 32768 + Q / 2) / Q}, {939, (939 * 32768 + Q / 2) / Q}, {2308, (2308 * 32768 + Q / 2) / Q}, {2437, (2437 * 32768 + Q / 2) / Q}, {2388, (2388 * 32768 + Q / 2) / Q}, {733, (733 * 32768 + Q / 2) / Q}, {2337, (2337 * 32768 + Q / 2) / Q}, {268, (268 * 32768 + Q / 2) / Q}, {641, (641 * 32768 + Q / 2) / Q},
    {1584, (1584 * 32768 + Q / 2) / Q}, {2298, (2298 * 32768 + Q / 2) / Q}, {2037, (2037 * 32768 + Q / 2) / Q}, {3220, (3220 * 32768 + Q / 2) / Q}, {375, (375 * 32768 + Q / 2) / Q}, {2549, (2549 * 32768 + Q / 2) / Q}, {2090, (2090 * 32768 + Q / 2) / Q}, {1645, (1645 * 32768 + Q / 2) / Q}, {1063, (1063 * 32768 + Q / 2) / Q}, {319, (319 * 32768 + Q / 2) / Q}, {2773, (2773 * 32768 + Q / 2) / Q}, {757, (757 * 32768 + Q / 2) / Q},
    {2099, (2099 * 32768 + Q / 2) / Q}, {561, (561 * 32768 + Q / 2) / Q}, {2466, (2466 * 32768 + Q / 2) / Q}, {2594, (2594 * 32768 + Q / 2) / Q}, {2804, (2804 * 32768 + Q / 2) / Q}, {1092, (1092 * 32768 + Q / 2) / Q}, {403, (403 * 32768 + Q / 2) / Q}, {1026, (1026 * 32768 + Q / 2) / Q}, {1143, (1143 * 32768 + Q / 2) / Q}, {2150, (2150 * 32768 + Q / 2) / Q}, {2775, (2775 * 32768 + Q / 2) / Q}, {886, (886 * 32768 + Q / 2) / Q},
    {1722, (1722 * 32768 + Q / 2) / Q}, {1212, (1212 * 32768 + Q / 2) / Q}, {1874, (1874 * 32768 + Q / 2) / Q}, {1029, (1029 * 32768 + Q / 2) / Q}, {2110, (2110 * 32768 + Q / 2) / Q}, {2935, (2935 * 32768 + Q / 2) / Q}, {885, (885 * 32768 + Q / 2) / Q}, {2154, (2154 * 32768 + Q / 2) / Q},
};
static inline __attribute__((always_inline)) void encode(uint8_t *bytes, const int16_t *x, int d) {
  for (int i = 0; i < 256; i += 8) {
    uint32_t held = 0;
    for (int j = 0, bits = 0; j < 8; j++) {
      held |= ((uint32_t)x[i + j] & ((1u << d) - 1)) << bits;
      for (bits += d; bits >= 8; bits -= 8, held >>= 8)
        *bytes++ = (uint8_t)held;
    }
  }
}
static inline __attribute__((always_inline)) void decode(int16_t *x, const uint8_t *bytes, int d) {
  for (int i = 0; i < 256; i += 8) {
    uint32_t held = 0;
    for (int j = 0, bits = 0; j < 8; j++, bits -= d, held >>= d) {
      for (; bits < d; bits += 8)
        held |= (uint32_t)*bytes++ << bits;
      x[i + j] = (int16_t)(held & ((1u << d) - 1));
    }
  }
}
static inline __attribute__((always_inline)) int16_t compress(int x, int d) {
  uint32_t n = ((uint32_t)canonical((int16_t)x) << d) + Q / 2;
  return (int16_t)(((uint64_t)n * 10321340 >> 35) & ((1u << d) - 1));
}
static inline __attribute__((always_inline)) int16_t decompress(int16_t y, int d) { return (int16_t)((y * Q + (1 << (d - 1))) >> d); }
size_t fastpq_kem_sample_portable(kem_poly *a, const uint8_t *bytes, size_t blocks, size_t count) {
  for (size_t left = 56 * blocks; left > 0 && count < 256; left--, bytes += 3) {
    int16_t d1 = (int16_t)(bytes[0] | (bytes[1] & 15) << 8), d2 = (int16_t)(bytes[1] >> 4 | bytes[2] << 4);
    a->c[count] = d1;
    count += d1 < Q;
    a->c[count] = d2;
    count += d2 < Q;
  }
  return count < 256 ? count : 256;
}
static inline __attribute__((always_inline)) void cbd(kem_poly * f, const uint8_t *bytes, int eta) {
  const uint32_t lowest = eta == 2 ? 0x5555 : 0x249249, field = (1u << eta) - 1;
  for (int i = 0; i < 256; i += 4, bytes += eta) {
    uint32_t bits = bytes[0] | (uint32_t)bytes[1] << 8 | (eta == 3 ? (uint32_t)bytes[2] << 16 : 0), sums = 0;
    for (int j = 0; j < eta; j++)
      sums += bits >> j & lowest;
    for (int j = 0; j < 4; j++, sums >>= 2 * eta)
      f->c[i + j] = (int16_t)((int)(sums & field) - (int)(sums >> eta & field));
  }
}
static void forward(int16_t *x) {
  for (int len = 128, i = 1; len >= 2; len /= 2)
    for (int start = 0; start < 256; start += 2 * len, i++)
      for (int j = start; j < start + len; j++) {
        int16_t t = times(x[j + len], zeta[i]);
        x[j + len] = (int16_t)(x[j] - t);
        x[j] = (int16_t)(x[j] + t);
      }
  for (int i = 0; i < 256; i++)
    x[i] = reduce(x[i]);
}
static void inverse(int16_t *x) {
  for (int len = 2, i = 127; len <= 128; len *= 2) {
    for (int start = 0; start < 256; start += 2 * len, i--)
      for (int j = start; j < start + len; j++) {
        int16_t t = x[j];
        x[j] = (int16_t)(t + x[j + len]);
        x[j + len] = times((int16_t)(x[j + len] - t), zeta[i]);
      }
    for (int j = 0; len == 8 && j < 256; j++)
      x[j] = reduce(x[j]);
  }
  for (int j = 0; j < 256; j++)
    x[j] = times(x[j], (known){3303, (3303 * 32768 + Q / 2) / Q});
}
void fastpq_kem_prepare_portable(kem_factor * b, const kem_poly *a) {
  for (int i = 0; i < 256; i++)
    b->c[i] = reduce(a->c[i]);
  for (int i = 0; i < 128; i += 2) {
    b->c[256 + i] = times(b->c[2 * i + 1], zeta[64 + i / 2]);
    b->c[257 + i] = (int16_t)-times(b->c[2 * i + 3], zeta[64 + i / 2]);
  }
}
static inline __attribute__((always_inline)) void row(int16_t * w, const kem_poly *a, int stride, const kem_factor *b, int k) {
  for (int j = 0; j < 128; j++) {
    int32_t even = 0, odd = 0;
    for (int i = 0; i < k; i++) {
      const int16_t *x = a[i * stride].c + 2 * j, *y = b[i].c + 2 * j;
      even += x[0] * y[0] + x[1] * b[i].c[256 + j];
      odd += x[0] * y[1] + x[1] * y[0];
    }
    w[2 * j] = narrow(even);
    w[2 * j + 1] = narrow(odd);
  }
}
void fastpq_kem_pack12_portable(uint8_t bytes[384], const kem_poly *a) {
  int16_t x[256];
  for (int i = 0; i < 256; i++)
    x[i] = canonical(a->c[i]);
  encode(bytes, x, 12);
}
size_t fastpq_kem_unpack12_portable(kem_poly *a, const uint8_t bytes[384]) {
  unsigned above = 0;
  decode(a->c, bytes, 12);
  for (int i = 0; i < 256; i++)
    above |= (unsigned)(Q - 1 - a->c[i]) >> opaque(31);
  return above;
}
void fastpq_kem_noise_ntt2_portable(kem_poly * a, const uint8_t *bytes, kem_poly *tmp) { (void)tmp, cbd(a, bytes, 2); forward(a->c); } void fastpq_kem_noise_prepare2_portable(kem_factor * b, const uint8_t *bytes, kem_poly *tmp) { fastpq_kem_noise_ntt2_portable(tmp, bytes, 0); fastpq_kem_prepare_portable(b, tmp); }
void fastpq_kem_noise_ntt3_portable(kem_poly * a, const uint8_t *bytes, kem_poly *tmp) { (void)tmp, cbd(a, bytes, 3); forward(a->c); } void fastpq_kem_noise_prepare3_portable(kem_factor * b, const uint8_t *bytes, kem_poly *tmp) { fastpq_kem_noise_ntt3_portable(tmp, bytes, 0); fastpq_kem_prepare_portable(b, tmp); }
void fastpq_kem_expand_prepare10_portable(kem_factor * b, const uint8_t *bytes, kem_poly *tmp) { decode(tmp->c, bytes, 10); for (int i = 0; i < 256; i++) tmp->c[i] = decompress(tmp->c[i], 10); forward(tmp->c); fastpq_kem_prepare_portable(b, tmp); }
void fastpq_kem_expand_prepare11_portable(kem_factor * b, const uint8_t *bytes, kem_poly *tmp) { decode(tmp->c, bytes, 11); for (int i = 0; i < 256; i++) tmp->c[i] = decompress(tmp->c[i], 11); forward(tmp->c); fastpq_kem_prepare_portable(b, tmp); }
static inline __attribute__((always_inline)) void encrypt(uint8_t *bytes, const kem_poly *a, const kem_factor *b, const uint8_t *noise, const uint8_t *m, kem_poly *tmp,
                    int k, int d) {
  int16_t *w = tmp[0].c, *e = tmp[1].c;
  row(w, a, 1, b, k);
  inverse(w);
  cbd(tmp + 1, noise, 2);
  for (int i = 0; i < 256; i++)
    w[i] = compress(w[i] + e[i] + (m ? -(m[i / 8] >> i % 8 & opaque(1)) & (Q + 1) / 2 : 0), d);
  encode(bytes, w, d);
}
static inline __attribute__((always_inline)) uint64_t word(const uint8_t *p) {
  uint64_t w;
  memcpy(&w, p, 8);
  return w;
}
void fastpq_kem_key_row2_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e) { int16_t x[256]; row(x, a, 2, b, 2); for (int i = 0; i < 256; i++) x[i] = canonical((int16_t)(x[i] + e->c[i])); encode(bytes, x, 12); } void fastpq_kem_encrypt_u2_portable(uint8_t * bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp) { encrypt(bytes, a, b, noise, 0, tmp, 2, 10); } void fastpq_kem_encrypt_v2_portable(uint8_t * bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp) { encrypt(bytes, a, b, noise, m, tmp, 2, 4); } void fastpq_kem_decrypt2_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp) { int16_t *w = tmp[0].c, *x = tmp[1].c; row(w, a, 1, b, 2); inverse(w); decode(x, v, 4); for (int i = 0; i < 256; i++) x[i] = compress(decompress(x[i], 4) - w[i], 1); encode(m, x, 1); } void fastpq_kem_select2_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2) { uint64_t differ = 0; for (int i = 0; i < 32 * (10 * 2 + 4); i += 8) differ |= word(c + i) ^ word(c2 + i); differ = -(-(uint64_t)(uint32_t)(differ | differ >> 32) >> opaque(63)); __asm__("" : "+r"(differ)); for (int i = 0; i < 32; i += 8) { uint64_t w = (word(key + i) & ~differ) | (word(other + i) & differ); memcpy(out + i, &w, 8); } }
void fastpq_kem_key_row3_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e) { int16_t x[256]; row(x, a, 3, b, 3); for (int i = 0; i < 256; i++) x[i] = canonical((int16_t)(x[i] + e->c[i])); encode(bytes, x, 12); } void fastpq_kem_encrypt_u3_portable(uint8_t * bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp) { encrypt(bytes, a, b, noise, 0, tmp, 3, 10); } void fastpq_kem_encrypt_v3_portable(uint8_t * bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp) { encrypt(bytes, a, b, noise, m, tmp, 3, 4); } void fastpq_kem_decrypt3_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp) { int16_t *w = tmp[0].c, *x = tmp[1].c; row(w, a, 1, b, 3); inverse(w); decode(x, v, 4); for (int i = 0; i < 256; i++) x[i] = compress(decompress(x[i], 4) - w[i], 1); encode(m, x, 1); } void fastpq_kem_select3_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2) { uint64_t differ = 0; for (int i = 0; i < 32 * (10 * 3 + 4); i += 8) differ |= word(c + i) ^ word(c2 + i); differ = -(-(uint64_t)(uint32_t)(differ | differ >> 32) >> opaque(63)); __asm__("" : "+r"(differ)); for (int i = 0; i < 32; i += 8) { uint64_t w = (word(key + i) & ~differ) | (word(other + i) & differ); memcpy(out + i, &w, 8); } }
void fastpq_kem_key_row4_portable(uint8_t bytes[384], const kem_poly *a, const kem_factor *b, const kem_poly *e) { int16_t x[256]; row(x, a, 4, b, 4); for (int i = 0; i < 256; i++) x[i] = canonical((int16_t)(x[i] + e->c[i])); encode(bytes, x, 12); } void fastpq_kem_encrypt_u4_portable(uint8_t * bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], kem_poly *tmp) { encrypt(bytes, a, b, noise, 0, tmp, 4, 11); } void fastpq_kem_encrypt_v4_portable(uint8_t * bytes, const kem_poly *a, const kem_factor *b, const uint8_t noise[128], const uint8_t m[32], kem_poly *tmp) { encrypt(bytes, a, b, noise, m, tmp, 4, 5); } void fastpq_kem_decrypt4_portable(uint8_t m[32], const kem_poly *a, const kem_factor *b, const uint8_t *v, kem_poly *tmp) { int16_t *w = tmp[0].c, *x = tmp[1].c; row(w, a, 1, b, 4); inverse(w); decode(x, v, 5); for (int i = 0; i < 256; i++) x[i] = compress(decompress(x[i], 5) - w[i], 1); encode(m, x, 1); } void fastpq_kem_select4_portable(uint8_t out[32], const uint8_t key[32], const uint8_t other[32], const uint8_t *c, const uint8_t *c2) { uint64_t differ = 0; for (int i = 0; i < 32 * (11 * 4 + 5); i += 8) differ |= word(c + i) ^ word(c2 + i); differ = -(-(uint64_t)(uint32_t)(differ | differ >> 32) >> opaque(63)); __asm__("" : "+r"(differ)); for (int i = 0; i < 32; i += 8) { uint64_t w = (word(key + i) & ~differ) | (word(other + i) & differ); memcpy(out + i, &w, 8); } }
