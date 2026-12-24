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

static inline __attribute__((always_inline)) uint64_t rotate(uint64_t x, int n) { return x << n | x >> (-n & 63); }
static inline __attribute__((always_inline)) uint64_t word_at(const uint8_t *p) {
  uint64_t w = 0;
  for (int i = 0; i < 8; i++)
    w |= (uint64_t)p[i] << 8 * i;
  return w;
}
static inline __attribute__((always_inline)) void round_(uint64_t b[25], const uint64_t a[25], uint64_t constant) {
  static const int8_t offset[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14};
  uint64_t c[5], d[5], r[5];
  for (int x = 0; x < 5; x++)
    c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
  for (int x = 0; x < 5; x++)
    d[x] = c[(x + 4) % 5] ^ rotate(c[(x + 1) % 5], 1);
  for (int y = 0; y < 5; y++) {
    for (int x = 0; x < 5; x++) {
      int from = (x + 3 * y) % 5;
      r[x] = rotate(a[from + 5 * x] ^ d[from], offset[from + 5 * x]);
    }
    for (int x = 0; x < 5; x++)
      b[x + 5 * y] = r[x] ^ (~r[(x + 1) % 5] & r[(x + 2) % 5]);
  }
  b[0] ^= constant;
}
void fastpq_keccak_one_portable(uint64_t s[25]) {
  static const uint64_t constant[24] = {
      0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
      0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
      0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
      0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
      0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
  };
  uint64_t t[25];
  for (int i = 0; i < 24; i += 2) {
    round_(t, s, constant[i]);
    round_(s, t, constant[i + 1]);
  }
}
static inline __attribute__((always_inline)) void absorb(uint64_t s[25], const uint8_t *in, size_t count, int words) {
  uint64_t a[25];
  memcpy(a, s, sizeof a);
  for (; count > 0; count--) {
    for (int i = 0; i < words; i++, in += 8)
      a[i] ^= word_at(in);
    fastpq_keccak_one_portable(a);
  }
  memcpy(s, a, sizeof a);
  memset(a, 0, sizeof a);
  __asm__ volatile("" : : "r"(a) : "memory");
  return;
}
void fastpq_keccak_one136_portable(uint64_t s[25], const uint8_t *in, size_t count) { absorb(s, in, count, 17); }
void fastpq_keccak_one168_portable(uint64_t s[25], const uint8_t *in, size_t count) { absorb(s, in, count, 21); }
