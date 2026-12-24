#include "prog.h"
#include <limits.h>
#if !defined(__x86_64__) && !defined(__aarch64__) && !defined(PROG_ANY_TARGET)
#error "On other targets compilers were seen to branch on secrets. Define PROG_ANY_TARGET to build all the same."
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
typedef char prog_int_has_32_bits[INT_MAX == 2147483647 ? 1 : -1];

/* Value barriers: the compiler learns nothing of the value that passes. They are a best effort; timing is tested on each binary. */
#if defined(__GNUC__)
static inline uint32_t hide32(uint32_t x) { __asm__("" : "+r"(x)); return x; }
static inline uint64_t hide64(uint64_t x) { __asm__("" : "+r"(x)); return x; }
static inline void wipe(void *p, uint64_t n) { __builtin_memset(p, 0, n); __asm__ __volatile__("" : : "r"(p) : "memory"); }
static inline void settle(const void *p, const void *q) { __asm__ __volatile__("" : : "r"(p), "r"(q) : "memory"); }
#define PROG_APART __attribute__((noinline))
#else
static inline void settle(const void *p, const void *q) { (void)p; (void)q; }
#define PROG_APART
static inline uint32_t hide32(uint32_t x) { volatile uint32_t y = x; return y; }
static inline uint64_t hide64(uint64_t x) { volatile uint64_t y = x; return y; }
static inline void wipe(void *p, uint64_t n) { volatile uint8_t *q = p; for (uint64_t i = 0; i < n; i++) q[i] = 0; }
#endif
static PROG_APART void burn(uint64_t n) { uint8_t stack[n]; wipe(stack, n); }
static inline uint32_t ct_lt32(uint32_t a, uint32_t b) { return hide32((uint32_t)(hide64((uint64_t)a - b) >> 63)); }
static inline uint32_t ct_eq32(uint32_t a, uint32_t b) { return hide32((uint32_t)(hide64((uint64_t)(a ^ b) - 1) >> 63)); }
static inline uint32_t ct_lt64(uint64_t a, uint64_t b) { return hide32((uint32_t)(hide64(a ^ ((a ^ b) | ((a - b) ^ a))) >> 63)); }
static inline uint32_t ct_eq64(uint64_t a, uint64_t b) { return hide32((uint32_t)(hide64(~(a ^ b) & ((a ^ b) - 1)) >> 63)); }
static inline uint32_t ct_le32(uint32_t a, uint32_t b) { return hide32(ct_lt32(b, a) ^ 1); }
static inline uint32_t ct_ne32(uint32_t a, uint32_t b) { return hide32(ct_eq32(a, b) ^ 1); }
static inline uint32_t ct_le64(uint64_t a, uint64_t b) { return hide32(ct_lt64(b, a) ^ 1); }
static inline uint32_t ct_ne64(uint64_t a, uint64_t b) { return hide32(ct_eq64(a, b) ^ 1); }
/* a if c = 1, b if c = 0 */
static inline uint32_t ct_sel32(uint64_t c, uint32_t a, uint32_t b) { return b ^ (hide32(0 - (uint32_t)c) & (a ^ b)); }
static inline uint64_t ct_sel64(uint64_t c, uint64_t a, uint64_t b) { return b ^ (hide64(0 - c) & (a ^ b)); }
static inline uint8_t mulhi8(uint8_t a, uint8_t b) { return (uint8_t)(((uint32_t)a * b) >> 8); }
static inline uint16_t mulhi16(uint16_t a, uint16_t b) { return (uint16_t)(((uint32_t)a * b) >> 16); }
static inline uint32_t mulhi32(uint32_t a, uint32_t b) { return (uint32_t)(((uint64_t)a * b) >> 32); }
#if defined(__SIZEOF_INT128__) && !defined(PROG_NO_INT128)
__extension__ typedef unsigned __int128 prog_u128;
static inline uint64_t mulhi64(uint64_t a, uint64_t b) { return (uint64_t)(((prog_u128)a * b) >> 64); }
#else
static inline uint64_t mulhi64_mid(uint64_t a, uint64_t b) { return (a >> 32) * (uint32_t)b + (((uint64_t)(uint32_t)a * (uint32_t)b) >> 32); }
static inline uint64_t mulhi64(uint64_t a, uint64_t b) { return (a >> 32) * (b >> 32) + (mulhi64_mid(a, b) >> 32) + (((uint32_t)a * (b >> 32) + (uint32_t)mulhi64_mid(a, b)) >> 32); }
#endif
static inline uint8_t rotl8(uint8_t x, uint64_t n) { return (uint8_t)(((uint32_t)x << n) | ((uint32_t)x >> (8 - n))); }
static inline uint16_t rotl16(uint16_t x, uint64_t n) { return (uint16_t)(((uint32_t)x << n) | ((uint32_t)x >> (16 - n))); }
static inline uint32_t rotl32(uint32_t x, uint64_t n) { return (x << n) | (x >> ((32 - n) & 31)); }
static inline uint64_t rotl64(uint64_t x, uint64_t n) { return (x << n) | (x >> ((64 - n) & 63)); }

static inline void patch(uint8_t *restrict dst, const uint8_t *src, uint64_t n) { for (uint64_t i = 0; i < n; i++) dst[i] = src[i]; }
static inline void reveal(const prog_io *io, uint8_t *dst, const uint8_t *src, uint64_t n) {
  patch(dst, src, n);
  io->reveal(io->ctx, dst, n);
}
static inline int commit(const prog_io *io, uint8_t *pub, uint64_t pub_len, const uint8_t *sec, uint64_t sec_len) {
  settle(pub, sec);
  return io->commit(io->ctx, pub, pub_len, sec, sec_len);
}
static inline void reveal32(const prog_io *io, uint32_t *restrict dst, const uint32_t *src, uint64_t n) {
  for (uint64_t i = 0; i < n; i++) dst[i] = src[i];
  io->reveal32(io->ctx, dst, n);
}
static inline uint64_t reveal64(const prog_io *io, uint64_t x) {
  uint8_t b[8];
  for (int i = 0; i < 8; i++) b[i] = (uint8_t)(x >> (8 * i));
  io->reveal(io->ctx, b, 8);
  x = 0;
  for (int i = 0; i < 8; i++) x |= (uint64_t)b[i] << (8 * i);
  return x;
}

static const uint64_t p_keccak_rc[24] = {
  1, 32898, UINT64_C(0x800000000000808a), UINT64_C(0x8000000080008000),
  32907, 0x80000001u, UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008009),
  138, 136, 0x80008009u, 0x8000000au,
  0x8000808bu, UINT64_C(0x800000000000008b), UINT64_C(0x8000000000008089), UINT64_C(0x8000000000008003),
  UINT64_C(0x8000000000008002), UINT64_C(0x8000000000000080), 32778, UINT64_C(0x800000008000000a),
  UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008080), 0x80000001u, UINT64_C(0x8000000080008008)
};

static const uint64_t p_cshake_start[25] = {
  UINT64_C(0x82e75e2677fad95), UINT64_C(0xfebf5b542a65a920), UINT64_C(0x611ccf0f188ccf83), UINT64_C(0xfc4521529eaf929f),
  UINT64_C(0xf28ee18c5c205d01), UINT64_C(0x14519f9e2e686d0e), UINT64_C(0x65c50d03e117c541), UINT64_C(0x45eda1eb6bae853a),
  UINT64_C(0x6e1d75c95f1e2c4d), UINT64_C(0xb71af468fc2a9d74), UINT64_C(0x65f004bf0034de27), UINT64_C(0x6775af5562608808),
  UINT64_C(0xce8f61c524223c89), UINT64_C(0xe1b69e2feb5bc8fc), UINT64_C(0xb0e2d7f592bbc81e), UINT64_C(0x4619666ea14d9b36),
  UINT64_C(0x2b7b323b5b4b0bf3), UINT64_C(0x98e053c3988cbbd4), UINT64_C(0x8ccf15c5b2d10d0a), UINT64_C(0xe730c63905872c9b),
  UINT64_C(0xf509673ea51bbdda), UINT64_C(0xfa7187a6215f536d), UINT64_C(0xac78501e36c28eb6), UINT64_C(0x786742612239828f),
  UINT64_C(0x80e1d9baf10a10aa)
};

static const uint32_t p_zetas[256] = {
  1, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987, 7778734, 3542485, 2682288, 2129892,
  3764867, 7375178, 557458, 7159240, 5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
  5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733, 3602218, 3182878, 2740543, 4793971,
  5269599, 2101410, 3704823, 1159875, 394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
  3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364, 5483103, 3192354, 556856, 3870317,
  2917338, 1853806, 3345963, 1858416, 3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
  2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088, 1528066, 482649, 1148858, 5418153,
  7814814, 169688, 2462444, 5046034, 4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
  5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354, 7062739, 2461387, 3035980, 621164,
  3901472, 7153756, 2925816, 3374250, 1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
  348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507, 1753, 6444997, 5720892, 6924527,
  2660408, 6600190, 8321269, 2772600, 1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
  8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952, 6695264, 4969849, 2678278, 4611469,
  4829411, 635956, 8129971, 5925040, 4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
  3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000, 2998219, 141835, 8291116, 2513018,
  7025525, 613238, 7070156, 6161950, 7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
  6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006, 6903432, 1994046, 2491325, 6987258,
  507927, 7192532, 7655613, 6545891, 5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
  3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144, 3994671, 8368538, 7009900, 3020393,
  3363542, 214880, 545376, 7609976, 3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
  6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710, 8077412, 3531229, 4405932, 4606686,
  1900052, 7598542, 1054478, 7648983
};

static inline uint64_t p_j_code(uint64_t k, const uint8_t *s, uint64_t s_len) {
  return s[2 * k] + (uint64_t)256 * s[2 * k + 1];
}

static uint64_t p_r_shape(uint64_t n, const uint8_t *s, uint64_t s_len) {
  uint64_t c = p_j_code(n, s, s_len);
  uint64_t ok = 1024 <= c && c < 1048;
  for (uint64_t k = 0, k_end = n; k < k_end; k++) {
    uint64_t a = p_j_code(k, s, s_len);
    uint64_t j_code_r = p_j_code(k + 1, s, s_len);
    ok = ok & (a < 1024) & (a < j_code_r);
    for (uint64_t u = 0, u_end = k; u < u_end; u++) {
      ok &= (s[2 * u] & 31) != (s[2 * k] & 31);
    }
  }
  return ok;
}

static inline uint32_t p_load32(const uint8_t s[4]) {
  return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
}

static uint64_t p_r_fit(const uint8_t h[4], const uint8_t *s, uint64_t s_len, const uint8_t *w, uint64_t w_len) {
  uint64_t ok = 192 < h[1] && (uint64_t)2 * h[1] < 384 + s_len && h[2] <= 128;
  for (uint64_t k = 0; k < s_len; k++) {
    ok &= s[k] < h[2];
    if (k != 0) {
      ok &= s[k - 1] < s[k];
    }
  }
  for (uint64_t k = 0, k_end = w_len >> 2; k < k_end; k++) {
    uint32_t load32_r = p_load32(w + 4 * k);
    ok &= load32_r < 8380417;
  }
  return ok;
}

static inline uint64_t p_j_ld3(const uint8_t s[3]) {
  return s[0] + ((uint64_t)s[1] << 8) + ((uint64_t)s[2] << 16);
}

static inline uint64_t p_load64(const uint8_t s[8]) {
  uint32_t load32_r = p_load32(s);
  uint32_t load32_r_2 = p_load32(s + 4);
  return load32_r + ((uint64_t)load32_r_2 << 32);
}

static uint64_t p_j_valid(uint64_t n, uint64_t p, const uint8_t *s, uint64_t s_len) {
  uint64_t ok = 1;
  if (p == 8380417) {
    for (uint64_t i = 0, i_end = n; i < i_end; i++) {
      uint64_t j_ld3_r = p_j_ld3(s + 3 * i);
      if (p <= j_ld3_r) {
        ok = 0;
      }
    }
  } else {
    for (uint64_t i = 0, i_end = n >> 1; i < i_end; i++) {
      uint64_t x = p_load64(s + 9 * i);
      if (p <= (x & UINT64_C(0x3ffffffff)) || p <= (x >> 34) + ((uint64_t)s[9 * i + 8] << 30)) {
        ok = 0;
      }
    }
    if ((n & 1) == 1) {
      uint64_t o = 9 * (n >> 1);
      uint32_t load32_r = p_load32(s + o);
      if (p <= load32_r + ((uint64_t)s[o + 4] << 32)) {
        ok = 0;
      }
    }
  }
  return ok;
}

static uint64_t p_r_sheet(const uint8_t *req, uint64_t req_len, const uint8_t *seen, uint64_t seen_len, const uint8_t *yp, uint64_t yp_len) {
  uint64_t r = 0;
  if ((req_len == 36 || req_len == 38 || req_len == 40) && yp_len == 16128) {
    uint64_t n = (req_len - 34) >> 1;
    uint64_t y = 2732 + 8192 * n;
    if (y <= seen_len && seen_len <= y + 128) {
      uint64_t a = p_r_shape(n, req + 32, 2 * n + 2);
      uint64_t b = p_r_fit(seen + 2600, seen + y, seen_len - y, seen + 2732, 8192 * n);
      uint64_t j_valid_r = p_j_valid(5376, 8380417, yp, yp_len);
      r = n * (a & b & j_valid_r);
    }
  }
  return r;
}

static void p_bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = b[i];
  }
}

static inline void p_sponge_xor(uint64_t p, uint64_t b, uint64_t a[restrict 25]) {
  a[p >> 3] ^= (uint64_t)(uint8_t)b << (8 * (p & 7));
}

static void p_keccak_f(uint64_t a[restrict 25]) {
  uint64_t a0 = a[0];
  uint64_t a1 = a[1];
  uint64_t a2 = a[2];
  uint64_t a3 = a[3];
  uint64_t a4 = a[4];
  uint64_t a5 = a[5];
  uint64_t a6 = a[6];
  uint64_t a7 = a[7];
  uint64_t a8 = a[8];
  uint64_t a9 = a[9];
  uint64_t a10 = a[10];
  uint64_t a11 = a[11];
  uint64_t a12 = a[12];
  uint64_t a13 = a[13];
  uint64_t a14 = a[14];
  uint64_t a15 = a[15];
  uint64_t a16 = a[16];
  uint64_t a17 = a[17];
  uint64_t a18 = a[18];
  uint64_t a19 = a[19];
  uint64_t a20 = a[20];
  uint64_t a21 = a[21];
  uint64_t a22 = a[22];
  uint64_t a23 = a[23];
  uint64_t a24 = a[24];
  for (uint64_t r = 0; r < 12; r++) {
    uint64_t c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
    uint64_t c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
    uint64_t c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
    uint64_t c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
    uint64_t c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
    uint64_t d0 = c4 ^ rotl64(c1, 1);
    uint64_t d1 = c0 ^ rotl64(c2, 1);
    uint64_t d2 = c1 ^ rotl64(c3, 1);
    uint64_t d3 = c2 ^ rotl64(c4, 1);
    uint64_t d4 = c3 ^ rotl64(c0, 1);
    uint64_t b0 = rotl64(a0 ^ d0, 0);
    uint64_t b1 = rotl64(a6 ^ d1, 44);
    uint64_t b2 = rotl64(a12 ^ d2, 43);
    uint64_t b3 = rotl64(a18 ^ d3, 21);
    uint64_t b4 = rotl64(a24 ^ d4, 14);
    uint64_t e0 = b0 ^ (~b1 & b2) ^ p_keccak_rc[2 * r];
    uint64_t e1 = b1 ^ (~b2 & b3);
    uint64_t e2 = b2 ^ (~b3 & b4);
    uint64_t e3 = b3 ^ (~b4 & b0);
    uint64_t e4 = b4 ^ (~b0 & b1);
    uint64_t b5 = rotl64(a3 ^ d3, 28);
    uint64_t b6 = rotl64(a9 ^ d4, 20);
    uint64_t b7 = rotl64(a10 ^ d0, 3);
    uint64_t b8 = rotl64(a16 ^ d1, 45);
    uint64_t b9 = rotl64(a22 ^ d2, 61);
    uint64_t e5 = b5 ^ (~b6 & b7);
    uint64_t e6 = b6 ^ (~b7 & b8);
    uint64_t e7 = b7 ^ (~b8 & b9);
    uint64_t e8 = b8 ^ (~b9 & b5);
    uint64_t e9 = b9 ^ (~b5 & b6);
    uint64_t b10 = rotl64(a1 ^ d1, 1);
    uint64_t b11 = rotl64(a7 ^ d2, 6);
    uint64_t b12 = rotl64(a13 ^ d3, 25);
    uint64_t b13 = rotl64(a19 ^ d4, 8);
    uint64_t b14 = rotl64(a20 ^ d0, 18);
    uint64_t e10 = b10 ^ (~b11 & b12);
    uint64_t e11 = b11 ^ (~b12 & b13);
    uint64_t e12 = b12 ^ (~b13 & b14);
    uint64_t e13 = b13 ^ (~b14 & b10);
    uint64_t e14 = b14 ^ (~b10 & b11);
    uint64_t b15 = rotl64(a4 ^ d4, 27);
    uint64_t b16 = rotl64(a5 ^ d0, 36);
    uint64_t b17 = rotl64(a11 ^ d1, 10);
    uint64_t b18 = rotl64(a17 ^ d2, 15);
    uint64_t b19 = rotl64(a23 ^ d3, 56);
    uint64_t e15 = b15 ^ (~b16 & b17);
    uint64_t e16 = b16 ^ (~b17 & b18);
    uint64_t e17 = b17 ^ (~b18 & b19);
    uint64_t e18 = b18 ^ (~b19 & b15);
    uint64_t e19 = b19 ^ (~b15 & b16);
    uint64_t b20 = rotl64(a2 ^ d2, 62);
    uint64_t b21 = rotl64(a8 ^ d3, 55);
    uint64_t b22 = rotl64(a14 ^ d4, 39);
    uint64_t b23 = rotl64(a15 ^ d0, 41);
    uint64_t b24 = rotl64(a21 ^ d1, 2);
    uint64_t e20 = b20 ^ (~b21 & b22);
    uint64_t e21 = b21 ^ (~b22 & b23);
    uint64_t e22 = b22 ^ (~b23 & b24);
    uint64_t e23 = b23 ^ (~b24 & b20);
    uint64_t e24 = b24 ^ (~b20 & b21);
    uint64_t cx0 = e0 ^ e5 ^ e10 ^ e15 ^ e20;
    uint64_t cx1 = e1 ^ e6 ^ e11 ^ e16 ^ e21;
    uint64_t cx2 = e2 ^ e7 ^ e12 ^ e17 ^ e22;
    uint64_t cx3 = e3 ^ e8 ^ e13 ^ e18 ^ e23;
    uint64_t cx4 = e4 ^ e9 ^ e14 ^ e19 ^ e24;
    uint64_t dx0 = cx4 ^ rotl64(cx1, 1);
    uint64_t dx1 = cx0 ^ rotl64(cx2, 1);
    uint64_t dx2 = cx1 ^ rotl64(cx3, 1);
    uint64_t dx3 = cx2 ^ rotl64(cx4, 1);
    uint64_t dx4 = cx3 ^ rotl64(cx0, 1);
    uint64_t bx0 = rotl64(e0 ^ dx0, 0);
    uint64_t bx1 = rotl64(e6 ^ dx1, 44);
    uint64_t bx2 = rotl64(e12 ^ dx2, 43);
    uint64_t bx3 = rotl64(e18 ^ dx3, 21);
    uint64_t bx4 = rotl64(e24 ^ dx4, 14);
    a0 = bx0 ^ (~bx1 & bx2) ^ p_keccak_rc[2 * r + 1];
    a1 = bx1 ^ (~bx2 & bx3);
    a2 = bx2 ^ (~bx3 & bx4);
    a3 = bx3 ^ (~bx4 & bx0);
    a4 = bx4 ^ (~bx0 & bx1);
    uint64_t bx5 = rotl64(e3 ^ dx3, 28);
    uint64_t bx6 = rotl64(e9 ^ dx4, 20);
    uint64_t bx7 = rotl64(e10 ^ dx0, 3);
    uint64_t bx8 = rotl64(e16 ^ dx1, 45);
    uint64_t bx9 = rotl64(e22 ^ dx2, 61);
    a5 = bx5 ^ (~bx6 & bx7);
    a6 = bx6 ^ (~bx7 & bx8);
    a7 = bx7 ^ (~bx8 & bx9);
    a8 = bx8 ^ (~bx9 & bx5);
    a9 = bx9 ^ (~bx5 & bx6);
    uint64_t bx10 = rotl64(e1 ^ dx1, 1);
    uint64_t bx11 = rotl64(e7 ^ dx2, 6);
    uint64_t bx12 = rotl64(e13 ^ dx3, 25);
    uint64_t bx13 = rotl64(e19 ^ dx4, 8);
    uint64_t bx14 = rotl64(e20 ^ dx0, 18);
    a10 = bx10 ^ (~bx11 & bx12);
    a11 = bx11 ^ (~bx12 & bx13);
    a12 = bx12 ^ (~bx13 & bx14);
    a13 = bx13 ^ (~bx14 & bx10);
    a14 = bx14 ^ (~bx10 & bx11);
    uint64_t bx15 = rotl64(e4 ^ dx4, 27);
    uint64_t bx16 = rotl64(e5 ^ dx0, 36);
    uint64_t bx17 = rotl64(e11 ^ dx1, 10);
    uint64_t bx18 = rotl64(e17 ^ dx2, 15);
    uint64_t bx19 = rotl64(e23 ^ dx3, 56);
    a15 = bx15 ^ (~bx16 & bx17);
    a16 = bx16 ^ (~bx17 & bx18);
    a17 = bx17 ^ (~bx18 & bx19);
    a18 = bx18 ^ (~bx19 & bx15);
    a19 = bx19 ^ (~bx15 & bx16);
    uint64_t bx20 = rotl64(e2 ^ dx2, 62);
    uint64_t bx21 = rotl64(e8 ^ dx3, 55);
    uint64_t bx22 = rotl64(e14 ^ dx4, 39);
    uint64_t bx23 = rotl64(e15 ^ dx0, 41);
    uint64_t bx24 = rotl64(e21 ^ dx1, 2);
    a20 = bx20 ^ (~bx21 & bx22);
    a21 = bx21 ^ (~bx22 & bx23);
    a22 = bx22 ^ (~bx23 & bx24);
    a23 = bx23 ^ (~bx24 & bx20);
    a24 = bx24 ^ (~bx20 & bx21);
  }
  a[0] = a0;
  a[1] = a1;
  a[2] = a2;
  a[3] = a3;
  a[4] = a4;
  a[5] = a5;
  a[6] = a6;
  a[7] = a7;
  a[8] = a8;
  a[9] = a9;
  a[10] = a10;
  a[11] = a11;
  a[12] = a12;
  a[13] = a13;
  a[14] = a14;
  a[15] = a15;
  a[16] = a16;
  a[17] = a17;
  a[18] = a18;
  a[19] = a19;
  a[20] = a20;
  a[21] = a21;
  a[22] = a22;
  a[23] = a23;
  a[24] = a24;
}

static uint64_t p_sponge_absorb(uint64_t p, uint64_t rate, uint64_t a[restrict 25], const uint8_t *m, uint64_t m_len) {
  uint64_t pos = p;
  for (uint64_t i = 0; i < m_len; i++) {
    p_sponge_xor(pos, m[i], a);
    pos += 1;
    if (pos == rate) {
      p_keccak_f(a);
      pos = 0;
    }
  }
  return pos;
}

static inline void p_store_lane(uint64_t v, uint8_t out[restrict 8]) {
  out[0] = (uint8_t)v;
  out[1] = (uint8_t)(v >> 8);
  out[2] = (uint8_t)(v >> 16);
  out[3] = (uint8_t)(v >> 24);
  out[4] = (uint8_t)(v >> 32);
  out[5] = (uint8_t)(v >> 40);
  out[6] = (uint8_t)(v >> 48);
  out[7] = (uint8_t)(v >> 56);
}

static void p_sponge_read(uint8_t *restrict out, uint64_t out_len, const uint64_t a[25]) {
  for (uint64_t i = 0, i_end = out_len >> 3; i < i_end; i++) {
    p_store_lane(a[i], out + 8 * i);
  }
  for (uint64_t j = out_len - (out_len & 7); j < out_len; j++) {
    out[j] = (uint8_t)(a[j >> 3] >> (8 * (j & 7)));
  }
}

static void p_sponge_squeeze(uint64_t p, uint64_t rate, uint64_t d, uint64_t a[restrict 25], uint8_t *restrict out, uint64_t out_len) {
  p_sponge_xor(p, d, a);
  p_sponge_xor(rate - 1, 128, a);
  uint64_t blocks = out_len / rate;
  for (uint64_t i = 0, i_end = blocks; i < i_end; i++) {
    p_keccak_f(a);
    p_sponge_read(out + rate * i, rate, a);
  }
  uint64_t rest = out_len % rate;
  if (rest != 0) {
    p_keccak_f(a);
    p_sponge_read(out + rate * blocks, rest, a);
  }
}

static void p_shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  p_sponge_squeeze(pos, 136, 31, state, out, out_len);
}

static void p_shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  p_sponge_squeeze(pos, 136, 31, state, out, out_len);
}

static void p_sponge_start(uint64_t a[restrict 25]) {
  for (uint64_t i = 0; i < 25; i++) {
    a[i] = p_cshake_start[i];
  }
}

static void p_cshake256_6(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, const uint8_t *m3, uint64_t m3_len, const uint8_t *m4, uint64_t m4_len, const uint8_t *m5, uint64_t m5_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  p_sponge_start(state);
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  pos = p_sponge_absorb(pos, 136, state, m2, m2_len);
  pos = p_sponge_absorb(pos, 136, state, m3, m3_len);
  pos = p_sponge_absorb(pos, 136, state, m4, m4_len);
  pos = p_sponge_absorb(pos, 136, state, m5, m5_len);
  p_sponge_squeeze(pos, 136, 4, state, out, out_len);
}

static void p_cshake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  p_sponge_start(state);
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  pos = p_sponge_absorb(pos, 136, state, m2, m2_len);
  p_sponge_squeeze(pos, 136, 4, state, out, out_len);
}

static void p_r_head(uint64_t n, uint8_t hd[restrict 512], const uint8_t *req, uint64_t req_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *seen, uint64_t seen_len) {
  uint8_t h[16] = {0};
  uint8_t t[64] = {0};
  uint64_t y = 2732 + 8192 * n;
  uint64_t w = seen_len - y;
  uint64_t f = (uint64_t)seen[2601] - 192;
  uint64_t a = seen[2600] < 2 * f + 1 ? 2 * f + 1 : seen[2600];
  uint64_t b = (w + seen[2603] + 1) >> 1;
  hd[0] = 1;
  hd[1] = seen[2600];
  hd[2] = (uint8_t)f;
  hd[3] = (uint8_t)(a < b ? b : a);
  hd[4] = (uint8_t)w;
  hd[5] = (uint8_t)n;
  hd[6] = req[32 + 2 * n];
  p_bcopy(hd + 8, 2 * n + 2, req + 32, 2 * n + 2);
  p_bcopy(hd + 16, 32, req, 32);
  p_bcopy(hd + 64, 64, seen + 2604, 64);
  p_bcopy(hd + 384, w, seen + y, w);
  p_shake256_1(seen, 2592, t, 64);
  p_shake256_2(t, 64, msg, msg_len, hd + 256, 64);
  h[0] = 67;
  h[3] = (uint8_t)(n + 1);
  p_cshake256_6(h, 3, seen + 2668, 64, h + 3, 1, req + 32, 2 * n + 2, req, 32, msg, msg_len, t, 64);
  p_bcopy(hd + 128, 64, t, 64);
  h[0] = 66;
  p_cshake256_3(h, 3, t, 64, h + 4, 12, hd + 192, 64);
}

static void p_bzero(uint8_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = 0;
  }
}

static inline uint64_t p_j_bit(uint64_t j, const uint8_t m[16]) {
  return ((uint64_t)m[j >> 3] >> (j & 7)) & 1;
}

static inline uint64_t p_r_slot(uint64_t a, uint64_t b) {
  return b - (a < b);
}

static uint64_t p_r_sumu(uint64_t i, uint8_t x[restrict 64], const uint8_t *sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint64_t all = 1;
  p_bzero(x, 64);
  for (uint64_t k = 0, k_end = hd[4]; k < k_end; k++) {
    uint64_t b = p_j_bit(hd[384 + k], hd + 16);
    if (k != i && b == 1) {
      uint64_t r_slot_r = p_r_slot(k, i);
      uint64_t y = 262144 * k + 118784 + 64 * r_slot_r;
      all &= sec[262144 * k + 9];
      for (uint64_t t = 0; t < 64; t++) {
        x[t] ^= sec[y + t];
      }
    }
  }
  return all;
}

static void p_j_move(uint64_t dst, uint64_t src, uint64_t n, uint8_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    a[dst + i] = a[src + i];
  }
}

static uint64_t p_r_marked(uint64_t i, uint8_t v[restrict 128], const uint8_t hd[512], const uint8_t a[16]) {
  uint64_t ok = 1;
  for (uint64_t k = 0, k_end = hd[4]; k < k_end; k++) {
    uint64_t j_bit_r = p_j_bit(hd[384 + k], a);
    uint8_t j_bit_r_2 = (uint8_t)j_bit_r;
    v[k] = j_bit_r_2;
  }
  for (uint64_t j = 0; j < 128; j++) {
    uint64_t j_bit_r_3 = p_j_bit(j, a);
    uint64_t hit = j_bit_r_3 ^ 1;
    for (uint64_t k = 0, k_end = hd[4]; k < k_end; k++) {
      hit |= hd[384 + k] == j && k != i;
    }
    ok &= hit;
  }
  return ok;
}

static uint64_t p_r_wide(uint64_t i, const uint8_t hd[512], const uint8_t m[128]) {
  uint64_t c = 0;
  uint64_t d = 0;
  for (uint64_t k = 0, k_end = hd[4]; k < k_end; k++) {
    if (k == i || m[k] == 1) {
      c += 1;
      uint64_t j_bit_r = p_j_bit(hd[384 + k], hd + 32);
      d += j_bit_r;
    }
  }
  return hd[3] <= c && hd[1] <= d;
}

static uint64_t p_r_covers(uint64_t i, const uint8_t hd[512], const uint8_t v[128], const uint8_t u[128]) {
  uint64_t all = 1;
  for (uint64_t k = 0, k_end = hd[4]; k < k_end; k++) {
    uint64_t b = p_j_bit(hd[384 + k], hd + 16);
    if (k != i && b == 1) {
      all = all & v[k] & u[k];
    }
  }
  return all;
}

static uint8_t p_same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  uint8_t d = 0;
  for (uint64_t i = 0; i < a_len; i++) {
    d |= (uint8_t)(a[i] ^ b[i]);
  }
  return (uint8_t)ct_eq32(d, 0);
}

static void p_cshake256_4(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, const uint8_t *m3, uint64_t m3_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  p_sponge_start(state);
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  pos = p_sponge_absorb(pos, 136, state, m2, m2_len);
  pos = p_sponge_absorb(pos, 136, state, m3, m3_len);
  p_sponge_squeeze(pos, 136, 4, state, out, out_len);
}

static uint8_t p_r_nil(const uint8_t *s, uint64_t s_len) {
  uint64_t d = 0;
  for (uint64_t i = 0; i < s_len; i++) {
    d |= s[i];
  }
  return (uint8_t)(d == 0);
}

static inline uint64_t p_j_bytes(uint64_t n, uint64_t p) {
  uint64_t r = 3 * n;
  if (p != 8380417) {
    r = 9 * (n >> 1) + 5 * (n & 1);
  }
  return r;
}

static void p_j_unpack(uint64_t p, uint64_t *restrict a, uint64_t a_len, const uint8_t *s, uint64_t s_len) {
  if (p == 8380417) {
    for (uint64_t i = 0; i < a_len; i++) {
      uint64_t j_ld3_r = p_j_ld3(s + 3 * i);
      a[i] = j_ld3_r;
    }
  } else {
    for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
      uint64_t x = p_load64(s + 9 * i);
      a[2 * i] = x & UINT64_C(0x3ffffffff);
      a[2 * i + 1] = (x >> 34) + ((uint64_t)s[9 * i + 8] << 30);
    }
    if ((a_len & 1) == 1) {
      uint64_t o = 9 * (a_len >> 1);
      uint32_t load32_r = p_load32(s + o);
      a[a_len - 1] = (load32_r + ((uint64_t)s[o + 4] << 32)) & UINT64_C(0x3ffffffff);
    }
  }
}

static inline void p_j_st8(uint64_t x, uint8_t s[restrict 8]) {
  s[0] = (uint8_t)(x >> 0);
  s[1] = (uint8_t)(x >> 8);
  s[2] = (uint8_t)(x >> 16);
  s[3] = (uint8_t)(x >> 24);
  s[4] = (uint8_t)(x >> 32);
  s[5] = (uint8_t)(x >> 40);
  s[6] = (uint8_t)(x >> 48);
  s[7] = (uint8_t)(x >> 56);
}

static void p_j_st(uint8_t *restrict s, uint64_t s_len, const uint64_t *a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    p_j_st8(a[i], s + 8 * i);
  }
}

static PROG_APART void p_j_unpackw(uint64_t p, uint8_t *restrict a, uint64_t a_len, const uint8_t *s, uint64_t s_len) {
  uint64_t t[512] = {0};
  uint64_t n = a_len >> 3;
  for (uint64_t b = 0, b_end = (n + 0x1ff) >> 9; b < b_end; b++) {
    uint64_t m = n - 512 * b < 512 ? n - 512 * b : 512;
    uint64_t j_bytes_r = p_j_bytes(512 * b, p);
    uint64_t j_bytes_r_2 = p_j_bytes(m, p);
    p_j_unpack(p, t, m, s + j_bytes_r, j_bytes_r_2);
    p_j_st(a + 4096 * b, 8 * m, t, m);
  }
}

static PROG_APART uint64_t p_r_unlock(uint64_t i, uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t x[64]) {
  uint8_t z[4224] = {0};
  uint8_t c[5] = {0};
  uint64_t r = 0;
  if (h[9] == 1) {
    uint64_t g = (uint64_t)hd[4] - 1;
    c[0] = 82;
    c[3] = hd[384 + i];
    c[4] = 2;
    p_cshake256_4(c, 3, x, 64, hd + 128, 64, c + 3, 2, z, 4096);
    c[1] = 1;
    p_cshake256_4(c, 3, x, 64, hd + 128, 64, c + 3, 2, z + 4096, 128);
    for (uint64_t k = 0, k_end = 32 * g + 109; k < k_end; k++) {
      z[k] ^= h[118784 + 64 * g + k];
    }
    r = p_r_nil(z, 64);
    if (r == 1) {
      p_bcopy(h + 2048, 64, x, 64);
      h[10] = 1;
      uint64_t j_valid_r = p_j_valid(10, UINT64_C(0x3cb0d0799), z + 64, 45);
      if (j_valid_r == 1) {
        p_j_unpackw(UINT64_C(0x3cb0d0799), h + 2560, 80, z + 64, 45);
        h[16] = 1;
        p_bcopy(h + 98304, 32 * g, z + 109, 32 * g);
      } else {
        h[5] = 1;
      }
    }
  }
  return r;
}

static void p_r_unsealed(uint64_t i, uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t *a, uint64_t a_len, const uint8_t su[64]) {
  uint8_t v[128] = {0};
  uint64_t go = 0;
  if (a_len == 16 || a_len == 80) {
    go = p_r_marked(i, v, hd, a);
    uint64_t r_wide_r = p_r_wide(i, hd, v);
    go &= r_wide_r == (a_len == 80);
  }
  if (go == 1 && a_len == 80) {
    uint64_t r_covers_r = p_r_covers(i, hd, v, h + 128);
    uint64_t same_r = p_same(a + 16, 64, su, 64);
    if (r_covers_r == 1 && same_r == 0) {
      go = 0;
    } else if (h[10] == 1) {
      go = p_same(a + 16, 64, h + 2048, 64);
    } else {
      go = p_r_unlock(i, h, hd, a + 16);
    }
  }
  if (go == 1) {
    for (uint64_t k = 0, k_end = hd[4]; k < k_end; k++) {
      h[256 + k] |= (uint8_t)(h[128 + k] & (v[k] ^ 1));
    }
  } else {
    h[5] = 1;
  }
}

static void p_r_second(uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t *a, uint64_t a_len) {
  uint64_t n = hd[5];
  uint64_t g = (uint64_t)hd[4] - 1;
  uint64_t ok = 0;
  if (a_len == 9 * n + 32 * g) {
    ok = p_j_valid(2 * n, UINT64_C(0x3cb0d0799), a, 9 * n);
  }
  if (ok == 1) {
    p_j_unpackw(UINT64_C(0x3cb0d0799), h + 2688, 16 * n, a, 9 * n);
    h[17] = 1;
    p_bcopy(h + 102400, 32 * g, a + 9 * n, 32 * g);
  } else {
    h[5] = 1;
  }
}

static inline uint64_t p_r_part(const uint8_t hd[512]) {
  uint64_t g = (uint64_t)hd[4] - 1 - hd[2];
  return 11 + 30 * g;
}

static inline uint64_t p_j_lenp(uint64_t n) {
  return 9 * (n >> 1) + 5 * (n & 1);
}

static inline uint64_t p_r_partat(uint64_t j, const uint8_t hd[512]) {
  uint64_t r_part_r = p_r_part(hd);
  uint64_t l = p_j_lenp(r_part_r);
  return l + (64 + l) * (j - 1);
}

static uint64_t p_r_lockat(uint64_t lk, uint64_t g, const uint8_t hd[512]) {
  uint64_t y = p_r_partat(hd[5], hd);
  for (uint64_t u = 0, u_end = g; u < u_end; u++) {
    y = y + 64 + 5376 * ((lk >> u) & 1);
  }
  return y;
}

static void p_r_third(uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t *a, uint64_t a_len) {
  uint64_t c = p_r_part(hd);
  uint64_t l = p_j_lenp(c);
  uint64_t m = p_r_lockat(h[3], (uint64_t)2 * hd[5], hd);
  uint64_t ok = 0;
  if (a_len == m) {
    ok = p_j_valid(c, UINT64_C(0x3cb0d0799), a, l);
  }
  if (ok == 1) {
    p_j_unpackw(UINT64_C(0x3cb0d0799), h + 4096, 8 * c, a, l);
    h[18] = 1;
    p_bcopy(h + 145920, m, a, a_len);
  } else {
    h[5] = 1;
  }
}

static void p_r_checked(uint64_t i, uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t *a, uint64_t a_len) {
  uint64_t j = h[4];
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    if (h[128 + u] == 1) {
      uint64_t r_slot_r = p_r_slot(i, u);
      uint64_t y = 32 * r_slot_r;
      uint64_t r_nil_r = p_r_nil(a + y, 32);
      if (r_nil_r == 1) {
        h[1024 + 128 * j + u] = 1;
      } else {
        h[640 + 128 * j + u] = 1;
      }
      p_bcopy(h + (106496 + 4096 * j + 32 * u), 32, a + y, 32);
    }
  }
}

static void p_j_ld(uint64_t *restrict a, uint64_t a_len, const uint8_t *s, uint64_t s_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    uint64_t load64_r = p_load64(s + 8 * i);
    a[i] = load64_r;
  }
}

static void p_j_six(uint64_t c, uint8_t b[restrict 52], const uint64_t x[10]) {
  b[0] = (uint8_t)c;
  for (uint64_t k = 0; k < 10; k++) {
    for (uint64_t i = 0; i < 5; i++) {
      b[1 + 5 * k + i] = (uint8_t)(x[k] >> (8 * i));
    }
  }
}

static void p_j_shut(uint64_t a, uint8_t *restrict s, uint64_t s_len, const uint64_t x[10]) {
  uint8_t b[52] = {0};
  uint8_t y[64] = {0};
  p_j_six(a, b, x);
  for (uint64_t c = 0; c < 268; c++) {
    if (64 * c < s_len) {
      b[0] = (uint8_t)(a - (c >> 8));
      b[51] = (uint8_t)(c & 0xff);
      p_shake256_1(b, 52, y, 64);
      for (uint64_t i = 0, i_end = s_len - 64 * c < 64 ? s_len - 64 * c : 64; i < i_end; i++) {
        s[64 * c + i] ^= y[i];
      }
    }
  }
}

static void p_r_content(uint64_t g, uint8_t h[restrict 262144], uint8_t t[restrict 5440]) {
  uint64_t key[10] = {0};
  p_j_ld(key, 10, h + (2112 + (uint64_t)80 * h[11]), 80);
  p_j_shut(254 - g, t, 5440, key);
  uint64_t j_valid_r = p_j_valid(1792, 8380417, t + 64, 5376);
  if (j_valid_r == 1) {
    p_j_unpackw(8380417, h + 131584, 14336, t + 64, 5376);
    h[12] = 1;
  } else {
    h[5] = 1;
  }
}

static PROG_APART void p_r_locked(uint64_t chalIx, uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t *a, uint64_t a_len) {
  uint8_t t[5440] = {0};
  uint64_t r_lockat_r = p_r_lockat(h[3], chalIx, hd);
  uint64_t y = 145920 + r_lockat_r;
  uint64_t ok = 0;
  if (a_len == 5440) {
    ok = p_same(a, 64, h + y, 64);
  }
  if (ok == 1) {
    p_bcopy(t, 5440, a, a_len);
    p_r_content(chalIx, h, t);
  } else {
    h[5] = 1;
  }
}

static void p_r_answer(uint64_t i, uint64_t chalIx, uint8_t h[restrict 262144], const uint8_t hd[512], const uint8_t *a, uint64_t a_len, const uint8_t su[64]) {
  uint64_t k = h[0];
  uint64_t g = (uint64_t)hd[4] - 1;
  h[0] = 0;
  if (a_len == 0) {
    if (k == 3 || k == 4) {
      p_j_move(128 * k, 128, 128, h, 262144);
    } else {
      h[6] = 1;
      if (k == 1) {
        h[7] = 1;
      }
    }
  } else if (k == 1) {
    if (a_len == 96 * g + 109) {
      p_bcopy(h + 118784, 96 * g + 109, a, a_len);
      h[9] = 1;
    } else {
      h[5] = 1;
    }
  } else if (k == 2) {
    p_r_unsealed(i, h, hd, a, a_len, su);
  } else if (k == 3) {
    p_r_second(h, hd, a, a_len);
  } else if (k == 4) {
    p_r_third(h, hd, a, a_len);
  } else if (k == 5) {
    if (a_len == 32 * g) {
      p_r_checked(i, h, hd, a, a_len);
    } else {
      h[5] = 1;
    }
  } else {
    p_r_locked(chalIx, h, hd, a, a_len);
  }
}

static void p_r_peel(uint64_t i, uint8_t *restrict sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint8_t x[64] = {0};
  if (sec[262144 * i + 9] == 1 && sec[262144 * i + 10] == 0 && sec[262144 * i + 5] == 0) {
    uint64_t all = p_r_sumu(i, x, sec, sec_len, hd);
    if (all == 1) {
      uint64_t r = p_r_unlock(i, sec + 262144 * i, hd, x);
    }
  }
}

static inline uint64_t p_r_size(uint64_t k, const uint8_t hd[512]) {
  uint64_t n = 1;
  if (k == 0) {
    n = 10;
  } else if (k == 1) {
    n = (uint64_t)2 * hd[5];
  }
  return n;
}

static inline uint64_t p_r_entat(uint64_t k) {
  uint64_t y = 2560 + 128 * k;
  if (2 <= k) {
    y = 30720 * k - 57344;
  }
  return y;
}

static inline uint64_t p_r_has(uint64_t k, uint64_t u, const uint8_t *sec, uint64_t sec_len) {
  return sec[262144 * u + 5] == 0 && sec[262144 * u + 16 + k] == 1;
}

static inline uint64_t p_j_step(uint64_t t) {
  uint32_t u = (uint32_t)(t & 0x3fffff);
  uint64_t v = (uint64_t)u * 1876823;
  uint32_t m = (uint32_t)(v & 0x3fffff);
  return (t + m * UINT64_C(0x3cb0d0799)) >> 22;
}

static inline uint64_t p_j_csub(uint64_t x, uint64_t p) {
  uint64_t c = x - p;
  return c + (p & (0 - (c >> 63)));
}

static inline uint64_t p_j_redc(uint64_t t0, uint64_t t1, uint64_t t2) {
  uint64_t j_step_r = p_j_step(t0);
  uint64_t a = j_step_r + t1;
  uint64_t j_step_r_2 = p_j_step(a);
  uint64_t j_csub_r = p_j_csub(j_step_r_2 + t2, UINT64_C(0x3cb0d0799));
  return j_csub_r;
}

static inline uint64_t p_j_montp(uint64_t a, uint64_t b) {
  uint32_t a0 = (uint32_t)(a & 0x3fffff);
  uint32_t a1 = (uint32_t)(a >> 22);
  uint32_t b0 = (uint32_t)(b & 0x3fffff);
  uint32_t b1 = (uint32_t)(b >> 22);
  uint64_t j_redc_r = p_j_redc((uint64_t)a0 * b0, (uint64_t)a0 * b1 + (uint64_t)a1 * b0, (uint64_t)a1 * b1);
  return j_redc_r;
}

static inline uint64_t p_j_up(uint64_t a, uint64_t p) {
  uint64_t r = a;
  if (p != 8380417) {
    r = p_j_montp(a, UINT64_C(0x20966d2a0));
  }
  return r;
}

static inline uint64_t p_j_sub(uint64_t a, uint64_t b, uint64_t p) {
  uint64_t j_csub_r = p_j_csub(a + p - b, p);
  return j_csub_r;
}

static inline uint32_t p_csub(uint32_t x) {
  uint32_t t = x - 8380417;
  return t + (((t >> 23) * 8396818) >> 9);
}

static inline uint32_t p_redq(uint64_t p) {
  uint32_t a = (uint32_t)(p >> 18);
  uint64_t m = (uint64_t)a * 0x100400e0;
  uint32_t h = (uint32_t)(m >> 33);
  uint32_t csub_r = p_csub((uint32_t)(p - (uint64_t)h * 8380417));
  return csub_r;
}

static inline uint32_t p_mulq(uint32_t a, uint32_t b) {
  uint64_t p = (uint64_t)a * b;
  uint32_t redq_r = p_redq(p);
  return redq_r;
}

static inline uint64_t p_j_mont(uint64_t a, uint64_t b, uint64_t p) {
  uint64_t r = 0;
  if (p == 8380417) {
    r = p_mulq((uint32_t)a, (uint32_t)b);
  } else {
    r = p_j_montp(a, b);
  }
  return r;
}

static uint64_t p_j_pow(uint64_t a, uint64_t e, uint64_t p) {
  uint64_t b = p_j_up(a, p);
  uint64_t r = p_j_up(1, p);
  for (uint64_t i = 0; i < 64; i++) {
    r = p_j_mont(r, r, p);
    if (((e >> (63 - i)) & 1) == 1) {
      r = p_j_mont(r, b, p);
    }
  }
  uint64_t j_mont_r = p_j_mont(r, 1, p);
  return j_mont_r;
}

static uint64_t p_j_inv(uint64_t a, uint64_t p) {
  uint64_t j_pow_r = p_j_pow(a, p - 2, p);
  return j_pow_r;
}

static void p_j_binv(uint64_t p, uint64_t *restrict a, uint64_t a_len, uint64_t *restrict t, uint64_t t_len) {
  uint64_t r = p_j_up(1, p);
  for (uint64_t k = 0; k < a_len; k++) {
    t[k] = r;
    r = p_j_mont(r, a[k], p);
  }
  uint64_t j_inv_r = p_j_inv(r, p);
  r = p_j_up(j_inv_r, p);
  for (uint64_t j = 0; j < a_len; j++) {
    uint64_t k_2 = a_len - 1 - j;
    uint64_t x = a[k_2];
    uint64_t j_mont_r = p_j_mont(r, t[k_2], p);
    a[k_2] = j_mont_r;
    r = p_j_mont(r, x, p);
  }
}

static void p_j_dens(uint64_t p, uint64_t *restrict d, uint64_t d_len, uint64_t *restrict t, uint64_t t_len, const uint64_t *x, uint64_t x_len) {
  for (uint64_t k = 0; k < x_len; k++) {
    uint64_t j_up_r = p_j_up(x[k], p);
    t[k] = j_up_r;
    d[k] = 1;
  }
  for (uint64_t j = 0; j < x_len; j++) {
    uint64_t y = t[j];
    for (uint64_t k = 0, k_end = j; k < k_end; k++) {
      uint64_t j_sub_r = p_j_sub(t[k], y, p);
      uint64_t j_mont_r = p_j_mont(d[k], j_sub_r, p);
      d[k] = j_mont_r;
    }
    for (uint64_t k = j + 1; k < x_len; k++) {
      uint64_t j_sub_r_2 = p_j_sub(t[k], y, p);
      uint64_t j_mont_r_2 = p_j_mont(d[k], j_sub_r_2, p);
      d[k] = j_mont_r_2;
    }
  }
  p_j_binv(p, d, d_len, t, t_len);
}

static inline uint64_t p_j_mul(uint64_t a, uint64_t b, uint64_t p) {
  uint64_t j_mont_r = p_j_mont(a, b, p);
  uint64_t j_up_r = p_j_up(j_mont_r, p);
  return j_up_r;
}

static void p_j_nums(uint64_t y, uint64_t p, uint64_t *restrict w, uint64_t w_len, const uint64_t *d, uint64_t d_len, const uint64_t *x, uint64_t x_len) {
  uint64_t r = p_j_up(1, p);
  for (uint64_t k = 0; k < x_len; k++) {
    uint64_t j_mont_r = p_j_mont(d[k], r, p);
    w[k] = j_mont_r;
    uint64_t j_sub_r = p_j_sub(y, x[k], p);
    r = p_j_mul(r, j_sub_r, p);
  }
  r = p_j_up(1, p);
  for (uint64_t j = 0; j < x_len; j++) {
    uint64_t k_2 = x_len - 1 - j;
    uint64_t j_mont_r_2 = p_j_mont(w[k_2], r, p);
    w[k_2] = j_mont_r_2;
    uint64_t j_sub_r_2 = p_j_sub(y, x[k_2], p);
    r = p_j_mul(r, j_sub_r_2, p);
  }
}

static inline uint32_t p_j_redq(uint64_t x) {
  uint64_t a = (uint64_t)(uint32_t)(x >> 32) * 4193792 + (x & 0xffffffffu);
  uint64_t b = (uint64_t)(uint32_t)(a >> 32) * 4193792 + (a & 0xffffffffu);
  uint32_t redq_r = p_redq(b);
  return redq_r;
}

static inline uint64_t p_j_red(uint64_t t0, uint64_t t1, uint64_t t2, uint64_t p) {
  uint64_t r = 0;
  if (p == 8380417) {
    r = p_j_redq(t0 + (t1 << 22) + (t2 << 44));
  } else {
    r = p_j_redc(t0, t1, t2);
  }
  return r;
}

static uint64_t p_j_dot1(uint64_t o, uint64_t s, uint64_t p, const uint64_t *w, uint64_t w_len, const uint64_t *a, uint64_t a_len) {
  uint64_t t0 = 0;
  uint64_t t1 = 0;
  uint64_t t2 = 0;
  for (uint64_t k = 0; k < w_len; k++) {
    uint64_t x = a[o + s * k];
    uint32_t x0 = (uint32_t)(x & 0x3fffff);
    uint32_t x1 = (uint32_t)(x >> 22);
    uint64_t y = w[k];
    uint32_t w0 = (uint32_t)(y & 0x3fffff);
    uint32_t w1 = (uint32_t)(y >> 22);
    t0 += (uint64_t)x0 * w0;
    t1 = t1 + (uint64_t)x0 * w1 + (uint64_t)x1 * w0;
    t2 += (uint64_t)x1 * w1;
  }
  uint64_t j_red_r = p_j_red(t0, t1, t2, p);
  return j_red_r;
}

static PROG_APART uint64_t p_r_miss(uint64_t g, uint64_t n, uint64_t p, const uint64_t *a, uint64_t a_len, const uint64_t *x, uint64_t x_len) {
  uint64_t d[128] = {0};
  uint64_t w[128] = {0};
  uint64_t r = n;
  if (g + 1 < x_len) {
    p_j_dens(p, d, g + 1, w, g + 1, x, g + 1);
  }
  for (uint64_t k = g + 1; k < x_len; k++) {
    if (r == n) {
      p_j_nums(x[k], p, w, g + 1, d, g + 1, x, g + 1);
      for (uint64_t t = 0, t_end = n; t < t_end; t++) {
        uint64_t j_dot1_r = p_j_dot1(t, n, p, w, g + 1, a, a_len);
        if (j_dot1_r != a[n * k + t]) {
          r = t;
        }
      }
    }
  }
  return r;
}

static void p_r_step(uint64_t k, uint64_t p, uint64_t *restrict a, uint64_t a_len, uint64_t *restrict b, uint64_t b_len, const uint64_t *x, uint64_t x_len) {
  uint64_t u = p_j_up(a[k], p);
  uint64_t v = p_j_up(b[k], p);
  uint64_t y = x[k];
  for (uint64_t i = 0; i < a_len; i++) {
    uint64_t j_mont_r = p_j_mont(b[i], u, p);
    uint64_t j_mont_r_2 = p_j_mont(a[i], v, p);
    uint64_t j_sub_r = p_j_sub(j_mont_r, j_mont_r_2, p);
    b[i] = j_sub_r;
    uint64_t j_sub_r_2 = p_j_sub(x[i], y, p);
    uint64_t j_mont_r_3 = p_j_mont(a[i], j_sub_r_2, p);
    a[i] = j_mont_r_3;
  }
}

static void p_j_copy(uint64_t *restrict a, uint64_t a_len, const uint64_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = b[i];
  }
}

static PROG_APART void p_r_wb(uint64_t t, uint64_t n, uint64_t d, uint64_t p, uint64_t *restrict w, uint64_t w_len, const uint64_t *a, uint64_t a_len, const uint64_t *x, uint64_t x_len) {
  uint64_t u[256] = {0};
  uint64_t v[256] = {0};
  uint64_t y[256] = {0};
  uint64_t m = x_len;
  uint64_t e = 0;
  uint64_t f = d;
  for (uint64_t i = 0, i_end = m; i < i_end; i++) {
    u[i] = 1;
    uint64_t j_sub_r = p_j_sub(0, a[n * i + t], p);
    v[i] = j_sub_r;
    uint64_t j_up_r = p_j_up(x[i], p);
    y[i] = j_up_r;
  }
  for (uint64_t i = m, i_end = 2 * m; i < i_end; i++) {
    v[i] = 1;
    y[i] = y[i - m];
  }
  for (uint64_t k = 0, k_end = m; k < k_end; k++) {
    if (u[k] == 0 || (v[k] != 0 && f < e)) {
      p_r_step(k, p, v, 2 * m, u, 2 * m, y, 2 * m);
      f += 1;
    } else {
      p_r_step(k, p, u, 2 * m, v, 2 * m, y, 2 * m);
      e += 1;
    }
  }
  if (f < e) {
    p_j_copy(w, w_len, v + m, m);
  } else {
    p_j_copy(w, w_len, u + m, m);
  }
}

static uint64_t p_r_keep(uint64_t n, uint64_t *restrict a, uint64_t a_len, uint64_t *restrict x, uint64_t x_len, const uint64_t *w, uint64_t w_len) {
  uint64_t c = 0;
  for (uint64_t k = 0; k < w_len; k++) {
    if (w[k] != 0) {
      x[c] = x[k];
      for (uint64_t t = 0, t_end = n; t < t_end; t++) {
        a[n * c + t] = a[n * k + t];
      }
      c += 1;
    }
  }
  return c;
}

static PROG_APART uint64_t p_r_sift(uint64_t d, uint64_t need, uint64_t n, uint64_t p, uint64_t *restrict a, uint64_t a_len, uint64_t *restrict x, uint64_t x_len) {
  uint64_t w[128] = {0};
  uint64_t m = x_len;
  uint64_t r = 0;
  for (uint64_t i = 0; i < x_len; i++) {
    if (r == 0 && x_len + d < 2 * m && need <= m) {
      uint64_t t = p_r_miss(d, n, p, a, m * n, x, m);
      if (t == n) {
        r = m;
      } else {
        p_r_wb(t, n, d, p, w, m, a, m * n, x, m);
        uint64_t c = p_r_keep(n, a, m * n, x, m, w, m);
        m = c == m ? 0 : c;
      }
    }
  }
  return r;
}

static inline uint64_t p_j_add(uint64_t a, uint64_t b, uint64_t p) {
  uint64_t j_csub_r = p_j_csub(a + b, p);
  return j_csub_r;
}

static uint64_t p_j_dot(uint64_t o, uint64_t s, uint64_t p, const uint64_t *w, uint64_t w_len, const uint64_t *a, uint64_t a_len) {
  uint64_t r = 0;
  for (uint64_t b = 0, b_end = w_len >> 7; b < b_end; b++) {
    uint64_t j_dot1_r = p_j_dot1(o + 128 * s * b, s, p, w + 128 * b, 128, a, a_len);
    r = p_j_add(r, j_dot1_r, p);
  }
  uint64_t e = (w_len >> 7) << 7;
  uint64_t j_dot1_r_2 = p_j_dot1(o + s * e, s, p, w + e, w_len - e, a, a_len);
  uint64_t j_add_r = p_j_add(r, j_dot1_r_2, p);
  return j_add_r;
}

static void p_j_comb(uint64_t p, uint64_t *restrict r, uint64_t r_len, const uint64_t *w, uint64_t w_len, const uint64_t *a, uint64_t a_len) {
  for (uint64_t t = 0; t < r_len; t++) {
    uint64_t j_dot_r = p_j_dot(t, r_len, p, w, w_len, a, a_len);
    r[t] = j_dot_r;
  }
}

static PROG_APART void p_r_all(uint64_t d, uint64_t n, uint64_t p, uint64_t *restrict r, uint64_t r_len, const uint64_t *a, uint64_t a_len, const uint64_t *x, uint64_t x_len, const uint64_t *y, uint64_t y_len) {
  uint64_t e[128] = {0};
  uint64_t w[128] = {0};
  p_j_dens(p, e, d + 1, w, d + 1, x, d + 1);
  for (uint64_t k = 0; k < y_len; k++) {
    p_j_nums(y[k], p, w, d + 1, e, d + 1, x, d + 1);
    p_j_comb(p, r + n * k, n, w, d + 1, a, (d + 1) * n);
  }
}

static PROG_APART uint8_t p_r_solve(uint64_t k, uint8_t c[restrict 10320], const uint8_t *sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint64_t a[1280] = {0};
  uint64_t x[128] = {0};
  uint64_t y[129] = {0};
  uint64_t v[1290] = {0};
  uint64_t n = p_r_size(k, hd);
  uint64_t e = p_r_entat(k);
  uint64_t w = hd[4];
  uint64_t f = hd[2];
  uint64_t m = 0;
  for (uint64_t u = 0, u_end = w; u < u_end; u++) {
    y[u + 1] = (uint64_t)hd[384 + u] + 1;
    uint64_t r_has_r = p_r_has(k, u, sec, sec_len);
    if (r_has_r == 1) {
      p_j_ld(a + n * m, n, sec + (262144 * u + e), 8 * n);
      x[m] = (uint64_t)hd[384 + u] + 1;
      m += 1;
    }
  }
  uint64_t r = p_r_sift(f, 2 * f + 1, n, UINT64_C(0x3cb0d0799), a, m * n, x, m);
  if (r != 0) {
    p_r_all(f, n, UINT64_C(0x3cb0d0799), v, (w + 1) * n, a, m * n, x, m, y, w + 1);
    p_j_st(c, 8 * ((w + 1) * n), v, (w + 1) * n);
  }
  return (uint8_t)(r != 0);
}

static void p_r_list(uint64_t k, uint8_t *restrict sec, uint64_t sec_len, uint8_t cb[restrict 51600], uint8_t st[restrict 16], const uint8_t hd[512]) {
  if (st[8 + k] == 0) {
    uint64_t r_solve_r = p_r_solve(k, cb + 10320 * k, sec, sec_len, hd);
    uint8_t r_solve_r_2 = (uint8_t)r_solve_r;
    st[8 + k] = r_solve_r_2;
  }
  if (st[8 + k] == 1) {
    uint64_t r_size_r = p_r_size(k, hd);
    uint64_t n = 8 * r_size_r;
    uint64_t e = p_r_entat(k);
    for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
      uint64_t r_has_r = p_r_has(k, u, sec, sec_len);
      uint64_t same_r = p_same(sec + (262144 * u + e), n, cb + (10320 * k + n * (u + 1)), n);
      if (r_has_r == 1 && same_r == 0) {
        sec[262144 * u + 5] = 1;
      }
    }
  }
}

static void p_shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 168, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 168, state, m1, m1_len);
  p_sponge_squeeze(pos, 168, 31, state, out, out_len);
}

static void p_rejntt(uint32_t a[restrict 256], const uint8_t s[1008]) {
  uint64_t n = 0;
  for (uint64_t t = 0; t < 336; t++) {
    uint32_t z = s[3 * t] + (uint32_t)256 * s[3 * t + 1] + (uint32_t)65536 * (s[3 * t + 2] & 127);
    if (z < 8380417 && n < 256) {
      a[n] = z;
      n += 1;
    }
  }
  for (uint64_t j = n; j < 256; j++) {
    a[j] = 0;
  }
}

static void p_expandA(uint32_t A[restrict 14336], const uint8_t rho[32]) {
  uint8_t s[1008] = {0};
  uint8_t ix[2] = {0};
  for (uint64_t r = 0; r < 8; r++) {
    for (uint64_t c = 0; c < 7; c++) {
      ix[0] = (uint8_t)c;
      ix[1] = (uint8_t)r;
      p_shake128_2(rho, 32, ix, 2, s, 1008);
      p_rejntt(A + 256 * (7 * r + c), s);
    }
  }
}

static void p_vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = b[i];
  }
}

static inline uint32_t p_addq(uint32_t a, uint32_t b) {
  uint32_t csub_r = p_csub(a + b);
  return csub_r;
}

static inline uint32_t p_subq(uint32_t a, uint32_t b) {
  uint32_t csub_r = p_csub(a + 8380417 - b);
  return csub_r;
}

static void p_intt(uint32_t a[restrict 256]) {
  for (uint64_t l = 0; l < 8; l++) {
    uint64_t h = (uint64_t)1 << l;
    uint64_t top = ((uint64_t)256 >> l) - 1;
    for (uint64_t b = 0, b_end = (uint64_t)128 >> l; b < b_end; b++) {
      uint32_t z = p_zetas[top - b];
      uint64_t s = 2 * h * b;
      for (uint64_t j = s, j_end = s + h; j < j_end; j++) {
        uint32_t t = a[j];
        uint32_t v = a[j + h];
        uint32_t addq_r = p_addq(t, v);
        a[j] = addq_r;
        uint32_t subq_r = p_subq(v, t);
        uint32_t mulq_r = p_mulq(z, subq_r);
        a[j + h] = mulq_r;
      }
    }
  }
  for (uint64_t j = 0; j < 256; j++) {
    uint32_t mulq_r_2 = p_mulq(8347681, a[j]);
    a[j] = mulq_r_2;
  }
}

static inline uint16_t p_rd14(uint32_t w) {
  return (uint16_t)(((w * UINT64_C(0x8020070180) + UINT64_C(0x800000000000)) >> 48) & 0x3fff);
}

static PROG_APART void p_extend(uint16_t e[restrict 768], const uint32_t ah[256]) {
  uint32_t a[256] = {0};
  p_vcopy(a, 256, ah, 256);
  p_intt(a);
  for (uint64_t j = 0; j < 256; j++) {
    uint16_t r = p_rd14(a[j]);
    e[j] = r;
    uint32_t subq_r = p_subq(0, a[j]);
    uint16_t rd14_r = p_rd14(subq_r);
    e[256 + j] = rd14_r;
    e[512 + j] = r;
  }
}

static void p_offsets(uint16_t e[restrict 12288], const uint32_t A[14336]) {
  for (uint64_t r = 0; r < 8; r++) {
    p_extend(e + 768 * r, A + 1792 * r);
    p_extend(e + (6144 + 768 * r), A + (1792 * r + 256));
  }
}

static void p_j_ldq(uint32_t *restrict y, uint64_t y_len, const uint8_t *s, uint64_t s_len) {
  for (uint64_t i = 0; i < y_len; i++) {
    uint32_t load32_r = p_load32(s + 4 * i);
    y[i] = load32_r;
  }
}

static void p_ntt(uint32_t a[restrict 256]) {
  for (uint64_t l = 0; l < 8; l++) {
    uint64_t h = (uint64_t)128 >> l;
    uint64_t nb = (uint64_t)1 << l;
    for (uint64_t b = 0, b_end = nb; b < b_end; b++) {
      uint32_t z = p_zetas[nb + b];
      uint64_t s = 2 * h * b;
      for (uint64_t j = s, j_end = s + h; j < j_end; j++) {
        uint32_t t = p_mulq(z, a[j + h]);
        uint32_t u = a[j];
        uint32_t subq_r = p_subq(u, t);
        a[j + h] = subq_r;
        uint32_t addq_r = p_addq(u, t);
        a[j] = addq_r;
      }
    }
  }
}

static void p_ntts(uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
    p_ntt(a + 256 * i);
  }
}

static void p_arow(uint32_t w[restrict 256], const uint32_t A[1792], const uint32_t y[1792]) {
  for (uint64_t j = 0; j < 256; j++) {
    uint64_t p = (uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j] + (uint64_t)A[1024 + j] * y[1024 + j] + (uint64_t)A[1280 + j] * y[1280 + j] + (uint64_t)A[1536 + j] * y[1536 + j];
    uint32_t redq_r = p_redq(p);
    w[j] = redq_r;
  }
}

static PROG_APART void p_amul(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[1792]) {
  uint32_t t[1792] = {0};
  p_vcopy(t, 1792, y, 1792);
  p_ntts(t, 1792);
  for (uint64_t r = 0; r < 8; r++) {
    p_arow(w + 256 * r, A + 1792 * r, t);
    p_intt(w + 256 * r);
  }
}

static void p_vadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    uint32_t addq_r = p_addq(a[i], b[i]);
    a[i] = addq_r;
  }
}

static void p_abar(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[3840]) {
  p_amul(w, A, y);
  p_vadd(w, 2048, y + 1792, 2048);
}

static PROG_APART void p_j_shifted(uint16_t w[restrict 2048], const uint32_t A[14336], const uint8_t s[8192], const uint8_t d[64]) {
  uint32_t y[3840] = {0};
  uint32_t u[2048] = {0};
  for (uint64_t n = 0; n < 512; n++) {
    y[512 + n] = (d[n >> 3] >> (n & 7)) & 1;
  }
  p_j_ldq(y + 1792, 2048, s, 8192);
  p_abar(u, A, y);
  for (uint64_t n = 0; n < 2048; n++) {
    uint16_t rd14_r = p_rd14(u[n]);
    w[n] = (uint16_t)(rd14_r + 512);
  }
}

static void p_r_spot(uint64_t j, uint8_t y[restrict 64], uint16_t w[restrict 2048], const uint32_t A[14336], const uint8_t *pub, uint64_t pub_len, const uint8_t cb[51600]) {
  uint64_t a[10] = {0};
  uint8_t b[52] = {0};
  p_j_ld(a, 10, cb, 80);
  p_j_six(0xff, b, a);
  b[51] = (uint8_t)j;
  p_shake256_1(b, 52, y, 64);
  p_j_shifted(w, A, pub + (12288 + 8192 * j), y);
}

static inline uint16_t p_term(uint16_t x) {
  uint16_t t = (uint16_t)(x << 6);
  uint16_t m = (uint16_t)(0 - (t >> 15));
  uint16_t a = (uint16_t)((uint16_t)((t ^ m) - m) >> 6);
  uint16_t d = (uint16_t)(122 - a);
  uint16_t f = (uint16_t)(d & (uint16_t)((d >> 15) - 1));
  return (uint16_t)((uint32_t)f * f);
}

static uint32_t p_half(const uint16_t b[1024], const uint16_t e[2560]) {
  uint16_t lo = 0;
  uint16_t hi = 0;
  for (uint64_t j = 0; j < 256; j++) {
    uint16_t term_r = p_term((uint16_t)(b[j] + e[j]));
    uint16_t term_r_2 = p_term((uint16_t)(b[256 + j] + e[768 + j]));
    uint16_t term_r_3 = p_term((uint16_t)(b[512 + j] + e[1536 + j]));
    uint16_t term_r_4 = p_term((uint16_t)(b[768 + j] + e[2304 + j]));
    uint16_t g = (uint16_t)((uint16_t)((uint16_t)(term_r + term_r_2) + term_r_3) + term_r_4);
    lo += g;
    hi += (uint16_t)(g >> 8);
  }
  uint16_t r = (uint16_t)(lo - (uint16_t)(hi << 8));
  return (uint32_t)256 * hi + r;
}

static PROG_APART void p_j_scores(uint32_t sc[restrict 8192], const uint16_t e[12288], const uint16_t w[2048]) {
  uint16_t v[2048] = {0};
  for (uint64_t k1 = 0; k1 < 16; k1++) {
    for (uint64_t r = 0; r < 8; r++) {
      for (uint64_t j = 0; j < 256; j++) {
        v[256 * r + j] = (uint16_t)(w[256 * r + j] + e[6656 + 768 * r - k1 + j]);
      }
    }
    for (uint64_t k0 = 0; k0 < 512; k0++) {
      uint32_t half_r = p_half(v, e + (512 - k0));
      uint32_t half_r_2 = p_half(v + 1024, e + (3584 - k0));
      sc[512 * k1 + k0] = half_r + half_r_2;
    }
  }
}

static uint64_t p_j_least(const uint32_t sc[8192]) {
  uint64_t best = UINT64_C(0x100000000);
  uint64_t k = 0;
  for (uint64_t i = 0; i < 8192; i++) {
    if (sc[i] < best) {
      best = sc[i];
      k = i;
    }
  }
  return k;
}

static void p_j_high(uint64_t k, uint32_t w1[restrict 2048], const uint16_t e[12288], const uint16_t w[2048]) {
  for (uint64_t r = 0; r < 8; r++) {
    for (uint64_t j = 0; j < 256; j++) {
      w1[256 * r + j] = (((uint32_t)w[256 * r + j] + e[512 + 768 * r - (k & 0x1ff) + j] + e[6656 + 768 * r - (k >> 9) + j]) >> 10) & 15;
    }
  }
}

static void p_pack(uint64_t c, uint8_t *restrict o, uint64_t o_len, const uint32_t *a, uint64_t a_len) {
  uint64_t acc = 0;
  for (uint64_t i = 0; i < a_len; i++) {
    acc += (uint64_t)a[i] << ((i * c) & 7);
    for (uint64_t p = (i * c) >> 3, p_end = ((i + 1) * c) >> 3; p < p_end; p++) {
      o[p] = (uint8_t)acc;
      acc = acc >> 8;
    }
  }
}

static PROG_APART void p_r_cands(uint8_t p[restrict 32768], uint8_t ks[restrict 64], const uint16_t e[12288], const uint16_t w[2048]) {
  uint32_t sc[8192] = {0};
  uint32_t w1[2048] = {0};
  p_j_scores(sc, e, w);
  for (uint64_t t = 0; t < 32; t++) {
    uint64_t k = p_j_least(sc);
    sc[k] = 0xffffffffu;
    ks[2 * t] = (uint8_t)(k & 0xff);
    ks[2 * t + 1] = (uint8_t)(k >> 8);
    p_j_high(k, w1, e, w);
    p_pack(4, p + 1024 * t, 1024, w1, 2048);
  }
}

static uint64_t p_j_distinct(const uint8_t p[32768]) {
  uint64_t ok = 1;
  for (uint64_t t = 0; t < 32; t++) {
    for (uint64_t u = 0, u_end = t; u < u_end; u++) {
      uint64_t same_r = p_same(p + 1024 * u, 1024, p + 1024 * t, 1024);
      if (same_r == 1) {
        ok = 0;
      }
    }
  }
  return ok;
}

static inline uint16_t p_ones(uint16_t a, uint16_t b, uint64_t s) {
  return (uint16_t)((uint16_t)((a ^ b) - 1) >> s);
}

static void p_places(uint16_t pos[restrict 64], const uint8_t s[384]) {
  for (uint64_t k = 0; k < 64; k++) {
    pos[k] = 256;
  }
  uint16_t n = 0;
  for (uint64_t t = 8; t < 384; t++) {
    uint16_t j = s[t];
    uint16_t take = (uint16_t)(ct_lt32(n, 60) & ct_le32(j, (uint16_t)(n + 196)));
    uint16_t ix = (uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take)));
    uint16_t d = (uint16_t)(256 - j);
    for (uint64_t k = 0; k < 64; k++) {
      uint16_t ones_r = p_ones((uint16_t)k, ix, 7);
      pos[k] -= (uint16_t)(d & ones_r);
    }
    n += take;
  }
}

static PROG_APART void p_ball(uint32_t c[restrict 256], const uint8_t ct[64]) {
  uint8_t s[384] = {0};
  uint16_t pos[64] = {0};
  uint16_t d[256] = {0};
  p_shake256_1(ct, 64, s, 384);
  p_places(pos, s);
  uint64_t signs = p_load64(s);
  for (uint64_t i = 0; i < 60; i++) {
    uint16_t j = pos[i];
    uint16_t v = (uint16_t)(1 + ((signs >> i) & 1));
    uint16_t old = 0;
    for (uint64_t k = 0; k < 256; k++) {
      uint16_t ones_r = p_ones((uint16_t)k, j, 9);
      old += (uint16_t)(d[k] & ones_r);
    }
    d[196 + i] = old;
    for (uint64_t k = 0; k < 256; k++) {
      uint16_t ones_r_2 = p_ones((uint16_t)k, j, 9);
      d[k] ^= (uint16_t)((d[k] ^ v) & ones_r_2);
    }
  }
  for (uint64_t k = 0; k < 256; k++) {
    c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);
  }
}

static void p_narrow(uint8_t d[restrict 256], const uint32_t c[256]) {
  for (uint64_t k = 0; k < 256; k++) {
    d[k] = (uint8_t)((c[k] & 1) + 0xff * (c[k] >> 22));
  }
}

static PROG_APART void p_j_auto(uint16_t o, uint16_t cc[restrict 128], const uint8_t d[256]) {
  uint16_t x[512] = {0};
  for (uint64_t i = 0; i < 256; i++) {
    x[i] = (uint16_t)((uint16_t)(256 - d[i]) & 0xff);
    x[256 + i] = d[i];
  }
  for (uint64_t j = 0; j < 128; j++) {
    uint16_t s = 0;
    for (uint64_t i = 0; i < 256; i++) {
      s += (uint16_t)((uint16_t)((uint16_t)((uint32_t)x[256 + i] * x[256 + i - j]) + o) & 0xff);
    }
    cc[j] = s;
  }
}

static uint64_t p_j_sumsq(uint64_t m, const uint16_t cc[128]) {
  uint64_t s = 0;
  for (uint64_t j = 1; j < 128; j++) {
    if (cc[j] < m) {
      s += (m - cc[j]) * (m - cc[j]);
    } else {
      s += (cc[j] - m) * (cc[j] - m);
    }
  }
  return s;
}

static uint64_t p_j_filter(const uint8_t c[256]) {
  uint16_t cc[128] = {0};
  p_j_auto(1, cc, c);
  uint64_t j_sumsq_r = p_j_sumsq(256, cc);
  return cc[0] == 316 && j_sumsq_r <= 2200;
}

static uint64_t p_j_twin(const uint8_t a[256], const uint8_t b[256]) {
  uint8_t d[256] = {0};
  uint16_t cc[128] = {0};
  uint64_t ok = 0;
  for (uint64_t i = 0; i < 256; i++) {
    d[i] = (uint8_t)(a[i] + b[i]);
  }
  p_j_auto(4, cc, d);
  if ((uint32_t)58701 * cc[0] <= 0x417206e) {
    uint64_t r = 0x417206e - (uint64_t)58701 * cc[0];
    uint64_t j_sumsq_r = p_j_sumsq(1024, cc);
    ok = 0x3451bccc * j_sumsq_r <= r * r;
  }
  return ok;
}

static uint64_t p_j_mate(uint64_t n, const uint8_t seen[8192], const uint8_t x[256]) {
  uint64_t r = n;
  for (uint64_t u = 0, u_end = n; u < u_end; u++) {
    if (r == n) {
      uint64_t j_twin_r = p_j_twin(seen + 256 * u, x);
      if (j_twin_r == 1) {
        r = u;
      }
    }
  }
  return r;
}

static PROG_APART uint64_t p_r_pair(uint8_t d[restrict 512], uint8_t ks[restrict 64], const uint16_t e[12288], const uint16_t w[2048], const uint8_t mu[64]) {
  uint8_t p[32768] = {0};
  uint8_t seen[8192] = {0};
  uint8_t ct[64] = {0};
  uint32_t c[256] = {0};
  uint8_t x[256] = {0};
  p_r_cands(p, ks, e, w);
  uint64_t ok = p_j_distinct(p);
  uint64_t got = 0;
  uint64_t n = 0;
  for (uint64_t t = 0; t < 32; t++) {
    if (ok == 1 && got == 0) {
      p_shake256_2(mu, 64, p + 1024 * t, 1024, ct, 64);
      p_ball(c, ct);
      p_narrow(x, c);
      uint64_t j_filter_r = p_j_filter(x);
      if (j_filter_r == 1) {
        uint64_t u = p_j_mate(n, seen, x);
        if (u < n) {
          p_bcopy(d, 256, seen + 256 * u, 256);
          p_bcopy(d + 256, 256, x, 256);
          got = 1;
        }
        p_bcopy(seen + 256 * n, 256, x, 256);
        n += 1;
      }
    }
  }
  return got;
}

static PROG_APART void p_r_pick(uint8_t pc[restrict 1536], uint8_t ks[restrict 192], uint8_t st[restrict 16], const uint8_t *pub, uint64_t pub_len, const uint8_t cb[51600]) {
  uint32_t A[14336] = {0};
  uint16_t e[12288] = {0};
  uint16_t w[2048] = {0};
  uint8_t y[64] = {0};
  uint8_t d[1536] = {0};
  p_expandA(A, pub + 8192);
  p_offsets(e, A);
  uint64_t ok = 1;
  for (uint64_t j = 0; j < 3; j++) {
    if (j < pub[5]) {
      p_r_spot(j, y, w, A, pub, pub_len, cb);
      uint64_t got = p_r_pair(d + 512 * j, ks + 64 * j, e, w, pub + 256);
      ok &= got;
    }
  }
  if (ok == 1) {
    p_bcopy(pc, 1536, d, 1536);
    st[6] = (uint8_t)((uint32_t)2 * pub[5]);
  } else {
    st[0] = 7;
    st[1] = 1;
  }
}

static inline uint64_t p_r_gives(uint64_t l, uint64_t j, uint64_t u, const uint8_t *sec, uint64_t sec_len) {
  uint64_t r_has_r = p_r_has(2 + j, u, sec, sec_len);
  return (u != l) & r_has_r & (sec[262144 * l + 640 + 128 * j + u] == 0);
}

static uint64_t p_r_points(uint64_t l, uint64_t j, uint64_t all, uint8_t m[restrict 128], const uint8_t *sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint64_t c = 0;
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    uint64_t r_gives_r = p_r_gives(l, j, u, sec, sec_len);
    uint64_t b = (u == l) | sec[262144 * l + 1024 + 128 * j + u] | (all & r_gives_r);
    m[u] = (uint8_t)b;
    c += b;
  }
  return c;
}

static void p_j_axpy(uint64_t c, uint64_t p, uint64_t *restrict a, uint64_t a_len, const uint64_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    uint64_t j_mont_r = p_j_mont(b[i], c, p);
    uint64_t j_add_r = p_j_add(a[i], j_mont_r, p);
    a[i] = j_add_r;
  }
}

static void p_j_vadd(uint64_t p, uint64_t *restrict a, uint64_t a_len, const uint64_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    uint64_t j_add_r = p_j_add(a[i], b[i], p);
    a[i] = j_add_r;
  }
}

static void p_r_point(uint64_t l, uint64_t j, uint64_t u, uint64_t y[restrict 10], const uint8_t *sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512]) {
  uint64_t r[10] = {0};
  uint64_t g = (uint64_t)hd[4] - 1;
  uint64_t f = hd[2];
  uint64_t e = 4104 + 30720 * j;
  if (u == l) {
    p_j_ld(y, 10, sec + (262144 * l + e + 80 * g), 80);
  } else {
    uint64_t v = p_r_slot(l, u);
    uint64_t r_slot_r = p_r_slot(u, l);
    p_j_ld(y, 10, sec + (262144 * u + e + 80 * r_slot_r), 80);
    if (f <= v) {
      p_j_ld(r, 10, sec + (262144 * l + e + 80 * (g + 1 + v - f)), 80);
      uint64_t load64_r = p_load64(cb + (10320 * (2 + j) + 8 * (u + 1)));
      uint64_t j_up_r = p_j_up(load64_r, UINT64_C(0x3cb0d0799));
      p_j_axpy(j_up_r, UINT64_C(0x3cb0d0799), y, 10, r, 10);
    }
    if (2 * f <= v) {
      p_j_ld(r, 10, sec + (262144 * l + e + 80 * (2 * g + 1 + v - 3 * f)), 80);
      p_j_vadd(UINT64_C(0x3cb0d0799), y, 10, r, 10);
    }
  }
}

static PROG_APART void p_j_lag(uint64_t y, uint64_t p, uint64_t *restrict w, uint64_t w_len, const uint64_t *x, uint64_t x_len) {
  uint64_t d[256] = {0};
  uint64_t t[256] = {0};
  p_j_dens(p, d, x_len, t, x_len, x, x_len);
  p_j_nums(y, p, w, w_len, d, x_len, x, x_len);
}

static PROG_APART void p_r_at(uint64_t d, uint64_t y, uint64_t p, uint64_t *restrict r, uint64_t r_len, const uint64_t *a, uint64_t a_len, const uint64_t *x, uint64_t x_len) {
  uint64_t w[128] = {0};
  p_j_lag(y, p, w, d + 1, x, d + 1);
  p_j_comb(p, r, r_len, w, d + 1, a, (d + 1) * r_len);
}

static PROG_APART uint8_t p_r_cand(uint64_t l, uint64_t j, uint64_t lim, uint64_t need, uint64_t z[restrict 10], const uint8_t *sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512], const uint8_t m[128]) {
  uint64_t a[1280] = {0};
  uint64_t x[128] = {0};
  uint64_t d = (uint64_t)2 * hd[2];
  uint64_t c = 0;
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    if (m[u] == 1 && c < lim) {
      p_r_point(l, j, u, a + 10 * c, sec, sec_len, cb, hd);
      x[c] = (uint64_t)hd[384 + u] + 1;
      c += 1;
    }
  }
  uint64_t r = p_r_sift(d, need, 10, UINT64_C(0x3cb0d0799), a, c * 10, x, c);
  if (r != 0) {
    p_r_at(d, 0, UINT64_C(0x3cb0d0799), z, 10, a, c * 10, x, c);
  }
  return (uint8_t)(r != 0);
}

static PROG_APART uint64_t p_r_opens(uint64_t j, uint8_t h[restrict 262144], const uint8_t hd[512], const uint64_t x[10]) {
  uint8_t t[17124] = {0};
  uint64_t c = p_r_part(hd);
  uint64_t l = p_j_lenp(c);
  uint64_t r_partat_r = p_r_partat(j + 1, hd);
  uint64_t y = 145920 + r_partat_r;
  p_bcopy(t, 64 + l, h + y, 64 + l);
  p_j_shut(248 - 2 * j, t, 64 + l, x);
  uint64_t r = p_r_nil(t, 64);
  if (r == 1) {
    p_j_st(h + (2192 + 80 * j), 80, x, 10);
    h[11] = (uint8_t)(j + 1);
    uint64_t j_valid_r = p_j_valid(c, UINT64_C(0x3cb0d0799), t + 64, l);
    if (j_valid_r == 1) {
      p_j_unpackw(UINT64_C(0x3cb0d0799), h + (34816 + 30720 * j), 8 * c, t + 64, l);
      h[19 + j] = 1;
    } else {
      h[5] = 1;
    }
  }
  return r;
}

static PROG_APART uint64_t p_r_turns(uint64_t j, uint64_t g, uint8_t h[restrict 262144], const uint8_t hd[512], const uint64_t x[10]) {
  uint8_t t[5440] = {0};
  uint64_t lk = h[3];
  uint64_t r_lockat_r = p_r_lockat(lk, g, hd);
  uint64_t y = 145920 + r_lockat_r;
  p_bcopy(t, 64, h + y, 64);
  p_j_shut(254 - g, t, 64, x);
  uint64_t r = p_r_nil(t, 64);
  if (r == 1) {
    p_j_st(h + (2192 + 80 * j), 80, x, 10);
    h[11] = (uint8_t)(j + 1);
    if (((lk >> g) & 1) == 1) {
      p_bcopy(t, 5440, h + y, 5440);
      p_r_content(g, h, t);
    }
  }
  return r;
}

static uint64_t p_r_go(uint64_t l, uint64_t j, uint64_t lim, uint64_t need, uint64_t g, uint8_t *restrict sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512], const uint8_t m[128]) {
  uint64_t z[10] = {0};
  uint64_t x[10] = {0};
  uint64_t r = p_r_cand(l, j, lim, need, z, sec, sec_len, cb, hd, m);
  if (r == 1) {
    p_j_ld(x, 10, sec + (262144 * l + 2112 + 80 * j), 80);
    p_j_vadd(UINT64_C(0x3cb0d0799), x, 10, z, 10);
    uint64_t load64_r = p_load64(cb + 10320 * (2 + j));
    if (load64_r == 0) {
      r = p_r_opens(j, sec + 262144 * l, hd, x);
    } else {
      r = p_r_turns(j, g, sec + 262144 * l, hd, x);
    }
  }
  return r;
}

static void p_r_row(uint64_t j, uint64_t l, uint64_t g, uint8_t *restrict sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512]) {
  uint8_t m[128] = {0};
  uint64_t d = (uint64_t)2 * hd[2];
  uint64_t r_has_r = p_r_has(2 + j, l, sec, sec_len);
  if (r_has_r == 1 && sec[262144 * l + 11] == j) {
    uint64_t c = p_r_points(l, j, 0, m, sec, sec_len, hd);
    if (d < c) {
      uint64_t r = p_r_go(l, j, 128, c, g, sec, sec_len, cb, hd, m);
      if (r == 0) {
        sec[262144 * l + 5] = 1;
      }
    } else {
      c = p_r_points(l, j, 1, m, sec, sec_len, hd);
      uint64_t s = p_r_go(l, j, d + 1, 0, g, sec, sec_len, cb, hd, m);
      if (s == 0) {
        s = p_r_go(l, j, 128, 0, g, sec, sec_len, cb, hd, m);
      }
    }
  }
}

static void p_r_level(uint64_t j, uint8_t *restrict sec, uint64_t sec_len, uint8_t cb[restrict 51600], uint8_t st[restrict 16], const uint8_t hd[512]) {
  uint64_t a = p_load64(cb + 10320 * (1 + j));
  if (st[2] == 0 && j < hd[5] && st[9 + j] == 1 && (j == 0 || a == 0)) {
    p_r_list(2 + j, sec, sec_len, cb, st, hd);
    uint64_t b = p_load64(cb + 10320 * (2 + j));
    if (st[10 + j] == 1) {
      if (1 < b && b != UINT64_C(0x3cb0d0798)) {
        st[2] = 1;
      } else if (b == 0 && j + 1 == hd[5]) {
        st[0] = 6;
        st[1] = 1;
      } else {
        if (b != 0) {
          st[0] = (uint8_t)(2 * j + (b != 1));
        }
        for (uint64_t l = 0; l < 128; l++) {
          if (l < hd[4]) {
            p_r_row(j, l, st[0], sec, sec_len, cb, hd);
          }
        }
      }
    }
  }
}

static uint64_t p_r_zrows(uint64_t lim, uint64_t a[restrict 229376], uint64_t x[restrict 128], const uint8_t *sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint64_t c = 0;
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    if (sec[262144 * u + 5] == 0 && sec[262144 * u + 12] == 1 && c < lim) {
      p_j_ld(a + 1792 * c, 1792, sec + (262144 * u + 131584), 14336);
      x[c] = (uint64_t)hd[384 + u] + 1;
      c += 1;
    }
  }
  return c;
}

static uint64_t p_r_in(uint64_t y, const uint64_t *x, uint64_t x_len) {
  uint64_t r = 0;
  for (uint64_t k = 0; k < x_len; k++) {
    if (x[k] == y) {
      r = 1;
    }
  }
  return r;
}

static void p_r_zname(uint8_t *restrict sec, uint64_t sec_len, const uint8_t hd[512], const uint64_t *x, uint64_t x_len) {
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    uint64_t b = p_r_in((uint64_t)hd[384 + u] + 1, x, x_len);
    if (sec[262144 * u + 12] == 1 && b == 0) {
      sec[262144 * u + 5] = 1;
    }
  }
}

static PROG_APART uint64_t p_r_offset(const uint8_t ks[64], const uint8_t d[256], const uint16_t e[12288], const uint16_t w[2048], const uint8_t mu[64]) {
  uint32_t u[2048] = {0};
  uint8_t p[1024] = {0};
  uint8_t ct[64] = {0};
  uint32_t c[256] = {0};
  uint8_t x[256] = {0};
  uint64_t got = 0;
  uint64_t r = 0;
  for (uint64_t t = 0; t < 32; t++) {
    if (got == 0) {
      uint64_t k = p_j_code(t, ks, 64);
      p_j_high(k, u, e, w);
      p_pack(4, p, 1024, u, 2048);
      p_shake256_2(mu, 64, p, 1024, ct, 64);
      p_ball(c, ct);
      p_narrow(x, c);
      uint64_t same_r = p_same(x, 256, d, 256);
      if (same_r == 1) {
        got = 1;
        r = k;
      }
    }
  }
  return r;
}

static void p_j_narrow(uint32_t *restrict a, uint64_t a_len, const uint64_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = (uint32_t)b[i];
  }
}

static void p_ballt(uint32_t c[restrict 256], const uint8_t ct[64]) {
  p_ball(c, ct);
  p_ntt(c);
}

static inline void p_shift(uint64_t k, uint32_t z[restrict 1792]) {
  uint64_t i = k & 0xff;
  if ((k & 256) == 0) {
    uint32_t addq_r = p_addq(z[i], 1);
    z[i] = addq_r;
  } else {
    uint32_t subq_r = p_subq(z[i], 1);
    z[i] = subq_r;
  }
  uint64_t j = 256 + (k >> 9);
  uint32_t addq_r_2 = p_addq(z[j], 1);
  z[j] = addq_r_2;
}

static void p_unpack(uint64_t c, uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len) {
  uint64_t acc = 0;
  for (uint64_t i = 0; i < a_len; i++) {
    for (uint64_t p = (i * c + 7) >> 3, p_end = ((i + 1) * c + 7) >> 3; p < p_end; p++) {
      acc += (uint64_t)o[p] << (8 * p - i * c);
    }
    a[i] = (uint32_t)(acc & (((uint64_t)1 << c) - 1));
    acc = acc >> c;
  }
}

static void p_cmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256]) {
  for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
    for (uint64_t j = 0; j < 256; j++) {
      uint32_t mulq_r = p_mulq(c[j], s[256 * i + j]);
      v[256 * i + j] = mulq_r;
    }
    p_intt(v + 256 * i);
  }
}

static void p_vsub(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    uint32_t subq_r = p_subq(a[i], b[i]);
    a[i] = subq_r;
  }
}

static PROG_APART void p_back(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t z[1792], const uint32_t c[256], const uint32_t t[2048]) {
  uint32_t th[2048] = {0};
  uint32_t ct[2048] = {0};
  p_amul(w, A, z);
  p_vcopy(th, 2048, t, 2048);
  p_ntts(th, 2048);
  p_cmul(ct, 2048, th, 2048, c);
  p_vsub(w, 2048, ct, 2048);
}

static uint64_t p_hints(uint8_t y[restrict 83], const uint32_t r[2048], const uint32_t w1[2048]) {
  p_bzero(y, 83);
  uint64_t n = 0;
  uint64_t ok = 1;
  for (uint64_t i = 0; i < 8; i++) {
    for (uint64_t j = 0; j < 256; j++) {
      uint32_t x = r[256 * i + j];
      uint32_t u = (x + 261887) / 523776;
      uint32_t w = w1[256 * i + j];
      if (u % 16 != w) {
        if (n < 75) {
          y[n] = (uint8_t)j;
        }
        n += 1;
        if (u * 523776 < x) {
          if ((u + 1) % 16 != w) {
            ok = 0;
          }
        } else if ((u + 15) % 16 != w) {
          ok = 0;
        }
      }
    }
    if (n <= 75) {
      y[75 + i] = (uint8_t)n;
    } else {
      ok = 0;
    }
  }
  return ok;
}

static void p_vfrom(uint32_t x, uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    uint32_t subq_r = p_subq(x, a[i]);
    a[i] = subq_r;
  }
}

static uint64_t p_vin(uint32_t lo, uint32_t hi, const uint32_t *a, uint64_t a_len) {
  uint64_t ok = 1;
  for (uint64_t i = 0; i < a_len; i++) {
    if (a[i] < lo || hi <= a[i]) {
      ok = 0;
    }
  }
  return ok;
}

static PROG_APART uint64_t p_assemble(uint64_t k, uint8_t sig[restrict 4627], uint32_t z[restrict 1792], const uint32_t A[14336], const uint8_t pk[2592], const uint8_t ct[64], const uint32_t c[256], const uint32_t w1[2048]) {
  uint32_t t[2048] = {0};
  uint32_t r[2048] = {0};
  p_shift(k, z);
  p_unpack(10, t, 2048, pk + 32, 2560);
  for (uint64_t n = 0; n < 2048; n++) {
    t[n] = 8192 * t[n];
  }
  p_back(r, A, z, c, t);
  uint64_t ok = p_hints(sig + 4544, r, w1);
  p_vfrom(524288, z, 1792);
  uint64_t vin_r = p_vin(121, 1048456, z, 1792);
  ok &= vin_r;
  if (ok == 1) {
    p_bcopy(sig, 64, ct, 64);
    p_pack(20, sig + 64, 4480, z, 1792);
  }
  return ok;
}

static PROG_APART uint64_t p_r_asm(uint64_t g, uint8_t sig[restrict 4627], uint64_t v[restrict 1792], const uint8_t *pub, uint64_t pub_len, const uint8_t cb[51600], const uint8_t pc[1536], const uint8_t ks[192]) {
  uint32_t A[14336] = {0};
  uint16_t e[12288] = {0};
  uint16_t w[2048] = {0};
  uint8_t y[64] = {0};
  uint64_t a[1792] = {0};
  uint32_t z[1792] = {0};
  uint32_t u[2048] = {0};
  uint8_t p[1024] = {0};
  uint8_t ct[64] = {0};
  uint32_t c[256] = {0};
  uint64_t j = g >> 1;
  p_expandA(A, pub + 8192);
  p_offsets(e, A);
  p_r_spot(j, y, w, A, pub, pub_len, cb);
  uint64_t k = p_r_offset(ks + 64 * j, pc + 256 * g, e, w, pub + 256);
  p_j_unpack(8380417, a, 1792, pub + (40960 + 5376 * j), 5376);
  p_j_vadd(8380417, v, 1792, a, 1792);
  for (uint64_t n = 0; n < 512; n++) {
    uint64_t j_add_r = p_j_add(v[512 + n], ((uint64_t)y[n >> 3] >> (n & 7)) & 1, 8380417);
    v[512 + n] = j_add_r;
  }
  p_j_narrow(z, 1792, v, 1792);
  p_j_high(k, u, e, w);
  p_pack(4, p, 1024, u, 2048);
  p_shake256_2(pub + 256, 64, p, 1024, ct, 64);
  p_ballt(c, ct);
  uint64_t ok = p_assemble(k, sig, z, A, pub + 8192, ct, c, u);
  return ok;
}

static PROG_APART void p_r_gather(uint8_t *restrict sec, uint64_t sec_len, uint8_t sig[restrict 4627], uint8_t st[restrict 16], const uint8_t *pub, uint64_t pub_len, const uint8_t cb[51600], const uint8_t pc[1536], const uint8_t ks[192]) {
  uint64_t a[229376] = {0};
  uint64_t x[128] = {0};
  uint64_t v[1792] = {0};
  uint64_t f = pub[2];
  uint64_t c = p_r_zrows(128, a, x, sec, sec_len, pub);
  uint64_t r = p_r_sift(f, 2 * f + 1, 1792, 8380417, a, c * 1792, x, c);
  if (r != 0) {
    p_r_zname(sec, sec_len, pub, x, r);
    p_r_at(f, 0, 8380417, v, 1792, a, c * 1792, x, c);
    uint64_t r_asm_r = p_r_asm(st[0], sig, v, pub, pub_len, cb, pc, ks);
    uint8_t r_asm_r_2 = (uint8_t)r_asm_r;
    st[5] = r_asm_r_2;
    st[1] = 1;
  } else {
    c = p_r_zrows(f + 1, a, x, sec, sec_len, pub);
    r = p_r_sift(f, 0, 1792, 8380417, a, c * 1792, x, c);
    if (r != 0) {
      p_r_at(f, 0, 8380417, v, 1792, a, c * 1792, x, c);
      uint64_t r_asm_r_3 = p_r_asm(st[0], sig, v, pub, pub_len, cb, pc, ks);
      uint8_t r_asm_r_4 = (uint8_t)r_asm_r_3;
      st[5] = r_asm_r_4;
      st[1] = st[5];
      st[3] = 1;
    }
  }
}

static void p_r_think(uint8_t *restrict sec, uint64_t sec_len, uint8_t st[restrict 16], uint8_t cb[restrict 51600], uint8_t pc[restrict 1536], uint8_t ks[restrict 192], uint8_t sig[restrict 4627], const uint8_t *pub, uint64_t pub_len) {
  uint64_t old = st[8];
  for (uint64_t i = 0; i < 128; i++) {
    if (i < pub[4]) {
      p_r_peel(i, sec, sec_len, pub);
    }
  }
  p_r_list(0, sec, sec_len, cb, st, pub);
  if (old == 1) {
    if (st[6] == 0) {
      p_r_pick(pc, ks, st, pub, pub_len, cb);
    }
    p_r_list(1, sec, sec_len, cb, st, pub);
    for (uint64_t j = 0; j < 3; j++) {
      p_r_level(j, sec, sec_len, cb, st, pub);
    }
    if (st[0] < 6 && st[1] == 0 && st[2] == 0) {
      p_r_gather(sec, sec_len, sig, st, pub, pub_len, cb, pc, ks);
    }
  }
}

static uint64_t p_r_back(uint64_t g, const uint8_t hd[512]) {
  uint64_t r = 0;
  for (uint64_t k = 0, k_end = hd[5]; k < k_end; k++) {
    uint64_t c = p_j_code(k, hd + 8, 8);
    if ((g >> 1) < k && c < 992) {
      r = 1;
    }
  }
  return r;
}

static inline uint64_t p_r_keyed(const uint8_t h[32], const uint8_t st[16]) {
  return st[0] < 6 && h[11] == (uint8_t)((st[0] >> 1) + 1);
}

static inline uint64_t p_r_waits(const uint8_t h[32], const uint8_t st[16]) {
  return h[0] != 0 && h[5] == 0 && (st[1] & h[7]) == 0;
}

static inline void p_r_mark(uint64_t a, uint8_t h[restrict 32], const uint8_t st[16]) {
  uint64_t b = p_r_keyed(h, st);
  uint64_t c = p_r_waits(h, st);
  if (a == 0) {
    if (b == 1 && h[5] == 0 && h[6] == 0 && h[7] == 0 && h[0] == 0) {
      if (st[1] == 1) {
        h[1] = 7;
        h[7] = 1;
        h[8] = 1;
      } else if (h[12] == 0) {
        h[0] = 6;
        h[1] = 6;
        h[7] = 1;
        h[8] = 1;
      }
    }
  } else if (a == 1) {
    h[6] = (uint8_t)(h[6] | c);
  } else if (h[7] == 0 && h[5] == 0) {
    h[1] = (uint8_t)(8 - b);
    h[7] = 1;
    h[8] = (uint8_t)b;
  }
}

static void p_r_each(uint64_t w, uint64_t a, uint8_t *restrict sec, uint64_t sec_len, const uint8_t st[16]) {
  for (uint64_t i = 0, i_end = w; i < i_end; i++) {
    p_r_mark(a, sec + 262144 * i, st);
  }
}

static inline uint64_t p_r_stage(const uint8_t h[32]) {
  uint64_t k = 5;
  if (h[10] == 0) {
    k = 2;
  } else if (h[17] == 0) {
    k = 3;
  } else if (h[18] == 0) {
    k = 4;
  }
  return k;
}

static uint64_t p_r_offer(uint64_t i, uint8_t m[restrict 128], const uint8_t *sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint64_t k = p_r_stage(sec + 262144 * i);
  uint64_t j = sec[262144 * i + 11];
  uint64_t c = 0;
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    uint64_t b = 0;
    if (k == 2) {
      b = sec[262144 * u + 9];
    } else if (k != 5) {
      b = p_r_has(k - 3, u, sec, sec_len);
    } else if (j < 3) {
      uint64_t r_gives_r = p_r_gives(i, j, u, sec, sec_len);
      b = r_gives_r & (sec[262144 * i + 1024 + 128 * j + u] == 0);
    }
    if (u == i) {
      b = 0;
    }
    m[u] = (uint8_t)b;
    c += b;
  }
  return c;
}

static uint64_t p_r_due(uint64_t i, uint64_t c, const uint8_t m[128], const uint8_t *sec, uint64_t sec_len, const uint8_t st[16], const uint8_t hd[512]) {
  uint8_t x[128] = {0};
  uint64_t y = 262144 * i;
  uint64_t k = p_r_stage(sec + y);
  uint64_t j = sec[y + 11];
  uint64_t d = (uint64_t)2 * hd[2];
  uint64_t r_keyed_r = p_r_keyed(sec + y, st);
  uint64_t ok = sec[y] == 0 && sec[y + 5] == 0 && sec[y + 6] == 0 && sec[y + 7] == 0 && r_keyed_r == 0;
  if (k == 5) {
    if (j < 3) {
      uint64_t n = p_r_points(i, j, 1, x, sec, sec_len, hd);
      ok = ok & st[10 + j] & (0 < c) & (d < n);
    } else {
      ok = 0;
    }
  } else {
    uint64_t fresh = sec[y + 2] != k;
    for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
      fresh |= m[u] & (sec[y + 128 + u] ^ 1);
    }
    if (k == 2) {
      uint64_t r_wide_r = p_r_wide(i, hd, m);
      ok = ok & fresh & r_wide_r;
    } else {
      ok = ok & fresh & st[5 + k] & (d <= c);
    }
  }
  return ok;
}

static PROG_APART void p_r_ring(uint8_t *restrict sec, uint64_t sec_len, const uint8_t st[16], const uint8_t hd[512]) {
  uint8_t due[128] = {0};
  uint8_t m[16384] = {0};
  for (uint64_t i = 0, i_end = hd[4]; i < i_end; i++) {
    uint64_t c = p_r_offer(i, m + 128 * i, sec, sec_len, hd);
    uint64_t r_due_r = p_r_due(i, c, m + 128 * i, sec, sec_len, st, hd);
    uint8_t r_due_r_2 = (uint8_t)r_due_r;
    due[i] = r_due_r_2;
  }
  for (uint64_t i = 0, i_end = hd[4]; i < i_end; i++) {
    if (due[i] == 1) {
      uint64_t y = 262144 * i;
      uint64_t k = p_r_stage(sec + y);
      sec[y] = (uint8_t)k;
      sec[y + 1] = (uint8_t)k;
      sec[y + 2] = (uint8_t)k;
      sec[y + 4] = sec[y + 11];
      p_bcopy(sec + (y + 128), 128, m + 128 * i, 128);
    }
  }
}

static uint64_t p_r_count(uint64_t w, uint64_t a, const uint8_t *sec, uint64_t sec_len, const uint8_t st[16]) {
  uint64_t c = 0;
  for (uint64_t i = 0, i_end = w; i < i_end; i++) {
    uint64_t y = 262144 * i;
    if (a == 0) {
      c += 2 <= sec[y + 1] && sec[y + 1] <= 6;
    } else if (a == 1) {
      uint64_t r_keyed_r = p_r_keyed(sec + y, st);
      c += r_keyed_r & (sec[y + 5] == 0);
    } else {
      uint64_t r_waits_r = p_r_waits(sec + y, st);
      c += r_waits_r;
    }
  }
  return c;
}

static uint64_t p_r_calls(uint64_t late, uint8_t *restrict sec, uint64_t sec_len, const uint8_t st[16], const uint8_t hd[512]) {
  uint64_t w = hd[4];
  p_r_ring(sec, sec_len, st, hd);
  uint64_t keys = p_r_count(w, 1, sec, sec_len, st);
  uint64_t calls = p_r_count(w, 0, sec, sec_len, st);
  if (st[1] == 1 || st[3] == 1 || (uint64_t)2 * hd[2] < keys || calls == 0) {
    p_r_each(w, 0, sec, sec_len, st);
  }
  calls = p_r_count(w, 0, sec, sec_len, st);
  uint64_t pend = p_r_count(w, 2, sec, sec_len, st);
  return calls != 0 || (late != 1 && pend != 0);
}

static void p_r_wave(uint64_t late, uint8_t *restrict sec, uint64_t sec_len, uint8_t st[restrict 16], const uint8_t hd[512]) {
  uint64_t b = p_r_back(st[0], hd);
  uint64_t stay = 0;
  if (st[2] == 0 && (st[1] == 0 || b == 1)) {
    if (late == 1) {
      p_r_each(hd[4], 1, sec, sec_len, st);
      st[7] += (uint8_t)(st[7] < 9);
    }
    if (st[7] < 9) {
      stay = p_r_calls(late, sec, sec_len, st, hd);
    }
  }
  if (stay == 0) {
    p_r_each(hd[4], 2, sec, sec_len, st);
    st[4] = 1;
  }
}

static void p_r_report(uint64_t w, uint8_t out[restrict 5143], const uint8_t *sec, uint64_t sec_len, const uint8_t st[16], const uint8_t sig[4627]) {
  out[0] = st[0];
  out[1] = st[1];
  out[2] = st[4];
  out[3] = st[2];
  for (uint64_t i = 0, i_end = w; i < i_end; i++) {
    out[4 + i] = sec[262144 * i + 5];
    out[132 + i] = sec[262144 * i + 6];
    out[260 + i] = sec[262144 * i + 1];
    out[388 + i] = sec[262144 * i + 8];
  }
  p_bcopy(out + 516, 4627, sig, 4627);
}

static uint64_t p_r_slots(uint64_t i, uint64_t a, uint64_t n, uint64_t d, uint64_t o, uint8_t out[restrict 12288], const uint8_t *sec, uint64_t sec_len, const uint8_t hd[512]) {
  uint64_t y = o;
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    if (u != i) {
      if (d == 1) {
        out[y] = hd[384 + u];
      }
      if (sec[262144 * i + 128 + u] == 1) {
        uint64_t r_slot_r = p_r_slot(u, i);
        p_bcopy(out + (y + d), n, sec + (262144 * u + a + n * r_slot_r), n);
      }
      y = y + d + n;
    }
  }
  return y;
}

static inline void p_j_st3(uint64_t x, uint8_t s[restrict 3]) {
  s[0] = (uint8_t)(x >> 0);
  s[1] = (uint8_t)(x >> 8);
  s[2] = (uint8_t)(x >> 16);
}

static void p_j_pack(uint64_t p, uint8_t *restrict s, uint64_t s_len, const uint64_t *a, uint64_t a_len) {
  if (p == 8380417) {
    for (uint64_t i = 0; i < a_len; i++) {
      p_j_st3(a[i], s + 3 * i);
    }
  } else {
    for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
      p_j_st8(a[2 * i] + ((a[2 * i + 1] & 0x3fffffff) << 34), s + 9 * i);
      s[9 * i + 8] = (uint8_t)(a[2 * i + 1] >> 30);
    }
    if ((a_len & 1) == 1) {
      uint64_t o = 9 * (a_len >> 1);
      p_j_st3(a[a_len - 1], s + o);
      s[o + 3] = (uint8_t)(a[a_len - 1] >> 24);
      s[o + 4] = (uint8_t)(a[a_len - 1] >> 32);
    }
  }
}

static uint64_t p_r_vec(uint64_t k, uint64_t u, uint64_t o, uint8_t out[restrict 12288], const uint8_t cb[51600], const uint8_t hd[512]) {
  uint64_t v[10] = {0};
  uint64_t n = p_r_size(k, hd);
  uint64_t l = p_j_lenp(n);
  p_j_ld(v, n, cb + (10320 * k + 8 * n * (u + 1)), 8 * n);
  out[o] = (uint8_t)n;
  p_j_pack(UINT64_C(0x3cb0d0799), out + (o + 8), l, v, n);
  return o + 8 + l;
}

static uint64_t p_r_common(uint64_t k, uint64_t o, uint8_t out[restrict 12288], const uint8_t cb[51600], const uint8_t hd[512]) {
  uint64_t y = o + 10;
  out[o + 8] = hd[4];
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    out[y] = hd[384 + u];
    y = p_r_vec(k, u, y + 1, out, cb, hd);
  }
  return y + 1;
}

static uint64_t p_r_echo(uint64_t i, uint64_t k, uint64_t o, uint8_t out[restrict 12288], const uint8_t *sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512]) {
  uint64_t y = p_r_common(k, o, out, cb, hd);
  out[y + 22] = (uint8_t)(hd[4] - 1);
  y = p_r_slots(i, 98304 + 4096 * k, 32, 1, y + 24, out, sec, sec_len, hd);
  return y;
}

static PROG_APART uint64_t p_r_terms(uint64_t i, uint64_t j, uint8_t out[restrict 12288], const uint8_t *sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512]) {
  uint64_t v[1397] = {0};
  uint64_t c = 0;
  for (uint64_t u = 0, u_end = hd[4]; u < u_end; u++) {
    if (u != i) {
      uint64_t load64_r = p_load64(cb + (10320 * (2 + j) + 8 * (u + 1)));
      v[c] = load64_r;
      if (sec[262144 * i + 128 + u] == 1) {
        uint64_t r_slot_r = p_r_slot(u, i);
        p_j_ld(v + (c + 1), 10, sec + (262144 * u + 4104 + 30720 * j + 80 * r_slot_r), 80);
      }
      c += 11;
    }
  }
  uint64_t l = p_j_lenp(c);
  p_j_pack(UINT64_C(0x3cb0d0799), out + 4, l, v, c);
  return 4 + l;
}

static uint64_t p_r_dial(uint64_t i, uint64_t lk, uint64_t chalIx, uint8_t out[restrict 12288], const uint8_t *sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512]) {
  uint64_t key[10] = {0};
  uint64_t y = 262144 * i;
  uint64_t k = sec[y + 1];
  uint64_t l = 0;
  out[1] = hd[6];
  if (2 <= k && k <= 5) {
    out[0] = 8;
    out[2] = (uint8_t)(k - 2);
  }
  if (k == 2) {
    l = p_r_slots(i, 118784, 64, 0, 3, out, sec, sec_len, hd);
  } else if (k == 3) {
    l = p_r_echo(i, 0, 3, out, sec, sec_len, cb, hd);
    p_bcopy(out + l, 64, sec + (y + 2048), 64);
    l += 64;
  } else if (k == 4) {
    out[3] = (uint8_t)lk;
    l = p_r_echo(i, 1, 4, out, sec, sec_len, cb, hd);
  } else if (k == 5) {
    out[3] = sec[y + 4];
    l = p_r_terms(i, sec[y + 4], out, sec, sec_len, cb, hd);
  } else if (k == 6 || k == 7) {
    out[0] = 11;
    out[2] = (uint8_t)chalIx;
    out[3] = (uint8_t)(7 - k);
    p_j_ld(key, 10, sec + (y + 2112 + (uint64_t)80 * sec[y + 11]), 80);
    p_j_pack(UINT64_C(0x3cb0d0799), out + 4, 45, key, 10);
    l = 49;
  } else if (k == 8) {
    out[0] = 11;
    out[2] = 6;
    l = 49;
  }
  return l;
}

static void p_cshake256_7(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, const uint8_t *m3, uint64_t m3_len, const uint8_t *m4, uint64_t m4_len, const uint8_t *m5, uint64_t m5_len, const uint8_t *m6, uint64_t m6_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  p_sponge_start(state);
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  pos = p_sponge_absorb(pos, 136, state, m2, m2_len);
  pos = p_sponge_absorb(pos, 136, state, m3, m3_len);
  pos = p_sponge_absorb(pos, 136, state, m4, m4_len);
  pos = p_sponge_absorb(pos, 136, state, m5, m5_len);
  pos = p_sponge_absorb(pos, 136, state, m6, m6_len);
  p_sponge_squeeze(pos, 136, 4, state, out, out_len);
}

static void p_j_view(uint64_t m, uint64_t n, uint64_t aux, uint8_t next[restrict 64], const uint8_t th[64], const uint8_t *inp, uint64_t inp_len, const uint8_t *z, uint64_t z_len, const uint8_t *rc, uint64_t rc_len) {
  uint8_t h[4] = {0};
  h[0] = 66;
  h[3] = (uint8_t)aux;
  p_cshake256_7(h, 3, th, 64, inp, 8, z, z_len, inp + m, n - m, h + 3, 1, rc, rc_len, next, 64);
}

static PROG_APART uint64_t p_r_plead(uint64_t i, uint64_t u, uint64_t k, uint64_t m, uint8_t out[restrict 12288], const uint8_t *sec, uint64_t sec_len, const uint8_t cb[51600], const uint8_t hd[512], const uint8_t pc[1536]) {
  uint8_t t[12288] = {0};
  uint8_t c[5] = {0};
  uint64_t v[10] = {0};
  uint64_t s = p_r_slot(u, i);
  uint64_t y = 262144 * u;
  uint64_t l = 130;
  if (k == 0) {
    p_bcopy(out + 1, 64, hd + 128, 64);
    out[65] = 2;
    c[0] = 83;
    c[3] = hd[384 + u];
    c[4] = hd[384 + i];
    p_cshake256_4(c, 3, sec + (y + 118784 + 64 * s), 64, hd + 128, 64, c + 3, 2, out + 66, 64);
  } else if (k < 3) {
    out[0] = 1;
    if (k == 1) {
      p_bcopy(out + 1, 64, hd + 192, 64);
      out[65] = 13;
      l = 66;
    } else {
      uint64_t n = p_r_common(0, 0, t, cb, hd);
      p_j_view(8, n, 0, out + 1, hd + 192, t, 12288, t, 0, t, 0);
      out[65] = 16;
      out[66] = (uint8_t)m;
      p_bcopy(out + 67, 256 * m, pc, 256 * m);
      l = 67 + 256 * m;
    }
    l = p_r_vec(k - 1, u, l, out, cb, hd);
    p_bcopy(out + l, 32, sec + (y + 94208 + 4096 * k + 32 * s), 32);
    l += 32;
  } else {
    out[0] = 3;
    p_bcopy(out + 1, 64, hd + 64, 64);
    out[65] = hd[6];
    out[66] = (uint8_t)(k - 3);
    p_bcopy(out + 67, 5, cb + (10320 * (k - 1) + 8 * (u + 1)), 5);
    p_j_ld(v, 10, sec + (y + 4104 + 30720 * (k - 3) + 80 * s), 80);
    p_j_pack(UINT64_C(0x3cb0d0799), out + 72, 45, v, 10);
    p_bcopy(out + 117, 32, sec + (262144 * i + 94208 + 4096 * k + 32 * u), 32);
    l = 149;
  }
  return l;
}

static uint64_t p_j_okp(uint64_t n, uint64_t lo, uint64_t hi, const uint8_t *s, uint64_t s_len) {
  uint64_t bad = 0;
  for (uint64_t k = 0, k_end = n >> 1; k < k_end; k++) {
    uint64_t load64_r = p_load64(s + 9 * k);
    uint64_t a = load64_r & UINT64_C(0x3ffffffff);
    uint64_t load64_r_2 = p_load64(s + (9 * k + 1));
    uint64_t b = load64_r_2 >> 26;
    bad = bad | (a < lo) | (hi <= a) | (b < lo) | (hi <= b);
  }
  if ((n & 1) == 1) {
    uint64_t o = 9 * (n >> 1);
    uint32_t load32_r = p_load32(s + o);
    uint64_t c = load32_r + ((uint64_t)s[o + 4] << 32);
    bad = bad | (c < lo) | (hi <= c);
  }
  return bad ^ 1;
}

static uint64_t p_j_okq(uint64_t n, const uint8_t *s, uint64_t s_len) {
  uint64_t bad = 0;
  for (uint64_t k = 0, k_end = n; k < k_end; k++) {
    uint64_t a = s[3 * k] + ((uint64_t)s[3 * k + 1] << 8) + ((uint64_t)s[3 * k + 2] << 16);
    bad |= 8380417 <= a;
  }
  return bad ^ 1;
}

static uint64_t p_j_okv(uint64_t o, uint64_t a, uint64_t b, uint64_t lo, uint64_t hi, const uint8_t *s, uint64_t s_len) {
  uint64_t l = p_j_lenp(a);
  uint32_t load32_r = p_load32(s + (o - 8));
  uint32_t load32_r_2 = p_load32(s + (o - 4));
  uint64_t j_okp_r = p_j_okp(a, lo, hi, s + o, l);
  uint64_t j_okq_r = p_j_okq(b, s + (o + l), 3 * b);
  return (load32_r == a && load32_r_2 == b) & j_okp_r & j_okq_r;
}

static uint64_t p_j_echoed(const uint8_t *s, uint64_t s_len) {
  uint64_t ok = 0;
  if (41 <= s_len) {
    uint64_t l = 1;
    if (s[0] == 16) {
      l = 2 + (uint64_t)256 * s[1];
    }
    if (s[0] <= 16 && s[0] != 14 && l <= 1538 && l + 40 <= s_len) {
      uint64_t a = p_load32(s + l);
      uint64_t b = p_load32(s + (l + 4));
      uint64_t j_lenp_r = p_j_lenp(a);
      if (a <= 32768 && b <= 32768 && s_len == l + 40 + j_lenp_r + 3 * b) {
        ok = p_j_okv(l + 8, a, b, 0, UINT64_C(0x3cb0d0799), s, s_len);
        for (uint64_t k = 1, k_end = l; k < k_end; k++) {
          ok &= k == 1 || s[k] <= 1 || s[k] == 0xff;
        }
      }
    }
  }
  return ok;
}

static uint64_t p_j_claim(const uint8_t *s, uint64_t s_len, const uint8_t name[64]) {
  uint64_t n = 0;
  if (197 <= s_len) {
    if (s[131] == 0) {
      n = (uint64_t)64 * (s_len == 261 && s[196] <= 2);
    } else if (s[131] == 1) {
      uint64_t j_echoed_r = p_j_echoed(s + 196, s_len - 196);
      n = 32 * j_echoed_r;
    } else if (s[131] == 2) {
      n = (uint64_t)192 * (s_len == 388);
    } else if (s[131] == 3 && s_len == 248) {
      uint64_t j_okp_r = p_j_okp(1, 0, UINT64_C(0x3cb0d0799), s + 198, 5);
      uint64_t j_okp_r_2 = p_j_okp(10, 0, UINT64_C(0x3cb0d0799), s + 203, 45);
      n = 45 * ((s[196] < 24 && s[197] < 3) & j_okp_r & j_okp_r_2);
    }
    uint64_t same_r = p_same(s + 1, 64, name, 64);
    n = n * ((s[0] == 5) & same_r);
  }
  return n;
}

static uint64_t p_h_claim(const uint8_t *inp, uint64_t inp_len, const uint8_t name[64]) {
  uint64_t m = 0;
  if (229 <= inp_len) {
    m = p_j_claim(inp, inp_len - (uint64_t)32 * (inp[131] == 3), name);
    if (inp[65] == inp[66]) {
      m = 0;
    }
  }
  return m;
}

static void p_cshake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  p_sponge_start(state);
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  p_sponge_squeeze(pos, 136, 4, state, out, out_len);
}

static void p_h_made(uint64_t l, uint8_t *restrict pub, uint64_t pub_len, const uint8_t *a, uint64_t a_len) {
  uint8_t h[4] = {0};
  uint8_t dg[64] = {0};
  uint64_t g = (uint64_t)pub[3] - 1;
  uint64_t o = pub[6] == 0 ? 64 * g : 0;
  if (a_len != o + 32 * g) {
    pub[516 + l] = 1;
  } else {
    h[0] = 71;
    h[3] = 2;
    if (pub[6] == 0) {
      p_cshake256_4(h, 4, pub + 16385, 64, pub + 4, 1, a, o, dg, 64);
    } else {
      uint64_t s = p_load64(pub + 8);
      p_cshake256_2(h, 3, pub + 16451, s, dg, 64);
    }
    p_bcopy(pub + 128, 64, dg, 64);
    p_bcopy(pub + 2048, 32 * g, a + o, 32 * g);
    pub[512] = 1;
  }
}

static void p_h_said(uint64_t l, uint8_t *restrict pub, uint64_t pub_len, const uint8_t *a, uint64_t a_len) {
  uint64_t c = (uint64_t)32 * (pub[6] != 0 && pub[5] != l);
  if (a_len == 1 && a[0] == 0) {
    pub[900 + l] = 1;
  } else if (a_len == 1 + c && a[0] == 1) {
    pub[900 + l] = 2;
    p_bcopy(pub + (8192 + 32 * l), c, a + 1, c);
  } else {
    pub[516 + l] = 1;
  }
}

static void p_j_vtag(uint64_t a, uint64_t b, uint64_t w, uint8_t t[restrict 64], const uint8_t key[64], const uint8_t y[64]) {
  uint8_t h[6] = {0};
  h[0] = 81;
  h[3] = (uint8_t)a;
  h[4] = (uint8_t)b;
  h[5] = (uint8_t)w;
  p_cshake256_4(h, 3, key, 64, y, 64, h + 3, 3, t, 64);
}

static void p_cshake256_5(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, const uint8_t *m3, uint64_t m3_len, const uint8_t *m4, uint64_t m4_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  p_sponge_start(state);
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  pos = p_sponge_absorb(pos, 136, state, m2, m2_len);
  pos = p_sponge_absorb(pos, 136, state, m3, m3_len);
  pos = p_sponge_absorb(pos, 136, state, m4, m4_len);
  p_sponge_squeeze(pos, 136, 4, state, out, out_len);
}

static void p_j_runhash(uint64_t a, uint64_t b, uint8_t v[restrict 192], const uint8_t key[64], const uint8_t rid[64]) {
  uint8_t h[5] = {0};
  uint8_t y[64] = {0};
  h[0] = 73;
  h[3] = (uint8_t)(a < b ? a : b);
  h[4] = (uint8_t)(a < b ? b : a);
  p_cshake256_4(h, 3, key, 64, rid, 64, h + 3, 2, y, 64);
  h[0] = 77;
  p_cshake256_4(h, 3, y, 64, rid, 64, h + 3, 2, v, 192);
}

static void p_j_zero(uint64_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = 0;
  }
}

static PROG_APART void p_j_digits(uint64_t n, uint64_t p, uint64_t *restrict a, uint64_t a_len, const uint8_t s[2048]) {
  uint32_t l[512] = {0};
  uint64_t c[32] = {0};
  uint32_t p0 = (uint32_t)(p & 0xffffffffu);
  uint32_t p1 = (uint32_t)(p >> 32);
  for (uint64_t j = 0; j < 32; j++) {
    for (uint64_t i = 0; i < 16; i++) {
      uint32_t load32_r = p_load32(s + (64 * j + 4 * i));
      l[32 * i + j] = load32_r;
    }
  }
  for (uint64_t k = 0, k_end = n; k < k_end; k++) {
    p_j_zero(c, 32);
    for (uint64_t i = 0; i < 16; i++) {
      uint64_t o = 32 * i;
      for (uint64_t j = 0; j < 32; j++) {
        uint32_t y = l[o + j];
        uint64_t z = c[j];
        uint64_t x = (uint64_t)y * p0 + (z & 0xffffffffu);
        c[j] = (uint64_t)y * p1 + (z >> 32) + (x >> 32);
        l[o + j] = (uint32_t)x;
      }
    }
    for (uint64_t j = 0; j < 32; j++) {
      a[n * j + k] = c[j];
    }
  }
}

static PROG_APART void p_j_late(uint64_t l, uint64_t k, uint64_t p, uint64_t v[restrict 256], const uint8_t key[64], const uint8_t rid[64]) {
  uint8_t h[6] = {0};
  uint8_t s[2048] = {0};
  uint64_t b = (l < k ? 527 : 1039) + 16 * p;
  h[0] = 75;
  h[1] = (uint8_t)(b & 0xff);
  h[2] = (uint8_t)(b >> 8);
  h[3] = (uint8_t)(l < k ? l : k);
  h[4] = (uint8_t)(l < k ? k : l);
  p_cshake256_4(h, 3, key, 64, rid, 64, h + 3, 3, s, 1024);
  p_j_digits(8, UINT64_C(0x3cb0d0799), v, 256, s);
}

static PROG_APART void p_j_term(uint64_t x, uint64_t i, uint64_t k, uint64_t p, uint64_t j, uint64_t r[restrict 10], const uint8_t key[64], const uint8_t rid[64]) {
  uint64_t v[256] = {0};
  p_j_late(i, k, p, v, key, rid);
  uint64_t u = p_j_up(x, UINT64_C(0x3cb0d0799));
  for (uint64_t e = 0; e < 10; e++) {
    uint64_t j_montp_r = p_j_montp(v[60 + 20 * j + e], u);
    uint64_t j_add_r = p_j_add(j_montp_r, v[70 + 20 * j + e], UINT64_C(0x3cb0d0799));
    r[e] = j_add_r;
  }
}

static void p_j_value(uint8_t v[restrict 192], const uint8_t key[64], const uint8_t *s, uint64_t s_len) {
  uint8_t h[5] = {0};
  uint8_t t[64] = {0};
  uint64_t r[10] = {0};
  uint64_t x[1] = {0};
  h[3] = s[66];
  h[4] = s[65];
  if (s[131] == 0) {
    h[0] = 83;
    p_j_vtag(s[66], s[65], s[196], t, key, s + 132);
    p_cshake256_4(h, 3, t, 64, s + 132, 64, h + 3, 2, v, 64);
  } else if (s[131] == 1) {
    h[0] = 74;
    p_cshake256_5(h, 3, key, 64, s + 132, 64, h + 3, 2, s + 196, s_len - 228, v, 32);
  } else if (s[131] == 2) {
    p_j_runhash(s[65], s[66], v, key, s + 132);
  } else {
    p_j_unpack(UINT64_C(0x3cb0d0799), x, 1, s + 198, 5);
    p_j_term(x[0], s[65], s[66], s[196], s[197], r, key, s + 132);
    p_j_pack(UINT64_C(0x3cb0d0799), v, 45, r, 10);
  }
}

static uint64_t p_j_printed(const uint8_t key[64], const uint8_t *s, uint64_t s_len) {
  uint8_t v[192] = {0};
  p_j_runhash(s[65], s[66], v, key, s + 1);
  uint64_t same_r = p_same(v, 64, s + 67, 64);
  return same_r;
}

static uint64_t p_h_true(uint64_t m, const uint8_t key[64], const uint8_t *s, uint64_t s_len) {
  uint8_t v[192] = {0};
  uint8_t u[192] = {0};
  p_j_value(v, key, s, s_len);
  p_j_value(u, key, s, s_len);
  uint64_t j_printed_r = p_j_printed(key, s, s_len);
  uint64_t same_r = p_same(v, m, s + (s_len - m), m);
  uint64_t same_r_2 = p_same(u, 192, v, 192);
  return j_printed_r & same_r & same_r_2;
}

static uint64_t p_h_count(uint64_t v, const uint8_t *a, uint64_t a_len) {
  uint64_t c = 0;
  for (uint64_t l = 0; l < a_len; l++) {
    c += a[l] == v;
  }
  return c;
}

static void p_h_ask(uint64_t s, uint64_t a, uint64_t b, uint64_t x, uint8_t *restrict pub, uint64_t pub_len) {
  pub[1] = (uint8_t)s;
  pub[514] = (uint8_t)(s == 4);
  for (uint64_t l = 0; l < 128; l++) {
    uint8_t y = (uint8_t)(a <= l && l < b && l != x);
    pub[256 + l] = y;
    pub[772 + l] = y;
  }
}

static void p_h_step(uint8_t *restrict pub, uint64_t pub_len) {
  uint64_t s = pub[1];
  uint64_t n = pub[3];
  uint64_t i = pub[4];
  uint64_t j = pub[5];
  uint64_t no = p_h_count(1, pub + 900, n);
  uint64_t yes = p_h_count(2, pub + 900, n);
  if (s == 0) {
    p_h_ask(1, i, i + 1, 128, pub, pub_len);
  } else if (s == 1 && pub[512] == 1) {
    p_h_ask(2, 0, n, i, pub, pub_len);
  } else if (s == 2 && no <= pub[2] && pub[6] != 0 && pub[256 + j] == 0) {
    p_h_ask(3, j, j + 1, 128, pub, pub_len);
  } else {
    if (s == 2 && pub[2] < no) {
      pub[516 + i] = 1;
    } else if (s != 1 && pub[6] != 0 && pub[516 + i] == 0 && pub[516 + j] == 0) {
      uint64_t f = pub[2];
      pub[644 + i] = (uint8_t)(pub[900 + j] != 2 && yes < 2 * f);
      pub[644 + j] = 1;
    }
    p_h_ask(4, 0, 0, 128, pub, pub_len);
  }
}

static PROG_APART void prog_r_open_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint64_t n = p_r_sheet(inp, inp_len, priv, priv_len, coins, coins_len);
  if (n != 0 && msg_len != 0) {
    p_r_head(n, pub, inp, inp_len, msg, msg_len, priv, priv_len);
    pub[512] = 8;
    p_bcopy(pub + 8192, 2592, priv, 2592);
    p_bcopy(pub + 12288, 8192 * n, priv + 2732, 8192 * n);
    p_bcopy(pub + 40960, 16128, coins, coins_len);
    for (uint64_t i = 0, i_end = pub[4]; i < i_end; i++) {
      sec[262144 * i] = 1;
    }
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, inp, 0, inp, 0);
  return;
}
void prog_r_open(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->r_open, sizeof work->r_open);
  prog_r_open_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_r_take_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const su = work->r_take.su;
  uint64_t i = msg[0];
  if (pub[0] == 1 && i < pub[4] && pub[516] == 0) {
    if (sec[262144 * i] != 0 && sec[262144 * i + 5] == 0) {
      uint64_t all = p_r_sumu(i, su, sec, sec_len, pub);
      p_r_answer(i, pub[512], sec + 262144 * i, pub, inp, inp_len, su);
    }
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, inp, 0, inp, 0);
  return;
}
void prog_r_take(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->r_take, sizeof work->r_take);
  prog_r_take_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_r_next_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const st = work->r_next.st;
  uint8_t *const cb = work->r_next.cb;
  uint8_t *const pc = work->r_next.pc;
  uint8_t *const ks = work->r_next.ks;
  uint8_t *const sig = work->r_next.sig;
  uint8_t *const out = work->r_next.out;
  if (pub[0] != 1) {
    out[2] = 1;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, out, 3, out, 0);
    return;
  }
  if (pub[516] == 0) {
    p_bcopy(st, 16, pub + 512, 16);
    p_bcopy(cb, 51600, pub + 65536, 51600);
    p_bcopy(pc, 1536, pub + 1024, 1536);
    p_bcopy(ks, 192, pub + 2560, 192);
    p_bcopy(sig, 4627, pub + 3072, 4627);
    p_r_think(sec, sec_len, st, cb, pc, ks, sig, pub, pub_len);
    p_r_wave(inp[0], sec, sec_len, st, pub);
    p_bcopy(pub + 512, 16, st, 16);
    p_bcopy(pub + 65536, 51600, cb, 51600);
    p_bcopy(pub + 1024, 1536, pc, 1536);
    p_bcopy(pub + 2560, 192, ks, 192);
    p_bcopy(pub + 3072, 4627, sig, 4627);
  }
  p_r_report(pub[4], out, sec, sec_len, pub + 512, pub + 3072);
  uint64_t l = 516 + (uint64_t)4627 * pub[517];
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, out, l, out, 0);
  return;
}
void prog_r_next(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->r_next, sizeof work->r_next);
  prog_r_next_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_r_call_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const out = work->r_call.out;
  uint64_t i = inp[0];
  uint64_t l = 0;
  if (pub[0] == 1 && i < pub[4]) {
    uint64_t lk = inp[1] & (((uint64_t)1 << (uint8_t)((uint32_t)2 * pub[5])) - 1);
    l = p_r_dial(i, lk, pub[512], out, sec, sec_len, pub + 65536, pub);
    if (sec[262144 * i + 1] == 4) {
      sec[262144 * i + 3] = (uint8_t)lk;
    }
    sec[262144 * i + 1] = 0;
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, out, l, out, 0);
  return;
}
void prog_r_call(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->r_call, sizeof work->r_call);
  prog_r_call_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_r_claim_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const out = work->r_claim.out;
  uint64_t i = inp[0];
  uint64_t u = inp[1];
  uint64_t k = inp[2];
  uint64_t l = 0;
  if (pub[0] == 1 && i < pub[4] && u < pub[4] && u != i && k < 6) {
    if (sec[262144 * i + 256 + 128 * k + u] == 1 && (k == 0 || pub[518] != 0)) {
      l = p_r_plead(i, u, k, pub[518], out, sec, sec_len, pub + 65536, pub, pub + 1024);
    }
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, out, l, out, 0);
  return;
}
void prog_r_claim(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->r_claim, sizeof work->r_claim);
  prog_r_claim_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_h_open_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  if (msg_len != 8813) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  uint64_t m = p_h_claim(inp, inp_len, msg);
  if (m == 0 && inp_len != 1) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  uint8_t i = inp[m == 0 ? 0 : 65];
  uint8_t j = inp[m == 0 ? 0 : 66];
  uint8_t n = msg[8810];
  if (msg[8809] < 192 || 128 < n || n <= i || n <= j) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  pub[0] = 1;
  pub[2] = (uint8_t)(msg[8809] - 192);
  pub[3] = n;
  pub[4] = i;
  pub[5] = j;
  pub[16384] = 13;
  p_bcopy(pub + 16385, 64, msg, 64);
  if (m != 0) {
    uint64_t c = (uint64_t)32 * (inp[131] == 3);
    pub[6] = (uint8_t)m;
    pub[7] = (uint8_t)c;
    p_j_st8(inp_len - c, pub + 8);
    p_bcopy(pub + 16451, inp_len, inp, inp_len);
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, inp, 0, inp, 0);
  return;
}
void prog_h_open(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->h_open, sizeof work->h_open);
  prog_h_open_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_h_take_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint64_t l = msg[0] & 127;
  if (pub[0] == 0 || pub[256 + l] == 0) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  pub[256 + l] = 0;
  if (inp_len == 0) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  if (pub[1] == 1) {
    p_h_made(l, pub, pub_len, inp, inp_len);
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  if (pub[1] == 2) {
    p_h_said(l, pub, pub_len, inp, inp_len);
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  if (inp_len != 64) {
    pub[516 + l] = 1;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  uint64_t s = p_load64(pub + 8);
  uint64_t x = p_h_true(pub[6], inp, pub + 16451, s);
  uint64_t y = (uint64_t)reveal64(io, x);
  if (y == 1) {
    pub[(uint64_t)516 + pub[4]] = 1;
    p_bcopy(pub + 192, 64, inp, inp_len);
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, inp, 0, inp, 0);
  return;
}
void prog_h_take(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->h_take, sizeof work->h_take);
  prog_h_take_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_h_next_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const r = work->h_next.r;
  if (pub[0] == 0) {
    r[2] = 1;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, r, 3, r, 0);
    return;
  }
  uint64_t c = p_h_count(1, pub + 256, pub[3]);
  if (pub[1] != 4 && (c == 0 || inp[0] == 1)) {
    p_h_step(pub, pub_len);
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, pub + 512, 516, pub, 0);
  return;
}
void prog_h_next(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->h_next, sizeof work->h_next);
  prog_h_next_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}

static PROG_APART void prog_h_call_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const t = work->h_call.t;
  uint64_t l = inp[0] & 127;
  if (pub[0] == 0 || pub[772 + l] == 0) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, inp, 0, inp, 0);
    return;
  }
  pub[772 + l] = 0;
  pub[16449] = (uint8_t)l;
  uint64_t s = p_load64(pub + 8);
  if (pub[1] == 1) {
    pub[16450] = (uint8_t)(pub[6] != 0);
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, pub + 16384, 67 + s + pub[7], pub, 0);
    return;
  }
  uint64_t i = pub[4];
  uint64_t o = 2048 + 32 * (l - (i < l));
  if (pub[1] == 2) {
    p_bcopy(t, 66, pub + 16384, 66);
    t[66] = 2;
    t[67] = (uint8_t)i;
    t[68] = (uint8_t)(pub[6] == 0 ? l : pub[5]);
    p_bcopy(t + 69, 64, pub + 128, 64);
    p_bcopy(t + 133, 32, pub + o, 32);
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, t, 165, t, 0);
    return;
  }
  uint64_t c = (uint64_t)32 * pub[3];
  p_bcopy(t, 4096, pub + 8192, 4096);
  p_bcopy(t + 32 * i, 32, pub + o, 32);
  pub[16450] = 3;
  p_bcopy(pub + (16451 + s), c, t, c);
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, pub + 16384, 67 + s + c, pub, 0);
  return;
}
void prog_h_call(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->h_call, sizeof work->h_call);
  prog_h_call_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
}
