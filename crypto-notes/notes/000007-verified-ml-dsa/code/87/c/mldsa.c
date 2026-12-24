#include "mldsa.h"
#include <limits.h>
#if !defined(__x86_64__) && !defined(__aarch64__) && !defined(MLDSA_ANY_TARGET)
#error "On other targets compilers were seen to branch on secrets. Define MLDSA_ANY_TARGET to build all the same."
#endif
#if defined(__GNUC__)
#pragma GCC diagnostic ignored "-Wunused-function"
#pragma GCC diagnostic ignored "-Wunused-parameter"
#endif
typedef char mldsa_int_has_32_bits[INT_MAX == 2147483647 ? 1 : -1];

/* Value barriers: the compiler learns nothing of the value that passes. They are a best effort; timing is tested on each binary. */
#if defined(__GNUC__)
static inline uint32_t hide32(uint32_t x) { __asm__("" : "+r"(x)); return x; }
static inline uint64_t hide64(uint64_t x) { __asm__("" : "+r"(x)); return x; }
static inline void wipe(void *p, uint64_t n) { __builtin_memset(p, 0, n); __asm__ __volatile__("" : : "r"(p) : "memory"); }
#define MLDSA_APART __attribute__((noinline))
#else
#define MLDSA_APART
static inline uint32_t hide32(uint32_t x) { volatile uint32_t y = x; return y; }
static inline uint64_t hide64(uint64_t x) { volatile uint64_t y = x; return y; }
static inline void wipe(void *p, uint64_t n) { volatile uint8_t *q = p; for (uint64_t i = 0; i < n; i++) q[i] = 0; }
#endif
static MLDSA_APART void burn(uint64_t n) { uint8_t stack[n]; wipe(stack, n); }
static inline void patch(uint8_t *restrict dst, const uint8_t *src, uint64_t n) { for (uint64_t i = 0; i < n; i++) dst[i] = src[i]; }
static inline void reveal(const mldsa_io *io, uint8_t *dst, const uint8_t *src, uint64_t n) {
  patch(dst, src, n);
  io->reveal(io->ctx, dst, n);
}
static inline uint64_t reveal64(const mldsa_io *io, uint64_t x) {
  uint8_t b[8];
  for (int i = 0; i < 8; i++) b[i] = (uint8_t)(x >> (8 * i));
  io->reveal(io->ctx, b, 8);
  x = 0;
  for (int i = 0; i < 8; i++) x |= (uint64_t)b[i] << (8 * i);
  return x;
}

static inline uint32_t ct_lt32(uint32_t a, uint32_t b) { return hide32((uint32_t)(hide64((uint64_t)a - b) >> 63)); }
static inline uint32_t ct_eq32(uint32_t a, uint32_t b) { return hide32((uint32_t)(hide64((uint64_t)(a ^ b) - 1) >> 63)); }
static inline uint32_t ct_le32(uint32_t a, uint32_t b) { return hide32(ct_lt32(b, a) ^ 1); }
static inline uint64_t rotl64(uint64_t x, uint64_t n) { return (x << n) | (x >> ((64 - n) & 63)); }

static const uint64_t p_keccak_rc[24] = {
  1, 32898, UINT64_C(0x800000000000808a), UINT64_C(0x8000000080008000),
  32907, 0x80000001u, UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008009),
  138, 136, 0x80008009u, 0x8000000au,
  0x8000808bu, UINT64_C(0x800000000000008b), UINT64_C(0x8000000000008089), UINT64_C(0x8000000000008003),
  UINT64_C(0x8000000000008002), UINT64_C(0x8000000000000080), 32778, UINT64_C(0x800000008000000a),
  UINT64_C(0x8000000080008081), UINT64_C(0x8000000000008080), 0x80000001u, UINT64_C(0x8000000080008008)
};

static const uint32_t p_twiddles[256] = {
  4193792, 25847, 5771523, 7861508, 237124, 7602457, 7504169, 466468, 1826347, 2353451, 8021166, 6288512,
  3119733, 5495562, 3111497, 2680103, 2725464, 1024112, 7300517, 3585928, 7830929, 7260833, 2619752, 6271868,
  6262231, 4520680, 6980856, 5102745, 1757237, 8360995, 4010497, 280005, 2706023, 95776, 3077325, 3530437,
  6718724, 4788269, 5842901, 3915439, 4519302, 5336701, 3574422, 5512770, 3539968, 8079950, 2348700, 7841118,
  6681150, 6736599, 3505694, 4558682, 3507263, 6239768, 6779997, 3699596, 811944, 531354, 954230, 3881043,
  3900724, 5823537, 2071892, 5582638, 4450022, 6851714, 4702672, 5339162, 6927966, 3475950, 2176455, 6795196,
  7122806, 1939314, 4296819, 7380215, 5190273, 5223087, 4747489, 126922, 3412210, 7396998, 2147896, 2715295,
  5412772, 4686924, 7969390, 5903370, 7709315, 7151892, 8357436, 7072248, 7998430, 1349076, 1852771, 6949987,
  5037034, 264944, 508951, 3097992, 44288, 7280319, 904516, 3958618, 4656075, 8371839, 1653064, 5130689,
  2389356, 8169440, 759969, 7063561, 189548, 4827145, 3159746, 6529015, 5971092, 8202977, 1315589, 1341330,
  1285669, 6795489, 7567685, 6940675, 5361315, 4499357, 4751448, 3839961, 2091667, 3407706, 2316500, 3817976,
  5037939, 2244091, 5933984, 4817955, 266997, 2434439, 7144689, 3513181, 4860065, 4621053, 7183191, 5187039,
  900702, 1859098, 909542, 819034, 495491, 6767243, 8337157, 7857917, 7725090, 5257975, 2031748, 3207046,
  4823422, 7855319, 7611795, 4784579, 342297, 286988, 5942594, 4108315, 3437287, 5038140, 1735879, 203044,
  2842341, 2691481, 5790267, 1265009, 4055324, 1247620, 2486353, 1595974, 4613401, 1250494, 2635921, 4832145,
  5386378, 1869119, 1903435, 7329447, 7047359, 1237275, 5062207, 6950192, 7929317, 1312455, 3306115, 6417775,
  7100756, 1917081, 5834105, 7005614, 1500165, 777191, 2235880, 3406031, 7838005, 5548557, 6709241, 6533464,
  5796124, 4656147, 594136, 4603424, 6366809, 2432395, 2454455, 8215696, 1957272, 3369112, 185531, 7173032,
  5196991, 162844, 1616392, 3014001, 810149, 1652634, 4686184, 6581310, 5341501, 3523897, 3866901, 269760,
  2213111, 7404533, 1717735, 472078, 7953734, 1723600, 6577327, 1910376, 6712985, 7276084, 8119771, 4546524,
  5441381, 6144432, 7959518, 6094090, 183443, 7403526, 1612842, 4834730, 7826001, 3919660, 8332111, 7018208,
  3937738, 1400424, 7534263, 1976782
};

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

static void p_shake256_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  p_sponge_squeeze(pos, 136, 31, state, out, out_len);
}

static void p_shake128_2(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 168, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 168, state, m1, m1_len);
  p_sponge_squeeze(pos, 168, 31, state, out, out_len);
}

static inline uint32_t p_load24(const uint8_t s[3]) {
  return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16);
}

static uint64_t p_uniform(uint64_t k, uint32_t a[restrict 256], const uint8_t s[1008]) {
  uint64_t n = 0;
  for (uint64_t t = 0, t_end = k; t < t_end; t++) {
    uint32_t load24_r = p_load24(s + 3 * t);
    uint32_t z = load24_r & 0x7fffff;
    if (z < 8380417 && n < 256) {
      a[n] = z;
      n += 1;
    }
  }
  return n >> 8;
}

static uint64_t p_expand(uint32_t A[restrict 14336], const uint8_t rho[32]) {
  uint8_t s[1008] = {0};
  uint8_t ix[2] = {0};
  uint64_t ok = 1;
  for (uint64_t r = 0; r < 8; r++) {
    for (uint64_t c = 0; c < 7; c++) {
      ix[0] = (uint8_t)c;
      ix[1] = (uint8_t)r;
      p_shake128_2(rho, 32, ix, 2, s, 840);
      uint64_t a = p_uniform(280, A + 256 * (7 * r + c), s);
      if (a == 0) {
        p_shake128_2(rho, 32, ix, 2, s, 1008);
        a = p_uniform(336, A + 256 * (7 * r + c), s);
      }
      ok &= a;
    }
  }
  return ok;
}

static void p_vcopy(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = b[i];
  }
}

static void p_fifth(uint32_t a[restrict 256]) {
  for (uint64_t i = 0; i < 256; i++) {
    a[i] = (a[i] & 15) - 5 * ((205 * (a[i] & 15)) >> 10);
  }
}

static MLDSA_APART uint64_t p_bounded(const mldsa_io *io, uint32_t a[256], const uint8_t s[512]) {
  uint8_t p[512] = {0};
  uint8_t m[512] = {0};
  uint32_t b[258] = {0};
  for (uint64_t t = 0; t < 512; t++) {
    p[t] = (uint8_t)(((uint8_t)((s[t] & 15) - 15) >> 7) + (uint8_t)((uint32_t)2 * ((uint8_t)((s[t] >> 4) - 15) >> 7)));
  }
  reveal(io, m, p, 512);
  uint64_t n = 0;
  for (uint64_t t = 0; t < 512; t++) {
    if (n < 256) {
      b[n] = s[t] & 15;
      n += m[t] & 1;
      b[n] = s[t] >> 4;
      n += (uint64_t)m[t] >> 1;
    }
  }
  p_vcopy(a, 256, b, 256);
  p_fifth(a);
  return n >> 8;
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

static void p_turn(uint32_t x, uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = x + 8380417 - a[i];
  }
}

static void p_lower(uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = a[i] - 8380417 + (8380417 & (0 - ((a[i] - 8380417) >> 30)));
  }
}

static void p_ffrom(uint32_t x, uint32_t *restrict a, uint64_t a_len) {
  p_turn(x, a, a_len);
  p_lower(a, a_len);
}

static inline uint32_t p_mont(uint64_t p) {
  uint32_t m = (uint32_t)p * 0xfc7fdfffu;
  return (uint32_t)((p + (uint64_t)m * 8380417) >> 32);
}

static void p_forth(uint32_t a[restrict 256]) {
  for (uint64_t l = 0; l < 4; l++) {
    uint64_t h = (uint64_t)64 >> (2 * l);
    uint64_t nb = (uint64_t)1 << (2 * l);
    for (uint64_t b = 0, b_end = nb; b < b_end; b++) {
      uint32_t z = p_twiddles[nb + b];
      uint32_t y = p_twiddles[2 * (nb + b)];
      uint32_t x = p_twiddles[2 * (nb + b) + 1];
      uint64_t s = 4 * h * b;
      for (uint64_t j = s, j_end = s + h; j < j_end; j++) {
        uint32_t r = p_mont((uint64_t)z * a[j + 2 * h]);
        uint32_t t = p_mont((uint64_t)z * a[j + 3 * h]);
        uint32_t u = a[j];
        uint32_t v = a[j + h];
        uint32_t e = v + t;
        e = p_mont((uint64_t)y * e);
        uint32_t f = v + 16760834 - t;
        f = p_mont((uint64_t)x * f);
        a[j] = u + r + e;
        a[j + h] = u + r + 16760834 - e;
        a[j + 2 * h] = u + 16760834 - r + f;
        a[j + 3 * h] = u + 0x1ff8004 - r - f;
      }
    }
  }
}

static void p_frow(uint32_t w[restrict 256], const uint32_t A[1792], const uint32_t y[1792]) {
  for (uint64_t j = 0; j < 256; j++) {
    uint32_t mont_r = p_mont((uint64_t)A[j] * y[j] + (uint64_t)A[256 + j] * y[256 + j] + (uint64_t)A[512 + j] * y[512 + j] + (uint64_t)A[768 + j] * y[768 + j] + (uint64_t)A[1024 + j] * y[1024 + j] + (uint64_t)A[1280 + j] * y[1280 + j] + (uint64_t)A[1536 + j] * y[1536 + j]);
    w[j] = mont_r;
  }
}

static void p_fold(uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = (a[i] & 0x7fffff) + ((a[i] >> 23) << 13) - (a[i] >> 23);
  }
}

static void p_backward(uint32_t a[restrict 256]) {
  for (uint64_t l = 0; l < 3; l++) {
    uint64_t h = (uint64_t)1 << (2 * l);
    uint64_t top = ((uint64_t)128 >> (2 * l)) - 1;
    for (uint64_t b = 0, b_end = (uint64_t)64 >> (2 * l); b < b_end; b++) {
      uint32_t z = p_twiddles[top - b];
      uint32_t y = p_twiddles[2 * (top - b) + 1];
      uint32_t x = p_twiddles[2 * (top - b)];
      uint64_t s = 4 * h * b;
      for (uint64_t j = s, j_end = s + h; j < j_end; j++) {
        uint32_t r = a[j];
        uint32_t t = a[j + h];
        uint32_t u = a[j + 2 * h];
        uint32_t v = a[j + 3 * h];
        uint32_t e = t + 0x3ff00080 - r;
        e = p_mont((uint64_t)y * e);
        uint32_t f = v + 0x3ff00080 - u;
        f = p_mont((uint64_t)x * f);
        a[j] = r + t + u + v;
        a[j + h] = e + f;
        u = u + v + 0x7fe00100 - r - t;
        uint32_t mont_r = p_mont((uint64_t)z * u);
        a[j + 2 * h] = mont_r;
        f = f + 16760834 - e;
        uint32_t mont_r_2 = p_mont((uint64_t)z * f);
        a[j + 3 * h] = mont_r_2;
      }
    }
  }
  for (uint64_t j = 0; j < 64; j++) {
    uint32_t r_2 = a[j];
    uint32_t t_2 = a[j + 64];
    uint32_t u_2 = a[j + 128];
    uint32_t v_2 = a[j + 192];
    uint32_t e_2 = t_2 + 0x3ff00080 - r_2;
    e_2 = p_mont((uint64_t)5356017 * e_2);
    uint32_t f_2 = v_2 + 0x3ff00080 - u_2;
    f_2 = p_mont((uint64_t)1225192 * f_2);
    uint32_t g = r_2 + t_2 + u_2 + v_2;
    uint32_t mont_r_3 = p_mont((uint64_t)41978 * g);
    a[j] = mont_r_3;
    a[j + 64] = e_2 + f_2;
    u_2 = u_2 + v_2 + 0x7fe00100 - r_2 - t_2;
    uint32_t mont_r_4 = p_mont((uint64_t)4404704 * u_2);
    a[j + 128] = mont_r_4;
    f_2 = f_2 + 16760834 - e_2;
    uint32_t mont_r_5 = p_mont((uint64_t)25847 * f_2);
    a[j + 192] = mont_r_5;
  }
  p_fold(a, 256);
  p_lower(a, 256);
}

static MLDSA_APART void p_famul(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[1792]) {
  uint32_t t[1792] = {0};
  p_vcopy(t, 1792, y, 1792);
  for (uint64_t i = 0; i < 7; i++) {
    p_forth(t + 256 * i);
  }
  for (uint64_t r = 0; r < 8; r++) {
    p_frow(w + 256 * r, A + 1792 * r, t);
    p_backward(w + 256 * r);
  }
}

static void p_plus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] += b[i];
  }
}

static void p_fadd(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  p_plus(a, a_len, b, b_len);
  p_lower(a, a_len);
}

static void p_fabar(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t y[3840]) {
  p_famul(w, A, y);
  p_fadd(w, 2048, y + 1792, 2048);
}

static void p_split(uint32_t u[restrict 2048], uint32_t t[restrict 2048]) {
  for (uint64_t n = 0; n < 2048; n++) {
    uint32_t a = (t[n] + 0xfff) >> 13;
    u[n] = a;
    t[n] = 4096 + (a << 13) - t[n];
  }
}

static void p_bcopy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = b[i];
  }
}

static void p_shake256_1(const uint8_t *m0, uint64_t m0_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  p_sponge_squeeze(pos, 136, 31, state, out, out_len);
}

static void p_shake256_3(const uint8_t *m0, uint64_t m0_len, const uint8_t *m1, uint64_t m1_len, const uint8_t *m2, uint64_t m2_len, uint8_t *restrict out, uint64_t out_len) {
  uint64_t state[25] = {0};
  uint64_t pos = 0;
  pos = p_sponge_absorb(pos, 136, state, m0, m0_len);
  pos = p_sponge_absorb(pos, 136, state, m1, m1_len);
  pos = p_sponge_absorb(pos, 136, state, m2, m2_len);
  p_sponge_squeeze(pos, 136, 31, state, out, out_len);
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

static void p_unpack3(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len) {
  p_unpack(3, a, a_len, o, o_len);
}

static void p_joint(uint32_t a[restrict 1792], const uint32_t b[1792]) {
  for (uint64_t i = 0; i < 1792; i++) {
    a[i] = 8384515 - b[i] - (a[i] << 11);
  }
}

static void p_fntt(uint32_t a[restrict 256]) {
  p_forth(a);
  p_fold(a, 256);
  p_lower(a, 256);
}

static void p_fntts(uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0, i_end = a_len >> 8; i < i_end; i++) {
    p_fntt(a + 256 * i);
  }
}

static MLDSA_APART void p_secrets(uint32_t s[restrict 2048], const uint8_t x[1440]) {
  uint32_t t[1792] = {0};
  p_unpack3(t, 1792, x, 672);
  p_unpack3(s, 2048, x + 672, 768);
  p_joint(s, t);
  p_turn(2, s + 1792, 256);
  p_lower(s, 2048);
  p_fntts(s, 2048);
}

static inline uint32_t p_load32(const uint8_t s[4]) {
  return s[0] + ((uint32_t)s[1] << 8) + ((uint32_t)s[2] << 16) + ((uint32_t)s[3] << 24);
}

static inline uint64_t p_load64(const uint8_t s[8]) {
  uint32_t load32_r = p_load32(s);
  uint32_t load32_r_2 = p_load32(s + 4);
  return load32_r + ((uint64_t)load32_r_2 << 32);
}

static void p_unpack13(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len) {
  for (uint64_t i = 0, i_end = a_len >> 3; i < i_end; i++) {
    uint64_t x = p_load64(o + 13 * i);
    uint64_t y = p_load64(o + (13 * i + 5));
    a[8 * i] = (uint32_t)(x & 0x1fff);
    a[8 * i + 1] = (uint32_t)((x >> 13) & 0x1fff);
    a[8 * i + 2] = (uint32_t)((x >> 26) & 0x1fff);
    a[8 * i + 3] = (uint32_t)((x >> 39) & 0x1fff);
    a[8 * i + 4] = (uint32_t)((y >> 12) & 0x1fff);
    a[8 * i + 5] = (uint32_t)((y >> 25) & 0x1fff);
    a[8 * i + 6] = (uint32_t)((y >> 38) & 0x1fff);
    a[8 * i + 7] = (uint32_t)(y >> 51);
  }
}

static void p_unpack20(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len) {
  for (uint64_t i = 0, i_end = a_len >> 1; i < i_end; i++) {
    uint32_t load32_r = p_load32(o + 5 * i);
    a[2 * i] = load32_r & 0xfffff;
    uint32_t load32_r_2 = p_load32(o + (5 * i + 1));
    a[2 * i + 1] = load32_r_2 >> 12;
  }
}

static void p_mask(uint64_t k, uint32_t y[restrict 1792], const uint8_t rho[64]) {
  uint8_t b[640] = {0};
  uint8_t ix[2] = {0};
  for (uint64_t r = 0; r < 7; r++) {
    ix[0] = (uint8_t)(k + r);
    ix[1] = (uint8_t)((k + r) >> 8);
    p_shake256_2(rho, 64, ix, 2, b, 640);
    p_unpack20(y + 256 * r, 256, b, 640);
  }
  p_ffrom(524288, y, 1792);
}

static inline uint32_t p_top(uint32_t a) {
  return (((a + 127) >> 7) * 1025 + 2097152) >> 22;
}

static MLDSA_APART void p_commit_to(uint64_t k, uint8_t ct[restrict 64], uint32_t y[restrict 1792], uint32_t w[restrict 2048], const uint32_t A[14336], const uint8_t mu[64], const uint8_t rho[64]) {
  uint8_t b[1024] = {0};
  p_mask(k, y, rho);
  p_famul(w, A, y);
  for (uint64_t n = 0; n < 1024; n++) {
    uint32_t top_r = p_top(w[2 * n]);
    uint32_t top_r_2 = p_top(w[2 * n + 1]);
    b[n] = (uint8_t)((top_r & 15) + 16 * (top_r_2 & 15));
  }
  p_shake256_2(mu, 64, b, 1024, ct, 64);
}

static void p_vzero(uint32_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = 0;
  }
}

static uint64_t p_open_ball(uint32_t c[restrict 256], const uint8_t ct[64]) {
  uint8_t s[384] = {0};
  p_shake256_1(ct, 64, s, 384);
  p_vzero(c, 256);
  uint64_t signs = p_load64(s);
  uint64_t i = 196;
  for (uint64_t t = 8; t < 384; t++) {
    uint64_t j = s[t];
    if (i < 256 && j <= i) {
      c[i] = c[j];
      c[j] = (uint32_t)(1 + 8380415 * ((signs >> (i - 196)) & 1));
      i += 1;
    }
  }
  p_fntt(c);
  return i >> 8;
}

static void p_fcmul(uint32_t *restrict v, uint64_t v_len, const uint32_t *s, uint64_t s_len, const uint32_t c[256]) {
  for (uint64_t i = 0, i_end = v_len >> 8; i < i_end; i++) {
    for (uint64_t j = 0; j < 256; j++) {
      uint32_t mont_r = p_mont((uint64_t)c[j] * s[256 * i + j]);
      v[256 * i + j] = mont_r;
    }
    p_backward(v + 256 * i);
  }
}

static void p_lift11(uint32_t a[restrict 1792]) {
  for (uint64_t i = 0; i < 1792; i++) {
    a[i] += 2098176;
  }
}

static void p_high11(uint32_t w[restrict 1792], const uint32_t v[1792]) {
  for (uint64_t i = 0; i < 1792; i++) {
    w[i] = w[i] + 8381441 - (v[i] >> 11);
  }
}

static void p_minus(uint32_t *restrict a, uint64_t a_len, const uint32_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = a[i] + 8380417 - b[i];
  }
}

static inline uint32_t p_ftop(uint32_t a) {
  uint32_t x = (a + 127) >> 7;
  return ((x << 10) + x + 2097152) >> 22;
}

static uint32_t p_lowfails(const uint32_t w[2048]) {
  uint32_t f = 0;
  for (uint64_t n = 0; n < 2048; n++) {
    uint32_t u = p_ftop(w[n]);
    uint32_t x = w[n] + 261767 + (u << 9) - ((u << 19) + (u >> 4));
    f += (x | (523534 - x)) >> 30;
  }
  return f;
}

static uint32_t p_lows_joint(uint32_t w[restrict 2048], uint32_t v[restrict 2048], const uint32_t s[2048], const uint32_t c[256]) {
  p_fcmul(v, 2048, s, 2048, c);
  p_lift11(v);
  p_lower(v, 1792);
  p_high11(w, v);
  p_fold(w, 1792);
  p_minus(w + 1792, 256, v + 1792, 256);
  p_lower(w, 2048);
  uint32_t lowfails_r = p_lowfails(w);
  return (0 - lowfails_r) >> 31;
}

static void p_low11(uint32_t z[restrict 1792], const uint32_t v[1792]) {
  for (uint64_t i = 0; i < 1792; i++) {
    z[i] = 8905729 - z[i] - (v[i] & 0x7ff);
  }
}

static uint32_t p_out5(uint32_t lo, uint32_t hi, const uint32_t z[1792]) {
  uint32_t f = 0;
  for (uint64_t n = 0; n < 1792; n++) {
    f += ((z[n] - lo) | (hi - z[n])) >> 30;
  }
  return f;
}

static uint32_t p_answer_joint(uint32_t z[restrict 1792], const uint32_t v[1792]) {
  p_low11(z, v);
  p_lower(z, 1792);
  uint32_t out5_r = p_out5(121, 1048455, z);
  return (0 - out5_r) >> 31;
}

static uint32_t p_far(const uint32_t v[2048]) {
  uint32_t f = 0;
  for (uint64_t n = 0; n < 2048; n++) {
    f += ((261887 - v[n]) & (v[n] - 8118530)) >> 30;
  }
  return f;
}

static void p_tops(uint32_t a[restrict 2048], const uint32_t b[2048]) {
  for (uint64_t n = 0; n < 2048; n++) {
    a[n] = ((((b[n] + 127) >> 7) << 10) + ((b[n] + 127) >> 7) + 2097152) >> 22;
  }
}

static void p_differ(uint32_t a[restrict 2048], const uint32_t b[2048]) {
  for (uint64_t n = 0; n < 2048; n++) {
    a[n] = (((a[n] ^ b[n]) & 15) + 15) >> 4;
  }
}

static uint32_t p_total(const uint32_t a[2048]) {
  uint32_t f = 0;
  for (uint64_t n = 0; n < 2048; n++) {
    f += a[n];
  }
  return f;
}

static MLDSA_APART uint32_t p_hinted(uint8_t h[restrict 2048], const uint32_t r[2048], const uint32_t t[2048], const uint32_t c[256]) {
  uint32_t v[2048] = {0};
  uint32_t u[2048] = {0};
  p_fcmul(v, 2048, t, 2048, c);
  uint32_t f = p_far(v);
  p_fadd(v, 2048, r, 2048);
  p_tops(u, v);
  p_tops(v, r);
  p_differ(u, v);
  for (uint64_t n = 0; n < 2048; n++) {
    h[n] = (uint8_t)u[n];
  }
  uint32_t total_r = p_total(u);
  return ((0 - f) | (75 - total_r)) >> 31;
}

static void p_bzero(uint8_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = 0;
  }
}

static MLDSA_APART void p_finish(const mldsa_io *io, uint8_t sig[4627], const uint32_t z[1792], const uint8_t h[2048]) {
  uint8_t b[4480] = {0};
  uint8_t g[2048] = {0};
  p_pack(20, b, 4480, z, 1792);
  reveal(io, sig + 64, b, 4480);
  reveal(io, g, h, 2048);
  p_bzero(sig + 4544, 83);
  uint64_t n = 0;
  for (uint64_t i = 0; i < 8; i++) {
    for (uint64_t j = 0; j < 256; j++) {
      if (g[256 * i + j] == 1) {
        sig[4544 + n] = (uint8_t)j;
        n += 1;
      }
    }
    sig[4619 + i] = (uint8_t)n;
  }
}

static MLDSA_APART uint64_t p_quick_pass(const mldsa_io *io, uint64_t k, uint8_t sig[4627], const uint32_t A[14336], const uint32_t s[2048], const uint32_t t[2048], const uint8_t mu[64], const uint8_t rho[64]) {
  uint8_t ct[64] = {0};
  uint32_t c[256] = {0};
  uint32_t z[1792] = {0};
  uint32_t w[2048] = {0};
  uint8_t h[2048] = {0};
  uint32_t p[2048] = {0};
  p_commit_to(k, ct, z, w, A, mu, rho);
  reveal(io, sig, ct, 64);
  uint64_t v = 2;
  uint64_t full = p_open_ball(c, sig);
  if (full == 1) {
    uint32_t f = p_lows_joint(w, p, s, c);
    v = (uint64_t)reveal64(io, (uint64_t)1 - f);
    if (v == 1) {
      f = p_answer_joint(z, p);
      v = (uint64_t)reveal64(io, (uint64_t)1 - f);
      if (v == 1) {
        f = p_hinted(h, w, t, c);
        v = (uint64_t)reveal64(io, (uint64_t)1 - f);
        if (v == 1) {
          p_finish(io, sig, z, h);
        }
      }
    }
  }
  return v;
}

static void p_take16(uint16_t j, uint16_t d, uint16_t p[restrict 64], const uint16_t r[64]) {
  for (uint64_t k = 0; k < 64; k++) {
    p[k] -= (uint16_t)(d & ((uint16_t)((r[k] ^ j) - 1) >> 7));
  }
}

static void p_fplaces(uint16_t pos[restrict 64], const uint8_t s[384], const uint16_t r[256]) {
  for (uint64_t k = 0; k < 64; k++) {
    pos[k] = 256;
  }
  uint16_t n = 0;
  for (uint64_t t = 8; t < 384; t++) {
    uint16_t j = s[t];
    uint16_t take = (uint16_t)(ct_lt32(n, 60) & ct_le32(j, (uint16_t)(n + 196)));
    p_take16((uint16_t)(n + (uint16_t)((uint32_t)64 * (uint16_t)(1 - take))), (uint16_t)(256 - j), pos, r);
    n += take;
  }
}

static uint16_t p_pick16(uint16_t j, const uint16_t d[256], const uint16_t r[256]) {
  uint16_t old = 0;
  for (uint64_t k = 0; k < 256; k++) {
    old += (uint16_t)(d[k] & ((uint16_t)((r[k] ^ j) - 1) >> 9));
  }
  return old;
}

static void p_put16(uint16_t j, uint16_t v, uint16_t d[restrict 256], const uint16_t r[256]) {
  for (uint64_t k = 0; k < 256; k++) {
    d[k] ^= (uint16_t)((d[k] ^ v) & ((uint16_t)((r[k] ^ j) - 1) >> 9));
  }
}

static MLDSA_APART uint32_t p_hidden_ball(uint32_t c[restrict 256], const uint8_t ct[64]) {
  uint8_t s[384] = {0};
  uint16_t pos[64] = {0};
  uint16_t d[256] = {0};
  uint16_t r[256] = {0};
  p_shake256_1(ct, 64, s, 384);
  for (uint64_t k = 0; k < 256; k++) {
    r[k] = (uint16_t)k;
  }
  p_fplaces(pos, s, r);
  uint64_t signs = p_load64(s);
  for (uint64_t i = 0; i < 60; i++) {
    uint16_t j = pos[i];
    uint16_t pick16_r = p_pick16(j, d, r);
    d[196 + i] = pick16_r;
    p_put16(j, (uint16_t)(1 + ((signs >> i) & 1)), d, r);
  }
  for (uint64_t k = 0; k < 256; k++) {
    c[k] = (d[k] & 1) + (uint32_t)8380416 * (d[k] >> 1);
  }
  p_fntt(c);
  return (uint32_t)1 - (pos[59] >> 8);
}

static MLDSA_APART uint64_t p_quiet_pass(const mldsa_io *io, uint64_t k, uint8_t sig[4627], const uint32_t A[14336], const uint32_t s[2048], const uint32_t t[2048], const uint8_t mu[64], const uint8_t rho[64]) {
  uint8_t ct[64] = {0};
  uint32_t c[256] = {0};
  uint32_t z[1792] = {0};
  uint32_t w[2048] = {0};
  uint8_t h[2048] = {0};
  uint32_t p[2048] = {0};
  p_commit_to(k, ct, z, w, A, mu, rho);
  uint32_t full = p_hidden_ball(c, ct);
  uint32_t f = p_lows_joint(w, p, s, c);
  uint32_t g = p_answer_joint(z, p);
  uint32_t e = p_hinted(h, w, t, c);
  uint32_t u = (full & (1 - (f | g | e))) + 2 * (1 - full);
  uint64_t v = (uint64_t)reveal64(io, u);
  if (v == 1) {
    reveal(io, sig, ct, 64);
    p_finish(io, sig, z, h);
  }
  return v;
}

static MLDSA_APART uint64_t p_signing(const mldsa_io *io, uint64_t quick, uint8_t sig[4627], const uint8_t sk[4896], const uint8_t mu[64], const uint8_t rnd[32]) {
  uint8_t rho[32] = {0};
  uint8_t seed[64] = {0};
  uint32_t A[14336] = {0};
  uint32_t s[2048] = {0};
  uint32_t t[2048] = {0};
  reveal(io, rho, sk, 32);
  uint64_t v = 2;
  uint64_t ok = p_expand(A, rho);
  if (ok == 1) {
    p_shake256_3(sk + 32, 32, rnd, 32, mu, 64, seed, 64);
    p_secrets(s, sk + 128);
    p_unpack13(t, 2048, sk + 1568, 3328);
    p_ffrom(4096, t, 2048);
    p_fntts(t, 2048);
    v = 0;
    for (uint64_t i = 0; i < 1024; i++) {
      if (v == 0) {
        if (quick == 1) {
          v = p_quick_pass(io, 7 * i, sig, A, s, t, mu, seed);
        } else {
          v = p_quiet_pass(io, 7 * i, sig, A, s, t, mu, seed);
        }
      }
    }
  }
  return v & 1;
}

static uint64_t p_unhint(uint8_t h[restrict 2048], const uint8_t y[83]) {
  p_bzero(h, 2048);
  uint64_t ok = 1;
  uint64_t a = 0;
  for (uint64_t i = 0; i < 8; i++) {
    uint64_t e = y[75 + i];
    if (e < a || 75 < e) {
      ok = 0;
    }
    if (ok == 1) {
      for (uint64_t j = a, j_end = e; j < j_end; j++) {
        if (a < j) {
          if (y[j] <= y[j - 1]) {
            ok = 0;
          }
        }
        h[256 * i + y[j]] = 1;
      }
      a = e;
    }
  }
  for (uint64_t j = a; j < 75; j++) {
    if (y[j] != 0) {
      ok = 0;
    }
  }
  return ok;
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

static void p_unpack10(uint32_t *restrict a, uint64_t a_len, const uint8_t *o, uint64_t o_len) {
  for (uint64_t i = 0, i_end = a_len >> 2; i < i_end; i++) {
    uint32_t x = p_load32(o + 5 * i);
    a[4 * i] = x & 0x3ff;
    a[4 * i + 1] = (x >> 10) & 0x3ff;
    a[4 * i + 2] = (x >> 20) & 0x3ff;
    uint32_t load32_r = p_load32(o + (5 * i + 1));
    a[4 * i + 3] = load32_r >> 22;
  }
}

static MLDSA_APART void p_fback(uint32_t w[restrict 2048], const uint32_t A[14336], const uint32_t z[1792], const uint32_t c[256], const uint32_t t[2048]) {
  uint32_t y[1792] = {0};
  uint32_t u[256] = {0};
  p_vcopy(y, 1792, z, 1792);
  for (uint64_t i = 0; i < 7; i++) {
    p_forth(y + 256 * i);
  }
  for (uint64_t r = 0; r < 8; r++) {
    p_vcopy(u, 256, t + 256 * r, 256);
    p_forth(u);
    p_frow(w + 256 * r, A + 1792 * r, y);
    for (uint64_t j = 0; j < 256; j++) {
      uint32_t mont_r = p_mont((uint64_t)c[j] * u[j]);
      uint32_t x = w[256 * r + j] + 16760834 - mont_r;
      uint32_t mont_r_2 = p_mont((uint64_t)4193792 * x);
      w[256 * r + j] = mont_r_2;
    }
    p_backward(w + 256 * r);
  }
}

static inline uint32_t p_use_hint(uint8_t h, uint32_t r) {
  uint32_t u = p_top(r);
  if (h == 1) {
    if (u * 523776 < r) {
      u += 1;
    } else {
      u += 15;
    }
  }
  return u & 15;
}

static uint8_t p_same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  uint8_t d = 0;
  for (uint64_t i = 0; i < a_len; i++) {
    d |= (uint8_t)(a[i] ^ b[i]);
  }
  return (uint8_t)ct_eq32(d, 0);
}

static MLDSA_APART void mldsa_keygen_body(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  (void)io; (void)work;
  uint8_t *const ix = work->keygen.ix;
  uint8_t *const x = work->keygen.x;
  uint8_t *const b = work->keygen.b;
  uint8_t *const pk = work->keygen.pk;
  uint8_t *const sk = work->keygen.sk;
  uint32_t *const A = work->keygen.A;
  uint32_t *const s = work->keygen.s;
  uint32_t *const t = work->keygen.t;
  uint32_t *const u = work->keygen.u;
  ix[0] = 8;
  ix[1] = 7;
  p_shake256_2(coins, 32, ix, 2, x, 128);
  reveal(io, pk, x, 32);
  uint64_t ok = p_expand(A, pk);
  ix[1] = 0;
  for (uint64_t r = 0; r < 15; r++) {
    ix[0] = (uint8_t)r;
    p_shake256_2(x + 32, 64, ix, 2, b, 512);
    uint64_t a = p_bounded(io, s + 256 * r, b);
    ok &= a;
  }
  if (ok == 0) {
    io->reply(io->ctx, pk, 0, pk, 0);
    return;
  }
  p_pack(3, sk + 128, 1440, s, 3840);
  p_ffrom(2, s, 3840);
  p_fabar(t, A, s);
  p_split(u, t);
  p_pack(10, b, 2560, u, 2048);
  reveal(io, pk + 32, b, 2560);
  p_pack(13, sk + 1568, 3328, t, 2048);
  p_bcopy(sk, 32, x, 32);
  p_bcopy(sk + 32, 32, x + 96, 32);
  p_shake256_1(pk, 2592, sk + 64, 64);
  io->reply(io->ctx, pk, 2592, sk, 4896);
}
void mldsa_keygen(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  wipe(&work->keygen, sizeof work->keygen);
  mldsa_keygen_body(io, work, inp, inp_len, msg, msg_len, priv, priv_len, coins);
  wipe(&work->keygen, sizeof work->keygen);
  burn(15904);
}

static MLDSA_APART void mldsa_sign_body(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  (void)io; (void)work;
  uint8_t *const mu = work->sign.mu;
  uint8_t *const sig = work->sign.sig;
  if (priv_len != 4896 || msg_len == 0) {
    io->reply(io->ctx, sig, 0, sig, 0);
    return;
  }
  p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
  uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
  io->reply(io->ctx, sig, 4627 * ok, sig, 0);
}
void mldsa_sign(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  wipe(&work->sign, sizeof work->sign);
  mldsa_sign_body(io, work, inp, inp_len, msg, msg_len, priv, priv_len, coins);
  wipe(&work->sign, sizeof work->sign);
  burn(125840);
}

static MLDSA_APART void mldsa_sign_mu_body(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  (void)io; (void)work;
  uint8_t *const mu = work->sign_mu.mu;
  uint8_t *const sig = work->sign_mu.sig;
  if (priv_len != 4896 || msg_len != 64) {
    io->reply(io->ctx, sig, 0, sig, 0);
    return;
  }
  p_bcopy(mu, 64, msg, msg_len);
  uint64_t ok = p_signing(io, 0, sig, priv, mu, coins);
  io->reply(io->ctx, sig, 4627 * ok, sig, 0);
}
void mldsa_sign_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  wipe(&work->sign_mu, sizeof work->sign_mu);
  mldsa_sign_mu_body(io, work, inp, inp_len, msg, msg_len, priv, priv_len, coins);
  wipe(&work->sign_mu, sizeof work->sign_mu);
  burn(125840);
}

static MLDSA_APART void mldsa_quick_body(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  (void)io; (void)work;
  uint8_t *const mu = work->quick.mu;
  uint8_t *const sig = work->quick.sig;
  if (priv_len != 4896 || msg_len == 0) {
    io->reply(io->ctx, sig, 0, sig, 0);
    return;
  }
  p_shake256_2(priv + 64, 64, msg, msg_len, mu, 64);
  uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
  io->reply(io->ctx, sig, 4627 * ok, sig, 0);
}
void mldsa_quick(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  wipe(&work->quick, sizeof work->quick);
  mldsa_quick_body(io, work, inp, inp_len, msg, msg_len, priv, priv_len, coins);
  wipe(&work->quick, sizeof work->quick);
  burn(125840);
}

static MLDSA_APART void mldsa_quick_mu_body(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  (void)io; (void)work;
  uint8_t *const mu = work->quick_mu.mu;
  uint8_t *const sig = work->quick_mu.sig;
  if (priv_len != 4896 || msg_len != 64) {
    io->reply(io->ctx, sig, 0, sig, 0);
    return;
  }
  p_bcopy(mu, 64, msg, msg_len);
  uint64_t ok = p_signing(io, 1, sig, priv, mu, coins);
  io->reply(io->ctx, sig, 4627 * ok, sig, 0);
}
void mldsa_quick_mu(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t coins[32]) {
  wipe(&work->quick_mu, sizeof work->quick_mu);
  mldsa_quick_mu_body(io, work, inp, inp_len, msg, msg_len, priv, priv_len, coins);
  wipe(&work->quick_mu, sizeof work->quick_mu);
  burn(125840);
}

static MLDSA_APART void mldsa_verify_body(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const out = work->verify.out;
  uint8_t *const pk = work->verify.pk;
  uint8_t *const sig = work->verify.sig;
  uint8_t *const h = work->verify.h;
  uint32_t *const A = work->verify.A;
  uint8_t *const tr = work->verify.tr;
  uint8_t *const mu = work->verify.mu;
  uint32_t *const c = work->verify.c;
  uint32_t *const z = work->verify.z;
  uint32_t *const t = work->verify.t;
  uint32_t *const w = work->verify.w;
  uint8_t *const b = work->verify.b;
  if (inp_len != 2592 || priv_len != 4627 || msg_len == 0) {
    io->reply(io->ctx, out, 1, out, 0);
    return;
  }
  p_bcopy(pk, 2592, inp, inp_len);
  reveal(io, sig, priv, priv_len);
  p_unpack20(z, 1792, sig + 64, 4480);
  uint64_t ok = p_unhint(h, sig + 4544);
  uint64_t vin_r = p_vin(121, 1048456, z, 1792);
  if (ok == 0 || vin_r == 0) {
    io->reply(io->ctx, out, 1, out, 0);
    return;
  }
  ok = p_expand(A, pk);
  uint64_t full = p_open_ball(c, sig);
  if (ok == 0 || full == 0) {
    io->reply(io->ctx, out, 1, out, 0);
    return;
  }
  p_shake256_1(pk, 2592, tr, 64);
  p_shake256_2(tr, 64, msg, msg_len, mu, 64);
  p_ffrom(524288, z, 1792);
  p_unpack10(t, 2048, pk + 32, 2560);
  for (uint64_t n = 0; n < 2048; n++) {
    t[n] = 8192 * t[n];
  }
  p_fback(w, A, z, c, t);
  for (uint64_t n = 0; n < 1024; n++) {
    uint32_t use_hint_r = p_use_hint(h[2 * n], w[2 * n]);
    uint32_t use_hint_r_2 = p_use_hint(h[2 * n + 1], w[2 * n + 1]);
    b[n] = (uint8_t)(use_hint_r + 16 * use_hint_r_2);
  }
  p_shake256_2(mu, 64, b, 1024, tr, 64);
  uint64_t same_r = p_same(tr, 64, sig, 64);
  uint8_t same_r_2 = (uint8_t)same_r;
  out[0] = same_r_2;
  io->reply(io->ctx, out, 1, out, 0);
}
void mldsa_verify(const mldsa_io *io, mldsa_work *work, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->verify, sizeof work->verify);
  mldsa_verify_body(io, work, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->verify, sizeof work->verify);
  burn(17072);
}
