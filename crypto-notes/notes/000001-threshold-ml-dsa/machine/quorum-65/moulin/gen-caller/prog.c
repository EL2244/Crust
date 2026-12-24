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

static const uint8_t p_c_words[64] = {
  111, 119, 110, 101, 114, 32, 117, 115, 101, 32, 102, 97,
  109, 105, 108, 121, 32, 115, 105, 122, 101, 115, 32, 110,
  117, 109, 98, 101, 114, 32, 107, 101, 121, 32, 107, 101,
  121, 103, 101, 110, 108, 101, 97, 118, 101, 106, 111, 105,
  110, 116, 101, 115, 116, 32, 111, 102, 32, 115, 104, 97,
  114, 105, 110, 103
};

static const uint8_t p_c_heads[7] = {
  0, 6, 10, 17, 23, 30, 34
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

static void p_c_sponge(uint64_t rate, uint64_t d, uint8_t out[restrict 64], const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  uint64_t st[25] = {0};
  uint64_t p = p_sponge_absorb(0, rate, st, a, a_len);
  p = p_sponge_absorb(p, rate, st, b, b_len);
  p_sponge_squeeze(p, rate, d, st, out, 64);
}

static void p_c_sha3(uint8_t out[restrict 64], const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  p_c_sponge(72, 6, out, a, a_len, b, b_len);
}

static void p_c_copy(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = b[i];
  }
}

static void p_c_closing(uint64_t k, uint8_t out[restrict 64], const uint8_t *b, uint64_t b_len, const uint8_t m[26]) {
  uint8_t h[64] = {0};
  p_c_sha3(h, b, b_len, b, 0);
  if (k == 1) {
    p_c_sha3(out, m, 26, h, 64);
  } else {
    p_c_copy(out, 64, h, 64);
  }
}

static uint8_t p_c_same(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  uint8_t d = 0;
  for (uint64_t i = 0; i < a_len; i++) {
    d |= (uint8_t)(a[i] ^ b[i]);
  }
  return (uint8_t)ct_eq32(d, 0);
}

static uint64_t p_c_whole(uint64_t n, uint64_t k, const uint8_t *f, uint64_t f_len, const uint8_t m[26]) {
  uint8_t h[64] = {0};
  p_c_closing(k, h, f, n, m);
  uint64_t c_same_r = p_c_same(h, 64, f + n, 64);
  return c_same_r;
}

static uint64_t p_c_secret(const prog_io *io, uint8_t s[1275], const uint8_t *f, uint64_t f_len, const uint8_t m[26]) {
  uint64_t ok = 0;
  if (f_len == 2587) {
    uint64_t c_whole_r = p_c_whole(2523, 0, f, f_len, m);
    ok = (uint64_t)reveal64(io, c_whole_r);
    if (ok == 1) {
      reveal(io, s, f, 1184);
      reveal(io, s + 1184, f + 2432, 91);
      ok = p_c_same(s + 1249, 26, m, 26);
    }
  }
  return ok;
}

static uint64_t p_c_num(const uint8_t *a, uint64_t a_len) {
  uint64_t x = 0;
  for (uint64_t i = 0; i < a_len; i++) {
    x += (uint64_t)a[i] << (8 * i);
  }
  return x;
}

static uint64_t p_c_key(const uint8_t k[1184]) {
  uint64_t ok = 1;
  for (uint64_t b = 0; b < 24; b++) {
    uint64_t any = 0;
    for (uint64_t j = 0; j < 16; j++) {
      uint64_t v = p_c_num(k + (48 * b + 3 * j), 3);
      ok = ok & (v % 4096 < 3329) & (v / 4096 < 3329);
      any |= v;
    }
    ok &= any != 0;
  }
  return ok;
}

static uint64_t p_c_keys(uint64_t n, const uint8_t *b, uint64_t b_len) {
  uint64_t ok = 1;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    uint64_t c_key_r = p_c_key(b + 1184 * i);
    ok &= c_key_r;
  }
  return ok;
}

static uint64_t p_c_file(uint64_t o, uint64_t max, const uint8_t *pub, uint64_t pub_len) {
  uint64_t n = p_c_num(pub + o, 8);
  if (max + 1 < n) {
    n = 1;
  }
  return n;
}

static uint64_t p_c_lines(uint64_t s[restrict 135], const uint8_t *t, uint64_t t_len) {
  uint64_t c = 0;
  uint64_t ok = 0;
  if (t_len != 0) {
    ok = t[t_len - 1] == 10;
  }
  s[0] = 0;
  if (ok == 1) {
    for (uint64_t i = 0; i < t_len; i++) {
      if (t[i] == 10) {
        if (c < 134) {
          c += 1;
          s[c] = i + 1;
        } else {
          ok = 0;
        }
      } else {
        ok = ok & (32 <= t[i]) & (t[i] <= 126) & (t[i] != 32 || 32 < t[i + 1]);
      }
    }
  }
  return ok ? c : 0;
}

static uint64_t p_c_starts(uint64_t o, uint64_t n, const uint8_t *a, uint64_t a_len) {
  uint64_t r = 0;
  if (n <= a_len) {
    r = 1;
    for (uint64_t i = 0, i_end = n; i < i_end; i++) {
      r &= a[i] == p_c_words[o + i];
    }
  }
  return r;
}

static uint64_t p_c_tops(const uint8_t *t, uint64_t t_len, const uint64_t s[135]) {
  uint64_t ok = 1;
  for (uint64_t i = 0; i < 6; i++) {
    uint64_t c_starts_r = p_c_starts(p_c_heads[i], (uint64_t)p_c_heads[i + 1] - p_c_heads[i], t + s[i], s[i + 1] - 1 - s[i]);
    ok = ok & (s[i + 1] - s[i] <= 401) & c_starts_r;
  }
  return ok;
}

static uint64_t p_c_dec(uint64_t x, uint8_t *restrict a, uint64_t a_len) {
  uint64_t n = 1;
  uint64_t y = x / 10;
  for (uint64_t i = 0; i < 19; i++) {
    if (y != 0) {
      n += 1;
      y = y / 10;
    }
  }
  y = x;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    a[n - 1 - i] = (uint8_t)(48 + y % 10);
    y = y / 10;
  }
  return n;
}

static uint64_t p_c_rows(uint64_t n, uint64_t p[restrict 260], const uint8_t *t, uint64_t t_len, const uint64_t s[135]) {
  uint8_t a[21] = {0};
  uint64_t ok = 1;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    uint64_t l = p_c_dec(i, a, 20);
    a[l] = 32;
    uint64_t w = s[7 + i] - 1 - s[6 + i];
    if (l + 1 <= w && w <= 100) {
      uint64_t c_same_r = p_c_same(t + s[6 + i], l + 1, a, l + 1);
      ok &= c_same_r;
      p[4 + 2 * i] = s[6 + i] + l + 1;
      p[5 + 2 * i] = w - l - 1;
    } else {
      ok = 0;
    }
  }
  return ok;
}

static uint64_t p_c_equal(const uint8_t *a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  uint64_t r = 0;
  if (a_len == b_len) {
    r = p_c_same(a, a_len, b, b_len);
  }
  return r;
}

static uint64_t p_c_first(uint64_t i, const uint64_t p[260], const uint8_t *t, uint64_t t_len) {
  uint64_t ok = 1;
  for (uint64_t j = 0, j_end = i; j < j_end; j++) {
    uint64_t c_equal_r = p_c_equal(t + p[4 + 2 * i], p[5 + 2 * i], t + p[4 + 2 * j], p[5 + 2 * j]);
    ok &= c_equal_r ^ 1;
  }
  return ok;
}

static uint64_t p_c_distinct(uint64_t n, const uint64_t p[260], const uint8_t *t, uint64_t t_len) {
  uint64_t ok = 1;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    uint64_t c_first_r = p_c_first(i, p, t, t_len);
    ok &= c_first_r;
  }
  return ok;
}

static uint64_t p_c_numbers(uint8_t u[restrict 64], const uint8_t *s, uint64_t s_len) {
  uint64_t n = 0;
  uint64_t v = 0;
  uint64_t on = 0;
  for (uint64_t i = 0, i_end = s_len + 1; i < i_end; i++) {
    uint64_t x = 0;
    if (i < s_len) {
      x = s[i];
    }
    if (48 <= x && x <= 57) {
      v = 10 * v + x - 48;
      v = v < 0xff ? v : 0xff;
      on = 1;
    } else if (on == 1) {
      if (n < 64) {
        u[n] = (uint8_t)v;
      }
      n += 1;
      v = 0;
      on = 0;
    }
  }
  return n;
}

static uint64_t p_c_render(uint64_t n, uint8_t a[restrict 340], const uint8_t u[64]) {
  uint64_t l = 0;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    if (i != 0) {
      if (i % 4 == 0) {
        a[l] = 44;
        l += 1;
      }
      a[l] = 32;
      l += 1;
    }
    uint64_t w = p_c_dec(u[i], a + l, 20);
    l += w;
  }
  return l;
}

static inline uint64_t p_c_least(const uint8_t h[4]) {
  uint64_t g = 1;
  if (192 <= h[1]) {
    g = 2 * ((uint64_t)h[1] - 192) + 1;
  }
  return h[0] < g ? g : h[0];
}

static inline uint64_t p_c_fit(const uint8_t h[4]) {
  uint64_t m = p_c_least(h);
  uint64_t g = h[1];
  return 193 <= g && g < (uint64_t)h[0] + 192 && m <= h[2] && h[2] <= 128 && g < (uint64_t)h[3] + 192 && h[3] <= m;
}

static uint64_t p_c_sizes(uint8_t g[restrict 64], const uint8_t *s, uint64_t s_len) {
  uint8_t a[340] = {0};
  uint8_t u[64] = {0};
  uint64_t n = p_c_numbers(u, s, s_len);
  uint64_t k = 0;
  if (n % 4 == 0 && n <= 64) {
    uint64_t l = p_c_render(n, a, u);
    uint64_t ok = p_c_equal(s, s_len, a, l);
    for (uint64_t i = 0, i_end = n / 4; i < i_end; i++) {
      p_c_copy(g + 4 * i, 4, u + 4 * i, 4);
      if (u[4 * i + 1] < 64) {
        g[4 * i + 1] = (uint8_t)(u[4 * i + 1] + 192);
        uint64_t c_fit_r = p_c_fit(g + 4 * i);
        ok &= c_fit_r;
      } else {
        ok = 0;
      }
    }
    k = ok ? n / 4 : 0;
  }
  return k;
}

static uint64_t p_c_keyed(const uint8_t *k, uint64_t k_len) {
  uint64_t ok = k_len == 128;
  for (uint64_t i = 0; i < k_len; i++) {
    uint8_t x = k[i];
    ok &= (48 <= x && x <= 57) || (97 <= x && x <= 102);
  }
  if (k_len == 1) {
    ok = k[0] == 45;
  }
  return ok;
}

static PROG_APART uint64_t p_c_named(uint64_t d, uint64_t p[restrict 260], uint8_t hd[restrict 4], const uint8_t *t, uint64_t t_len) {
  uint64_t s[135] = {0};
  uint8_t g[64] = {0};
  uint8_t a[20] = {0};
  uint64_t c = p_c_lines(s, t, t_len);
  uint64_t ok = 0;
  if (6 <= c) {
    ok = p_c_tops(t, t_len, s);
  }
  if (ok == 1) {
    ok = p_c_rows(c - 6, p, t, t_len, s);
  }
  if (ok == 1) {
    ok = p_c_distinct(c - 6, p, t, t_len);
  }
  if (ok == 1) {
    uint64_t k = p_c_sizes(g, t + (s[3] + 6), s[4] - s[3] - 7);
    uint64_t l = p_c_dec(d, a, 20);
    ok = 0;
    if (k != 0) {
      p_c_copy(hd, 4, g + 4 * (d % k), 4);
      uint64_t c_equal_r = p_c_equal(t + (s[4] + 7), s[5] - s[4] - 8, a, l);
      uint64_t c_keyed_r = p_c_keyed(t + (s[5] + 4), s[6] - s[5] - 5);
      ok = c_equal_r & c_keyed_r & (c - 6 == hd[2]);
    }
    p[0] = s[4];
    p[1] = s[5] + 4;
    p[2] = s[6] - s[5] - 5;
  }
  return ok;
}

static uint64_t p_c_text(uint64_t o, uint64_t d, uint64_t p[restrict 260], uint8_t hd[restrict 4], uint8_t th[restrict 64], const uint8_t pub[374848]) {
  uint64_t ok = 0;
  uint64_t n = p_c_file(o, 32768, pub, 374848);
  if (n != 0) {
    ok = p_c_named(d, p, hd, pub + (o + 8), n - 1);
    p_c_sha3(th, pub + (o + 8), n - 1, pub, 0);
  }
  return ok;
}

static uint64_t p_c_operator(uint64_t n, uint8_t a[restrict 100], const uint8_t pub[374848], const uint64_t p[260]) {
  uint64_t l = 0;
  if (pub[40] < n) {
    l = p[5 + (uint64_t)2 * pub[40]];
    p_c_copy(a, l, pub + (6160 + p[4 + (uint64_t)2 * pub[40]]), l);
  }
  return l;
}

static uint64_t p_c_new(uint64_t n, const uint8_t *b, uint64_t b_len, const uint8_t k[1184]) {
  uint64_t ok = 1;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    uint64_t c_same_r = p_c_same(b + 1184 * i, 1184, k, 1184);
    ok &= c_same_r ^ 1;
  }
  return ok;
}

static uint64_t p_c_apart(uint64_t n, const uint8_t *b, uint64_t b_len) {
  uint64_t ok = 1;
  for (uint64_t i = 0, i_end = n; i < i_end; i++) {
    uint64_t c_new_r = p_c_new(i, b, b_len, b + 1184 * i);
    ok &= c_new_r;
  }
  return ok;
}

static uint64_t p_c_described(uint64_t o, uint64_t d, uint8_t h[restrict 64], const uint8_t pub[374848], const uint8_t hd[4], const uint8_t th[64]) {
  uint8_t x[128] = {0};
  uint64_t ok = 0;
  uint64_t n = hd[2];
  uint64_t c_file_r = p_c_file(o, 151564, pub, 374848);
  if (n <= 128 && c_file_r == 13 + 1184 * n) {
    uint64_t c_num_r = p_c_num(pub + (o + 8), 8);
    uint64_t c_same_r = p_c_same(pub + (o + 16), 4, hd, 4);
    uint64_t c_keys_r = p_c_keys(n, pub + (o + 20), 1184 * n);
    uint64_t c_apart_r = p_c_apart(n, pub + (o + 20), 1184 * n);
    ok = (c_num_r == d) & c_same_r & c_keys_r & c_apart_r;
    p_c_copy(x, 64, th, 64);
    p_c_sha3(x + 64, pub + (o + 8), 12 + 1184 * n, pub, 0);
    p_c_sha3(h, x, 128, pub, 0);
  }
  return ok;
}

static uint64_t p_c_mine(uint64_t n, const uint8_t pub[374848], const uint8_t ek[1184]) {
  uint64_t ok = 0;
  if (pub[40] < n) {
    ok = p_c_same(pub + (71724 + (uint64_t)1184 * pub[40]), 1184, ek, 1184);
  }
  return ok;
}

static uint64_t p_c_stored(const prog_io *io, uint8_t fp[6637], const uint8_t *f, uint64_t f_len, const uint8_t pub[374848], const uint8_t name[64], const uint8_t *want, uint64_t want_len) {
  uint8_t h[64] = {0};
  uint64_t ok = 0;
  if (f_len == 31981) {
    uint64_t c_whole_r = p_c_whole(31917, 1, f, f_len, pub);
    ok = (uint64_t)reveal64(io, c_whole_r);
    if (ok == 1) {
      reveal(io, fp, f, 6637);
      p_c_sha3(h, fp, 6636, pub, 0);
      uint64_t c_same_r = p_c_same(fp, 64, name, 64);
      uint64_t c_same_r_2 = p_c_same(fp + 6624, 8, pub + 32, 8);
      uint64_t c_fit_r = p_c_fit(fp + 6632);
      ok = c_same_r & c_same_r_2 & c_fit_r & (fp[6636] == pub[40]);
      uint64_t c_equal_r = p_c_equal(h, 64, want, want_len);
      ok += ok * c_equal_r;
    }
  }
  return ok;
}

static void p_c_hex(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  for (uint64_t i = 0; i < b_len; i++) {
    uint8_t h = (uint8_t)(b[i] >> 4);
    uint8_t l = (uint8_t)(b[i] & 15);
    a[2 * i] = (uint8_t)(h + (h < 10 ? 48 : 87));
    a[2 * i + 1] = (uint8_t)(l + (l < 10 ? 48 : 87));
  }
}

static PROG_APART uint64_t p_c_theirs(uint8_t q[restrict 64], uint8_t h[restrict 128], uint8_t hd[restrict 4], const uint8_t pub[374848], const uint8_t *inp, uint64_t inp_len, const uint8_t ek[1184], const uint64_t p[260]) {
  uint64_t p2[260] = {0};
  uint8_t th[64] = {0};
  uint8_t x[128] = {0};
  uint64_t other = p_c_num(pub + 338, 8);
  uint64_t r = 18;
  uint64_t ok = p_c_text(38928, other, p2, hd, th, pub);
  if (ok == 1) {
    ok = p_c_described(223276, other, q, pub, hd, th);
    if (ok == 1) {
      r = 16;
      uint64_t c_new_r = p_c_new(hd[2], pub + 223296, (uint64_t)1184 * hd[2], ek);
      if (c_new_r == 1 && (uint64_t)68 + inp[67] + 1952 <= inp_len) {
        p_c_sha3(h, pub, 26, q, 64);
        p_c_sha3(h + 64, inp + ((uint64_t)68 + inp[67]), 1952, inp, 0);
        p_c_hex(x, 128, h + 64, 64);
        uint64_t k = p_c_equal(pub + (6160 + p[1]), p[2], x, 128);
        uint64_t k2 = p_c_equal(pub + (38936 + p2[1]), p2[2], x, 128);
        uint64_t leave = pub[336] == 3;
        uint64_t key = leave ? k2 & (k | (p[2] == 1)) : k & (k2 | (p2[2] == 1));
        uint64_t c_num_r = p_c_num(pub + 32, 8);
        uint64_t c_num_r_2 = p_c_num(pub + 48, 8);
        uint64_t time_ = (leave ? other : c_num_r) <= c_num_r_2 / 0x3b9aca00;
        uint64_t c_equal_r = p_c_equal(pub + 6160, p[0], pub + 38936, p2[0]);
        r = time_ ? (key ? (c_equal_r ? 1 : 21) : 20) : 19;
      }
    }
  }
  return r;
}

static PROG_APART uint64_t p_c_run(uint8_t q[restrict 128], uint8_t h[restrict 192], uint8_t hd[restrict 8], const uint8_t pub[374848], const uint8_t *inp, uint64_t inp_len, const uint8_t ek[1184]) {
  uint64_t p[260] = {0};
  uint8_t th[64] = {0};
  uint64_t d = p_c_num(pub + 32, 8);
  uint64_t r = 17;
  uint64_t ok = p_c_text(6152, d, p, hd, th, pub);
  uint64_t c_same_r = p_c_same(th, 64, pub + 64, 64);
  if (ok == 1 && c_same_r == 1) {
    if (pub[336] != 3) {
      ok = p_c_described(71704, d, q, pub, hd, th);
      if (ok == 1) {
        ok = p_c_mine(hd[2], pub, ek);
      }
      p_c_sha3(h, pub, 26, q, 64);
    }
    if (ok == 1) {
      if (pub[336] == 1) {
        uint64_t c_num_r = p_c_num(pub + 48, 8);
        r = d <= c_num_r / 0x3b9aca00 ? (p[2] == 1 ? 1 : 20) : 19;
      } else {
        r = p_c_theirs(q + 64, h + 64, hd + 4, pub, inp, inp_len, ek, p);
      }
    }
  }
  return r;
}

static void p_c_word(uint64_t o, uint8_t *restrict a, uint64_t a_len) {
  for (uint64_t i = 0; i < a_len; i++) {
    a[i] = p_c_words[o + i];
  }
}

static uint64_t p_c_line(uint64_t e, uint64_t d, uint64_t other, uint8_t a[restrict 700], const uint8_t *name, uint64_t name_len, const uint8_t h[192], const uint8_t m[26]) {
  uint64_t n = 4;
  if (e == 1) {
    n = 6;
    p_c_word(34, a, 6);
  } else if (e == 3) {
    n = 5;
    p_c_word(40, a, 5);
  } else {
    p_c_word(45, a, 4);
  }
  a[n] = 32;
  uint64_t l = p_c_dec(d, a + (n + 1), 20);
  n = n + 1 + l;
  a[n] = 32;
  l = p_c_dec(other, a + (n + 1), 20);
  n = n + 1 + l;
  a[n] = 32;
  if (e == 1) {
    a[n + 1] = 45;
    n += 2;
  } else {
    p_c_hex(a + (n + 1), 128, name, 64);
    n += 129;
  }
  for (uint64_t i = 0; i < 3; i++) {
    a[n + 129 * i] = 32;
    p_c_hex(a + (n + 129 * i + 1), 128, h + 64 * i, 64);
  }
  a[n + 387] = 32;
  p_c_copy(a + (n + 388), 26, m, 26);
  a[n + 388 + 26] = 10;
  return n + 389 + 26;
}

static uint64_t p_c_opens(uint64_t o, uint64_t n, const uint8_t *pub, uint64_t pub_len) {
  uint64_t r = 0;
  uint64_t c_num_r = p_c_num(pub + o, 8);
  if (c_num_r == n + 65) {
    r = p_c_whole(n, 0, pub + (o + 8), n + 64, pub);
  }
  return r;
}

static uint64_t p_c_bound(uint64_t o, const uint8_t *pub, uint64_t pub_len, const uint8_t h[64]) {
  uint64_t c_opens_r = p_c_opens(o, 64, pub, pub_len);
  uint64_t c_same_r = p_c_same(pub + (o + 8), 64, h, 64);
  return c_opens_r & c_same_r;
}

static inline uint64_t p_c_shape(uint64_t e, uint8_t s[restrict 9], const uint8_t *inp, uint64_t inp_len, const uint8_t hd[8], const uint8_t c[4]) {
  uint64_t ok = 1;
  if (e == 1) {
    s[1] = 1;
    s[3] = (uint8_t)(hd[1] - 192);
    s[7] = hd[2];
  } else if (e == 2) {
    uint64_t w = 2 * ((uint64_t)c[1] - 192 + inp[65]);
    ok = inp_len == (uint64_t)68 + inp[67] && inp[64] == 32 && inp[65] != 0 && inp[66] <= inp[67] && w <= (uint64_t)inp[67] + 1;
    uint64_t c_least_r = p_c_least(c);
    ok = ok & (c_least_r <= inp[66]) & (inp[67] <= c[2]);
    if (ok == 1) {
      s[1] = 4;
      s[3] = (uint8_t)(c[1] - 192);
      s[5] = 32;
      s[6] = inp[65];
      s[7] = inp[66];
      s[8] = (uint8_t)(inp[67] - inp[66]);
    }
  } else if (e == 3) {
    uint64_t c_least_r_2 = p_c_least(c);
    ok = c_least_r_2 <= inp[67] && inp[67] <= c[2];
    s[1] = 3;
    s[3] = (uint8_t)(c[1] - 192);
    s[4] = (uint8_t)(hd[5] - 192);
    s[7] = inp[67];
    s[8] = hd[6];
  } else {
    uint64_t c_least_r_3 = p_c_least(hd + 4);
    ok = c_least_r_3 <= inp[67];
    s[1] = 3;
    s[3] = (uint8_t)(hd[5] - 192);
    s[4] = (uint8_t)(hd[1] - 192);
    s[7] = inp[67];
    s[8] = hd[2];
  }
  return ok;
}

static uint64_t p_c_later(uint64_t o, uint64_t now, const uint8_t *pub, uint64_t pub_len) {
  uint64_t r = 1;
  uint64_t c_num_r = p_c_num(pub + o, 8);
  if (c_num_r != 0) {
    uint64_t c_opens_r = p_c_opens(o, 8, pub, pub_len);
    uint64_t c_num_r_2 = p_c_num(pub + (o + 8), 8);
    r = c_opens_r & (c_num_r_2 < now);
  }
  return r;
}

static uint64_t p_c_form(uint64_t e, uint8_t a[restrict 311087], const uint8_t pub[374848], const uint8_t ek[1184], const uint8_t h[128], const uint8_t hd[8], const uint8_t fp[6637], const uint8_t g[9]) {
  a[0] = 1;
  p_c_copy(a + 1, 9, g, 9);
  p_c_copy(a + 10, 128, h, 128);
  p_c_copy(a + 138, 1184, ek, 1184);
  uint64_t n = 1322;
  if (e == 2 || e == 3) {
    p_c_copy(a + n, 6637, fp, 6637);
    n += 6637;
  } else {
    a[n] = pub[40];
    n += 1;
  }
  if (e == 1 || e == 4) {
    uint64_t l1 = 12 + (uint64_t)1184 * hd[2];
    p_c_copy(a + n, l1, pub + 71712, l1);
    n += l1;
  }
  if (e == 3 || e == 4) {
    uint64_t l2 = 12 + (uint64_t)1184 * hd[6];
    p_c_copy(a + n, l2, pub + 223284, l2);
    n += l2;
  }
  return n;
}

static uint64_t p_c_tested(uint64_t d, const uint8_t *M, uint64_t M_len, const uint8_t name[64], const uint8_t text[64]) {
  uint8_t a[300] = {0};
  p_c_word(49, a, 15);
  a[15] = 32;
  uint64_t n = p_c_dec(d, a + 16, 20);
  n += 16;
  a[n] = 32;
  p_c_hex(a + (n + 1), 128, name, 64);
  a[n + 129] = 32;
  p_c_hex(a + (n + 130), 128, text, 64);
  a[n + 258] = 10;
  uint64_t c_equal_r = p_c_equal(M, M_len, a, n + 259);
  return c_equal_r;
}

static PROG_APART uint64_t p_c_test(const uint8_t pub[374848], const uint8_t *M, uint64_t M_len) {
  uint64_t p[260] = {0};
  uint8_t hd[4] = {0};
  uint8_t th[64] = {0};
  uint8_t h[64] = {0};
  uint8_t g[64] = {0};
  uint64_t d = p_c_num(pub + 32, 8);
  uint64_t r = 16;
  uint64_t c_tested_r = p_c_tested(d, M, M_len, pub + 384, pub + 64);
  if (c_tested_r == 1) {
    r = 17;
    uint64_t ok = p_c_text(6152, d, p, hd, th, pub);
    uint64_t c_same_r = p_c_same(th, 64, pub + 64, 64);
    ok &= c_same_r;
    if (ok == 1) {
      ok = p_c_described(71704, d, h, pub, hd, th);
    }
    if (ok == 1) {
      p_c_sha3(g, pub, 26, h, 64);
      uint64_t c_opens_r = p_c_opens(3936, 2144, pub, 374848);
      uint64_t c_same_r_2 = p_c_same(pub + 3944, 64, pub + 384, 64);
      uint64_t c_same_r_3 = p_c_same(pub + 5960, 64, g, 64);
      ok = c_opens_r & c_same_r_2 & c_same_r_3;
      r = ok ? 1 : 16;
    }
  }
  return r;
}

static uint64_t p_c_list(uint8_t *restrict a, uint64_t a_len, const uint8_t *b, uint64_t b_len) {
  uint64_t n = 0;
  for (uint64_t i = 0; i < b_len; i++) {
    if (i != 0) {
      a[n] = 44;
      n += 1;
    }
    uint64_t l = p_c_dec(b[i], a + n, 20);
    n += l;
  }
  return n;
}

static uint64_t p_c_members(uint8_t a[restrict 540], const uint8_t A[16]) {
  uint8_t s[128] = {0};
  uint64_t n = 0;
  for (uint64_t i = 0; i < 128; i++) {
    if (((A[i / 8] >> (i % 8)) & 1) == 1) {
      s[n] = (uint8_t)i;
      n += 1;
    }
  }
  uint64_t l = 1;
  if (n == 0) {
    a[0] = 45;
  } else {
    l = p_c_list(a, 540, s, n);
  }
  return l;
}

static void p_c_hmac(uint8_t out[restrict 64], const uint8_t key[64], const uint8_t *m, uint64_t m_len) {
  uint8_t k[72] = {0};
  uint8_t h[64] = {0};
  p_c_copy(k, 64, key, 64);
  for (uint64_t i = 0; i < 72; i++) {
    k[i] ^= 54;
  }
  p_c_sha3(h, k, 72, m, m_len);
  for (uint64_t i = 0; i < 72; i++) {
    k[i] ^= 106;
  }
  p_c_sha3(out, k, 72, h, 64);
}

static uint64_t p_c_order(uint64_t n, uint64_t m, const uint8_t pub[374848]) {
  uint64_t e = pub[336];
  uint64_t r = 7;
  if (1 <= e && e <= 4) {
    r = 1;
  } else if (e == 14) {
    r = 2;
  } else if (e == 16 && n == 0 && m == 0) {
    r = 3;
  } else if (e == 15 || e == 16) {
    r = 4;
  } else {
    uint64_t c_same_r = p_c_same(pub + 368, 16, pub + 338, 16);
    if (pub[42] == 1 && c_same_r == 1) {
      if (e == 7) {
        r = 5;
      } else if (m == 0 && 5 <= e && e <= 11) {
        r = 6;
      }
    }
  }
  return r;
}

static PROG_APART void prog_c_hash_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_hash.a;
  uint8_t *const b = work->c_hash.b;
  p_c_sha3(a, inp, inp_len, msg, msg_len);
  p_c_sha3(b, priv, priv_len, coins, coins_len);
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 64, b, 64);
  return;
}
void prog_c_hash(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_hash, sizeof work->c_hash);
  prog_c_hash_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_hash, sizeof work->c_hash);
  burn(10472);
}

static PROG_APART void prog_c_ending_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_ending.a;
  uint8_t *const h = work->c_ending.h;
  a[0] = 16;
  if (pub_len < 26 || inp_len != 1) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  if (1 < inp[0]) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  p_c_closing(inp[0], h, priv, priv_len, pub);
  uint64_t s = 0;
  if (coins_len == 64) {
    s = p_c_same(h, 64, coins, coins_len);
  }
  uint64_t r = (uint64_t)reveal64(io, s);
  a[0] = (uint8_t)r;
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 1, h, 64);
  return;
}
void prog_c_ending(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_ending, sizeof work->c_ending);
  prog_c_ending_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_ending, sizeof work->c_ending);
  burn(10584);
}

static PROG_APART void prog_c_place_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_place.a;
  a[0] = 16;
  if (pub_len < 26) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t ok = p_c_secret(io, a + 1, priv, priv_len, pub);
  if (ok == 0) {
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  a[0] = 1;
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 1250, a, 0);
  return;
}
void prog_c_place(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_place, sizeof work->c_place);
  prog_c_place_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_place, sizeof work->c_place);
  burn(10712);
}

static PROG_APART void prog_c_valid_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_valid.a;
  a[0] = 16;
  if (msg_len % 1184 == 0 && msg_len <= 151552) {
    uint64_t c_keys_r = p_c_keys(msg_len / 1184, msg, msg_len);
    if (c_keys_r == 1) {
      a[0] = 1;
    }
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 1, a, 0);
  return;
}
void prog_c_valid(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_valid, sizeof work->c_valid);
  prog_c_valid_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_valid, sizeof work->c_valid);
  burn(8384);
}

static PROG_APART void prog_c_young_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_young.a;
  a[0] = 16;
  if (inp_len == 40) {
    uint64_t t = p_c_num(inp, 8);
    uint64_t u = p_c_num(inp + 8, 8);
    uint64_t life = p_c_num(inp + 16, 8);
    uint64_t b = p_c_num(inp + 24, 8);
    uint64_t w = p_c_num(inp + 32, 8);
    if (life <= 0x40000000 && b <= u && w <= t) {
      if (u - b < life) {
        if (t - w < life * 0x3b9aca00 && (t - w) / 0x3b9aca00 <= u - b + 1 + (u - b) / 1024) {
          a[0] = 1;
        }
      }
    }
  }
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 1, a, 0);
  return;
}
void prog_c_young(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_young, sizeof work->c_young);
  prog_c_young_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_young, sizeof work->c_young);
  burn(8304);
}

static PROG_APART void prog_c_naming_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_naming.a;
  uint64_t *const p = work->c_naming.p;
  uint8_t *const hd = work->c_naming.hd;
  uint8_t *const th = work->c_naming.th;
  if (pub_len != 374848) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t c_num_r = p_c_num(pub + 32, 8);
  uint64_t ok = p_c_text(6152, c_num_r, p, hd, th, pub);
  if (ok == 0) {
    a[0] = 17;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t l = p_c_operator(hd[2], a + 70, pub, p);
  a[0] = 1;
  uint64_t c_same_r = p_c_same(th, 64, pub + 64, 64);
  uint8_t c_same_r_2 = (uint8_t)c_same_r;
  a[1] = c_same_r_2;
  p_c_copy(a + 2, 64, th, 64);
  p_c_copy(a + 66, 4, hd, 4);
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 70 + l, a, 0);
  return;
}
void prog_c_naming(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_naming, sizeof work->c_naming);
  prog_c_naming_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_naming, sizeof work->c_naming);
  burn(10616);
}

static PROG_APART void prog_c_committee_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_committee.a;
  uint64_t *const p = work->c_committee.p;
  uint8_t *const hd = work->c_committee.hd;
  uint8_t *const th = work->c_committee.th;
  uint8_t *const h = work->c_committee.h;
  if (pub_len != 374848) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t d = p_c_num(pub + 32, 8);
  uint64_t ok = p_c_text(6152, d, p, hd, th, pub);
  if (ok == 0) {
    a[0] = 17;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  ok = p_c_described(71704, d, h, pub, hd, th);
  if (ok == 0) {
    a[0] = 17;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  if (pub[41] != 0) {
    uint64_t c_mine_r = p_c_mine(hd[2], pub, pub + 2400);
    uint64_t c_same_r = p_c_same(th, 64, pub + 64, 64);
    ok = c_mine_r & c_same_r;
  }
  if (ok == 0) {
    a[0] = 17;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t l = p_c_operator(hd[2], a + 193, pub, p);
  a[0] = 1;
  p_c_copy(a + 1, 64, h, 64);
  p_c_sha3(a + 65, pub, 26, h, 64);
  p_c_copy(a + 129, 64, th, 64);
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 193 + l, a, 0);
  return;
}
void prog_c_committee(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_committee, sizeof work->c_committee);
  prog_c_committee_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_committee, sizeof work->c_committee);
  burn(10824);
}

static PROG_APART void prog_c_share_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_share.a;
  if (pub_len != 374848) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t e = pub[336];
  uint64_t n = p_c_num(pub + 354, 4);
  uint64_t m = p_c_num(pub + 358, 4);
  if (msg_len != n + m) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  if ((e != 15 || n != 144) && (e != 16 || n < 64 || m != 64)) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t ok = p_c_stored(io, a + 1, priv, priv_len, pub, msg, msg + (e == 15 ? 80 : n), 64);
  if (ok != 2) {
    a[0] = (uint8_t)(22 - 6 * ok);
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  a[0] = 1;
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 6638, a, 0);
  return;
}
void prog_c_share(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_share, sizeof work->c_share);
  prog_c_share_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_share, sizeof work->c_share);
  burn(10888);
}

static PROG_APART void prog_c_start_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_start.a;
  uint8_t *const b = work->c_start.b;
  uint8_t *const s = work->c_start.s;
  uint8_t *const q = work->c_start.q;
  uint8_t *const h = work->c_start.h;
  uint8_t *const hd = work->c_start.hd;
  uint8_t *const t = work->c_start.t;
  uint8_t *const y = work->c_start.y;
  uint8_t *const fp = work->c_start.fp;
  uint8_t *const g = work->c_start.g;
  if (pub_len != 374848) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t e = pub[336];
  if (e < 1 || 4 < e) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  if (e != 1) {
    if (inp_len < 68) {
      a[0] = 16;
      patch(pub, sec, 0);
      if (!commit(io, pub, pub_len, sec, sec_len)) return;
      io->reply(io->ctx, a, 1, a, 0);
      return;
    }
    if (128 < inp[67] || inp_len < (uint64_t)68 + inp[67]) {
      a[0] = 16;
      patch(pub, sec, 0);
      if (!commit(io, pub, pub_len, sec, sec_len)) return;
      io->reply(io->ctx, a, 1, a, 0);
      return;
    }
  }
  uint64_t ok = p_c_secret(io, s, priv, priv_len, pub);
  uint64_t c_same_r = p_c_same(s + 1185, 64, pub + 64, 64);
  if (ok == 0 || s[1184] != pub[40] || c_same_r == 0) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  if (e != 2) {
    ok = p_c_run(q, h, hd, pub, inp, inp_len, s);
    if (ok != 1) {
      a[0] = (uint8_t)ok;
      patch(pub, sec, 0);
      if (!commit(io, pub, pub_len, sec, sec_len)) return;
      io->reply(io->ctx, a, 1, a, 0);
      return;
    }
    uint64_t c_num_r = p_c_num(pub + 32, 8);
    uint64_t c_num_r_2 = p_c_num(pub + 338, 8);
    uint64_t l = p_c_line(e, c_num_r, c_num_r_2, t, inp, inp_len, h, pub);
    p_c_sha3(y, t, l, t, 0);
    uint64_t c_same_r_2 = p_c_same(y, 64, pub + 128, 64);
    if (c_same_r_2 == 0) {
      a[0] = 2;
      p_c_copy(a + 1, 128, q, 128);
      p_c_copy(a + 129, 64, y, 64);
      p_c_copy(a + 193, l, t, l);
      patch(pub, sec, 0);
      if (!commit(io, pub, pub_len, sec, sec_len)) return;
      io->reply(io->ctx, a, 193 + l, a, 0);
      return;
    }
    if (e != 3) {
      uint64_t c_bound_r = p_c_bound(3664, pub, pub_len, q);
      if (c_bound_r == 0) {
        a[0] = 16;
        patch(pub, sec, 0);
        if (!commit(io, pub, pub_len, sec, sec_len)) return;
        io->reply(io->ctx, a, 1, a, 0);
        return;
      }
    }
    if (e != 1) {
      uint64_t c_bound_r_2 = p_c_bound(3800, pub, pub_len, q + 64);
      if (c_bound_r_2 == 0) {
        a[0] = 16;
        patch(pub, sec, 0);
        if (!commit(io, pub, pub_len, sec, sec_len)) return;
        io->reply(io->ctx, a, 1, a, 0);
        return;
      }
    }
  }
  uint64_t k = 1248;
  p_c_copy(b, 1248, priv + 1184, 1248);
  if (e == 2 || e == 3) {
    ok = p_c_stored(io, fp, coins, coins_len, pub, inp, msg, msg_len);
    if (ok != 2) {
      a[0] = (uint8_t)(22 - 6 * ok);
      patch(pub, sec, 0);
      if (!commit(io, pub, pub_len, sec, sec_len)) return;
      io->reply(io->ctx, a, 1, a, 0);
      return;
    }
    p_c_copy(b + 1248, 25280, coins + 6637, 25280);
    k = 26528;
  }
  ok = p_c_shape(e, g, inp, inp_len, hd, fp + 6632);
  if (ok == 0) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t c_num_r_3 = p_c_num(pub + 48, 8);
  uint64_t c_later_r = p_c_later(3584, c_num_r_3, pub, pub_len);
  if (c_later_r == 0) {
    a[0] = 23;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t n = p_c_form(e, a, pub, s, h, hd, fp, g);
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, n, b, k);
  return;
}
void prog_c_start(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_start, sizeof work->c_start);
  prog_c_start_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_start, sizeof work->c_start);
  burn(15640);
}

static PROG_APART void prog_c_request_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_request.a;
  uint8_t *const z = work->c_request.z;
  uint8_t *const h = work->c_request.h;
  if (pub_len != 374848) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t e = pub[336];
  uint64_t n = p_c_num(pub + 354, 4);
  uint64_t m = p_c_num(pub + 358, 4);
  if (msg_len != n + m || m < 65) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  if ((e != 7 || n < 32 || pub[42] != 1 || pub[43] != 2 || pub[44] != 4) && (e != 15 || n != 144)) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  p_c_sha3(h, z, 2, msg + (n + 64), m - 64);
  uint64_t c_same_r = p_c_same(h, 64, msg + n, 64);
  if (c_same_r == 0) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t o = e == 7 ? 16 : 64;
  uint64_t kind = 4;
  if (e == 7) {
    kind = 3;
    if (pub[40] < 128) {
      kind = 3 - (((uint64_t)msg[(uint64_t)16 + pub[40] / 8] >> (pub[40] % 8)) & 1);
    }
  }
  uint64_t c_starts_r = p_c_starts(49, 15, msg + (n + 64), m - 64);
  if (c_starts_r == 1) {
    uint64_t r = p_c_test(pub, msg + (n + 64), m - 64);
    if (r != 1) {
      a[0] = (uint8_t)r;
      patch(pub, sec, 0);
      if (!commit(io, pub, pub_len, sec, sec_len)) return;
      io->reply(io->ctx, a, 1, a, 0);
      return;
    }
  } else if (kind == 3) {
    a[0] = 1;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  a[0] = (uint8_t)kind;
  p_c_sha3(a + 1, msg + (n + 64), m - 64, z, 0);
  p_c_sha3(a + 65, pub + 448, 1952, z, 0);
  uint64_t l = p_c_members(a + 129, msg + o);
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 129 + l, a, 0);
  return;
}
void prog_c_request(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_request, sizeof work->c_request);
  prog_c_request_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_request, sizeof work->c_request);
  burn(13292);
}

static PROG_APART void prog_c_frame_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_frame.a;
  uint8_t *const x = work->c_frame.x;
  uint8_t *const t = work->c_frame.t;
  if (pub_len != 374848 || priv_len != 64 || inp_len != 64) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t n = p_c_num(pub + 354, 4);
  uint64_t m = p_c_num(pub + 358, 4);
  if (8 <= pub[337] || msg_len != n + m || 0x2000000 < n || 0x1000040 < m) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t c_num_r = p_c_num(pub + 56, 8);
  if (c_num_r == 0 && msg_len != 0) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  p_c_sponge(136, 31, a + 1, pub + 336, 26, msg, msg_len);
  p_c_copy(x + 1, 26, pub, 26);
  p_c_copy(x + 27, 73, pub + 256, 73);
  p_c_copy(x + 100, 8, pub + 56, 8);
  p_c_copy(x + 108, 64, a + 1, 64);
  p_c_hmac(t, priv, x, 172);
  uint64_t c_same_r = p_c_same(t, 64, inp, inp_len);
  uint64_t ok = (uint64_t)reveal64(io, c_same_r);
  if (ok == 0) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  uint64_t c_order_r = p_c_order(n, m, pub);
  uint8_t c_order_r_2 = (uint8_t)c_order_r;
  a[0] = c_order_r_2;
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 65, a, 0);
  return;
}
void prog_c_frame(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_frame, sizeof work->c_frame);
  prog_c_frame_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_frame, sizeof work->c_frame);
  burn(10736);
}

static PROG_APART void prog_c_answer_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_answer.a;
  uint8_t *const y = work->c_answer.y;
  uint8_t *const x = work->c_answer.x;
  uint8_t *const t = work->c_answer.t;
  if (pub_len != 374848 || priv_len != 64 || inp_len != 69) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  p_c_copy(y, 64, inp, 64);
  p_c_sponge(136, 31, y + 64, inp + 64, 5, msg, msg_len);
  p_c_sha3(a + 1, pub + 192, 64, y, 128);
  x[0] = 1;
  p_c_copy(x + 1, 73, pub + 256, 73);
  p_c_copy(x + 74, 64, a + 1, 64);
  p_c_hmac(t, priv, x, 138);
  reveal(io, a + 65, t, 64);
  a[0] = 1;
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 129, a, 0);
  return;
}
void prog_c_answer(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_answer, sizeof work->c_answer);
  prog_c_answer_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_answer, sizeof work->c_answer);
  burn(10624);
}

static PROG_APART void prog_c_nonce_body(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  (void)io; (void)work;
  uint8_t *const a = work->c_nonce.a;
  uint8_t *const x = work->c_nonce.x;
  uint8_t *const t = work->c_nonce.t;
  if (priv_len != 64 || inp_len != 17 || coins_len != 64) {
    a[0] = 16;
    patch(pub, sec, 0);
    if (!commit(io, pub, pub_len, sec, sec_len)) return;
    io->reply(io->ctx, a, 1, a, 0);
    return;
  }
  p_c_copy(x, 17, inp, inp_len);
  p_c_copy(x + 17, 64, coins, coins_len);
  p_c_hmac(t, priv, x, 81);
  reveal(io, a + 1, t, 32);
  a[0] = 1;
  patch(pub, sec, 0);
  if (!commit(io, pub, pub_len, sec, sec_len)) return;
  io->reply(io->ctx, a, 33, a, 0);
  return;
}
void prog_c_nonce(const prog_io *io, prog_work *work, uint8_t *pub, uint64_t pub_len, uint8_t *sec, uint64_t sec_len, const uint8_t *inp, uint64_t inp_len, const uint8_t *msg, uint64_t msg_len, const uint8_t *priv, uint64_t priv_len, const uint8_t *coins, uint64_t coins_len) {
  wipe(&work->c_nonce, sizeof work->c_nonce);
  prog_c_nonce_body(io, work, pub, pub_len, sec, sec_len, inp, inp_len, msg, msg_len, priv, priv_len, coins, coins_len);
  wipe(&work->c_nonce, sizeof work->c_nonce);
  burn(10624);
}
