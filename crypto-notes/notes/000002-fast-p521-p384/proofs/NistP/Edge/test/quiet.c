/* The subject of quiet.py: functions in constant time, and three for public data only (ctz, clz, sum_vt). */
#include <stddef.h>
#include <stdint.h>
#include <string.h>
typedef uint8_t u8;
typedef uint64_t u64;
__extension__ typedef unsigned __int128 u128;
typedef unsigned char carry;

static inline u64 hide(u64 x) { __asm__("" : "+r"(x)); return x; }
static inline u64 is_negative(u64 x) { return hide((u64)((int64_t)x >> 63)); }
static inline u64 is_zero(u64 x) { return is_negative(~x & (x - 1)); }
static inline u64 is_less(u64 x, u64 y) { return hide((u64)(((u128)x - y) >> 64)); }
static inline u64 bit_mask(u64 x, int i) { return i ? is_negative(x << (63 - i)) : hide(0 - (x & 1)); }
static inline u64 choose(u64 mask, u64 a, u64 b) { return b ^ (mask & (a ^ b)); }
static inline u64 sar(u64 x, u64 n) { return (u64)((int64_t)x >> n); }
static inline u64 shrd(u64 lo, u64 hi, int n) { return lo >> n | hi << (64 - n); }
static inline u64 ctz(u64 x) { return x ? (u64)__builtin_ctzll(x) : 64; }
static inline u64 clz(u64 x) { return x ? (u64)__builtin_clzll(x) : 64; }
static inline void in_memory(void *p) { (void)p; }
static inline u64 addc(carry *c, u64 a, u64 b) {
  u128 t = (u128)a + b + *c;
  *c = (carry)(t >> 64);
  return (u64)t;
}
static inline void copy(u64 *d, const u64 *s, size_t n) {
  for (size_t i = 0; i < n; i++) d[i] = s[i];
}
static inline void copy_if(u64 mask, u64 *d, const u64 *s, size_t n) {
  for (size_t i = 0; i < n; i++) d[i] = choose(mask, s[i], d[i]);
}
static inline void lookup(u64 *restrict d, const u64 *restrict table, size_t n, size_t rows, u64 index) {
  for (size_t i = 0; i < n; i++) d[i] = 0;
  for (size_t j = 0; j < rows; j++) {
    u64 mask = is_zero(index ^ j);
    for (size_t i = 0; i < n; i++) d[i] |= table[n * j + i] & mask;
  }
}

static void entry(u64 q[restrict 12], const u64 table[restrict 384], u64 h[restrict 6], u64 flip) {
  u64 row[12];
  u64 t0 = h[5];
  u64 t1 = ~bit_mask(t0, 63);
  lookup(row, table, 12, 32, (t0 ^ t1) >> 59);
  copy(q, row, 12);
  copy_if(flip ^ is_less(t0, t1), q, &row[6], 6);
}

static void sum_vt(u64 q[12], const u64 h[6]) {
  if (h[0]) q[0] = h[1];
}

void fastp_body(u8 out[96], const u8 k[48], const u64 table[384]) {
  u64 q[12], h[6];
  memcpy(h, k, 48);
  entry(q, table, h, h[0]);
  memcpy(out, q, 96);
}
