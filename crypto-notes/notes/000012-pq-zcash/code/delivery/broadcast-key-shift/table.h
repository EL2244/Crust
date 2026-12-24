// The retrieval table: a standard Ribbon with bands of 128 bits, after Dillinger and Walzer.
// A triple gives the equation <coefficients, T[start .. start + 127]> = bit over GF(2), and Build solves them all.
typedef unsigned __int128 u128;
typedef struct { u64 start; u128 band; } equation;
typedef struct { u64 slots; u128 *band; u8 *bit, *T; } table;

static inline int parity(u128 x) { return __builtin_parityll((u64)x ^ (u64)(x >> 64)); }
// h holds 24 uniform bytes
static inline equation equation_of(u64 slots, const u64 h[3]) {
  return (equation){(u64)((u128)h[0] * (slots - 127) >> 64), (u128)h[1] << 64 | h[2] | 1};
}
static table table_new(u64 slots) { return (table){slots, calloc(slots, 16), calloc(slots, 1), calloc(slots / 8 + 32, 1)}; }
static void table_free(table t) { free(t.band); free(t.bit); free(t.T); }
// Gaussian elimination on the fly. Returns 0 if the equation contradicts earlier ones.
static inline int table_add(table t, equation e, int bit) {
  for (;;) {
    if (!t.band[e.start]) { t.band[e.start] = e.band; t.bit[e.start] = bit; return 1; }
    e.band ^= t.band[e.start]; bit ^= t.bit[e.start];
    if (!e.band) return !bit;
    int z = (u64)e.band ? __builtin_ctzll((u64)e.band) : 64 + __builtin_ctzll((u64)(e.band >> 64));
    e.start += z; e.band >>= z;
  }
}
static void table_solve(table t) {
  u128 window = 0;
  for (u64 i = t.slots; i--;) {
    window <<= 1;
    int b = t.bit[i] ^ parity(t.band[i] & window);
    window |= b;
    t.T[i / 8] |= b << i % 8;
  }
}
static inline int table_look(const u8 *T, equation e) {
  u128 lo;
  memcpy(&lo, T + e.start / 8, 16);
  int s = e.start % 8;
  return parity(e.band & (s ? lo >> s | (u128)T[e.start / 8 + 16] << (128 - s) : lo));
}
