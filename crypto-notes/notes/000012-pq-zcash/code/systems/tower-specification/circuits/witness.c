/* Runs a witness program: evaluates the statement's operations and writes the table of a wallet proof. */
#include "witness.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;

#if defined(__PCLMUL__)
#include <immintrin.h>
static inline u128 clmul(u64 a, u64 b) { return (u128)_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0); }
#else
static inline u128 clmul(u64 a, u64 b) {
  u128 r = 0;
  for (int i = 0; i < 64; i++) r ^= ((u128)a << i) & -(u128)(b >> i & 1);
  return r;
}
#endif
static inline u64 reduce(u128 p) {
  u64 lo = (u64)p, hi = (u64)(p >> 64);
  hi ^= hi >> 60 ^ hi >> 61 ^ hi >> 63;
  return lo ^ hi ^ hi << 1 ^ hi << 3 ^ hi << 4;
}
u64 wc_mul(u64 a, u64 b) { return reduce(clmul(a, b)); }
u64 wc_inv(u64 a) {
  u64 r = 1;
  for (int i = 1; i < 64; i++) a = wc_mul(a, a), r = wc_mul(r, a);
  return r;
}

static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
static const uint8_t SCHEDULE[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};
#define ROR(x, n) ((x) >> (n) | (x) << (32 - (n)))
#define MIX(a, b, c, d, x, y)                                                          \
  v[a] += v[b] + m[s[x]], v[d] = ROR(v[d] ^ v[a], 16), v[c] += v[d], v[b] = ROR(v[b] ^ v[c], 12); \
  v[a] += v[b] + m[s[y]], v[d] = ROR(v[d] ^ v[a], 8), v[c] += v[d], v[b] = ROR(v[b] ^ v[c], 7);

/* The call of the block w (indexed by word number): writes the output, and its second half if the control word asks for it.
   Bit 56 of the control word switches the IV on. */
static void compress(u64 *w) {
  u32 m[16], v[16], cv[8], on = -(u32)(w[W_LF] >> 56 & 1);
  memcpy(m, w + W_M, 64);
  memcpy(cv, w + W_CV, 32);
  memcpy(v, cv, 32);
  for (int i = 0; i < 4; i++) v[8 + i] = IV[i] & on;
  v[12] = (u32)w[W_T], v[13] = (u32)(w[W_T] >> 32), v[14] = w[W_LF] & 255, v[15] = w[W_LF] >> 32 & 255;
  for (int r = 0; r < 7; r++) {
    const uint8_t *s = SCHEDULE[r];
    MIX(0, 4, 8, 12, 0, 1) MIX(1, 5, 9, 13, 2, 3) MIX(2, 6, 10, 14, 4, 5) MIX(3, 7, 11, 15, 6, 7)
    MIX(0, 5, 10, 15, 8, 9) MIX(1, 6, 11, 12, 10, 11) MIX(2, 7, 8, 13, 12, 13) MIX(3, 4, 9, 14, 14, 15)
  }
  for (int i = 0; i < 8; i++) m[i] = v[i] ^ v[i + 8], m[8 + i] = v[i + 8] ^ cv[i];
  memcpy(w + W_OUT, m, 32);
  if (w[W_LF] >> 63) memcpy(w + W_CUR, m + 8, 32);
}
/* Choices on witness bits, without a branch or an address that depends on them */
static inline u64 mask(u64 bit) { __asm__("" : "+r"(bit)); return -bit; }
static inline u64 pick(u64 bit, u64 yes, u64 no) { return no ^ ((yes ^ no) & mask(bit)); }
static void adder(u64 *w, u64 x, u64 y, u64 carry) {
  u128 s = (u128)x + y + carry;
  w[W_X] = x, w[W_Y] = y, w[W_C] = (u64)s ^ x ^ y, w[W_CO] = (u64)(s >> 64) | carry << 1, w[W_AND] = x & y;
}
/* sum of products in K[Y]/(Y^3 + Y + 1), then up to three words to add */
static void field_dot(const u64 *v, const u32 *a, u32 n, u64 *o) {
  u128 s[5] = {0};
  u32 j = 0;
  for (; j + 6 <= n; j += 6)
    for (int p = 0; p < 3; p++)
      for (int q = 0; q < 3; q++) s[p + q] ^= clmul(v[a[j + p]], v[a[j + 3 + q]]);
  o[0] = reduce(s[0] ^ s[3]), o[1] = reduce(s[1] ^ s[3] ^ s[4]), o[2] = reduce(s[2] ^ s[4]);
  for (u32 p = 0; p < 3 && j + p < n; p++) o[p] ^= v[a[j + p]];
}

long wc_fill(const wc_program *p, const u64 *const *inputs, u64 *v, u64 *table, const char **failed) {
  long bad = 0;
  memset(table, 0, 8 * p->blocks * p->words);
  table[COL_ONE - W_T] = 1, table[COL_ID - W_T] = p->id;
  for (u64 i = 0; i < p->ops; i++) {
    const wc_op *o = p->op + i;
    const u32 *a = p->arg + o->first;
    u64 *r = v + o->out, *w = table + (size_t)o->block * p->words - W_T, ok = 1;
    const u64 *in = o->kind <= OP_BIT || o->kind == OP_DIG || o->kind == OP_BIT1 ? inputs[o->c >> 32] + (u32)o->c : 0;
    switch (o->kind) {
      case OP_VAR: *r = *in; break;
      case OP_BIT: case OP_BIT1: *r = *in, ok = *r < 2; break;
      case OP_CST: *r = o->c; break;
      case OP_XOR: { u64 s = 0; for (u32 j = 0; j < o->n; j++) s ^= v[a[j]]; *r = s; break; }
      case OP_SC: *r = wc_mul(v[a[0]], o->c); break;
      case OP_DOT: {
        u128 s = 0;
        for (u32 j = 0; j + 1 < o->n; j += 2) s ^= clmul(v[a[j]], v[a[j + 1]]);
        *r = reduce(s) ^ (o->n & 1 ? v[a[o->n - 1]] : 0);
        break;
      }
      case OP_GATE: *r = v[a[0]] & mask(v[a[1]] == 1); break;
      case OP_NOT: *r = v[a[0]] ^ 1; break;
      case OP_ISZ: r[0] = !v[a[0]], r[1] = wc_inv(v[a[0]]); break;
      case OP_TST: adder(w, v[a[0]], 1ull << o->c, 0), *r = v[a[0]] >> o->c & 1; break;
      case OP_BAND: adder(w, v[a[0]], v[a[1]], 0), *r = w[W_AND]; break;
      case OP_ALU: adder(w, v[a[0]], v[a[1]], v[a[2]] & 1), r[0] = w[W_X] ^ w[W_Y] ^ w[W_C], r[1] = w[W_CO] & 1, r[2] = w[W_AND]; break;
      case OP_CALL: case OP_TRI: {
        w[W_T] = v[a[0]], w[W_LF] = o->c;
        for (int j = 0; j < 4; j++) w[W_CV + j] = v[a[1 + j]];
        for (int j = 0; j < 8; j++) w[W_M + j] = v[a[5 + j]];
        if (o->kind == OP_TRI) { /* the digit names the slot that the current word equals */
          u64 one = v[a[13]] & 1, two = v[a[14]] & 1;
          w[W_LF] ^= (one * 0x1eull ^ two * 0x66ull) << 56;
          for (int j = 0; j < 4; j++) w[W_CUR + j] = pick(two, w[W_M + 4 + j], pick(one, w[W_M + j], w[W_CV + j]));
        }
        compress(w);
        memcpy(r, w + W_OUT, 32), memcpy(r + 4, w + W_CUR, 32);
        break;
      }
      case OP_NODE: {
        u64 b = v[a[5]] & 1;
        w[W_T] = v[a[0]], w[W_LF] = o->c ^ b * 0x78ull << 56;
        for (int j = 0; j < 4; j++) {
          w[W_CV + j] = v[a[1 + j]], w[W_CUR + j] = v[a[6 + j]];
          w[W_M + j] = pick(b, v[a[10 + j]], v[a[6 + j]]), w[W_M + 4 + j] = pick(b, v[a[6 + j]], v[a[10 + j]]);
        }
        compress(w);
        memcpy(r, w + W_OUT, 32);
        break;
      }
      case OP_FDOT: field_dot(v, a, o->n, r); break;
      case OP_BITS: for (int j = 0; j < 64; j++) r[j] = v[a[0]] >> j & 1; break;
      case OP_DIG: { /* three bits, then two digits below 3 as pairs (is 1, is 2) */
        u64 x = in[0], y = in[1], z = in[2], s = y & z;
        ok = (x | y | z) < 2;
        r[0] = x, r[1] = y, r[2] = z, r[3] = pick(s != 0, x, z), r[4] = y ^ s, r[5] = x & ~s, r[6] = s;
        break;
      }
      case OP_ZERO: ok = !v[a[0]]; break;
      case OP_SAME: ok = v[a[0]] == v[a[1]]; break;
      case OP_PUB: table[o->c - W_T] = v[a[0]]; break;
    }
    if (!ok && !bad++ && failed) *failed = p->names + o->name;
  }
  for (u64 i = 0; i < p->hosts; i++) table[p->host[i].word] = v[p->host[i].value];
  for (u64 b = 0; b < p->blocks; b++) { /* idle calls and adders act on whatever their inputs hold */
    u64 *w = table + b * p->words - W_T;
    if (!(p->used[b] & 1)) compress(w);
    if (!(p->used[b] & 2)) adder(w, w[W_X], w[W_Y], 0);
  }
  return bad;
}

int wc_block_holds(const u64 *block) {
  u64 w[W_AUX];
  memcpy(w + W_T, block, 8 * (W_AUX - W_T));
  compress(w);
  adder(w, w[W_X], w[W_Y], w[W_CO] >> 1 & 1);
  int ok = !memcmp(w + W_T, block, 8 * (W_AUX - W_T));
  for (int u = 0; u < 12; u++)
    if (w[W_LF] >> (57 + u / 2) & 1) ok &= w[W_CUR + u % 4] == w[u < 4 ? W_CV + u : W_M + u - 4];
  return ok;
}

static void *take(FILE *f, size_t size, size_t n) {
  void *x = calloc(n + 1, size);
  if (x && fread(x, size, n, f) != n) free(x), x = 0;
  return x;
}
wc_program *wc_load(const char *file) {
  FILE *f = fopen(file, "rb");
  wc_program *p = f ? calloc(1, sizeof *p) : 0;
  int ok = p && fread(p, 8, 9, f) == 9 && (p->inputs = take(f, 8, p->parts)) && (p->op = take(f, sizeof(wc_op), p->ops)) &&
           (p->arg = take(f, 4, p->args)) && (p->host = take(f, sizeof(wc_host), p->hosts)) && (p->used = take(f, 1, p->blocks)) &&
           (p->names = take(f, 1, p->name_bytes));
  if (f) fclose(f);
  if (!ok) wc_free(p), p = 0;
  return p;
}
void wc_free(wc_program *p) {
  if (!p) return;
  free(p->inputs), free(p->op), free(p->arg), free(p->host), free(p->used), free(p->names), free(p);
}
