// A private read from two servers: a distributed point function on AES, and a server's answer.
//   ./xor_reads ROWS BYTES SLOTS
// For each slot the wallet makes two keys, each server returns the XOR of the rows that its key
// selects, and the two answers XOR to the row wanted. The table is random bytes.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef __m128i B;
enum { MAXD = 24, MAXS = 8 };
static B rk[3][11];  // fixed public AES keys for the left child, the right child and the leaf

static B step(B k, B t) {
  k ^= _mm_slli_si128(k, 4), k ^= _mm_slli_si128(k, 8);
  return k ^ _mm_shuffle_epi32(t, 0xff);
}
#define E(i, c) k[i] = step(k[i - 1], _mm_aeskeygenassist_si128(k[i - 1], c));
static void expand(B *k, int n) {
  k[0] = _mm_set1_epi32(n);
  E(1, 1) E(2, 2) E(3, 4) E(4, 8) E(5, 16) E(6, 32) E(7, 64) E(8, 128) E(9, 27) E(10, 54)
}
static B prg(int which, B s) {
  B x = s ^ rk[which][0];
  for (int i = 1; i < 10; i++) x = _mm_aesenc_si128(x, rk[which][i]);
  return _mm_aesenclast_si128(x, rk[which][10]) ^ s;
}
static B low(void) { return _mm_set_epi32(0, 0, 0, 1); }
static B ctl(B s) { return _mm_shuffle_epi32(_mm_cmpeq_epi32(s & low(), low()), 0); }  // low bit, spread
static B fresh(void) {
  uint64_t a = (uint64_t)rand() << 33 ^ (uint64_t)rand() << 11 ^ rand(), b = (uint64_t)rand() << 33 ^ (uint64_t)rand() << 11 ^ rand();
  return _mm_set_epi64x(a, b);
}

// A node is a 127-bit seed with a control bit in its lowest place. A leaf stands for 128 rows.
// The two correction words of a level differ only in that bit, so a level takes 129 bits.
typedef struct { B root, cw[MAXD][2], last; int depth; } Key;
static void gen(Key k[2], int depth, uint64_t index) {
  B s[2] = {fresh() & ~low(), fresh() | low()};
  for (int p = 0; p < 2; p++) k[p].root = s[p], k[p].depth = depth;
  for (int d = 0; d < depth; d++) {
    int keep = index >> (7 + depth - 1 - d) & 1;
    B c[2][2], cw[2];
    for (int p = 0; p < 2; p++)
      for (int b = 0; b < 2; b++) c[p][b] = prg(b, s[p] & ~low());
    cw[!keep] = c[0][!keep] ^ c[1][!keep];
    cw[keep] = (cw[!keep] & ~low()) | ((c[0][keep] ^ c[1][keep] ^ low()) & low());
    for (int p = 0; p < 2; p++) {
      k[p].cw[d][0] = cw[0], k[p].cw[d][1] = cw[1];
      s[p] = c[p][keep] ^ (ctl(s[p]) & cw[keep]);
    }
  }
  uint8_t unit[16] = {0};
  unit[(index & 127) / 8] = 1 << index % 8;
  k[0].last = k[1].last = prg(2, s[0] & ~low()) ^ prg(2, s[1] & ~low()) ^ _mm_loadu_si128((B *)unit);
}
static void eval(B *out, const Key *k) {  // all 128 << depth bits, level by level in place
  out[0] = k->root;
  for (int d = 0; d < k->depth; d++)
    for (long i = (1L << d) - 1; i >= 0; i--) {
      B s = out[i], m = ctl(s);
      out[2 * i] = prg(0, s & ~low()) ^ (m & k->cw[d][0]);
      out[2 * i + 1] = prg(1, s & ~low()) ^ (m & k->cw[d][1]);
    }
  for (long i = 0; i < 1L << k->depth; i++) out[i] = prg(2, out[i] & ~low()) ^ (ctl(out[i]) & k->last);
}

// One pass over the table serves four slots: each row goes into one of 16 sums, by the four
// bits that the slots give it, and each answer is the XOR of 8 sums.
static void add(uint64_t *restrict a, const uint64_t *restrict b, long n) {
  for (long i = 0; i < n; i++) a[i] ^= b[i];
}
static void answer(uint64_t *out, uint64_t *sums, B **bits, const Key *k, int slots, const uint64_t *table, long rows, long w) {
  int groups = (slots + 3) / 4;
  for (int s = 0; s < slots; s++) eval(bits[s], &k[s]);
  memset(sums, 0, groups * 16 * w * 8), memset(out, 0, slots * w * 8);
  for (long r = 0; r < rows; r++)
    for (int g = 0; g < groups; g++) {
      int pattern = 0;
      for (int s = 4 * g; s < 4 * g + 4 && s < slots; s++) pattern |= (((uint8_t *)bits[s])[r / 8] >> r % 8 & 1) << s % 4;
      add(sums + (16 * g + pattern) * w, table + r * w, w);
    }
  for (int s = 0; s < slots; s++)
    for (int p = 0; p < 16; p++)
      if (p >> s % 4 & 1) add(out + s * w, sums + (16 * (s / 4) + p) * w, w);
}
static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + 1e-9 * t.tv_nsec;
}

int main(int argc, char **argv) {
  if (argc != 4 || atol(argv[1]) < 1 || atol(argv[1]) > 128L << MAXD || atol(argv[2]) < 1 || atol(argv[2]) > 1 << 20 ||
      atoi(argv[3]) < 1 || atoi(argv[3]) > MAXS)
    return fprintf(stderr, "usage: xor_reads ROWS BYTES SLOTS, with at most 2^31 rows, 2^20 bytes and 8 slots\n"), 2;
  long rows = atol(argv[1]), w = (atol(argv[2]) + 63) / 64 * 8;
  int slots = atoi(argv[3]), depth = 0, right = 0, runs = 7;
  while (128L << depth < rows) depth++;
  for (int i = 0; i < 3; i++) expand(rk[i], i);
  uint64_t *table = aligned_alloc(64, rows * w * 8), *sums = aligned_alloc(64, 32 * w * 8), *out[2], x = 1;
  B *bits[MAXS];
  Key k[2][MAXS], pair[2];
  if (!table) return fprintf(stderr, "no memory for the table\n"), 1;
  for (long i = 0; i < rows * w; i++) table[i] = x = x * 6364136223846793005ULL + 1442695040888963407ULL;
  for (int s = 0; s < slots; s++) bits[s] = aligned_alloc(64, (16L << depth) + 64);
  for (int p = 0; p < 2; p++) out[p] = aligned_alloc(64, slots * w * 8);
  double best = 1e9;
  for (int run = 0; run < runs; run++) {
    long want[MAXS];
    for (int s = 0; s < slots; s++) gen(pair, depth, want[s] = rand() % rows), k[0][s] = pair[0], k[1][s] = pair[1];
    for (int p = 0; p < 2; p++) {
      double t = now();
      answer(out[p], sums, bits, k[p], slots, table, rows, w);
      if ((t = now() - t) < best) best = t;
    }
    add(out[0], out[1], slots * w);
    for (int s = 0; s < slots; s++) right += !memcmp(out[0] + s * w, table + want[s] * w, w * 8);
  }
  printf("%ld rows of %ld bytes, %d slots: keys of %d bytes, %d of %d rows right, %.2f ms per answer\n", rows, w * 8,
         slots, 32 + (129 * depth + 7) / 8, right, runs * slots, best * 1e3);
  return right != runs * slots;
}
