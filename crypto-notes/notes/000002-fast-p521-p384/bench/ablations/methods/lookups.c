/* Constant-time lookups by shuffles and permutations (chapter 5): 32 lookups in a table of 128 entries of 96 bytes.
 * A plane holds one word of every entry; results stay in planes, one word of all 32 lookups side by side, and the way back
 * to limbs, which is longer from narrower words, is not timed.
 * With differences, a group of eight entries is stored as its XOR with the group before it, so that the XOR of all
 * groups up to that of the index gives the entry. No load has a mask: KEEP holds a loaded vector in a register. */
// needs: avx2 avx512vl avx512bw avx512vbmi
// flags: -mavx2
#include "check.h"
#include <immintrin.h>

enum { N = 128, BYTES = 96, L = 32 };
#define ALIGN __attribute__((aligned(64)))
#define AVX2 __attribute__((noinline))
#define AVX512 __attribute__((noinline, target("avx512vl,avx512bw,avx512vbmi")))
#define UNROLL _Pragma("GCC unroll 16")
#define KEEP(x) __asm__("" : "+v"(x))
static uint8_t rows[N][BYTES] ALIGN, table[N * BYTES] ALIGN, out[L * BYTES] ALIGN, wanted[L] ALIGN;
typedef __m256i y;
typedef __m512i z;

/* lay writes planes of words of s bytes. Differences are taken along groups of eight within blocks of 'block'
 * entries, and along blocks. */
static void lay(int s, int differences, int block) {
  for (int w = 0; w < BYTES / s; w++)
    for (int i = 0; i < N; i++)
      for (int b = w * s; b < w * s + s; b++) {
        int group = differences && i % block >= 8, before = differences && i >= block;
        table[(w * N + i) * s + b % s] = rows[i][b] ^ (group ? rows[i - 8][b] : 0) ^ (before ? rows[i - block][b] : 0) ^
                                         (group && before && !SPOIL(1) ? rows[i - block - 8][b] : 0);
      }
}

AVX2 static void masks(void) { /* a masked pass over the rows for each lookup; words of 32 bytes */
  for (int c = 0; c < L; c++) {
    y sum[3] = {{0}}, want = _mm256_set1_epi8(wanted[c]), at = {0};
    for (int i = 0; i < N; i++, at = _mm256_add_epi8(at, _mm256_set1_epi8(1)))
      UNROLL for (int w = 0; w < 3; w++) sum[w] |= _mm256_cmpeq_epi8(want, at) & ((y *)rows[i])[w];
    UNROLL for (int w = 0; w < 3; w++) ((y *)out)[w * L + c] = sum[w];
  }
}

/* vpshufb on 16-bit words: sixteen bytes hold a word of eight entries, for sixteen lookups. The control has the two
 * bytes of the word, and bit 7 where the group is to give zero. It reaches 64 entries; a mask serves the second block. */
static inline __attribute__((always_inline)) void halves(int differences) {
  for (int q = 0; q < L; q += 16) {
    y i = _mm256_cvtepu8_epi16(*(__m128i *)(wanted + q)), c[8], upper = _mm256_cmpgt_epi16(i, _mm256_set1_epi16(63));
    i = _mm256_add_epi16(_mm256_mullo_epi16(i & _mm256_set1_epi16(63), _mm256_set1_epi16(0x202)), _mm256_set1_epi16(0x100));
    UNROLL for (int g = 0; g < 8; g++)
      c[g] = differences ? _mm256_sub_epi8(i, _mm256_set1_epi8(16 * g)) /* negative below group g */
                         : _mm256_add_epi8(i ^ _mm256_set1_epi8(16 * g), _mm256_set1_epi8(0x70));
    for (int w = 0; w < BYTES / 2; w++) {
      y sum[2] = {{0}};
      UNROLL for (int b = 0; b < 2; b++)
        UNROLL for (int g = 0; g < 8; g++)
          sum[b] ^= _mm256_shuffle_epi8(_mm256_broadcastsi128_si256(((__m128i *)table)[16 * w + 8 * b + g]), c[g]);
      *(y *)(out + 2 * (w * L + q)) = differences ? _mm256_xor_si256(sum[0], sum[1] & upper) : _mm256_blendv_epi8(sum[0], sum[1], upper);
    }
  }
}
AVX2 static void halves_plain(void) { halves(0); }
AVX2 static void halves_xor(void) { halves(1); }

/* vpermd on 32-bit words: eight entries for eight lookups, and a mask for each group. */
static inline __attribute__((always_inline)) void words(int differences) {
  for (int q = 0; q < L; q += 8) {
    y i = _mm256_cvtepu8_epi32(_mm_loadl_epi64((__m128i *)(wanted + q))), m[16];
    UNROLL for (int g = 0; g < 16; g++)
      m[g] = differences ? _mm256_cmpgt_epi32(i, _mm256_set1_epi32(8 * g - 1 + SPOIL(2)))
                         : _mm256_cmpeq_epi32(_mm256_srli_epi32(i, 3), _mm256_set1_epi32(g));
    __asm__("" : "+m"(m)); /* the masks are read from memory, not made again */
    for (int w = 0; w < BYTES / 4; w++) {
      y sum = _mm256_permutevar8x32_epi32(((y *)table)[16 * w], i);
      if (!differences) sum &= m[0]; /* with differences the first group always counts */
      UNROLL for (int g = 1; g < 16; g++) sum ^= _mm256_permutevar8x32_epi32(((y *)table)[16 * w + g], i) & m[g];
      *(y *)(out + 4 * (w * L + q)) = sum;
    }
  }
}
AVX2 static void words_plain(void) { words(0); }
AVX2 static void words_xor(void) { words(1); }

AVX512 static void bytes_vpermb(void) { /* 256 bits: a byte of 32 entries for 32 lookups */
  y i = *(y *)wanted;
  __mmask32 k[4];
  UNROLL for (int g = 1; g < 4; g++) k[g] = _mm256_cmpge_epu8_mask(i, _mm256_set1_epi8(32 * g + SPOIL(3)));
  for (int w = 0; w < BYTES; w++) {
    y sum = _mm256_permutexvar_epi8(i, ((y *)table)[4 * w]);
    UNROLL for (int g = 1; g < 4; g++) {
      y t = ((y *)table)[4 * w + g];
      KEEP(t);
      sum = _mm256_mask_permutexvar_epi8(sum, k[g], i, t);
    }
    ((y *)out)[w] = sum;
  }
}

AVX512 static void halves_vpermi2w(void) { /* 512 bits: a 16-bit word of 64 entries for 32 lookups */
  z i = _mm512_cvtepu8_epi16(*(y *)wanted), *t = (z *)table;
  __mmask32 upper = _mm512_cmpge_epu16_mask(i, _mm512_set1_epi16(64));
  for (int w = 0; w < BYTES / 2; w++, t += 4)
    ((z *)out)[w] = _mm512_mask_blend_epi16(upper, _mm512_permutex2var_epi16(t[0], i, t[1]), _mm512_permutex2var_epi16(t[2], i, t[3]));
}

AVX512 static void words_vpermi2d(void) { /* 512 bits: a 32-bit word of 32 entries for 16 lookups, twice from one load */
  z i[2], *t = (z *)table;
  __mmask16 k[2][4];
  UNROLL for (int q = 0; q < 2; q++) {
    i[q] = _mm512_cvtepu8_epi32(((__m128i *)wanted)[q]);
    UNROLL for (int g = 0; g < 4; g++) k[q][g] = _mm512_cmpeq_epi32_mask(_mm512_srli_epi32(i[q], 5), _mm512_set1_epi32(g));
  }
  for (int w = 0; w < BYTES / 4; w++) {
    z sum[2] = {i[0], i[1]}; /* each lane holds its index until its group overwrites it */
    UNROLL for (int g = 0; g < 4; g++, t += 2) {
      z a = t[0], b = t[1];
      KEEP(a);
      KEEP(b);
      UNROLL for (int q = 0; q < 2; q++) sum[q] = _mm512_mask2_permutex2var_epi32(a, sum[q], k[q][g], b);
    }
    ((z *)out)[2 * w] = sum[0], ((z *)out)[2 * w + 1] = sum[1];
  }
}

static const struct { const char *name; void (*run)(void); int size, differences, block; } forms[] = {
    {"masks", masks, 32, 0, N},
    {"vpshufb on 16-bit words", halves_plain, 2, 0, 64},
    {"vpshufb on 16-bit words; differences", halves_xor, 2, 1, 64},
    {"vpermd", words_plain, 4, 0, N},
    {"vpermd; differences", words_xor, 4, 1, N},
    {"vpermb in 256 bits", bytes_vpermb, 1, 0, N},
    {"vpermi2w in 512 bits", halves_vpermi2w, 2, 0, N},
    {"vpermi2d in 512 bits", words_vpermi2d, 4, 0, N}};
enum { FORMS = sizeof forms / sizeof *forms };

static void test(void) {
  for (int i = 0; i < N * BYTES; i++) rows[i / BYTES][i % BYTES] = random_word();
  for (int f = 0; f < FORMS; f++) {
    int s = forms[f].size;
    lay(s, forms[f].differences, forms[f].block);
    for (int t = 0; t < N; t++) { /* every index in every place */
      for (int c = 0; c < L; c++) wanted[c] = (t + 37 * c) % N;
      memset(out, 0x55, sizeof out);
      forms[f].run();
      for (int c = 0; c < L; c++)
        for (int w = 0; w < BYTES / s; w++) expect(!memcmp(out + (w * L + c) * s, rows[wanted[c]] + w * s, s), forms[f].name, t);
    }
  }
}

/* The time does not depend on the content of the table, so all forms read the last one laid out. */
#define LOOP(f) static void loop##f(void) { for (int i = 0; i < (f ? 40 : 4); i++) forms[f].run(); }
LOOP(0) LOOP(1) LOOP(2) LOOP(3) LOOP(4) LOOP(5) LOOP(6) LOOP(7)
static void timing(void) {
#define FORM(f) {forms[f].name, loop##f, (f ? 40 : 4) * L}
  RACE("lookup", "P-384", "AVX2", "lookup among 128 entries into planes", FORM(0), FORM(1), FORM(2), FORM(3), FORM(4));
  RACE("lookup", "P-384", "AVX-512", "lookup among 128 entries into planes", FORM(7), FORM(5), FORM(6));
}
