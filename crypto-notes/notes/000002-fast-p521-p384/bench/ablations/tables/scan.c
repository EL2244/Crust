/* scan.c, with -DN=32, 64 or 128: thirteen look-ups in one table of N entries of 96 bytes, in constant time. It tests
 * each form and times it, in cycles for each look-up and entry. */
#include "../turns.h"

enum { BYTES = 96, WORDS = BYTES / 8, COLUMNS = 13 };
#define ALIGNED __attribute__((aligned(64)))
static uint8_t rows[N][BYTES] ALIGNED, folded[N][BYTES] ALIGNED, planes[BYTES][N] ALIGNED, out[16][BYTES] ALIGNED;
static uint8_t index_of[16];
#define FOR(features) static __attribute__((noinline, target(features)))
#define UNROLL _Pragma("GCC unroll 16")

/* MASKS reads all entries for each look-up, and keeps the one whose number equals the index. */
#define MASKS(name, features, vector, mm, keep)                                   \
  FOR(features) void name(void *unused) {                                         \
    enum { PARTS = BYTES / sizeof(vector) };                                      \
    for (int c = 0; c < COLUMNS; c++) {                                           \
      vector sum[PARTS] = {0}, number = {0}, one = mm##_set1_epi8(1), wanted = mm##_set1_epi8(index_of[c]); \
      for (int r = 0; r < N; r++) {                                               \
        vector mask = mm##_cmpeq_epi8(wanted, number), *entry = (vector *)rows[r]; \
        number = mm##_add_epi8(number, one);                                      \
        UNROLL for (int i = 0; i < PARTS; i++) sum[i] = keep(sum[i], mask, entry[i]); \
      }                                                                           \
      UNROLL for (int i = 0; i < PARTS; i++) ((vector *)out[c])[i] = sum[i];      \
    }                                                                             \
  }
#define AND_OR(sum, mask, x) (sum | (mask & x))
#define TERNARY(sum, mask, x) _mm256_ternarylogic_epi32(sum, mask, x, 0xf8)
MASKS(masks128, "avx", __m128i, _mm, AND_OR)
MASKS(masks256, "avx2", __m256i, _mm256, AND_OR)
MASKS(ternlog256, "avx512f,avx512vl,avx512bw", __m256i, _mm256, TERNARY)

/* A byte plane has one byte of all entries. A shuffle picks it for sixteen indices from a group of sixteen entries, and
 * gives zero where the control has its top bit set. Eight planes are then transposed into a word of each result. */
FOR("avx") void planes128(void *unused) {
  __m128i indices = _mm_loadu_si128((__m128i *)index_of), control[N / 16];
  for (int g = 0; g < N / 16; g++) control[g] = _mm_adds_epu8(indices ^ _mm_set1_epi8(16 * g), _mm_set1_epi8(0x70));
  for (int w = 0; w < WORDS; w++) {
    __m128i v[8], pairs[2][4];
    for (int b = 0; b < 8; b++) {
      const __m128i *plane = (__m128i *)planes[8 * w + b];
      v[b] = _mm_shuffle_epi8(plane[0], control[0]);
      for (int g = 1; g < N / 16; g++) v[b] |= _mm_shuffle_epi8(plane[g], control[g]);
    }
    for (int i = 0; i < 4; i++) {
      pairs[0][i] = _mm_unpacklo_epi8(v[2 * i], v[2 * i + 1]);
      pairs[1][i] = _mm_unpackhi_epi8(v[2 * i], v[2 * i + 1]);
    }
    for (int half = 0; half < 2; half++) {
      const __m128i *x = pairs[half];
      __m128i a = _mm_unpacklo_epi16(x[0], x[1]), b = _mm_unpackhi_epi16(x[0], x[1]);
      __m128i c = _mm_unpacklo_epi16(x[2], x[3]), d = _mm_unpackhi_epi16(x[2], x[3]);
      __m128i words[4] = {_mm_unpacklo_epi32(a, c), _mm_unpackhi_epi32(a, c), _mm_unpacklo_epi32(b, d), _mm_unpackhi_epi32(b, d)};
      for (int q = 0; q < 4; q++) {
        _mm_storel_epi64((__m128i *)&out[8 * half + 2 * q][8 * w], words[q]);
        _mm_storeh_pd((double *)&out[8 * half + 2 * q + 1][8 * w], _mm_castsi128_pd(words[q]));
      }
    }
  }
}

static inline uint64_t opaque(uint64_t x) {
  __asm__("" : "+r"(x));
  return x;
}

static __attribute__((noinline)) void plain_masks(void *unused) {
  for (int c = 0; c < COLUMNS; c++) {
    uint64_t sum[WORDS] = {0};
    for (uint64_t r = 0; r < N; r++) {
      uint64_t mask = opaque((uint64_t)((int64_t)((r ^ index_of[c]) - 1) >> 63));
      for (int i = 0; i < WORDS; i++) sum[i] |= mask & ((uint64_t *)rows[r])[i];
    }
    memcpy(out[c], sum, BYTES);
  }
}

/* In the folded table the entry with number r is the exclusive or of those whose bits lie among the bits of r. */
#define F0(at) word[WORDS * (at)]
#define F1(at) (F0(at) ^ (bit[0] & F0((at) + 1)))
#define F2(at) (F1(at) ^ (bit[1] & F1((at) + 2)))
#define F3(at) (F2(at) ^ (bit[2] & F2((at) + 4)))
#define F4(at) (F3(at) ^ (bit[3] & F3((at) + 8)))
#define F32(at) (F4(at) ^ (bit[4] & F4((at) + 16)))
#define F64(at) (F32(at) ^ (bit[5] & F32((at) + 32)))
#define F128(at) (F64(at) ^ (bit[6] & F64((at) + 64)))
#define JOIN(a, b) a##b
#define FOLD(n) JOIN(F, n)(0)
static __attribute__((noinline)) void plain_folded(void *unused) {
  for (int c = 0; c < COLUMNS; c++) {
    uint64_t bit[7], sum[WORDS];
    UNROLL for (int j = 0; j < 7; j++) bit[j] = opaque(-(uint64_t)(index_of[c] >> j & 1));
    for (int i = 0; i < WORDS; i++) {
      const uint64_t *word = (uint64_t *)folded + i;
      sum[i] = FOLD(N);
    }
    memcpy(out[c], sum, BYTES);
  }
}

/* wrong counts the wrong results, with each index in each column. */
static int wrong(void (*form)(void *)) {
  int count = 0;
  for (int first = 0; first < N; first++) {
    for (int c = 0; c < 16; c++) index_of[c] = (first + 5 * c) % N;
    memset(out, 0, sizeof out);
    form(0);
    for (int c = 0; c < COLUMNS; c++) count += memcmp(out[c], rows[index_of[c]], BYTES) != 0;
  }
  return count;
}

int main(void) {
  static const struct { const char *name; void (*form)(void *); } forms[] = {{"planes-128", planes128},
      {"masks-128", masks128}, {"masks-256", masks256}, {"ternlog-256", ternlog256}, {"plain-masks", plain_masks},
      {"plain-folded", plain_folded}};
  srandom((unsigned)getpid());
  for (int r = 0; r < N; r++)
    for (int b = 0; b < BYTES; b++) planes[b][r] = folded[r][b] = rows[r][b] = (uint8_t)random();
  for (int step = 1; step < N; step *= 2)
    for (int r = 0; r < N; r++)
      for (int b = 0; b < BYTES && r & step; b++) folded[r][b] ^= folded[r - step][b];
  planes[95][N - 1] ^= 1, folded[N - 1][95] ^= 1; /* the controls */
  if (!wrong(planes128) || !wrong(plain_folded)) return fprintf(stderr, "a control passes\n"), 1;
  planes[95][N - 1] ^= 1, folded[N - 1][95] ^= 1;
  char entries[16];
  snprintf(entries, sizeof entries, "%d entries", N);
  for (int i = 0; i < 6; i++) {
    if (wrong(forms[i].form)) return fprintf(stderr, "WRONG %s\n", forms[i].name), 1;
    turn_t *t = turn("look-up", 384, COMPILER, entries, forms[i].name, i ? all_turns : 0, forms[i].form, 0);
    t->calls = 20, t->units = N * COLUMNS;
    snprintf(t->how, sizeof t->how, "compiled C alone; a look-up and entry; 13 look-ups");
  }
  turns();
}
