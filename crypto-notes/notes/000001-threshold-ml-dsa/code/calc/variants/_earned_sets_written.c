// The same check with code that is written for each public sample (AVX-512 with VNNI): each value of a rest is loaded once for 22 places and once for the other M - 22.
// Build: gcc -O3 -march=native. Run: ./a.out batches samples. It compares its sums with plain loops and prints nanoseconds for one pair. It rounds to nearest, tests 32 levels and adds no margin.
// With -DWIDE values are summed in 32 bits and squares in 64, on 16 rests in a vector. Rests stay in 16 bits and are widened once for each block of samples.
// -DSIZES=ROWS=5,M=34,TAU=48 sets other numbers of scored polynomials, places (23 to 44) and terms.
#ifndef SIZES
#define SIZES ROWS = 7, M = 41, TAU = 59
#endif
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#ifdef WIDE      // values under 2^17 at 287 places keep the squares under 2^43, so no sum saturates
enum { PASSES = 2, PLUS = 0xfe, MINUS = 0xfa, SIZE = 2400 }; typedef int64_t Sum;
#define SUMS(p) _mm512_insertf32x8(_mm512_castps256_ps512(_mm512_cvtepi64_ps(_mm512_load_si512(p))), _mm512_cvtepi64_ps(_mm512_load_si512((p) + 8)), 1)
#define LANE(k) ((k) / 16 * 16 + (k) % 2 * 8 + (k) % 16 / 2)
#else
enum { PASSES = 1, PLUS = 0xfd, MINUS = 0xf9, SIZE = 300 }; typedef int32_t Sum;
#define SUMS(p) CVT(_mm512_load_si512(p))
#define LANE(k) (((k) % 8 < 4 ? 0 : 16) + (k) / 8 * 4 + (k) % 4)
#endif
enum { SIZES, W = 32, Z = 32, SB = 64, BB = 48 / PASSES, CODE = 12288 };
typedef struct { int8_t c[256]; uint8_t at[ROWS][M]; float p[128]; } Sample;
#define CVT(v) _mm512_mask_mov_ps(_mm512_cvtepi32_ps(v), _mm512_cmpeq_epi32_mask(v, _mm512_set1_epi32(INT32_MAX)), _mm512_set1_ps(1e30f))      // a saturated sum is a hit
static uint8_t *q;
static void ev(int map, int pp, int w, int op, int d, int a, int b) {      // EVEX, 512 bits, registers d = a op b
  *q++ = 0x62; *q++ = (~d & 8) << 4 | (~b & 16) << 2 | (~b & 8) << 2 | (~d & 16) | map; *q++ = w << 7 | (~a & 15) << 3 | 4 | pp; *q++ = 0x40 | (~a & 16) >> 1; *q++ = op; *q++ = 0xc0 | (d & 7) << 3 | (b & 7); }
static void mem(int op, int d, int base, int at) {      // vmovdqa32 between d and base + 64 at; base 7 is rdi and 6 is rsi
  *q++ = 0x62; *q++ = (~d & 8) << 4 | 0x60 | (~d & 16) | 1; *q++ = 0x7d; *q++ = 0x48; *q++ = op;
  if (at >= -128 && at < 128) { *q++ = 0x40 | (d & 7) << 3 | base; *q++ = at; } else { int32_t x = at * 64; *q++ = 0x80 | (d & 7) << 3 | base; memcpy(q, &x, 4); q += 4; } }
static void write_half(uint8_t *to, const Sample *s, int r, int from) {      // rdi: the row of a batch, at its middle; rsi: two vectors of sums
  q = to; mem(0x6f, 30, 6, 0); mem(0x6f, 31, 6, 1);
  { int n = from ? M - 22 : 22, t = 0;
    for (int k = 0; k < 22; k++) ev(1, 1, 0, 0xef, k, k, k);
    for (int j = 0; j < 256; j++) { int used = 0;
      for (int k = 0; k < n; k++) { int d = s->at[r][from + k] - j, g = d >= 0 ? s->c[d] : -s->c[d + 256]; if (!g) continue;
        if (!used) { t = 22 + (j & 3); mem(0x6f, t, 7, j - 128); used = 1; }
        ev(1, 1, 0, g > 0 ? PLUS : MINUS, k, k, t); } }
    if (PASSES > 1) for (int k = 0; k < n; k++) { ev(1, 2, 0, 0x16, 27, 0, k); ev(2, 1, 1, 0x28, 26, k, k); ev(2, 1, 1, 0x28, 27, 27, 27); ev(1, 1, 1, 0xd4, 30, 30, 26); ev(1, 1, 1, 0xd4, 31, 31, 27); }      // squares of even and of odd lanes
    else for (int k = 0; k < n; k += 2) { ev(1, 1, 0, 0x61, 26, k, k + 1); ev(1, 1, 0, 0x69, 27, k, k + 1); ev(2, 1, 0, 0x53, 30, 26, 26); ev(2, 1, 0, 0x53, 31, 27, 27); } }
  mem(0x7f, 30, 6, 0); mem(0x7f, 31, 6, 1); *q++ = 0xc3; if (q - to > CODE) abort(); }
static uint64_t st = 88172645463325252ULL; static uint32_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st >> 32; }
int main(int c, char **v) { if (c < 3) { fprintf(stderr, "usage: batches samples\n"); exit(2); } int nb = atoi(v[1]) / BB * BB, ns = atoi(v[2]) / SB * SB; if (nb < BB || ns < SB) { fprintf(stderr, "need batches >= %d and samples >= %d\n", BB, SB); exit(2); } float level[Z]; for (int z = 0; z < Z; z++) level[z] = 1 + z / 32.f;
  int16_t (*x)[256][W] = aligned_alloc(64, (size_t)ROWS * nb * 256 * W * 2); float (*sp)[128][W] = aligned_alloc(64, (size_t)nb * 128 * W * 4); int32_t (*hits)[Z][W] = aligned_alloc(64, (size_t)nb * Z * W * 4), (*wide)[256][16] = aligned_alloc(64, 48 * 256 * 64); Sum (*part)[BB][W] = aligned_alloc(64, SB * BB * W * sizeof(Sum));
  Sample *S = calloc(ns, sizeof(Sample)); uint8_t *code = mmap(0, (size_t)SB * ROWS * 2 * CODE, 7, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); if (!x || !sp || !hits || !wide || !part || !S || code == MAP_FAILED) { fprintf(stderr, "out of memory\n"); exit(2); } memset(hits, 0, (size_t)nb * Z * W * 4);
  for (size_t i = 0; i < (size_t)ROWS * nb * 256 * W; i++) (&x[0][0][0])[i] = (int)(rnd() % (2 * SIZE + 1)) - SIZE;
  for (size_t i = 0; i < (size_t)nb * 128 * W; i++) (&sp[0][0][0])[i] = rnd() % 100 / 1e4f;
  for (int i = 0; i < ns; i++) { for (int t = 0; t < TAU;) { int a = 1 + rnd() % 255; if (!S[i].c[a]) S[i].c[a] = rnd() & 1 ? 1 : -1, t++; }
    for (int r = 0; r < ROWS; r++) { char in[256] = {0}; for (int t = 0; t < M;) { int a = rnd() & 255; if (!in[a]) in[a] = 1, S[i].at[r][t++] = a; } } for (int k = 0; k < 128; k++) S[i].p[k] = rnd() % 100 / 50.f; }
  struct timespec a, e; double gen = 0; long bad = 0; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &a);
  for (int i0 = 0; i0 < ns; i0 += SB) { struct timespec g0, g1; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &g0);
    for (int i = 0; i < SB; i++) for (int r = 0; r < 2 * ROWS; r++) write_half(code + ((size_t)(r / 2 * SB + i) * 2 + r % 2) * CODE, S + i0 + i, r / 2, r % 2 * 22);
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &g1); gen += (g1.tv_sec - g0.tv_sec) * 1e9 + g1.tv_nsec - g0.tv_nsec;
    for (int b0 = 0; b0 < nb; b0 += BB) { memset(part, 0, SB * BB * W * sizeof(Sum));
      for (int r = 0; r < ROWS; r++) {
        if (PASSES > 1) for (int b = 0; b < 2 * BB; b++) for (int j = 0; j < 256; j++) _mm512_store_si512(wide[b][j], _mm512_cvtepi16_epi32(_mm256_load_si256((void *)(x[(size_t)r * nb + b0 + b / 2][j] + b % 2 * 16))));
        for (int i = 0; i < 2 * SB; i++) { void (*f)(void *, void *) = (void *)(code + ((size_t)r * 2 * SB + i) * CODE);
          for (int b = 0; b < PASSES * BB; b++) f(PASSES > 1 ? (void *)wide[b][128] : (void *)x[(size_t)r * nb + b0 + b][128], part[i / 2][0] + b * W / PASSES); } }
      if (!i0 && !b0) for (int e = 0; e < 4; e++) for (int k = 0; k < W; k++) { long sum = 0; int i = e * (SB - 1) / 3, b = e * (BB - 1) / 3;
        for (int r = 0; r < ROWS; r++) for (int t = 0; t < M; t++) { long u = 0; for (int j = 0; j < 256; j++) { int d = S[i].at[r][t] - j; u += (d >= 0 ? S[i].c[d] : -S[i].c[d + 256]) * x[(size_t)r * nb + b][j][k]; } sum += u * u; }
        bad += sum != part[i][b][LANE(k)]; }
      for (int b = 0; b < BB; b++) for (int i = 0; i < SB; i++) { __m512 u = _mm512_setzero_ps(), w = u, u2 = u, w2 = u; const float *p = S[i0 + i].p, (*s)[W] = sp[b0 + b];
        for (int k = 0; k < 128; k += 2) { __m512 y = _mm512_set1_ps(p[k]), o = _mm512_set1_ps(p[k + 1]); u = _mm512_fmadd_ps(y, _mm512_load_ps(s[k]), u); w = _mm512_fmadd_ps(y, _mm512_load_ps(s[k] + 16), w); u2 = _mm512_fmadd_ps(o, _mm512_load_ps(s[k + 1]), u2); w2 = _mm512_fmadd_ps(o, _mm512_load_ps(s[k + 1] + 16), w2); }
        __m512 d = _mm512_set1_ps(1e-9f); u = _mm512_fmadd_ps(SUMS(part[i][b]), d, u + u2); w = _mm512_fmadd_ps(SUMS(part[i][b] + 16), d, w + w2);
        for (int z = 0; z < Z; z++) { __m512 t = _mm512_set1_ps(level[z]); int32_t *h = hits[b0 + b][z]; __m512i one = _mm512_set1_epi32(1), h0 = _mm512_load_si512(h), h1 = _mm512_load_si512(h + 16);
          _mm512_store_si512(h, _mm512_mask_add_epi32(h0, _mm512_cmp_ps_mask(u, t, _CMP_NLE_UQ), h0, one)); _mm512_store_si512(h + 16, _mm512_mask_add_epi32(h1, _mm512_cmp_ps_mask(w, t, _CMP_NLE_UQ), h1, one)); } } } }
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &e); double all = (e.tv_sec - a.tv_sec) * 1e9 + e.tv_nsec - a.tv_nsec;
  printf("written code: %.1f ns for a pair, and %.0f us to write the code of a sample; %ld of 128 sums differ (%d)\n", (all - gen) / ((double)nb * W * ns), gen / ns / 1e3, bad, hits[0][3][0]); return bad != 0; }
