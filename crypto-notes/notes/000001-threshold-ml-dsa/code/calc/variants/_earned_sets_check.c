// The sampled check on batches of rests. Build: gcc -O3 -march=native (AVX-512) or -O3 -mavx2 -mfma -mno-avx512f (AVX2).
// Run: ./a.out batches samples [dump]. It prints nanoseconds for one pair of rest and sample. With dump it reads in.bin and writes the squared shifts.
// A batch holds W rests in lanes. The refined part is summed in 16-bit integers on the rest in steps of 2^-8, and the other part is one product of 128 floats.
// It rounds to nearest, tests 32 levels and adds no margin, so it serves to take times.
// With -DWIDE values are summed in 32 bits and squares in 64. A vector then holds half of the lanes, so each polynomial of a batch takes two passes.
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
enum { ROWS = 7, M = 41, TAU = 59, Z = 32, BLOCK = 128 };
#ifdef __AVX512VNNI__
enum { W = 32, H = 16 };
typedef __m512i V; typedef __m512 F;
#define LD(p) _mm512_load_si512((const void *)(p))
#define ST(p, v) _mm512_store_si512((void *)(p), v)
#define ADD _mm512_add_epi16
#define SUB _mm512_sub_epi16
#define ZERO _mm512_setzero_si512()
#define SQ(lo, hi, a, b) { V u = _mm512_unpacklo_epi16(a, b), w = _mm512_unpackhi_epi16(a, b); lo = _mm512_dpwssds_epi32(lo, u, u); hi = _mm512_dpwssds_epi32(hi, w, w); }
#define SCALE 1.0f
#define CVT(v) _mm512_mask_mov_ps(_mm512_cvtepi32_ps(v), _mm512_cmpeq_epi32_mask(v, _mm512_set1_epi32(INT32_MAX)), _mm512_set1_ps(1e30f))      // a saturated sum is a hit
#define FMA _mm512_fmadd_ps
#define SET _mm512_set1_ps
#define FLD _mm512_load_ps
#define FST _mm512_store_ps
#define HIT(c, x, t) c = _mm512_mask_add_epi32(c, _mm512_cmp_ps_mask(x, t, _CMP_NLE_UQ), c, _mm512_set1_epi32(1))
#else
enum { W = 16, H = 8 };
typedef __m256i V; typedef __m256 F;
#define LD(p) _mm256_load_si256((const void *)(p))
#define ST(p, v) _mm256_store_si256((void *)(p), v)
#define ADD _mm256_add_epi16
#define SUB _mm256_sub_epi16
#define ZERO _mm256_setzero_si256()
#define UP(u) _mm256_srli_epi32(_mm256_add_epi32(_mm256_madd_epi16(u, u), _mm256_set1_epi32(255)), 8)
#define SQ(lo, hi, a, b) { V u = _mm256_unpacklo_epi16(a, b), w = _mm256_unpackhi_epi16(a, b); lo = _mm256_add_epi32(lo, UP(u)); hi = _mm256_add_epi32(hi, UP(w)); }
#define SCALE 256.0f      // these sums stay under 2^31
#define CVT _mm256_cvtepi32_ps
#define FMA _mm256_fmadd_ps
#define SET _mm256_set1_ps
#define FLD _mm256_load_ps
#define FST _mm256_store_ps
#define HIT(c, x, t) c = _mm256_sub_epi32(c, _mm256_castps_si256(_mm256_cmp_ps(x, t, _CMP_NLE_UQ)))
#endif
#ifdef WIDE      // values under 2^17 at 287 places keep the squares under 2^43, so no sum saturates
enum { PASSES = 2, PAIR = H / 2 }; typedef int32_t Word; typedef int64_t Sum;
#undef ADD
#undef SUB
#undef SQ
#undef SCALE
#define SCALE 1.0f
#define SQ(lo, hi, a, b) { V u = ODD(a), w = ODD(b); lo = ADD64(lo, ADD64(MUL(a, a), MUL(b, b))); hi = ADD64(hi, ADD64(MUL(u, u), MUL(w, w))); }
#define LANE(k) ((k) / H * H + (k) % 2 * PAIR + (k) % H / 2)
#ifdef __AVX512VNNI__
#define ADD _mm512_add_epi32
#define SUB _mm512_sub_epi32
#define ADD64 _mm512_add_epi64
#define MUL _mm512_mul_epi32
#define ODD(a) _mm512_srli_epi64(a, 32)
#define GET(p) _mm512_cvtepi16_epi32(_mm256_load_si256((const void *)(p)))
#define SUMS(p) _mm512_insertf32x8(_mm512_castps256_ps512(_mm512_cvtepi64_ps(LD(p))), _mm512_cvtepi64_ps(LD((p) + PAIR)), 1)
#else
#define ADD _mm256_add_epi32
#define SUB _mm256_sub_epi32
#define ADD64 _mm256_add_epi64
#define MUL _mm256_mul_epi32
#define ODD(a) _mm256_srli_epi64(a, 32)
#define GET(p) _mm256_cvtepi16_epi32(_mm_load_si128((const void *)(p)))
#define REAL(v) _mm256_cvtpd_ps(_mm256_sub_pd(_mm256_castsi256_pd(_mm256_or_si256(v, _mm256_set1_epi64x(0x4330000000000000))), _mm256_set1_pd(0x1p52)))
#define SUMS(p) _mm256_set_m128(REAL(LD((p) + PAIR)), REAL(LD(p)))
#endif
#else
enum { PASSES = 1, PAIR = H }; typedef int16_t Word; typedef int32_t Sum;
#define LANE(k) (((k) % 8 < 4 ? 0 : H) + (k) / 8 * 4 + (k) % 4)
#define GET LD
#define SUMS(p) CVT(LD(p))
#endif
typedef struct { int32_t off[TAU]; int32_t plus; int32_t at[ROWS][M + 1]; float p[128]; } Sample;      // public
typedef struct { int16_t x[ROWS][256][W]; float s[128][W]; int32_t hits[Z][W]; } Batch;               // secret; lanes of s and hits in the order of the unpack
static Word T[512][W / PASSES] __attribute__((aligned(64)));
static Sum part[BLOCK][W] __attribute__((aligned(64)));
#define AT(k) const char *p##k = (const char *)T + at[k]; V a##k = ZERO;
#define ALL(op) for (; t < end; t++) { long o = s->off[t]; a0 = op(a0, LD(p0 + o)); a1 = op(a1, LD(p1 + o)); a2 = op(a2, LD(p2 + o)); a3 = op(a3, LD(p3 + o)); a4 = op(a4, LD(p4 + o)); a5 = op(a5, LD(p5 + o)); }
static inline void six(const Sample *s, const int32_t *at, V *lo, V *hi, int last) {
  AT(0) AT(1) AT(2) AT(3) AT(4) AT(5) int t = 0, end = s->plus; ALL(ADD) end = TAU; ALL(SUB)
  V l = *lo, h = *hi; if (last) a5 = ZERO; SQ(l, h, a0, a1) SQ(l, h, a2, a3) SQ(l, h, a4, a5) *lo = l; *hi = h; }
static void run(Batch *b, const Sample *S, int n, float dl, const float *level, float *out) {
  memset(part, 0, sizeof part);
  for (int r = 0; r < ROWS; r++) for (int h = 0; h < PASSES * H; h += H) {
    for (int j = 0; j < 256; j++) { V v = GET(b->x[r][j] + h); ST(T[256 + j], v); ST(T[j], SUB(ZERO, v)); }
    for (int i = 0; i < n; i++) { V lo = LD(part[i] + h), hi = LD(part[i] + h + PAIR);
      for (int g = 0; g < 42; g += 6) six(S + i, S[i].at[r] + g, &lo, &hi, g == 36);
      ST(part[i] + h, lo); ST(part[i] + h + PAIR, hi); } }
  for (int i = 0; i < n; i++) { F u = SET(0), w = SET(0), u2 = SET(0), w2 = SET(0);
    for (int k = 0; k < 128; k += 2) { F p = SET(S[i].p[k]), q = SET(S[i].p[k + 1]); u = FMA(p, FLD(b->s[k]), u); w = FMA(p, FLD(b->s[k] + H), w); u2 = FMA(q, FLD(b->s[k + 1]), u2); w2 = FMA(q, FLD(b->s[k + 1] + H), w2); }
    F d = SET(dl * SCALE), one = SET(1); u = FMA(SUMS(part[i]), d, FMA(u2, one, u)); w = FMA(SUMS(part[i] + H), d, FMA(w2, one, w));
    if (out) { FST(out + i * W, u); FST(out + i * W + H, w); }
    for (int z = 0; z < Z; z++) { F t = SET(level[z]); V c = LD(b->hits[z]), e = LD(b->hits[z] + H); HIT(c, u, t); HIT(e, w, t); ST(b->hits[z], c); ST(b->hits[z] + H, e); } } }
static uint64_t st = 88172645463325252ULL; static uint32_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st >> 32; }
int main(int c, char **v) { if (c < 3) { fprintf(stderr, "usage: batches samples [dump]\n"); return 2; } int nb = atoi(v[1]), ns = atoi(v[2]); if (nb < 1 || ns < 1 || (c > 3 && ns > BLOCK)) { fprintf(stderr, "bad counts\n"); return 2; } Batch *B = aligned_alloc(64, sizeof(Batch) * nb); Sample *S = aligned_alloc(64, (sizeof(Sample) * ns + 63) / 64 * 64); float level[Z], dl = 1e-9f, *out = 0;
  if (!B || !S) { fprintf(stderr, "out of memory\n"); return 2; } memset(B, 0, sizeof(Batch) * nb); for (int z = 0; z < Z; z++) level[z] = 1 + z / 32.f;
  if (c > 3) { FILE *f = fopen("in.bin", "rb"); int16_t x[ROWS][256]; float s[128]; int32_t a[TAU], sg[TAU], at[ROWS][M]; if (!f || fread(&dl, 4, 1, f) != 1) return 1;
    for (int k = 0; k < W; k++) { if (fread(x, sizeof x, 1, f) != 1 || fread(s, sizeof s, 1, f) != 1) return 1; int lane = LANE(k);
      for (int r = 0; r < ROWS; r++) for (int j = 0; j < 256; j++) B->x[r][j][k] = x[r][j];
      for (int j = 0; j < 128; j++) B->s[j][lane] = s[j]; }
    fseek(f, 4 + 32 * (sizeof x + sizeof s), SEEK_SET);
    for (int i = 0; i < ns; i++) { if (fread(a, sizeof a, 1, f) != 1 || fread(sg, sizeof sg, 1, f) != 1 || fread(at, sizeof at, 1, f) != 1 || fread(S[i].p, 512, 1, f) != 1) return 1; for (int t = 0; t < TAU; t++) if (a[t] < 0 || a[t] > 256) { fprintf(stderr, "bad shift\n"); return 2; } for (int r = 0; r < ROWS; r++) for (int j = 0; j < M; j++) if (at[r][j] < 0 || at[r][j] > 255) { fprintf(stderr, "bad place\n"); return 2; } int k = 0;
      for (int pass = 1; pass >= -1; pass -= 2) { for (int t = 0; t < TAU; t++) if (sg[t] == pass) S[i].off[k++] = -a[t] * 2 * W; if (pass == 1) S[i].plus = k; } if (k != TAU) { fprintf(stderr, "bad signs\n"); return 2; }
      for (int r = 0; r < ROWS; r++) { for (int j = 0; j < M; j++) S[i].at[r][j] = (256 + at[r][j]) * 2 * W; S[i].at[r][M] = S[i].at[r][0]; } }
    out = aligned_alloc(64, 4 * W * BLOCK); run(B, S, ns, dl, level, out); f = fopen("out.bin", "wb");
    for (int i = 0; i < ns; i++) for (int k = 0; k < W; k++) fwrite(out + i * W + LANE(k), 4, 1, f);
    fclose(f); printf("%d\n", W); return 0; }
  for (int b = 0; b < nb; b++) { for (int i = 0; i < ROWS * 256 * W; i++) (&B[b].x[0][0][0])[i] = (int)(rnd() % 601) - 300; for (int i = 0; i < 128 * W; i++) (&B[b].s[0][0])[i] = rnd() % 100 / 1e4f; }
  for (int i = 0; i < ns; i++) { for (int t = 0; t < TAU; t++) S[i].off[t] = -(1 + rnd() % 255) * 2 * W; S[i].plus = 25 + rnd() % 10; for (int j = 0; j < ROWS * (M + 1); j++) (&S[i].at[0][0])[j] = (256 + rnd() % 256) * 2 * W; for (int k = 0; k < 128; k++) S[i].p[k] = rnd() % 100 / 50.f; }
  struct timespec a, e; clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &a);
  for (int i = 0; i < ns; i += BLOCK) for (int b = 0; b < nb; b++) run(B + b, S + i, ns - i < BLOCK ? ns - i : BLOCK, dl, level, 0);
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &e); long h = 0; for (int b = 0; b < nb; b++) h += B[b].hits[3][0];
  printf("lanes %d: %.1f ns for a pair; a batch takes %zu bytes (%ld)\n", W, ((e.tv_sec - a.tv_sec) * 1e9 + e.tv_nsec - a.tv_nsec) / ((double)nb * W * ns), sizeof(Batch), h); return 0; }
