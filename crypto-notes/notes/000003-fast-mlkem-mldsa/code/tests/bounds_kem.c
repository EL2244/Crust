/* The ML-KEM routines at the bounds of their contracts (lean/Proof/Kem/Jobs.lean). Each routine is called in
 * isolation on words up to the bound that it accepts. Its result must stay within the bound that it promises. Unless the input
 * is packed fields, it must also agree modulo q with the result on the reduced words, which routines_kem.c compares with
 * portable C. The words of a factor are chosen independently, which demands more than the contracts do. */
#include "edge.h"
#include "machine.h"
#include "vectors.h"
#include "guard.h"
enum { Q = 3329, MOST = 4 * 256 + 4 * 512 + 256, CALLS = 250000 };
typedef void routine(uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t, uintptr_t);

/* A letter for each argument:
 *   o  the output               a  a row of polynomials           c  a column of polynomials    b  factors
 *   e  one more polynomial      i  a polynomial, changed in place t  one followed by noise      f  its words packed as fields
 *   n  bytes of noise, or v     m  the message                    s, l  a state and a block     k, 0  the number of terms, null */
typedef struct {
  const char *name;
  unsigned cpu;
  routine *f;
  const char *arguments;
  int k, low, high, big; /* k polynomials in [low, high], factors and e within big */
  int size, bound;       /* words within bound, or bytes if bound is 0 */
} stage;
typedef struct { kem_poly a[13], e; kem_factor b[4]; } input;

#define F(name, T) fastpq_kem_##name##_##T
#define ROW(name, T, ...) {#name "_" #T, CPU_##T, F(name, T), __VA_ARGS__},
#define NAME(name, T, ...) routine F(name, T);
#define K(X, name, T, arguments, ...) X(name, T, arguments, 2, __VA_ARGS__) X(name, T, arguments, 3, __VA_ARGS__) X(name, T, arguments, 4, __VA_ARGS__)
#if defined(FASTPQ_X86)
enum { CPU_avx2 = FASTPQ_AVX2, CPU_avx512y = FASTPQ_AVX512Y, CPU_avx512 = FASTPQ_AVX512, HAT = 14800, FACTOR = 512 };
#define SHARED_BY(X, T)                                                                                                      \
  X(prepare, T, "oa", 1, -HAT, HAT, 0, 512, HAT) X(prepare, T, "oa", 1, 0, 4095, 0, 512, 4095)                               \
  X(pack12, T, "oa", 1, -HAT, HAT, 0, 384, 0) K(X, key_row, T, "ocbek", 0, Q - 1, HAT, 384, 0)
#define HALF(X, T, ROWS)                                                                                                     \
  SHARED_BY(X, T) X(unpack10, T, "of", 1, 0, 1023, 0, 256, 3348) X(unpack11, T, "of", 1, 0, 2047, 0, 256, 3348)              \
  X(forward, T, "oa", 1, -3348, 3348, 0, 256, HAT)                                                                           \
  X(row_inverse, T, "oabk", 4, 0, 4095, HAT, 256, ROWS) X(row_inverse, T, "oabk", 4, -HAT, HAT, 4095, 256, ROWS)             \
  X(compress10, T, "ot0", 1, -ROWS, ROWS, 0, 320, 0) X(compress11, T, "ot0", 1, -ROWS, ROWS, 0, 352, 0)                      \
  X(compress4, T, "otm", 1, -ROWS, ROWS, 0, 128, 0) X(compress5, T, "otm", 1, -ROWS, ROWS, 0, 160, 0)                        \
  X(recover4, T, "ont", 1, -ROWS, ROWS, 0, 32, 0) X(recover5, T, "ont", 1, -ROWS, ROWS, 0, 32, 0)
#define WHOLE(X, k, du, dv)                                                                                                  \
  X(compress##du, avx512, "oabn0k", k, 0, 4095, HAT, 32 * du, 0) X(compress##dv, avx512, "oabnmk", k, 0, 4095, HAT, 32 * dv, 0) \
  X(recover##dv, avx512, "oabn0k", k, 0, 4095, HAT, 32, 0) X(recover##dv, avx512, "oabn0k", k, -HAT, HAT, 4095, 32, 0)
#define STAGES(X)                                                                                                            \
  HALF(X, avx2, 28400) HALF(X, avx512y, 30600) SHARED_BY(X, avx512) WHOLE(X, 2, 10, 4) WHOLE(X, 3, 10, 4) WHOLE(X, 4, 11, 5) \
  X(expand_ntt10, avx512, "of", 1, 0, 1023, 0, 256, HAT) X(expand_ntt11, avx512, "of", 1, 0, 2047, 0, 256, HAT)              \
  X(expand_prepare10, avx512, "of", 1, 0, 1023, 0, 512, HAT) X(expand_prepare11, avx512, "of", 1, 0, 2047, 0, 512, HAT)
#elif defined(FASTPQ_ARM)
enum { CPU_neon = FASTPQ_NEON, HAT = 17600, FACTOR = 384 };
#define SET(X, k)                                                                                                            \
  X(row##k, neon, "oab", k, 0, 4095, HAT, 256, 23600) X(row##k##_with, neon, "oabsl", k, 0, 4095, HAT, 256, 23600)           \
  X(key_row##k, neon, "ocbe", k, 0, Q - 1, HAT, 384, 0)
#define STAGES(X)                                                                                                            \
  X(expand10, neon, "of", 1, 0, 1023, 0, 256, 8817) X(expand11, neon, "of", 1, 0, 2047, 0, 256, 8817)                        \
  X(to_order, neon, "i", 1, -8817, 8817, 0, 256, HAT) X(to_factor, neon, "oa", 1, -8817, 8817, 0, 384, HAT)                  \
  X(prepare, neon, "oa", 1, -HAT, HAT, 0, 384, HAT) X(pack12, neon, "oa", 1, -HAT, HAT, 0, 384, 0)                           \
  SET(X, 2) SET(X, 3) SET(X, 4)                                                                                              \
  X(middle, neon, "i", 1, -23600, 23600, 0, 256, 32500) X(middle_with, neon, "is", 1, -23600, 23600, 0, 256, 32500)          \
  X(finish_u10, neon, "oan", 1, -32500, 32500, 0, 320, 0) X(finish_u11, neon, "oan", 1, -32500, 32500, 0, 352, 0)            \
  X(finish_v4, neon, "oanm", 1, -32500, 32500, 0, 128, 0) X(finish_v5, neon, "oanm", 1, -32500, 32500, 0, 160, 0)            \
  X(finish_m4, neon, "oan", 1, -32500, 32500, 0, 32, 0) X(finish_m5, neon, "oan", 1, -32500, 32500, 0, 32, 0)
#else
enum { FACTOR = 384 };
#define STAGES(X)
#endif
STAGES(NAME)
#define PORTABLE(name) \
  static void name(uintptr_t o, uintptr_t a, uintptr_t b, uintptr_t n, uintptr_t t, uintptr_t none) { \
    (void)none, F(name, portable)((void *)o, (void *)a, (void *)b, (void *)n, (void *)t);            \
  }
PORTABLE(encrypt_u4) PORTABLE(decrypt4)
static const stage stages[] = {STAGES(ROW){"encrypt_u4_portable", 0, encrypt_u4, "oabnt", 4, 0, 4095, 2000, 352, 0},
                               {"decrypt4_portable", 0, decrypt4, "oabnt", 4, 0, 4095, 2000, 32, 0}, {0}};

static const stage *s;
static input wide, small; /* the input, and the same reduced modulo q */
static kem_factor got, want;
static _Alignas(64) uint8_t extra[256], noise[256]; /* noise or v, then the message; noise as bytes */
static struct { int16_t *at; int low, high, place; } word[MOST];
static int words, fields, reached;
static long bad;

static void run(kem_factor *out, const input *in) {
  static _Alignas(64) uint64_t state[64];
  static kem_poly tmp[2];
  static uint8_t packed[352 + 8];
  uintptr_t x[6] = {0};
  for (int i = 0; s->arguments[i]; i++) {
    const void *p = 0;
    switch (s->arguments[i]) {
    case 'o': p = out; break;
    case 'a': case 'c': p = in->a; break;
    case 'b': p = in->b; break;
    case 'e': p = &in->e; break;
    case 'i': p = memcpy(out, in->a, 512); break;
    case 't': tmp[0] = in->a[0], memcpy(tmp + 1, noise, 256), p = tmp; break;
    case 'f': {
      uint32_t bits = 0;
      uint8_t *to = packed;
      for (int j = 0, n = 0; j < 256; j++)
        for (bits |= (uint32_t)in->a->c[j] << n, n += fields; n >= 8; n -= 8, bits >>= 8)
          *to++ = (uint8_t)bits;
      p = packed;
      break;
    }
    case 'n': p = extra; break;
    case 'm': p = extra + 192; break;
    case 's': p = state; break;
    case 'l': p = extra; break;
    case 'k': p = (void *)(uintptr_t)s->k; break;
    }
    x[i] = (uintptr_t)p;
  }
  s->f(x[0], x[1], x[2], x[3], x[4], x[5]);
}

static void set(int i, int v) {
  *word[i].at = (int16_t)v;
  v = fields ? v : v % Q;
  v = word[i].low < 0 ? v - Q * (v > Q / 2) + Q * (v < -Q / 2) : v;
  *(int16_t *)((char *)&small + ((char *)word[i].at - (char *)&wide)) = (int16_t)v;
}

static void check(void) {
  int wrong = 0, most = 0;
  run(&got, &wide);
  if (!fields)
    run(&want, &small);
  for (int j = 0; s->bound && j < s->size; j++) {
    wrong |= !fields && (got.c[j] - want.c[j]) % Q;
    most = abs(got.c[j]) > most ? abs(got.c[j]) : most;
  }
  reached = most > reached ? most : reached;
  if ((s->bound ? wrong || most > s->bound : memcmp(&got, &want, (size_t)s->size)) && bad++ < 20)
    printf("FAIL %s, k = %d: %s\n", s->name, s->k, s->bound && !wrong ? "beyond the bound" : "another result");
}

/* The coefficient to which word j of a factor belongs. */
static int coefficient(int j) {
  int n = s->cpu == FASTPQ_AVX512 ? 32 : 16, v = j / 8 % 6;
  return s->cpu != FASTPQ_NEON ? j / (2 * n) * n + j % n : j / 48 * 32 + (v < 4 ? v / 2 * 16 + v % 2 : (v - 4) * 16 + 1) + j % 8 * 2;
}

static int below(int n) { return (int)(random64() % (unsigned)n); }

/* Noise, v and the message: all lowest, all highest, or random. */
static void addends(int how) {
  fill(extra, 256);
  if (how < 2)
    memset(extra, strstr(s->name, "_m") || strstr(s->name, "recover") ? 255 * how : how ? 0x33 : 0xcc, 192), memset(extra + 192, 255 * how, 32);
  for (int j = 0; j < 256; j++)
    noise[j] = (uint8_t)(16 * (how < 2 ? 4 * how - 2 : below(5) - 2));
}

/* Every word near an end of its range. One bit of a word's place, or none, picks the end. */
static void ends(int pattern, int jitter) {
  for (int i = 0; i < words; i++) {
    int up = word[i].low == 0 && !fields ? 1 : (pattern ^ word[i].place >> pattern / 2 % 9) & 1, by = jitter ? below(jitter) : 0;
    set(i, up ? word[i].high - by : word[i].low + by);
  }
}

/* Results depending on one word or on two: each value of it, paired with the same value, its negative, an end or a random value. */
static void sweep(void) {
  for (int how = 0; how < 3; how++)
    for (int v = s->low; v <= s->high; v++) {
      if (v % 64 == 0 || v == s->low)
        addends(how);
      int other = (int[]){v, -v, s->low, s->high, s->low + below(s->high - s->low + 1)}[below(5)], half = below(2);
      for (int i = 0; i < words; i++)
        set(i, i >> 7 == half ? v : other);
      check();
      for (int i = 0; i < words; i++)
        set(i, i >> 7 == half ? other : v);
      check();
    }
}

/* Searches for large results. Words and results fall into independent groups, found by changing one word at a time. Each group
 * has one result driven up or down, first by the best start among the patterns of ends, then by single-word changes that help. */
static int group[MOST + 512];
static int root(int i) { return group[i] == i ? i : (group[i] = root(group[i])); }
static void climb(void) {
  static int16_t in[256][MOST], out[256][512], best[256], saved[MOST];
  static kem_factor base;
  int groups = 0, ins[256] = {0}, outs[256] = {0}, number[MOST + 512], longest = 0, results = 0;
  for (int i = 0; i < words + s->size; i++)
    group[i] = i, number[i] = -1;
  for (int i = 0; i < words; i++) /* no multiple of q, so that every word has an effect */
    set(i, 1 + below(word[i].high < Q ? word[i].high : Q - 1));
  check(), base = got;
  for (int i = 0; i < words; i++) {
    int old = *word[i].at;
    set(i, old > word[i].low ? old - 1 : old + 1), check(), set(i, old);
    for (int j = 0; j < s->size; j++)
      if (got.c[j] != base.c[j])
        group[root(i)] = root(words + j);
  }
  for (int i = 0; i < words + s->size; i++) {
    int g = number[root(i)] < 0 ? (number[root(i)] = groups++) : number[root(i)];
    if (groups > 256) {
      bad++, printf("FAIL %s: a word has no effect\n", s->name);
      return;
    }
    if (i < words)
      in[g][ins[g]++] = (int16_t)i, longest = ins[g] > longest ? ins[g] : longest;
    else
      out[g][outs[g]++] = (int16_t)(i - words), results = outs[g] > results ? outs[g] : results;
  }
  int tries = CALLS / (4 * results * longest), rounds = tries < 3 && !s->big ? CALLS / (6 * longest) : 2 * results, span = 256 / groups;
  tries = tries < 3 ? 3 : tries;
#define GROUPS for (int g = 0; g < groups; g++) if (ins[g] && outs[g])
#define VALUE(g) (int16_t)(sign * got.c[out[g][target % outs[g]]])
  for (int round = 0; round < rounds; round++) {
    int sign = round & 1 ? -1 : 1, target = rounds < 2 * results ? below(results) : round / 2;
    for (int pattern = 0; pattern < 36; pattern++) {
      ends(pattern, pattern < 18 ? 0 : 16), check();
      GROUPS if (!pattern || VALUE(g) > best[g]) {
        best[g] = VALUE(g);
        for (int n = 0; n < ins[g]; n++)
          saved[in[g][n]] = *word[in[g][n]].at;
      }
    }
    GROUPS for (int n = 0; n < ins[g]; n++) set(in[g][n], saved[in[g][n]]);
    /* In a row, coefficients 2^b to 2^(b+1) - 1 of a group give the term that layer b adds. Their better sign shows on average.
     * Next, small changes go to each layer, one layer at a time. */
    for (int b = 2; s->big && span >> b > 1; b++) {
      long gain[256] = {0};
#define BLOCK(g) for (int n = 0, i; n < ins[g]; n++) if (i = in[g][n], word[i].high == s->big && word[i].place % span >> b == 1)
      for (int turn = 0; turn < 64; turn++) {
        GROUPS BLOCK(g) set(i, turn & 1 ? -*word[i].at : saved[i] > 0 ? s->big - below(16) : below(16) - s->big);
        check();
        GROUPS gain[g] += turn & 1 ? VALUE(g) : -VALUE(g);
      }
      GROUPS BLOCK(g) set(i, saved[i] = (int16_t)(gain[g] > 0 ? -saved[i] : saved[i]));
      check();
      GROUPS best[g] = VALUE(g);
    }
    for (int step = 0; step < (s->big ? 1024 : 2 * longest * tries); step++) {
      int chosen[256], b = s->big ? step % __builtin_ctz((unsigned)span) : 0;
      GROUPS {
        int i = in[g][step / tries % ins[g]];
        for (; s->big && (i = in[g][below(ins[g])], (word[i].place % span | 1) >> b != 1);) {}
        int low = word[i].low, high = word[i].high, near = high - low < Q ? high - low + 1 : Q, v;
        chosen[g] = i;
        switch (s->big ? 7 : below(8)) {
        case 0: v = low; break;
        case 1: v = high; break;
        case 2: v = low + below(near); break;
        case 3: v = high - below(near); break;
        case 4: v = low + below(high - low + 1); break;
        default: v = saved[i] + below(129) - 64, v = v < low ? low : v > high ? high : v;
        }
        set(i, v);
      }
      check();
      GROUPS {
        int i = chosen[g];
        if (VALUE(g) >= best[g])
          best[g] = VALUE(g), saved[i] = *word[i].at;
        else
          set(i, saved[i]);
      }
    }
  }
}

int main(void) {
  unsigned cpu[16];
  int count = targets(cpu);
  (void)run_files, (void)guarded;
  for (s = stages; s->name; s++) {
    int here = 0;
    for (int i = 0; i < count; i++)
      here |= (cpu[i] & 255) == s->cpu || (s->cpu == FASTPQ_NEON && (cpu[i] & 255) > 3 && (cpu[i] & 255) < 100);
    if (!here)
      continue;
    state_ = 1 + (uint64_t)(s - stages), words = reached = 0, fields = !strchr(s->arguments, 'f') ? 0 : s->high == 1023 ? 10 : 11;
#define WORDS(n, p, from, to, where) \
  for (int j = 0; j < (n); j++) word[words].at = (p) + j, word[words].low = from, word[words].high = to, word[words++].place = where;
    for (int i = 0; i < s->k; i++) {
      WORDS(256, wide.a[strchr(s->arguments, 'c') ? i * s->k : i].c, s->low, s->high, j)
      WORDS(s->big ? FACTOR : 0, wide.b[i].c, -s->big, s->big, coefficient(j))
    }
    WORDS(strchr(s->arguments, 'e') ? 256 : 0, wide.e.c, -s->big, s->big, j)
    if (!strcmp(s->name, "to_factor_neon")) { /* an input, found backwards through the layers, that the search misses */
      static const int16_t far[] = {8817, 8673, 8636, -8231, -8637, -8637, -8531, 8213, -8071, -8071, -8071, 8071, 8071, 8071, 8071, -8071};
      for (int i = 0; i < words; i++)
        set(i, i / 32 == 1 && i & 1 ? far[i / 2 % 16] : 0);
      check();
    }
    if (s->bound)
      climb();
    else if (s->k == 1)
      sweep();
    else
      for (int turn = 0; turn < 12000; turn++)
        addends(turn % 3), ends(turn / 3, 1 << turn / 54 % 10), check();
    s->bound ? printf("%s, k = %d: %d of %d\n", s->name, s->k, reached, s->bound) : printf("%s, k = %d\n", s->name, s->k);
  }
  printf("%ld failures\n", bad);
  return bad != 0;
}
