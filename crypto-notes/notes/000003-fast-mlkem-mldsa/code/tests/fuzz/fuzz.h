/* Differential fuzzing. An input describes valid keys, ciphertexts, signatures or messages and a few changes to them. Every
 * target must return the results the reference computes, through every function that applies. With -DAWSLC the reference is
 * AWS-LC; otherwise it is the portable target, and its results are compared with digests of AWS-LC's results kept in the
 * corpus. Under -DLIBFUZZER, main comes from libFuzzer. */
#include <sys/mman.h>
#include "vectors.h"
#include "reference.h"
enum { KINDS = 704 }; /* of changes to an input */
#ifdef LIBFUZZER
#include <sanitizer/asan_interface.h>
#define SEARCHING 1
__attribute__((section("__libfuzzer_extra_counters")))
#else
#define SEARCHING 0
#define ASAN_POISON_MEMORY_REGION(p, n)
#define ASAN_UNPOISON_MEMORY_REGION(p, n)
#endif
static uint8_t outcomes[3][8][KINDS];
static unsigned cpu, cpus[16], chosen[16];
#define CHECK(c) (void)((c) || (fprintf(stderr, "FAIL cpu %u, %s:%d: %s\n", cpu, __FILE__, __LINE__, #c), abort(), 0))
#define EACH for (unsigned *t = chosen; cpu = *t, cpu != ~0u; intact(), t++)

/* The input, consumed from its start; past its end come zeros. */
static const uint8_t *input;
static size_t left;
static void take(uint8_t *p, size_t n) {
  for (; n--; p++)
    *p = left ? (left--, *input++) : 0;
}
static uint32_t number(size_t bytes) {
  uint8_t b[4] = {0};
  take(b, bytes);
  return b[0] | b[1] << 8 | b[2] << 16 | (uint32_t)b[3] << 24;
}
static void text(uint8_t *p, size_t n) { /* a long string from four bytes, by the linear congruential generator of Numerical Recipes */
  for (uint32_t s = number(4); n--; s = s * 1664525 + 1013904223)
    *p++ = (uint8_t)(s >> 24);
}

/* Each buffer sits at a guard page or, for varied alignment, a few bytes above one. The assembly cannot cross it unnoticed.
 * Elsewhere the sanitizer checks the C. Inputs and the 64 bytes beside each buffer must not change. */
enum { ROOM = 1 << 17, ROOMS = 12 };
static struct { uint8_t *area, *from, *p, *to; const void *copy_of; size_t n; } rooms[ROOMS];
static uint8_t junk, shift;
static int all(const uint8_t *p, const uint8_t *end, int a, int b) {
  for (; p < end; p++)
    if (*p != a && *p != b)
      return 0;
  return 1;
}
static void vacate(int i) {
  uint8_t *p = rooms[i].p, *from = rooms[i].from, *to = rooms[i].to;
  if (!p)
    return;
  ASAN_UNPOISON_MEMORY_REGION(from, (size_t)(to - from));
  CHECK(all(from, p, junk, junk) && all(p + rooms[i].n, to, junk, junk));
  CHECK(!rooms[i].copy_of || !memcmp(p, rooms[i].copy_of, rooms[i].n));
  ASAN_POISON_MEMORY_REGION(from, (size_t)(to - from));
  rooms[i].p = 0;
}
static void intact(void) {
  for (int i = 0; i < ROOMS; i++)
    vacate(i);
}
static void *room(int i, size_t n, size_t alignment) {
  uint8_t *a = rooms[i].area;
  if (!a) {
    a = rooms[i].area = (uint8_t *)mmap(0, 3 * ROOM, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0) + ROOM;
    mprotect(a, ROOM, PROT_READ | PROT_WRITE);
    ASAN_POISON_MEMORY_REGION(a, ROOM);
  }
  vacate(i);
  size_t at = (!(shift & 64) ? ROOM - n : shift & 32 ? shift & 31 : 0) / alignment * alignment;
  size_t from = at < 64 ? 0 : (at - 64) / 8 * 8, to = at + n + 72 < ROOM ? (at + n + 72) / 8 * 8 : ROOM;
  ASAN_UNPOISON_MEMORY_REGION(a + from, to - from);
  memset(a + from, junk, to - from);
  ASAN_POISON_MEMORY_REGION(a + from, to - from);
  ASAN_UNPOISON_MEMORY_REGION(a + at, n);
  rooms[i].from = a + from, rooms[i].to = a + to, rooms[i].n = n, rooms[i].copy_of = 0;
  return rooms[i].p = a + at;
}
#define OUT(i, n) room(i, n, 1)
#define KEY(i, p) (p = room(i, sizeof *p, 64))
static const uint8_t *IN(int i, const void *p, size_t n) {
  if (!n && shift & 128)
    return 0;
  memcpy(room(i, n, 1), p, n), rooms[i].copy_of = p;
  return rooms[i].p;
}
static inline void input_from_now(int i) {
  static uint8_t copies[2][ROOM];
  rooms[i].copy_of = memcpy(copies[i & 1], rooms[i].p, rooms[i].n);
}
/* A call returned ok and wrote what was wanted, or left each byte unchanged or zero. */
#define GIVES(call, ok, p, want, n) CHECK((call) == (ok) && WROTE(ok, p, want, n))
#define WROTE(ok, p, want, n) ((ok) ? !memcmp(p, want, n) : all(p, p + (n), junk, 0))
#define PREPARES(call, ok, i) CHECK((call) == (ok) && ((ok) || all(rooms[i].p, rooms[i].p + rooms[i].n, 0, 0))), input_from_now(i)

/* A part of an encoding: count fields of some bits each, plus the values where something changes, extremes first and last. A
 * modulus marks a part to which constants are only added. */
typedef struct { size_t at, count; unsigned bits, near[4], modulus; } part;
static uint32_t get(const uint8_t *p, size_t i, unsigned bits) {
  uint32_t v = 0;
  for (size_t j = i * bits + bits; j-- > i * bits;)
    v = v << 1 | (p[j / 8] >> j % 8 & 1);
  return v;
}
static void set(uint8_t *p, size_t i, unsigned bits, uint32_t v) {
  for (size_t j = i * bits; j < i * bits + bits; j++, v >>= 1)
    p[j / 8] = (uint8_t)((p[j / 8] & ~(1 << j % 8)) | (v & 1) << j % 8);
}

/* Up to four changes. Returns their number. */
enum { SET, SET_RUN, SET_RISING, SET_EVERY_SECOND, SET_EXTREMES, ADD, ADD_EVERY_SECOND, SWAP, WAYS };
static unsigned made[20], changes;
static inline unsigned change(uint8_t *p, const part *parts, unsigned count, unsigned name) {
  unsigned n = number(1) % 5;
  for (unsigned k = 0; k < n; k++) {
    unsigned which = number(1) % count, way = number(1) % WAYS, pick = number(1), v = number(3);
    part x = parts[which];
    unsigned near = pick % 8 < 4 ? pick % 4 : 4, off = pick / 8 % 5, modulus = x.modulus ? x.modulus : 1u << x.bits;
    size_t i = number(2) % x.count, run = 1, step = 1;
    way = x.modulus ? ADD_EVERY_SECOND : way;
    if (way >= SET_RUN && way <= SET_EXTREMES)
      run = number(2) % x.count + 1;
    if (way == ADD_EVERY_SECOND) /* of one polynomial */
      i &= ~(size_t)254, run = 128;
    if (way == SET_EVERY_SECOND || way == ADD_EVERY_SECOND)
      step = 2;
    if (near < 4 && way != SET_EXTREMES)
      v = x.near[near] + off - 2;
    for (; run-- && i < x.count; i += step) {
      uint32_t old = get(p + x.at, i, x.bits), next = get(p + x.at, (i + 1) % x.count, x.bits), now = v;
      if (way == SET_RISING)
        v++;
      if (way == SET_EXTREMES)
        v = v * 1664525 + 1013904223, now = v >> 31 ? x.near[0] + off / 2 : x.near[3] - off / 2;
      if (way == ADD || way == ADD_EVERY_SECOND)
        now = (old + v % modulus) % modulus;
      if (way == SWAP)
        set(p + x.at, (i + 1) % x.count, x.bits, old), now = next;
      set(p + x.at, i, x.bits, now);
    }
    made[changes++] = ((name * 4 + which) * WAYS + way) * 5 + near;
  }
  return n;
}
/* Since constant-time code hides its outcome from libFuzzer, each kind of change counts as new once per outcome. Kinds from
 * OTHER onward belong to the single fuzzers. */
enum { OTHER = 4 * 4 * WAYS * 5 };
static inline void outcome(unsigned set, unsigned what) {
  outcomes[set][what][KINDS - 1]++;
  for (unsigned i = 0; i < changes; i++)
    outcomes[set][what][made[i]]++;
}

static void run(void);
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
  static unsigned count;
  input = data, left = size, changes = 0;
  count = count ? count : (unsigned)targets(cpus);
  (void)run_files;
  unsigned n = 0, portable = number(1) % 8;
  for (unsigned i = 0; i < count; i++) /* instrumented C is slow, so under libFuzzer an input picks at most one of the five pool widths */
    if (!SEARCHING || i >= 5 || i == portable || count == 5)
      chosen[n++] = cpus[i];
  chosen[n] = ~0u, junk = (uint8_t)number(1), shift = (uint8_t)number(1);
  fastpq_sha3_224_init(0, &results);
  run();
  return 0;
}

#ifndef LIBFUZZER
/* Runs a corpus line by line, each line holding an input and the digest of its results. With AWSLC, prints the lines with
   AWS-LC's digests. */
static void hex(const uint8_t *p, size_t n, char end) {
  while (n--)
    printf("%02x", *p++);
  putchar(end);
}
int main(int count, char **words) {
  static char line[1 << 16];
  long cases = 0, bad = 0;
  FILE *file = fopen(count > 2 ? words[2] : CORPUS, "r"); /* words[1] is the directory of the vectors, as for all tests */
  (void)hex;
  if (!file)
    return puts("no corpus"), 1;
  for (; fgets(line, sizeof line, file); cases++) {
    field f[2] = {0};
    uint8_t digest[28];
    int n = split(line, f);
    LLVMFuzzerTestOneInput(f[0].b, f[0].n);
    fastpq_sha3_squeeze(&results, digest, 28);
#ifdef AWSLC
    hex(f[0].b, f[0].n - left, ' '), hex(digest, 8, '\n');
#else
    if (n != 2 || memcmp(digest, f[1].b, 8))
      bad++, printf("FAIL line %ld\n", cases + 1);
#endif
    while (n)
      free(f[--n].b);
  }
  fprintf(stderr, "%ld cases on %d targets, %ld failures\n", cases, targets(cpus), bad);
  return bad || !cases;
}
#endif
