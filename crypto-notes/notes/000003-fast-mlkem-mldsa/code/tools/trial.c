/* Lays out encoded instructions in executable memory and times two layouts against each other. For search.py. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

enum { PLAIN, CONSTANT, LABEL, ALIGN, BRANCH, CALL };
struct piece {
  uint8_t length, kind, at; /* at: offset of the displacement field of a constant reference; log2 of an alignment */
  uint8_t bytes[21];
  uint64_t target; /* offset of a constant from the start of the code, or the index of a label */
};

#ifdef __x86_64__
#include <immintrin.h>
static uint64_t now(void) {
  _mm_lfence();
  return __builtin_ia32_rdtsc();
}
static void fence(void) { _mm_lfence(); }
static void wander(void) { __asm__ volatile(".rept 512\n\tjmp 1f\n\t.p2align 5\n1:\n\t.endr"); }

static uint8_t *pad(uint8_t *p, unsigned n) {
  static const char *nop[] = {"", "\x90", "\x66\x90", "\x0f\x1f\x00", "\x0f\x1f\x40\x00", "\x0f\x1f\x44\x00\x00", "\x66\x0f\x1f\x44\x00\x00",
                              "\x0f\x1f\x80\x00\x00\x00\x00", "\x0f\x1f\x84\x00\x00\x00\x00\x00"};
  for (unsigned k; n; n -= k, p += k)
    memcpy(p, nop[k = n < 8 ? n : 8], n < 8 ? n : 8);
  return p;
}

static uint8_t *constant(uint8_t *p, const struct piece *c, uint8_t *to) {
  int32_t d = to - (p + c->length);
  memcpy(p + c->at, &d, 4);
  return p + c->length;
}

/* The piece holds the short form; *far says whether an earlier pass found it too short. */
static uint8_t *branch(uint8_t *p, const struct piece *c, uint8_t *to, uint8_t *far) {
  int32_t d = to - (p + 2);
  if (!(*far |= to && d != (int8_t)d))
    return p[1] = d, p + 2;
  if (c->bytes[0] == 0xeb)
    *p++ = 0xe9;
  else
    *p++ = 0x0f, *p++ = c->bytes[0] + 0x10;
  d = to - (p + 4);
  memcpy(p, &d, 4);
  return p + 4;
}
#else
static uint64_t now(void) {
  uint64_t t;
  __asm__ volatile("isb\n\tmrs %0, cntvct_el0" : "=r"(t)::"memory");
  return t;
}
static void fence(void) { __asm__ volatile("isb" ::: "memory"); }
static void wander(void) { __asm__ volatile(".rept 512\n\tb 1f\n\t.p2align 5\n1:\n\t.endr"); }

static uint8_t *pad(uint8_t *p, unsigned n) {
  for (; n; n -= 4, p += 4)
    memcpy(p, "\x1f\x20\x03\xd5", 4);
  return p;
}

static uint8_t *constant(uint8_t *p, const struct piece *c, uint8_t *to) { /* adrp and add */
  uint32_t w[2], pages = ((uint64_t)to >> 12) - ((uint64_t)p >> 12);
  memcpy(w, c->bytes, 8);
  w[0] |= (pages & 3) << 29 | (pages >> 2 & 0x7ffff) << 5;
  w[1] |= ((uint64_t)to & 0xfff) << 10;
  memcpy(p, w, 8);
  return p + 8;
}

static uint8_t *branch(uint8_t *p, const struct piece *c, uint8_t *to, uint8_t *far) {
  uint32_t w, d = (to - p) >> 2;
  memcpy(&w, c->bytes, 4);
  w |= (w >> 26 & 31) == 5 ? d & 0x3ffffff : (w >> 25 & 0x3f) == 0x1b ? (d & 0x3fff) << 5 : (d & 0x7ffff) << 5; /* b and bl, tbz, others */
  memcpy(p, &w, 4);
  return (void)far, p + 4;
}
#endif

/* Group g is the pieces from first[g] up to first[g + 1]. Passes go on until no label moves. */
long build(uint8_t *code, const struct piece *pieces, const uint16_t *first, const uint16_t *sequence, int n) {
  uint8_t *label[256] = {0}, far[256] = {0}, *p = code;
  for (int moved = 1; moved;) {
    int branches = moved = 0;
    p = code;
    for (int i = 0; i < n; i++)
      for (const struct piece *c = pieces + first[sequence[i]]; c < pieces + first[sequence[i] + 1]; c++) {
        if ((c->kind == LABEL || c->kind >= BRANCH) && (c->target > 255 || (c->kind != LABEL && branches == 256))) abort();
        memcpy(p, c->bytes, 16);
        switch (c->kind) {
        case PLAIN: p += c->length; break;
        case CONSTANT: p = constant(p, c, code + c->target); break;
        case LABEL: moved |= label[c->target] != p, label[c->target] = p; break;
        case ALIGN: p = pad(p, -(uint64_t)p & ((1u << c->at) - 1)); break;
#ifdef __x86_64__
        case CALL: p = constant(p, c, label[c->target]); break;
#else
        case CALL:
#endif
        case BRANCH: p = branch(p, c, label[c->target], far + branches++); break;
        }
      }
  }
  return p - code;
}

typedef void routine(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);

/* All layouts run at the same address, so that none gains an advantage from its address. */
static uint64_t batch(uint8_t *room, const uint8_t *code, long size, const uint64_t *a, int calls, int fenced) {
  routine *f = (routine *)memcpy(room, code, size);
  uint64_t t = 0;
  __builtin___clear_cache((char *)room, (char *)room + size);
  for (int i = -1; fenced == 2 && i < calls; i++) { /* wander() has run other code: none of this code is still in the decoded-instruction caches */
    wander();
    uint64_t start = now();
    fence();
    f(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    t += i < 0 ? 0 : now() - start;
  }
  if (fenced == 2)
    return t;
  for (int i = -3; i < calls; i++) {
    if (i == 0)
      t = now();
    f(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    if (fenced)
      fence();
  }
  return now() - t;
}

static int ascending(const void *a, const void *b) { return *(const uint64_t *)a < *(const uint64_t *)b ? -1 : 1; }

/* Times rounds batches of each layout, alternating; sums the times ranked from the second to the fifth eighth, ascending. */
void compare(uint8_t *room, const uint8_t *f, const uint8_t *g, long size, const uint64_t *a, int calls, int rounds, int fenced, uint64_t sum[3]) {
  uint64_t t[2][64];
  if (rounds < 1 || rounds > 64) abort();
#ifdef __x86_64__
  unsigned mxcsr = _mm_getcsr();
  _mm_setcsr(0x1fbf);
#endif
  for (int i = 0; i < rounds; i++)
    for (int k = 0; k < 2; k++)
      t[k ^ (i & 1)][i] = batch(room, k ^ (i & 1) ? g : f, size, a, calls, fenced);
#ifdef __x86_64__
  _mm_setcsr(mxcsr);
  __asm__ volatile("vzeroupper");
#endif
  qsort(t[0], rounds, 8, ascending);
  qsort(t[1], rounds, 8, ascending);
  sum[0] = sum[1] = sum[2] = 0;
  for (int i = rounds / 8; i < (5 * rounds + 7) / 8; i++)
    sum[0] += t[0][i], sum[1] += t[1][i], sum[2]++;
}

uint64_t ticks(void) { return now(); }
