/* search DIR PIECE PACE SECONDS OUT [START] looks for a faster order of a piece, on the core that it runs on.
 * search DIR PIECE PACE 0 - FILE... prints the time of each order over that of the generator's.
 * An order is a line as in gen/orders.txt. Registers and encodings are chosen as by gen/order.go. The piece in the linked
 * code is replaced by a jump to the order under test. */
#include "comb.h"
#include "fastp.h"
#include "pieces.h"
#include "routines.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <x86intrin.h>

enum { MOST = 4096, NEVER = MOST };
static struct {
  int fresh, has_short, symbol, offset, n, value[4], field[4], length[2];
  uint8_t form[2][16];
} list[MOST];
static int sixteen, count, arriving, remaining, arrive[32][2], remain[32][2], gain[MOST], fixed[MOST];
static uint8_t needs[MOST][MOST / 8]; /* bit b of row a: b needs a */
static int pause_;     /* the start has a −1, which is a fence */
#define pause pause_
static int head, tail; /* places at both ends that stay as they are */
static int holds;      /* at most so many holds, of eight moves without effect; they have the number count */
typedef struct { short at[MOST]; int n, length; uint8_t code[1 << 15]; } order;
static uint8_t text[1 << 16] __attribute__((aligned(4096))), *entry;
static char *end;
static const order *loaded;
static uint64_t memory[MEMORY] __attribute__((aligned(4096))), before[MEMORY], after[MEMORY], work[4], warm[3];
static machine *run;
static uint64_t seed = 88172645463325252u;
static uint64_t draw(void) { seed ^= seed << 13, seed ^= seed >> 7; return seed ^= seed << 17; }

static void put(uint8_t *byte, int mask, int bits) { *byte = (uint8_t)((*byte & ~mask) | (bits & mask)); }

/* encode returns 0 if the registers do not suffice. */
static int encode(order *o) {
  static short last[MOST];
  static int8_t reg[MOST];
  int begins[32] = {0};
  uint32_t free = sixteen ? 0xffff : ~0u;
  for (int p = 0; p < o->n; p++) {
    int i = o->at[p], n = list[i].n;
    for (int k = 0; k < n; k++) last[list[i].value[k]] = (short)p;
    if (list[i].fresh && fixed[list[i].value[n - 1]]) begins[fixed[list[i].value[n - 1]] - 1] = p;
  }
  for (int k = 0; k < remaining; k++) last[remain[k][0]] = NEVER;
  for (int k = 0; k < arriving; k++) reg[arrive[k][0]] = (int8_t)arrive[k][1], free &= ~(1u << arrive[k][1]);
  uint8_t *c = o->code;
  for (int p = 0; p < o->n; p++) {
    typeof(list[0]) *x = &list[o->at[p]];
    if (pause && o->at[p] == count) {
      if (p < o->n * 9 / 20 || p > o->n * 11 / 20) return 0; /* it stays in the middle */
      memcpy(c, "\x0f\xae\xe8", 3), c += 3;
      continue;
    }
    for (int k = 0; k < 8 && o->at[p] == count; k++) memcpy(c, "\x62\xf1\xfd\x48\x6f\xc0", 6), c += 6;
    int v = x->value[x->n ? x->n - 1 : 0], any = 0, length;
    for (int k = 0; k < x->n; k++)
      if (last[x->value[k]] == p && !(x->fresh && x->value[k] == v)) free |= 1u << reg[x->value[k]];
    if (x->fresh) {
      uint32_t open = free;
      for (int k = 0; k < remaining; k++)
        if (p < begins[remain[k][1]] && begins[remain[k][1]] < last[v]) open &= ~(1u << remain[k][1]);
      if (fixed[v]) open = free & 1u << (fixed[v] - 1);
      if (!open) return 0;
      reg[v] = (int8_t)__builtin_ctz(gain[v] < 0 && open >> 16 ? open >> 16 << 16 : open);
      free &= ~(1u << reg[v]);
    }
    for (int k = 0; k < x->n; k++) any |= reg[x->value[k]];
    int vex = x->has_short && any < 16;
    memcpy(c, x->form[vex], 16), length = x->length[vex];
    for (int k = 0; k < x->n; k++) {
      int r = reg[x->value[k]];
      uint8_t *modrm = c + 5 - vex;
      if (x->field[k] == 0) put(modrm, 56, r << 3), put(c + 1, vex ? 128 : 144, (~r & 8) << 4 | (~r & 16));
      if (x->field[k] == 1) put(c + 2, 120, ~r << 3), put(c + 3, vex ? 0 : 8, ~r >> 1);
      if (x->field[k] == 2) put(modrm, 7, r), put(c + 1, vex ? 32 : 96, ~r << 2);
      if (x->field[k] == 3) put(c + length - 1, 240, r << 4);
    }
    if (vex && (c[1] & 127) == 0x61 && c[2] < 128) /* two bytes of prefix do */
      c[0] = 0xc5, put(c + 1, 127, c[2]), memmove(c + 2, c + 3, 13), length--;
    if (x->symbol) {
      uint8_t *at = c + length - 4;
      int32_t distance = (int32_t)(symbols[x->symbol] + x->offset - (char *)entry - (c + length - o->code));
      while (memcmp(at, "\0\x10\0", 4)) at--;
      memcpy(at, &distance, 4);
    }
    c += length;
  }
  int32_t back = (int32_t)(end - (char *)entry - (c + 5 - o->code));
  *c = 0xe9, memcpy(c + 1, &back, 4);
  o->length = (int)(c + 5 - o->code);
  if (loaded == o) loaded = 0;
  return 1;
}

static void load(const order *o) {
  if (loaded != o) memcpy(entry, o->code, (size_t)o->length), loaded = o;
}
static fastp_curve storage;
static fastp_work area;
static int behind; /* a pair is timed once, behind a key, as it runs in a call: the decoders count then */
static uint64_t ticks(const order *o) {
  static uint8_t key[66] = {0, 1}, point[132];
  load(o);
  run(warm, memory, 0, 0, 0, 0);
  if (behind) fastp_public_key(&storage, &area, point, key);
  _mm_lfence();
  uint64_t t = __rdtsc();
  _mm_lfence();
  for (int i = behind; i < 2; i++) run(work, memory, 0, 0, 0, 0);
  _mm_lfence();
  return __rdtsc() - t;
}
static int less(const void *a, const void *b) { return *(uint64_t *)a < *(uint64_t *)b ? -1 : 1; }
/* ratio is the time of b over that of a, from the best third of n runs each, taken in turns. */
static double ratio(const order *a, const order *b, int n) {
  static uint64_t x[2][1500];
  double sum[2] = {0};
  for (int i = 0; i < 2 * n; i++) x[(i + i / 2) % 2][i / 2] = ticks((i + i / 2) % 2 ? b : a);
  for (int k = 0; k < 2; k++) {
    qsort(x[k], (size_t)n, 8, less);
    for (int i = 0; i < n / 3; i++) sum[k] += (double)x[k][i];
  }
  return sum[1] / sum[0];
}
static int correct(const order *o) {
  memcpy(memory, before, sizeof before), load(o);
  run(work, memory, 0, 0, 0, 0);
  return !memcmp(memory, after, 8 * SCRATCH_AT) && !memcmp(memory + FIELD_AT, after + FIELD_AT, 8 * (MEMORY - FIELD_AT));
}

/* move takes an instruction up or down, with up to five that are in its way. */
static int move(order *o) {
  if (holds && draw() % 6 == 0) { /* a hold comes or goes */
    int p = head + (int)(draw() % (unsigned)(o->n - head - tail));
    if (draw() & 1) {
      if (o->n == count + holds) return 0;
      memmove(o->at + p + 1, o->at + p, 2 * (size_t)(o->n++ - p));
      return o->at[p] = (short)count;
    }
    while (p < o->n - tail && o->at[p] != count) p++;
    if (p == o->n - tail) return 0;
    memmove(o->at + p, o->at + p + 1, 2 * (size_t)(--o->n - p));
    return 1;
  }
  int p = head + (int)(draw() % (unsigned)(o->n - head - tail)), step = draw() & 1 ? -1 : 1, along[6] = {o->at[p]}, n = 1, passed[80], m = 0;
  int far = 1 + (int)(draw() % (draw() % 4 ? 6 : draw() % 4 ? 24 : 80));
  for (int j = p + step; far-- > 0 && j >= head && j < o->n - tail; j += step) {
    int y = o->at[j], held = 0;
    for (int k = 0; k < n; k++) held |= step < 0 ? needs[y][along[k] / 8] >> along[k] % 8 : needs[along[k]][y / 8] >> y % 8;
    if (!(held & 1)) passed[m++] = y;
    else if (n < 6) along[n++] = y;
    else break;
  }
  for (int k = 0; k < m + n; k++) o->at[p + k * step] = (short)(k < m ? passed[k] : along[k - m]);
  return m;
}

static int number(FILE *f) {
  int x;
  return fscanf(f, "%d", &x) == 1 ? x : (exit(2), 0);
}
static int get(order *o, const char *name) {
  FILE *f = fopen(name, "r");
  if (!f || fscanf(f, "%*s")) return 0;
  o->n = 0;
  for (int x; fscanf(f, "%d", &x) == 1;)
    do pause |= x == -1, o->at[o->n++] = (short)(x < 0 ? count : x); while ((x += 8) < 0 && o->at[o->n - 1] == count);
  return fclose(f), encode(o) && correct(o);
}
static void save(const order *o, const char *piece, const char *name) {
  FILE *f = fopen(name, "w");
  fputs(piece, f);
  for (int p = 0, k; p < o->n; p += k ? k : 1) {
    for (k = 0; p + k < o->n && o->at[p + k] == count;) k++;
    fprintf(f, " %d", k ? pause ? -1 : -8 * k : o->at[p]);
  }
  fputs("\n", f), fclose(f);
}
static uint64_t op(int code, int n, int d, int a, int b) {
  return (uint64_t)code | (uint64_t)n << 8 | (uint64_t)d << 16 | (uint64_t)a << 32 | (uint64_t)b << 48;
}

/* A routine on words runs as a whole. */
extern void Lfastp384_base_adx(uint64_t *, const uint64_t *, const uint64_t *), Lfastp384_times_adx(uint64_t *, const uint64_t *, const uint64_t *);
static void (*routine)(uint64_t *, const uint64_t *, const uint64_t *);
static void whole(const uint64_t *program, uint64_t *m) {
  if (program == work) routine(m + FIELD_AT, m + FIELD_AT + 32, m + FIELD_AT + 64);
}

/* alone calls a loop of gen/split384.go by itself. */
extern char Ltimes384plane[], Ltimes384double[], Ltimes384add[];
static char *unit;
static int alone(const uint64_t *program, uint64_t *m, const uint64_t *a, const uint8_t *b, const uint8_t *c, uint8_t *d) {
  for (int i = unit == Ltimes384add ? 24 : 1; i > 0; i--)
    __asm__ volatile("push %%rbp; push %%r14; push %%rbx; mov %0, %%r14; lea %c2(%0), %%r9; lea 1024(%%r9), %%r10; lea 2048(%%r9), %%rdi\n"
                     "movabs $0xf0f0f0f0f0f0f0f0, %%rax; kmovq %%rax, %%k2; mov $1, %%eax; kmovw %%eax, %%k3; mov $3, %%eax; kmovw %%eax, %%k4; mov $6, %%eax; kmovw %%eax, %%k5\n"
                     ".irp r, 0, 1, 2, 3, 4, 5; vmovdqu 640 + 32 * \\r(%%r9), %%ymm\\r; .endr\n"
                     "mov %3, %%ebp; mov %%ebp, %%r11d; mov $48, %%ebx; mov %%ebx, %%ecx; call *%1\n"
                     ".irp r, 0, 1, 2, 3, 4, 5; vmovdqu %%ymm\\r, 640 + 32 * \\r(%%r9); .endr; pop %%rbx; pop %%r14; pop %%rbp"
                     : : "S"(m), "d"(unit), "i"(8 * FIELD_AT), "r"((int)*program) : "rax", "rcx", "rdi", "r8", "r9", "r10", "r11", "memory");
  if (unit == Ltimes384plane) memset(m + FIELD_AT + 80, 0, 192); /* it leaves nothing in registers */
  return (void)a, (void)b, (void)c, (void)d, 0;
}

/* choose_work picks what is timed: the instructions that run the piece, on elements of no meaning. */
static void choose_work(const char *piece, int pace) {
  enum { F = FIELD_AT };
  unsigned cpu = !sixteen ? fastp_cpu() | (strstr(piece, "128") ? FASTP_NARROW : 0)
                          : strstr(piece, "avx2chain") || strstr(piece, "avx2lanes") || strstr(piece, "avx2_times") ? FASTP_MULX | FASTP_AVX2 | FASTP_TUNED
                          : strstr(piece, "avx2") ? FASTP_MULX | FASTP_AVX2 : FASTP_MULX;
  fastp_init(&storage, &area, strstr(piece, "384") ? 384 : 521, cpu);
  const curve *c = (const curve *)&storage;
  run = field_of(c)->run;
  memcpy(before, c->constants, sizeof c->constants);
  before[PACE] = (uint64_t)pace;
  for (int i = FIELD_AT; i < MEMORY; i++) before[i] = draw() >> 17;
  for (int i = 0; i < 8; i++) before[SLOT * T1 + i] = draw();
  uint64_t twice = op(TWICE, 64, F + 64, 0, 0), step = op(STEP, 24, F + 128, F + 201, F + 300);
  int u = field_of(c)->unit;
  if (strstr(piece, "full384") || strstr(piece, "384x_")) run = (machine *)whole, routine = pace ? Lfastp384_times_adx : Lfastp384_base_adx;
  if (strstr(piece, "open")) {
    run = fastp_run_open384, before[CHOICE] = (uint64_t)r384_open_base << 48;
    for (int i = 0; i < 6; i++) before[DIGITS_AT + i] = draw(), before[DIGITS_AT + SLOT + i] = draw();
    work[0] = op(TIMES, 6, F, SLOT * T1, DIGITS_AT);
  } else if (cpu & FASTP_TUNED && (sixteen || strstr(piece, "ifma521add") || strstr(piece, "ifma521double"))) {
    for (int i = 0; i < 3; i++)
      for (int j = 0; j < 8; j++) before[DIGITS_AT + SLOT * i + j] = draw();
    work[0] = op(TIMES, TIMES - BASE + 2, SLOT * WORK, SLOT * T1, DIGITS_AT);
  } else if (sixteen && strcmp(piece, "invert")) { /* small limbs, and the loops with some plain products or squares */
    for (int i = FIELD_AT; i < MEMORY && u == 1; i++) before[i] = draw() & 0x7fffff007fffff;
    work[0] = op(TWICE, 10, F, 0, 0), work[1] = op(STEP, 4, F + 32 * u, F + 65 * u, F + 80 * u);
    work[2] = op(strstr(piece, "square") ? SQR : MUL, 16, F + 100 * u, F + 120 * u, F + 140 * u);
    if (!strcmp(piece, "avx2521square")) work[0] = op(SQR, 64, F + 200, F + 300, F + 300), work[1] = END;
  } else if (strstr(piece, "lanes")) {
    int i = c->start[0];
    while ((c->store[i] & 255) != BASE) i++;
    work[0] = (c->store[i] & ~op(0, 0, 0, 65535, 0)) | op(0, 0, 0, SLOT * T1, 0);
  } else if (strstr(piece, "twice")) work[0] = twice;
  else if (strstr(piece, "step")) work[0] = step;
  else if (strstr(piece, "square")) work[0] = op(SQR, 128, F + 400, F + 100, 0);
  else if (strstr(piece, "columns")) work[0] = twice, work[1] = step;
  else if (strstr(piece, "product")) work[0] = op(MUL, 128, F + 400, F + 100, F + 240), work[1] = twice, work[2] = step;
  else {
    int i = c->start[0];
    while ((c->store[i] & 255) != INVERT) i++;
    work[0] = (c->store[i] & ~op(0, 0, 2047, 65535, 0)) | op(0, 0, SLOT * T0, SLOT * T1, 0);
  }
  if (strstr(piece, "product8")) work[1] = END;
  if ((behind = !!strstr(piece, "pair"))) warm[1] = work[1] = (work[0] & ~op(0, 0, 2047, 0, 65535)) | op(0, 0, SLOT * T2, 0, SLOT * N);
  warm[0] = (work[0] & 255) == INVERT || (work[0] & 255) == BASE || (work[0] & 255) == TIMES ? work[0] : (work[0] & ~op(0, 255, 0, 0, 0)) | op(0, 8, 0, 0, 0);
  if (strstr(piece, "times384") && !strstr(piece, "384x_")) {
    unit = strstr(piece, "plane") ? Ltimes384plane : strstr(piece, "add") ? Ltimes384add : Ltimes384double;
    run = (machine *)alone, warm[0] = work[0] = (uint64_t)pace;
  }
  memcpy(memory, before, sizeof before);
  run(work, memory, 0, 0, 0, 0);
  memcpy(after, memory, sizeof after);
}

int main(int argc, char **argv) {
  static order plain, now, next, best;
  char name[300];
  snprintf(name, sizeof name, "%s/%s.dat", argv[1], argv[2]);
  FILE *f = fopen(name, "r");
  sixteen = number(f), count = number(f), arriving = number(f);
  for (int k = 0; k < 2 * arriving; k++) arrive[k / 2][k % 2] = number(f);
  remaining = number(f);
  for (int k = 0; k < 2 * remaining; k++) remain[k / 2][k % 2] = number(f);
  for (int k = 0; k < remaining; k++) fixed[remain[k][0]] = remain[k][1] + 1;
  for (int i = 0; i < count; i++) {
    typeof(list[0]) *x = &list[i];
    x->fresh = number(f), x->has_short = number(f), x->symbol = number(f), x->offset = number(f), x->n = number(f);
    for (int k = 0; k < x->n; k++) gain[x->value[k] = number(f)] += 2 * x->has_short - 1;
    for (int k = 0; k < x->n; k++) x->field[k] = number(f);
    for (int k = number(f); k > 0; k--) needs[number(f)][i / 8] |= (uint8_t)(1 << i % 8);
    for (int s = 0; s < 2; s++)
      for (int k = 0, n = x->length[s] = number(f); k < n; k++) x->form[s][k] = (uint8_t)number(f);
    plain.at[i] = (short)i;
  }
  plain.n = count;
  if (getenv("HOLDS")) holds = atoi(getenv("HOLDS"));
  choose_work(argv[2], atoi(argv[3]));
  int i = 0;
  while (strcmp(pieces[i].name, argv[2])) i++;
  char *begin = pieces[i].begin;
  end = pieces[i].end, entry = text + (uintptr_t)begin % 4096;
  int32_t there = (int32_t)((char *)entry - begin - 5);
  if (mprotect(text, sizeof text, 7) || mprotect(begin - (uintptr_t)begin % 4096, 8192, 7)) return 2;
  *begin = (char)0xe9, memcpy(begin + 1, &there, 4);
  if (!encode(&plain) || !correct(&plain)) return puts("the generator's order fails"), 1;
  if (!atoi(argv[4])) {
    uint64_t least = ~0ull, chain = ~0ull;
    for (i = 0; i < 300; i++) { uint64_t t = ticks(&plain); least = t < least ? t : least;
      uint64_t x = 3, u = __rdtsc();
      for (int j = 0; j < 4000; j++) __asm__ volatile("imul %0, %0" : "+r"(x));
      u = __rdtsc() - u, chain = u < chain ? u : chain; }
    fprintf(stderr, "%.1f cycles a turn\n", least * 12000.0 / chain / 2.0 / (unit ? 48 - 24 * (unit == Ltimes384add) : work[0] >> 8 & 255));
    for (i = 6; i < argc; i++) printf("%.4f %s\n", get(&next, argv[i]) ? ratio(&plain, &next, 1500) : 9.0, argv[i]);
    return 0;
  }
  if (argc < 7 || !get(&now, argv[6])) now = plain;
  if (getenv("HEAD")) head = atoi(getenv("HEAD")), tail = atoi(getenv("TAIL"));
  seed ^= __rdtsc(), best = now;
  for (time_t until = time(0) + atoi(argv[4]); time(0) < until;) {
    for (int k = 0; k < 2000; k++) {
      int moved = 0;
      memcpy(next.at, now.at, 2 * (size_t)(next.n = now.n));
      for (int m = (int)(draw() % 3); m >= 0; m--) moved |= move(&next);
      if (moved && encode(&next) && ratio(&now, &next, 3) <= 1 && ratio(&now, &next, 9) <= 1 &&
          ratio(&now, &next, 60) < 0.9996)
        now = next, loaded = 0;
    }
    double r = ratio(&best, &now, 300); /* single moves are within the noise: go back if they have led astray */
    if (r < 0.9995 && !correct(&now)) return puts("wrong result"), 1;
    if (r < 0.9995) best = now, loaded = 0;
    if (r > 1.003) now = best, loaded = 0;
  }
  save(&best, argv[2], argv[5]);
  return 0;
}
