/* Anneals the order of the steps in one iteration of Keccak rounds (names in gen/rounds_a64.py), and the choice between SHA-3 and other
 * instructions, timing each candidate on this core: 24 iterations, two per loop body, with registers allocated as in the generator.
 *
 *   make build/search_rounds
 *   build/search_rounds PAIR PER FREE SECONDS HEAT START OUT
 *
 * FREE contains s if the choice of instructions may change, and + if steps may move into the previous iteration. HEAT is in cycles.
 * Each line of OUT is faster than the previous one; it lists the steps and, after a slash, the register of each result. */
#if defined(__aarch64__)
#include <ctype.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>

#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#define writable(yes) pthread_jit_write_protect_np(!(yes))
#define fresh(from, to) sys_icache_invalidate(from, (char *)(to) - (char *)(from))
#else
#define MAP_JIT 0
#define writable(yes)
#define fresh(from, to) __builtin___clear_cache((char *)(from), (char *)(to))
#endif

extern uint32_t enter[] __asm__("search_enter"); /* 16 instructions before the loop, 12 after it */
__asm__(".text\n.p2align 2\n.globl search_enter\nsearch_enter:\nsub sp,sp,192\nstr x0,[sp,8]\n"
        "stp x19,x20,[sp,16]\nstp x21,x22,[sp,32]\nstp x23,x24,[sp,48]\nstp x25,x26,[sp,64]\nstp x27,x28,[sp,80]\nstp x29,x30,[sp,96]\n"
        "stp d8,d9,[sp,112]\nstp d10,d11,[sp,128]\nstp d12,d13,[sp,144]\nstp d14,d15,[sp,160]\nnop\nnop\nnop\nnop\n"
        "ldp x19,x20,[sp,16]\nldp x21,x22,[sp,32]\nldp x23,x24,[sp,48]\nldp x25,x26,[sp,64]\nldp x27,x28,[sp,80]\nldp x29,x30,[sp,96]\n"
        "ldp d8,d9,[sp,112]\nldp d10,d11,[sp,128]\nldp d12,d13,[sp,144]\nldp d14,d15,[sp,160]\nadd sp,sp,192\nret\n");

typedef struct { int words, stage, step, p; } name;
typedef struct { int n; name at[512]; } order;
enum { A = 0, B = 25, E = 50, L = 75, N = 100, ADDED = 125, C = 150, D = 155, T = 160, U = 165, S0 = 170, S1 = 175, Z = 180, K, Q, PARKED, FETCHED, KEYS };
enum { NONE = -1, SP = -2, ROWS = 24, CALLS = 16
#ifdef __APPLE__
  * 8 /* the clock is coarse */
#endif
 };
static int pair, per, rotates, once, words_in_row, target[25], has[2][8][KEYS], pointer[4], more;
static int mark, mark_of[4096], kept[8192]; /* a result is identified by its step and iteration, and keeps its previous register if possible */
static int values, count, kind_of[4096], until[4096], reg[4096];
static struct { uint32_t bits; int out, in[3]; } code[2048]; /* registers at bit 0 (out or in[0]), then 5, 16, 10 */
static uint64_t table[ROWS * 8];
static uint32_t *text;
static double cycle;

static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return t.tv_sec * 1e9 + t.tv_nsec; }
static double chance(void) { return (random() + 1.) / 2147483649.; }
static int value(int kind) { mark_of[values] = mark++, kind_of[values] = kind, until[values] = NONE, reg[values] = NONE; return values++; }
static int emit(uint32_t bits, int kind, int a, int b, int c) {
  code[count].bits = bits, code[count].in[0] = a, code[count].in[1] = b, code[count].in[2] = c;
  return code[count++].out = kind == NONE ? NONE : value(kind);
}

#define NEED(v) do { if ((v) == NONE) return 0; } while (0)
#define GET(v, key) int v = h[key]; NEED(v)
static int run(const order *o, int t, int early, int row, int moves) {
  memset(pointer, NONE, sizeof pointer);
  for (const name *s = o->at; s < o->at + o->n; s++) {
    int w = s->words, p = s->p, x = p % 5, y = p - x, span = w ? per : 1, folds = w && !rotates;
    if (early && s->stage < span) continue;
    int *h = has[w][span * t + s->stage], *later = h + KEYS;
    static const char steps[] = "sDadRelnopkjQmXSirP";
    mark = 2 * ((t & 1) + 2 * (p + 25 * (strchr(steps, s->step) - steps + 20 * (w ? 1 + s->stage % per : 0))));
    uint32_t eor = folds ? 0xcac01c00 : w ? 0xca000000 : 0x6e201c00, bic = folds ? 0x8ae01c00 : w ? 0x8a200000 : 0x4e601c00;
    int *result = p ? later + A + p : h + Z;
    switch (s->step) {
    case 's': case 'S': {
      GET(a, A + p);
      int u = h[S0 + x], v = h[S1 + x], all = 1;
      if (s->step == 's' && u != NONE) h[S0 + x] = v == NONE ? emit(eor, w, u, a, NONE) : emit(0xce000000, w, u, v, a), h[S1 + x] = NONE;
      else if (v != NONE) return 0;
      else h[(u == NONE ? S0 : S1) + x] = a;
      h[ADDED + p] = SP;
      for (int q = x; q < 25; q += 5) all &= h[ADDED + q] == SP;
      if (all && h[S1 + x] == NONE) h[C + x] = h[S0 + x], h[S0 + x] = NONE;
      break; }
    case 'D': { GET(l, C + (p + 4) % 5); GET(r, C + (p + 1) % 5); h[D + p] = emit(0xce608c00, w, l, r, NONE); break; }
    case 'a': { GET(r, C + (p + 1) % 5); h[(w ? U : T) + p] = emit(w ? 0x93c01c00 : 0x4ee08400, w, r, r, NONE); break; }
    case 'i': { GET(u, T + p); GET(r, C + (p + 1) % 5); emit(0x6f414400, NONE, u, r, NONE); h[U + p] = u; break; }
    case 'd': { GET(l, C + (p + 4) % 5); GET(r, folds ? C + (p + 1) % 5 : U + p); h[D + p] = emit(eor, w, l, r, NONE); break; }
    case 'R': { GET(a, A + p); GET(d, D + x); h[B + target[p]] = emit(0xce801c00, w, a, d, NONE); break; }
    case 'e': {
      GET(a, h[PARKED] == p + 100 ? Q : A + p); GET(d, D + x);
      h[folds || !p ? B + target[p] : E + p] = emit(eor, w, d, a, NONE);
      break; }
    case 'l': { GET(e, E + p); h[w ? B + target[p] : L + p] = w ? emit(0x93c01c00, w, e, e, NONE) : emit(0x4f475400, w, e, NONE, NONE); break; }
    case 'r': { GET(l, L + p); GET(e, E + p); emit(0x6f474400, NONE, l, e, NONE); h[B + target[p]] = l; break; }
    case 'n': { GET(b, B + p); GET(u, B + y + (x + 1) % 5); GET(v, B + y + (x + 2) % 5); h[N + p] = emit(bic, w, v, u, NONE); break; }
    case 'o': { GET(b, B + p); GET(n, N + p); *result = emit(eor, w, b, n, NONE); break; }
    case 'X': {
      GET(b, B + p); GET(u, B + y + (x + 1) % 5); GET(v, B + y + (x + 2) % 5);
      *result = emit(0xce200000, w, b, v, u);
      break; }
    case 'p': pointer[p] = emit(0xf9400400, 1, SP, NONE, NONE); break;
    case 'k': NEED(pointer[p]); h[K] = emit((w ? 0xf9400000 | row << 10 : 0x3dc00000u | row / 2 << 10), w, pointer[p], NONE, NONE); break;
    case 'j': { GET(z, Z); GET(k, K); later[A] = emit(eor, w, z, k, NONE); break; }
    case 'P': {
      GET(a, A + p);
      if (h[B + target[p]] != NONE || (h != has[w][0] && h[FETCHED - KEYS] == NONE)) return 0;
      emit(0xf9000000, NONE, a, SP, NONE), h[PARKED] = p + 100;
      break; }
    case 'Q': NEED(h[PARKED]); h[Q] = emit(0xf9400000, 1, SP, NONE, NONE), h[FETCHED] = SP; break;
    case 'm':
      for (int i = 0; i <= p; i++) NEED(pointer[i]);
      if (moves) {
        more = emit(0xf9400000 | (row + words_in_row - 1) << 10, 1, pointer[p], NONE, NONE);
        emit(0xf9000400, NONE, emit(0x91000000 | 8 * (row + words_in_row) << 10, 1, pointer[p], NONE, NONE), SP, NONE);
      }
    }
  }
  return 1;
}

/* Register allocation, as done by take_registers and close in the generator. */
static int name_registers(int first, int held[2][8][KEYS]) {
  static int place[2][2048], at[2][2048];
  int pool[2][32], size[2] = {0, 0}, home[2][32], places[2] = {0, 0}, queue[2][4096], head[2] = {0, 0}, tail[2] = {0, 0}, wanted[128][2], n = 0;
  for (int r = 0; r < 32; r++) {
    pool[0][size[0]++] = r;
    if (per ? r < 31 && r != 18 : r > 7 && r < 11) pool[1][size[1]++] = r;
  }
  int left[2] = {size[0], size[1]};
  for (int i = first; i < count; i++)
    for (int j = 0; j < 3; j++)
      if (code[i].in[j] >= 0) until[code[i].in[j]] = i;
  for (int w = 0; w < 2; w++)
    for (int r = 0; r < 2; r++)
      for (int k = 0; k < KEYS; k++) {
        int v = k == PARKED ? NONE : held[w][r][k];
        if (v < 0 || until[v] == NONE || reg[v] != NONE) continue;
        if (!left[w]) return 0;
        reg[v] = SP, wanted[n][0] = has[w][r + (2 - once) * (w ? per : 1)][k], wanted[n++][1] = v;
      }
  for (int pass = 0; pass < 2; pass++)
    for (int i = 0; i < n; i++) {
      int v = wanted[i][1], w = kind_of[v], j = left[w] - 1;
      if (reg[v] != SP) continue;
      while (!pass && j >= 0 && pool[w][j] != kept[mark_of[wanted[i][0]]]) j--;
      if (j < 0 && pass) return 0;
      if (j >= 0) reg[v] = pool[w][j], pool[w][j] = pool[w][--left[w]], pool[w][left[w]] = reg[v];
    }
  for (int i = 0; i < n; i++) until[wanted[i][0]] = count, wanted[i][1] = reg[wanted[i][1]];
  until[more] = count;
  for (int w = 0; w < 2; w++)
    for (int i = 0; i < left[w]; i++) queue[w][tail[w]++] = pool[w][i];
  for (int i = first; i < count; i++) {
    for (int j = 0; j < 3; j++) {
      int v = code[i].in[j];
      if (v >= 0 && until[v] == i) queue[kind_of[v]][tail[kind_of[v]]++] = reg[v], until[v] = NONE;
    }
    int v = code[i].out, w = v < 0 ? 0 : kind_of[v], free = 0;
    if (v < 0) continue;
    if (head[w] == tail[w]) return 0;
    for (int j = head[w]; j < tail[w]; j++) free |= 1u << queue[w][j];
    if (free & (free - 1)) at[w][places[w]] = i, place[w][places[w]++] = free;
    for (int j = head[w]; j < tail[w]; j++)
      if (queue[w][j] == kept[mark_of[v]]) queue[w][j] = queue[w][head[w]], queue[w][head[w]] = kept[mark_of[v]];
    reg[v] = queue[w][head[w]++];
  }
  for (int w = 0; w < 2; w++) {
    unsigned ends = 0, starts = 0, rest = 0;
    for (int r = 0; r < 32; r++) home[w][r] = r;
    for (int i = 0; i < n; i++)
      if (kind_of[wanted[i][0]] == w) home[w][reg[wanted[i][0]]] = wanted[i][1], ends |= 1u << reg[wanted[i][0]], starts |= 1u << wanted[i][1];
    for (int i = 0, j = 0; i < size[w]; i++) {
      if (ends >> pool[w][i] & 1) continue;
      while (starts >> pool[w][j] & 1) j++;
      home[w][pool[w][i]] = pool[w][j++], rest |= 1u << pool[w][i];
    }
    if (rest & (rest - 1)) at[w][places[w]] = count, place[w][places[w]++] = rest;
    int *to = home[w], *in = place[w], m = places[w], done[4096][3], exchanges = 0, wrong = 1;
#define EXCHANGE(i, a, b) do {                                                           \
      int t_ = to[a]; to[a] = to[b], to[b] = t_;                                         \
      if (exchanges == 4096) return 0;                                                   \
      done[exchanges][0] = at[w][i], done[exchanges][1] = a, done[exchanges++][2] = b;   \
      for (int j_ = i + 1; j_ < m; j_++)                                                 \
        if ((in[j_] >> a ^ in[j_] >> b) & 1) in[j_] ^= 1u << a | 1u << b;                \
    } while (0)
    for (int tries = 0; wrong; tries++) {
      if (tries == 100) return 0;
      unsigned ring[32];
      for (int k = 0, from = random() % (m + 1), fresh = 1; k < m; k++) {
        int i = (from + 7919 * k) % m;
        for (unsigned a = 0, seen = 0; fresh && a < 32; a++) {
          unsigned all = 1u << a;
          if (seen & all) continue;
          for (int r = to[a]; r != (int)a; r = to[r]) all |= 1u << r;
          for (unsigned set = all; set; set &= set - 1) ring[__builtin_ctz(set)] = all & ~(set & -set);
          seen |= all;
        }
        fresh = 0;
        for (unsigned set = in[i]; set && !fresh; set &= set - 1) {
          int a = __builtin_ctz(set);
          if (ring[a] & in[i]) { int b = __builtin_ctz(ring[a] & in[i]); EXCHANGE(i, a, b); fresh = 1, k--; }
        }
      }
      wrong = 0;
      for (int r = 0; r < 32; r++) wrong |= to[r] != r;
      for (int k = 0; wrong && m && k < 1 + tries % 3; k++) {
        int i = random() % m, a, b;
        do a = random() % 32; while (!(in[i] >> a & 1));
        do b = random() % 32; while (!(in[i] >> b & 1) || a == b);
        EXCHANGE(i, a, b);
      }
    }
    for (int e = 0; e < exchanges; e++)
      for (int i = done[e][0]; i < count; i++) {
        int v = code[i].out;
        if (v >= 0 && kind_of[v] == w && (reg[v] == done[e][1] || reg[v] == done[e][2])) reg[v] ^= done[e][1] ^ done[e][2];
      }
  }
  return 1;
}

static int first;
static char given[2048];
static void keep(void) {
  for (int i = first; i < count; i++)
    if (code[i].out >= 0) kept[mark_of[code[i].out]] = reg[code[i].out];
}

static double cycles(const order *o, int times) {
  static int held[2][8][KEYS];
  values = count = 0;
  memset(has, NONE, sizeof has);
  for (int p = 0; p < 25; p++) has[0][0][A + p] = value(0), has[1][0][A + p] = value(1);
  if (!run(o, -1, 1, 0, 0)) return 0;
  first = count;
  memcpy(held, has, sizeof has);
  if (!run(o, 0, 0, 0, once) || (!once && !run(o, 1, 0, words_in_row, 1))) return 0;
  for (int i = first, k = 0; given[k]; i++)
    if (code[i].out >= 0) kept[mark_of[code[i].out]] = given[k] - (given[k] > '9' ? 'a' - 10 : '0'), k++;
  given[0] = 0;
  if (!name_registers(first, held)) return 0;
  uint32_t *p = text + 16;
  writable(1);
  for (int i = first; i < count; i++) {
    int shift[] = {0, 5, 16, 10}, k = 0;
    *p = code[i].bits;
    if (code[i].out >= 0) *p |= reg[code[i].out], k++;
    for (int j = 0; j < 3 && code[i].in[j] != NONE; j++) *p |= (code[i].in[j] == SP ? 31 : reg[code[i].in[j]]) << shift[k++];
    p++;
  }
  *p++ = 0xb5000000 | (-(count - first) & 0x7ffff) << 5 | reg[more];
  memcpy(text, enter, 64), memcpy(p, enter + 16, 48);
  writable(0);
  fresh(text, p + 12);
  double best = 1e18;
  for (int i = 0; i < times; i++) {
    double t = now();
    for (int k = 0; k < CALLS; k++) ((void (*)(void *))text)(table);
    if ((t = now() - t) < best) best = t;
  }
  return best / ROWS / CALLS / cycle;
}

static void put(order *o, int i, name s) { memmove(o->at + i + 1, o->at + i, (o->n++ - i) * sizeof s), o->at[i] = s; }
static name take(order *o, int i) { name s = o->at[i]; memmove(o->at + i, o->at + i + 1, (--o->n - i) * sizeof s); return s; }

static void vary(order *o, int choice, int stages) {
  int i = random() % o->n;
  name s = o->at[i];
  double kind = chance();
  const char *forms[] = {"Relr", "Xno", "Daid"};
  if (kind < .1 && choice && !s.words) {
    if (tolower(s.step) == 's') o->at[i].step ^= 32;
    for (int f = 0; f < 3; f++) {
      const char *form = forms[f];
      if (s.step == form[0]) {
        take(o, i);
        for (int k = strlen(form) - 1; k; k--) put(o, i, (name){0, s.stage, form[k], s.p});
      } else if (strchr(form, s.step) && s.p + f) {
        o->at[i].step = form[0];
        for (int k = o->n - 1; k >= 0; k--)
          if (!o->at[k].words && o->at[k].p == s.p && strchr(form + 1, o->at[k].step)) take(o, k);
      }
    }
  } else if (kind < .1 && s.step == 'P') {
    int p = 1 + random() % 24;
    for (int k = o->n - 1; k >= 0; k--)
      if (o->at[k].step == 'Q') take(o, k);
      else if (o->at[k].step == 'P') o->at[k].p = p;
    for (int k = o->n - 1; k >= 0; k--)
      if (o->at[k].words && o->at[k].step == 'e' && o->at[k].p == p) put(o, k, (name){1, o->at[k].stage, 'Q', p});
  } else if (kind < .3) {
    int j = i - 12 + random() % 25;
    if (j >= 0 && j < o->n) o->at[i] = o->at[j], o->at[j] = s;
  } else {
    int j = i + (random() & 1 ? 1 : -1) * (int)(1 - 8 * log(chance())), span = s.words ? per : 1;
    take(o, i);
    if (stages && j < 0 && s.stage == 0 && !strchr("pmkj", s.step)) j += o->n, s.stage = span;
    else if (j > o->n && s.stage == span) j -= o->n, s.stage = 0;
    put(o, j < 0 ? 0 : j > o->n ? o->n : j, s);
  }
}

static void print(FILE *f, const order *o) {
  if (once) fprintf(f, "once ");
  for (const name *s = o->at; s < o->at + o->n; s++) {
    if (s->words) fprintf(f, "%d", s->stage);
    fprintf(f, s->step == 'j' ? "%s%c " : "%s%c%d ", !s->words && s->stage ? "+" : "", s->step, s->p);
  }
  fprintf(f, "/ ");
  for (int i = first; i < count; i++)
    if (code[i].out >= 0) fputc("0123456789abcdefghijklmnopqrstuv"[reg[code[i].out]], f);
  fprintf(f, "\n"), fflush(f);
}

int main(int argc, char **argv) {
  static order current, other;
  char word[16];
  if (argc < 8) return 1;
  pair = atoi(argv[1]), per = atoi(argv[2]), words_in_row = (2 * pair + per + 2) / 2 * 2;
  FILE *in = fopen(argv[6], "r");
  while (fscanf(in, "%15s", word) == 1 && word[0] != '/') {
    if (!strcmp(word, "once") && (once = 1)) continue;
    int w = isdigit(word[0]) != 0, marked = w || word[0] == '+';
    rotates |= w && word[1] == 'l';
    current.at[current.n++] = (name){w, w ? word[0] - '0' : marked, word[marked], atoi(word + marked + 1)};
  }
  if (fscanf(in, "%2047s", given) != 1) given[0] = 0;
  for (int p = 0; p < 25; p++) target[(p % 5 + 3 * (p / 5)) % 5 + 5 * (p % 5)] = p;
  for (int i = 0; i < ROWS; i++) table[(i + 1) * words_in_row - 1] = i + 1 < ROWS;
#ifdef __APPLE__
  pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
#endif
  text = mmap(0, 1 << 16, 7, MAP_PRIVATE | MAP_ANONYMOUS | MAP_JIT, -1, 0);
  cycle = 1e18;
  for (int i = 0; i < 200; i++) {
    double t = now();
    uint64_t x = 1;
    for (int k = 0; k < 1000; k++) __asm__ volatile(".rept 100\nadd %0,%0,%0\n.endr" : "+r"(x));
    if ((t = (now() - t) / 1e5) < cycle) cycle = t;
  }
  double seconds = atof(argv[4]), heat = atof(argv[5]), start = now(), time = 0, done;
  srandom((unsigned)start);
  memset(kept, NONE, sizeof kept);
  while (!time) time = cycles(&current, 50);
  keep();
  double best = time;
  long tried = 0;
  FILE *out = fopen(argv[7], "w");
  print(out, &current);
  while ((done = (now() - start) / 1e9 / seconds) < 1) {
    other = current;
    for (int k = random() % 4 ? 1 : 2; k; k--) vary(&other, !!strchr(argv[3], 's'), !!strchr(argv[3], '+'));
    double t = cycles(&other, 3), limit = time - heat * (1 - done) * (1 - done) * log(chance());
    tried += t > 0;
    if (t > 0 && t < limit) {
      current = other, time = t, keep();
      if (t < best - .02 && (t = cycles(&other, 20)) > 0 && t < best - .02) best = t, print(out, &current);
    }
  }
  printf("%s: %ld candidates, %.2f cycles\n", argv[7], tried, best);
}
#else
#include <stdio.h>
int main(void) { return fputs("search_rounds runs on AArch64 only\n", stderr), 2; }
#endif
