/* The loops that forms.py writes: each is tested against its rule, then the cycles of a step are printed. Loops of whole batches
 * (batch_*) are only timed; time.c tests the orders that are kept. */
#define _GNU_SOURCE
#include "cycles.h"

typedef void steps(uint64_t sixes, uint64_t *words);
#define X(name) extern steps name;
#include "steps.h"
#undef X
#define X(name) {#name, name},
static const struct { const char *name; steps *run; } forms[] = {
#include "steps.h"
};

/* The rules of chapter 7. */
static void rule(int three, int j, int64_t *c, int64_t *f, int64_t *g) {
  int64_t s = three ? (j % 3 == 2 ? 1 : -1) : (*c < 0 ? 1 : -1), a = three ? j % 3 != 0 : 1, old = *g;
  if (old & 1) *g = (old + s * *f) / 2; else *g = old / 2;
  if ((old & 1) && *c >= 0) *f = old, *c = -*c; else *c += a;
}
static int64_t counted(char form, uint64_t w) { return form == 'b' ? 128 - (int64_t)(w & 255) : form == 'w' ? (int64_t)(uint32_t)w - (1LL << 31) : (int64_t)w; }

static uint64_t words[512] __attribute__((aligned(64)));
static void many_steps(void *x) { words[0] = random_word() << 6 | 64, words[1] = random_word() << 7, (*(steps **)x)(400, words); }
static void batches(void *x) { (*(steps **)x)(20, words); }

int main(void) {
  for (int i = 0; i < 512; i++) words[i] = random_word();
  for (unsigned i = 0; i < sizeof forms / sizeof *forms; i++) {
    steps *run = forms[i].run;
    char form = forms[i].name[0];
    if (form == 'b' && forms[i].name[1] == 'a') {
      printf("%.2f\n", cycles(batches, &run, 201) / 20);
      continue;
    }
    int wrong[2] = {0}; /* against its rule, and as a control against the other one */
    for (int k = 0; k < 4000; k++) {
      int64_t f = (int64_t)random_word() >> 10 | 1, g = (int64_t)random_word() >> (10 + k % 54), c = 0, n = 1 + k % 10;
      if (k % 7 == 0) g = (int64_t)((uint64_t)g << 40) >> 10; /* low zeros raise the counter */
      uint64_t w[3] = {(uint64_t)f << 6, (uint64_t)g << 7};
      forms[i].run(n, w);
      for (int j = 0; j < 6 * n; j++) rule((form == 'w' || form == 'b') != k / 2000, j, &c, &f, &g);
      wrong[k / 2000] += (int64_t)w[0] != 64 * f || (int64_t)w[1] >> 1 != 64 * g || counted(form, w[2]) != c;
    }
    if (wrong[0] || !wrong[1]) return fprintf(stderr, "%s is wrong, or its control is not\n", forms[i].name), 1;
    printf("%.3f\n", cycles(many_steps, &run, 201) / 2400);
  }
  return 0;
}
