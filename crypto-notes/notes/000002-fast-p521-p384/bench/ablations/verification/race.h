/* What the programs of this directory share on top of ../turns.h: calls that check their results and take their inputs
 * in turn, and the list of backends. Include this file first. */
#include "../turns.h"
#include "fastp.h"

typedef int timed(int i, long with); /* makes call number i, and returns 0 if its result is the expected one */
static struct form {
  const char *comparison, *name, *base, *how;
  timed *call;
  long with;
  int per; /* results of one call */
  turn_t *turn;
} forms[MOST_TURNS];
static int entered;

static void enter_form(const char *comparison, const char *name, const char *base, timed *call, long with, int per, const char *how) {
  if (entered == MOST_TURNS) abort();
  forms[entered++] = (struct form){comparison, name, base, how, call, with, per, 0};
}

static void call_form(void *form) {
  static int next;
  const struct form *f = form;
  if (f->call(next++, f->with)) fprintf(stderr, "%s, %s: wrong result\n", f->comparison, f->name), exit(1);
}

/* try_forms makes n calls of each form that has been entered, and forgets them. */
static void try_forms(int n) {
  for (; entered > 0; entered--)
    for (int i = 0; i < n; i++) call_form(&forms[entered - 1]);
}

/* race times them, in blocks of about 3 ms, and forgets them. */
static void race(int bits, const char *backend, unsigned cpu) {
  for (struct form *f = forms; f < forms + entered; f++) {
    struct timespec a, b;
    turn_t *t = f->turn = turn(f->comparison, bits, backend, f->comparison, f->name, 0, call_form, f);
    clock_gettime(CLOCK_MONOTONIC, &a);
    call_form(f), call_form(f);
    clock_gettime(CLOCK_MONOTONIC, &b);
    t->calls = 1 + (int)(6e6 / ((double)(b.tv_sec - a.tv_sec) * 1e9 + (double)(b.tv_nsec - a.tv_nsec)));
    t->units = f->per, t->settle = 2000; /* wide code of the form before may have lowered the clock */
    snprintf(t->how, sizeof t->how, "%s; cpu %u", f->how, cpu);
  }
  for (struct form *f = forms, *b; f < forms + entered; f->turn->base = b->turn, f++)
    for (b = forms; strcmp(b->name, f->base); b++)
      if (b == forms + entered - 1) fprintf(stderr, "no form %s\n", f->base), exit(1);
  turns();
  entered = 0;
}

/* start_race is the head of main. It returns 1 for "test" and 0 for "time". */
static int start_race(int argc, char **argv) {
  const char *what = argc > 1 ? argv[1] : "";
  if (strcmp(what, "test") && strcmp(what, "time")) fprintf(stderr, "usage: %s test|time\n", argv[0]), exit(2);
  srandom(what[1] == 'e' ? 1 : (unsigned)now());
  return what[1] == 'e';
}

/* backends lists the CPU feature words to time: the detected one (with BITS from the environment added), under which
 * routines may run, and then each backend of this processor without routines. ONLY names one of them. */
typedef struct { const char *name; unsigned cpu; } backend;
static int backends(backend *list) {
  unsigned all = fastp_cpu() | (getenv("BITS") ? (unsigned)atoi(getenv("BITS")) : 0), plain = all & ~(unsigned)FASTP_TUNED;
  const struct { const char *name; unsigned needs, cpu; } known[] = {
      {"detected", 0, all},
#ifdef __x86_64__
      {"ifma", FASTP_IFMA, plain},
      {"ifma128", FASTP_IFMA, plain | FASTP_NARROW},
      {"avx2", FASTP_MULX, FASTP_MULX | FASTP_AVX2},
      {"mulx", FASTP_MULX, FASTP_MULX},
#else
      {"sve", FASTP_SVE2, plain},
      {"words", FASTP_DIT, (plain & ~(unsigned)FASTP_SVE2) | FASTP_PAIRS}, /* on P-521, neon with more in general registers */
      {"neon", FASTP_A64, plain & ~(unsigned)(FASTP_SVE2 | FASTP_PAIRS)},
#endif
      {"portable", 0, all & (FASTP_DIT | FASTP_SB)}};
  int n = 0;
  for (size_t i = 0; i < sizeof known / sizeof *known; i++)
    if ((all & known[i].needs) == known[i].needs && (!getenv("ONLY") || !strcmp(getenv("ONLY"), known[i].name)))
      list[n++] = (backend){known[i].name, known[i].cpu};
  if (!n) fprintf(stderr, "no backend %s here\n", getenv("ONLY")), exit(2);
  return n;
}
