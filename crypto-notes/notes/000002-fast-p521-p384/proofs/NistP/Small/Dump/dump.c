/* Writes what fastp_init makes, and the runs of the comb writers, for each field that can be chosen. */
#include "curve.c"
#include <stdio.h>
static const field *real;
static const uint64_t *base;
static int length(const uint64_t *p) { int i = 0; for (; (p[i] & 255) != END; i++) i += (p[i] & 255) == SCAN || (p[i] & 255) == CHORD || (p[i] & 255) == CHORDBY; return i + 1; }
static void list(const uint64_t *p, int n) { for (int i = 0; i < n; i++) printf(" %llx", (unsigned long long)p[i]); printf("\n"); }
static int logged_run(const uint64_t *p, uint64_t *m, const uint64_t *t, const uint8_t *a, const uint8_t *b, uint8_t *o) {
  printf("run"), list(p, length(p));
  return real->run(p, m, t, a, b, o);
}
static int listing, start_at; /* of the start, only the first copy is listed */
static void residue(uint64_t *m, int e) {
  uint64_t p[2] = {GET | (uint64_t)SLOT * T2 << 16 | (uint64_t)(FIELD_AT + e * real->unit) << 32, END};
  real->run(p, m, 0, 0, 0, 0);
  printf("residue"), list(m + SLOT * T2, 9);
}
static void logged_table(uint64_t *m, vec x, vec n, uint64_t *t, int first, int size, int secret) {
  printf("table %x %x %x %x %x %x %x\n", x.at, n.at, x.n, (int)(t - base), first, size, secret);
  for (int i = 0; i < x.n && listing && (t - base < start_at || !first); i++) residue(m, x.at + i), residue(m, n.at + i);
  real->table(m, x, n, t, first, size, secret);
}
int main(void) {
  static fastp_curve storage; static fastp_work w; static uint64_t tables[1 << 16]; static int seen[64];
  curve *c = (curve *)&storage;
  for (unsigned cpu = 0; cpu < 32768; cpu++) for (int bits = 384; bits <= 521; bits += 137) {
    if (cpu & ~(fastp_cpu() | (fastp_cpu() & FASTP_MULX ? FASTP_AVX2 | FASTP_PACED | FASTP_NARROW : 0)) || seen[choose(bits, cpu)]++) continue;
    fastp_init(&storage, &w, bits, cpu);
    real = field_of(c);
    field f = *real;
    printf("field %s%d\nform %x %x %x %x %x %x\nmade %x\n", f.name, bits, bits, f.entry / 2, f.unit == 1 ? CAPACITY : 1, f.unit, f.entry, f.least, c->made);
    printf("memory %x %x %x %x\n", DIGITS_AT, SCRATCH_AT, FIELD_AT, MEMORY);
    printf("top %x\n", c->shapes[PUBLIC].join);
    printf("b"), list(c->b, 9);
    printf("constants"), list(c->constants, SLOT * CONSTANTS);
    for (int i = 0; i < 4; i++) { /* the last for a peer */
      const shape *s = &c->shapes[i < 3 ? i : SECRET];
      printf("shape %x %x %x %x %x %x", s->columns, s->teeth + !!s->shift, s->count, i ? s->join : 0, s->shift, s->offset);
      for (int j = 0; j <= s->count + (!s->once && (!i || !s->join)); j++) printf(" %x", s->at[j]);
      printf("\n");
    }
    for (int i = 0; i <= SIGN_BY; i++) printf("program"), list(c->store + c->start[i], length(c->store + c->start[i]));
    static fastp_extra more;
    const extra *e = (const extra *)&more;
    fastp_extend(&storage, &more);
    for (int i = 0; i < EXTRA; i++) printf("extra"), list(e->store + e->start[i], length(e->store + e->start[i]));
    { /* what fastp_extend writes behind the stamp: runs of words, and single halves */
      static fastp_extra ones;
      const uint32_t *a = (const uint32_t *)&more, *b = (const uint32_t *)&ones;
      memset(&more, 0, sizeof more), memset(&ones, 255, sizeof ones), fastp_extend(&storage, &more), fastp_extend(&storage, &ones);
      for (int i = 1, n = sizeof more / 8, j; i < n; i = j + 1) {
        for (j = i; j < n && more.opaque[j] == ones.opaque[j]; j++) {}
        if (j > i) printf("more %x", i), list(more.opaque + i, j - i);
        for (int h = 2 * j; h < 2 * j + 2 && j < n; h++) if (a[h] == b[h]) printf("half %x %x\n", h, a[h]);
      }
    }
    if (c->field == KIND_AVX2) printf("program"), list(c->store + c->start[ROUTINE_SUM] - OPEN_WORDS, OPEN_WORDS);
    printf("image"), list(c->store + c->base[SECRET], c->shapes[SECRET].at[c->shapes[SECRET].count + 1]);
    printf("public"), list(c->store + c->base[PUBLIC], c->shapes[PUBLIC].at[c->shapes[PUBLIC].count + 1]);
    f.run = logged_run, f.table = logged_table, fastp_fields[c->field] = &f, base = tables;
    for (int i = 0; i < 4; i++) {
      static const uint8_t seed[32] = {1};
      printf("comb\n");
      memory *m = memory_of(c, &w);
      hex(SLOT_AT(m, T0), parameters[bits == 521][3]), hex(SLOT_AT(m, T1), parameters[bits == 521][4]);
      listing = i < ONCE, start_at = c->shapes[i % 3].at[c->shapes[i % 3].count];
      comb_of(c, m, &c->shapes[i < 3 ? i : SECRET], tables, i < ONCE ? 0 : seed);
    }
    fastp_fields[c->field] = real;
  }
}
