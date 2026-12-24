/* faults NAME INPUT.. : plants faults in one honest witness of the circuit NAME.circ, NAME.wit; one input file for each part, in which the part's words come first.
   1. Flips a bit of each input in turn and fills the table again. A changed table is also tested against the rows if the filler accepts it or if the input's index is a multiple of 64.
   2. Flips a bit of each word of the table in turn, and tests the constraints that read it. */
#include <string.h>
#include "rows.h"

int main(int argc, char **argv) {
  char name[999];
  circuit c = read_circuit(strcat(strcpy(name, argv[1]), ".circ"));
  wc_program *p = wc_load(strcat(strcpy(name, argv[1]), ".wit"));
  u64 *x[64], size = c.blocks * c.words, *values = malloc(8 * p->values), *table = malloc(8 * size), *other = malloc(8 * size);
  long n, tested = 0, differ = 0;
  if (argc != 2 + (int)p->parts) return fprintf(stderr, "faults NAME INPUT..\n"), 2;
  for (u64 k = 0; k < p->parts; k++) x[k] = read_words(argv[2 + k], &n);
  if (wc_fill(p, (const u64 *const *)x, values, table, 0) || faults_in(&c, table)) return puts("the witness is false"), 1;
  for (u64 k = 0; k < p->parts; k++) {
    long refused = 0, moved = 0, free_ = 0, unread = 0;
    for (u64 i = 0; i < p->inputs[k]; i++) {
      x[k][i] ^= 1;
      long bad = wc_fill(p, (const u64 *const *)x, values, other, 0);
      x[k][i] ^= 1;
      if (bad) refused++;
      else if (memcmp(table + COL_ITEM - W_T, other + COL_ITEM - W_T, 32)) moved++;
      else if (memcmp(table, other, 8 * size)) free_++;
      else unread++;
      int same = !memcmp(table, other, 8 * size); /* a port that the two parts give differently is stored once */
      if (!same && (i % 64 == 0 || !bad)) tested++, differ += !bad != !faults_in(&c, other);
    }
    printf("part %lu: %lu inputs; refused %ld, true for another item %ld, true for the same item %ld, not read %ld\n", (unsigned long)k + 1, (unsigned long)p->inputs[k], refused, moved, free_, unread);
  }
  printf("filler and constraints differ on %ld of %ld tables\n", differ, tested);
  /* the rows that read each word */
  uint32_t *count = calloc(size + 1, 4);
  row_id r, *readers = 0;
  for (int pass = 0; pass < 2; pass++) {
    EACH_ROW(&c, r)
      for (int s = 0; s < 32; s++) {
        if (r.kind != (s < 3 ? 0u : s == 3 ? 1u : s == 8 || s >= 16 ? 2u : 3u)) continue;
        const u64 *m = c.list[32 * r.plain + s], *e = m + 2 + m[0];
        for (u64 i = r.row ? m[1 + r.row] : 0; i < m[2 + r.row]; i++) {
          u64 w = place(&c, e[4 * i], r.lane);
          if (pass) readers[--count[w]] = r; else count[w]++;
        }
      }
    if (!pass) { for (u64 w = 0; w < size; w++) count[w + 1] += count[w]; readers = malloc(sizeof r * count[size]); }
  }
  long accepted = 0, read = 0;
  for (u64 w = 0; w < size; w++) {
    table[w] ^= 1;
    int ok = wc_block_holds(table + w / c.words * c.words);
    for (u64 i = count[w]; ok && i < count[w + 1]; i++) ok = row_holds(&c, table, readers[i]);
    table[w] ^= 1;
    accepted += ok, read += ok && count[w] < count[w + 1];
  }
  printf("table: %lu words; a flip is accepted in %ld, of which rows read %ld\n", (unsigned long)size, accepted, read);
  return differ != 0;
}
