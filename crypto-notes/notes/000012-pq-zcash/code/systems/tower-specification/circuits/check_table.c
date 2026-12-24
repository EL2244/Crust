/* check_table CIRCUIT TABLES : tests each table against the rows of the circuit file and the constraints within blocks. */
#include "rows.h"

int main(int argc, char **argv) {
  if (argc < 3) return fprintf(stderr, "check_table CIRCUIT TABLES\n"), 2;
  circuit c = read_circuit(argv[1]);
  long n, refused = 0;
  u64 *tables = read_words(argv[2], &n), size = c.blocks * c.words;
  for (u64 i = 0; i < n / size; i++) {
    long bad = faults_in(&c, tables + i * size);
    if (bad) printf("table %lu: %ld false constraints\n", (unsigned long)i, bad), refused++;
  }
  printf("%lu tables, %ld refused\n", (unsigned long)(n / size), refused);
  return refused != 0;
}
