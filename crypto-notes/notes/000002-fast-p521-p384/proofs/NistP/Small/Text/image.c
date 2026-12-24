/* image BITS prints the words of a curve for the portable code: those before the tables of G, then the tables. */
#include "comb.h"
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  static fastp_curve storage; static fastp_work w;
  const curve *c = (const curve *)&storage;
  fastp_init(&storage, &w, atoi(argv[argc - 1]), 0);
  size_t head = offsetof(curve, store) / 8 + c->base[PUBLIC], end = offsetof(curve, store) / 8 + c->base[SECRET] + c->shapes[SECRET].at[c->shapes[SECRET].count + 1];
  for (size_t i = 0; i < end; i++) printf("%llx%s", (unsigned long long)storage.opaque[i], i + 1 == head || i + 1 == end ? "\n" : " ");
}
