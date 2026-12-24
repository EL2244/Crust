// box-check dir m hc bytes: tests the rows and the record that epoch wrote with the code of the box
#include "../../private-batch-lookup/box/files.h"
int main(int c, char **v) {
  char s[999];
  static u64 h[1 << 20];
  sprintf(s, "%s/files.clear", v[1]);
  fread(h, 8, 1 << 20, fopen(s, "rb"));
  memcpy(PID, h + 2, 32);
  File f = shape(h[0], atoi(v[2]), 2, 256, 128);
  f.hc = atoi(v[3]), f.nc = (f.s >> 2 * f.hc) + 1, f.L = atoi(v[4]), f.cap = (u8 *)(h + 14);
  u8 *x = malloc(f.L), r[32];
  sprintf(s, "%s/files", v[1]);
  FILE *g = fopen(s, "rb");
  long ok = 0;
  for (long i = 0; i < f.R && fread(x, 1, f.L, g) == f.L; i++) ok += fchk(&f, i, x);
  record(&f, h + 6, h[1], r);
  printf("the box accepts %ld of %ld rows; records %s\n", ok, f.R, memcmp(r, h + 10, 32) ? "differ" : "agree");
  return ok != f.R || memcmp(r, h + 10, 32);
}
