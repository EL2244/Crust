// The slices of Files, as the link sees them (include after epoch/layout.h and link/layout.h)
static Slice files_slice(const EShape &e, int s) {
  Slice z = {e.lgR, 16 * e.words, 128, 4 << e.lgm, 1, 0, 32, 5, 32 * s, 0};
  z.seed[0] = 1;
  return z;
}
static void files_fd(const EShape &e, u32 *fd) {
  int x[12] = {0x6b6e696c, e.lgR, 16 * e.words, 128, 4 << e.lgm, 1, 32};
  b3(fd, 32, x, sizeof x);
}
