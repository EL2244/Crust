// The slices of a window's tables, as the link sees them (include after shape.h and link/layout.h)
static Slice slice(int t, int s) {
  const Table &T = SH.t[t];
  int L = 16 * T.words, G = t == BODIES ? 4 : t == WORDS ? 8 : T.lgR < 14 ? 64 : 128, np = G * L / 2048 / T.slices;
  Slice z = {T.lgR, L, G, 4, t == TAGS, 0, np, lgc(np), 0, t == TAGS ? 0 : L / 2048 / T.slices};
  z.first = s * (t == TAGS ? slicew(T) : z.per);
  z.seed[0] = 1; // the seed of the masks in the parameter set
  return z;
}
static void link_fd(int t, u32 *fd) { // the format of a link: its shape
  Slice z = slice(t, 0);
  int x[12] = {0x6b6e696c, z.a, z.L, z.G, z.k, z.sparse, z.np, z.per};
  b3(fd, 32, x, sizeof x);
}
// words that a verifier of links exports for each: digest (2), rows, export, digest of the wallet's words (2), point
static int linkwords(int t) { return 6 + point(SH.t[t]); }
