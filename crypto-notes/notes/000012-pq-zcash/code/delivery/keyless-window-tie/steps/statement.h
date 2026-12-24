// What server and wallet both derive: the slices of this window, the links' statements and F's public input
static W RECORD; // digest of the release's record
static Slice slice_at(const Clear &c, int t, int s) {
  Slice z = slice(t, s);
  z.R = c.R[t], z.seg = 15 * t + (c.h0 >> 9) % 15;
  struct { W salt; long t, lg, L, G; } q = {salt(c), t, z.a, z.L, z.G};
  W o = oracle("code", &q, sizeof q);
  memcpy(z.salt, &o, 32);
  return z;
}
static long hintbytes(int t) { return 4L * 2048 * Layout(slice(t, 0)).groups; }
static W linkdigest(const Clear &c, int t, int s, const u32 *hint) {
  Slice z = slice_at(c, t, s);
  struct { W record, salt, hints; L2 cap; long R, seg, t, s; } q = {RECORD, salt(c), oracle("hints", hint, hintbytes(t)), capdigest(c, t), z.R, z.seg, t, s};
  return oracle("link", &q, sizeof q);
}
// words[t][s]: the digest of a link's statement, then that of its points and values
static L2 statement(const Clear &c, const Digests &p, const LV words[3][2], LV *aux) {
  LV x{GA, D1, D2, D3, KW[0], KW[1], KN[0], KN[1], HE, c.lists.a, c.lists.b};
  u128 par = c.h0 >> 12 & 1;
  LV y{surplusproduct(c), c.x0.a, c.x0.b, c.x.a, c.x.b, par | (par ^ HE.v != 0) << 1, c.end, p.bounds[0], p.bounds[1]};
  x.insert(x.end(), y.begin(), y.end());
  R(t, 3) x.insert(x.end(), p.cap[t].begin(), p.cap[t].end());
  x.insert(x.end(), p.filter.begin(), p.filter.end());
  R(t, 3) x.push_back((u128)c.R[t]), y.push_back((u128)c.R[t]);
  R(t, 3) R(s, SH.t[t].slices) x.insert(x.end(), words[t][s].begin(), words[t][s].end());
  if (aux) *aux = y;
  return chain(cFOLD, x);
}
static u8 *mapped(const string &n, long *z, int wr) {
  int f = open(n.c_str(), wr ? O_RDWR : O_RDONLY);
  if (f < 0) return 0;
  void *p = mmap(0, *z = lseek(f, 0, 2), wr ? 3 : 1, MAP_SHARED, f, 0);
  close(f);
  return p == MAP_FAILED ? 0 : (u8 *)p;
}
static const char *TABLE[3] = {"bodies", "words", "tags"};
