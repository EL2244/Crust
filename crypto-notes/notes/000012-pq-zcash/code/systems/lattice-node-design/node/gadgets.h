// gadgets on the API (included in both namespaces)
static W hash(int g, const W* x, int n, W* o4 = 0) {
  W s[5] = {Z0, Z0, Z0, Z0, cst(tagF(TAGS[g]))};
  for (int b = 0; b < n; b += 4) {
    for (int i = 0; i < 4 && b + i < n; i++) s[i] = s[i] + x[b + i];
    perm5(s, b + 4 < n ? 5 : o4 ? 4 : 1);
  }
  if (o4)
    for (int i = 0; i < 4; i++) o4[i] = s[i];
  return s[0];
}
static W hash(int g, std::initializer_list<W> x) { return hash(g, x.begin(), x.size()); }
static W sel(W b, W x, W y) { return y + b * (x - y); }  // b?x:y
static W hadd(int J, int i, W y) { return H(J, i) + y; }  // y is wired before the header word
static W hsub(int J, int i, W y) { return H(J, i) - y; }
static W bsum(const W* b, int n) {
  W s = b[n - 1];
  for (int i = n - 2; i >= 0; i--) s = dbl(s, b[i]);
  return s;
}
static void bits_(int l, W e, int n, W* b) {
  F c = can(e.v());
  for (int i = 0; i < n; i++) b[i] = bit(c.l[i >> 6] >> (i & 63) & 1);
  must_(l, Z0, Z0, e - bsum(b, n));
}  // n<=253 single bits
static void nz_(int l, W g, W x) { must_(l, x, nw(g.v() * inv(x.v())), g); }  // g=1 => x!=0
#ifdef STAMPRULE
static W sgap(W s, int J, W g) { return s - stc(J) - g; }  // st-st_J-g
#endif
#ifndef BITS
#define BITS(e, n, b) bits_(__LINE__, e, n, b)
#define NZ_(g, x) nz_(__LINE__, g, x)
#define EQH(J, i, e) EQ(hsub(J, i, e), Z0)
#define IFEQ(g, a, b) MUST(g, (a) - (b), Z0)
#endif
