// The shape of a link: cubes, addresses of the committed words, and the order of the wallet's words.
#pragma once
#include "build.h"
#include "shape.h"
static inline int lg2(long n) {
  int k = 0;
  while (1L << k < n) k++;
  return k;
}
enum { RATE0 = 1 }; // lg of the inverse rate at level 0
struct Layout {
  Slice s;
  int pn, a, jb, b, nx, nf, nd, nz, lp, lj, groups, lk, vars, rows1, row2, ne;
  long oT, oS; // word addresses of the rows T and of the small limbs; the packing digits start at 0
  OpenShape open;
  Layout(const Slice &s) : s(s), pn(s.pn), a(s.a), jb(s.a - 11) {
    int w = 11 - lg2(s.G);
    lp = s.sparse ? pn + w - 4 : lg2(s.per), lj = s.sparse ? 0 : pn - lp;
    b = s.sparse ? lp : lp + 7, nz = s.sparse ? 8 : 15;
    nx = s.sparse ? pn + w : 11, nf = s.sparse ? lg2(s.G) : pn, nd = s.sparse ? a + 3 - nf : a;
    groups = (s.np + s.k - 1) / s.k, ne = 8 + (1 << jb), lk = pn + 16;
    long h = 7L << (pn + 18), t = 1L << (a + b), m = 1L << (pn + 13);
    oT = (h + t - 1) & -t;
    oS = oT >= h + m ? h : (oT + t + m - 1) & -m;
    long e = oS > oT ? oS + m : oT + t;
    row2 = rows1 = (e + (1L << lk) - 1) >> lk;
    vars = lk + lg2(row2 + 1);
    open = open_shape(vars, lk, RATE0);
    if (pn < 3 || pn > 5 || nx < 9 || jb < 0 || jb > pn + 1 || a + b > 25 || s.np > 1 << pn || !s.sparse && (a > 15 || s.np != 1 << pn)) abort();
  }
  // challenges for the wallet: seed (2), zeta, eta_1, eta_2, xi, the point of the public table (21), and for the sparse
  // code the position, row and two points in z; then the values that the wallet computes
  int points() const { return 27 + (s.sparse ? 2 * a + 3 + 15 : 0); }
  int values() const { return ne + groups + 2 + (s.sparse ? 2 : 0); }
  int quotient() const { return (126 * (std::max(pn + 28, a + b + 7) + 1) - 127) / 128 + 1; }
};
enum { G_PHI = 2, G_ZETA = 7, G_XI = 5, G_THETA = 6 };
static const int W_DIGIT[3] = {0, 2, 9}, W_REST[3] = {0, 4, 11}; // lg of the weights of three limbs
