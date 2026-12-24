// Levels of the opening (Lemma 6). Level l holds 2^mu polynomials of 2^lk coefficients on 2^(lk + lr) points and opens t
// columns, in groups of 2^g for the bits g of t, each group on 2^g equal strata. The last fold leaves 2^kf coefficients.
#pragma once
struct OpenShape {
  int n, mu[6], lk[6], lr[6], t[6], kf;
  int exact; // level 0 is known to be a codeword, so its folds need no grinding
  int vars() const { return mu[0] + lk[0]; }
  int fold_bits(int l) const { return lk[l] + lr[l] > 6 && (l || !exact) ? lk[l] + lr[l] - 6 : 0; }
};
enum { QUERY_BITS = 22 };
static inline int open_queries(int lr) { return (const int[]){0, 240, 148, 120, 112, 104}[lr]; }
// vars in all, lk0 of them in a row of level 0, at rate 2^-lr0; later levels fold three or four variables
static inline OpenShape open_shape(int vars, int lk0, int lr0) {
  OpenShape s = {1, {vars - lk0}, {lk0}, {lr0}, {open_queries(lr0)}};
  for (int k = lk0, r = lr0; k > 10; s.n++) {
    int m = k - 4 < 9 ? 3 : 4;
    k -= m;
    r += r < 5;
    s.mu[s.n] = m, s.lk[s.n] = k, s.lr[s.n] = r, s.t[s.n] = open_queries(r);
  }
  s.kf = s.lk[s.n - 1];
  return s;
}
