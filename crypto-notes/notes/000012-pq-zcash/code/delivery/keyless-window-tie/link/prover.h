// The link's prover. LinkProver::run writes the proof that LinkVerifier reads, after the statement (digest, R).
#pragma once
#include "opening.h"
#include "gkr.h"
#include "bit_claims.h"
#include "byte_forest.h"
#include "layout.h"
#include "wallet.h"
// Tests. 1 hint, 2 row, 3 digit, 4 the same, made up for in J, 5 export, 6 digit, made up for in the values of w[lambda],
// 7 a query past row R, 8 a broken chain of panels, 9 digit, made up for in a tree's value and carried to check LIE,
// 10 hints of 32 bits, 12 hint of the last group, 13 digit of the last panel.
// SENT names the values of trees that the verifier sets itself, and reads from the proof once check 43, 44 or 45 is deleted.
// GIVEN makes up for the fault in a value left to the wallet. LAZY skips grinding: 1 to 4 at phi, zeta, xi, theta, 5 in
// the opening.
static int FAULT, SENT, GIVEN, LAZY;
extern "C" int tr_lazy;
static double cpu_s() {
  struct timespec t;
  clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}
struct LinkProver {
  Layout Y;
  Tr *t;
  int pn, a, P;
  double t0;
  Pt points, export_point; // after run: the wallet's challenges, and the export
  F export_value;
  LinkProver(const Layout &l) : Y(l), pn(l.pn), a(l.a), P(1 << l.pn) {}
  long held() const { return std::max(Y.s.R, Y.s.held); }
  void lap(const char *s) {
    if (getenv("VERB")) fprintf(stderr, "%s %.2f s\n", s, cpu_s() - t0);
    t0 = cpu_s();
  }
  struct Claims { // weights on one table, and the values
    struct One { long off; Pt p; F v; };
    std::vector<One> c;
  };
  // B^e(x) for a table B of n variables, through leaves 1 + bit (B^(2^j) + 1), j on top
  template <class E> E8 *power_leaves(const E8 *B, int n, E e) {
    E8 *o = rawtab(n + 7);
#pragma omp parallel for
    FOR(i, 1L << (n - 3)) {
      E8 b = B[i], x;
      FOR(k, 8) e8put(&x, k, uf(e(8 * i + k)));
      FOR(j, 128) {
        __mmask8 m = j < 127 ? _mm512_test_epi64_mask(j < 64 ? x.l : x.h, _mm512_set1_epi64(1ULL << j % 64)) : 0;
        o[(j << (n - 3)) + i] = {_mm512_mask_mov_epi64(_mm512_set1_epi64(1), m, b.l), _mm512_maskz_mov_epi64(m, b.h)};
        b = g8s(b);
      }
    }
    return o;
  }
  // omega + 1 with the low k variables of B fixed at r
  E8 *power_weights(const E8 *B, int n, int k, const Pt &r) {
    E8 *o = tab(n - k + 7), *e = geq8(r.data(), k);
#pragma omp parallel for
    FOR(i, 1L << (n - k - 3))
      FOR(h, 8) {
        long x = 8 * i + h;
        if (k < 3) {
          F s[128] = {};
          FOR(z, 1 << k) {
            F b = e8get(B, (x << k) + z);
            FOR(j, 128) s[j] ^= gm(e8get(e, z), b), b = gs(b);
          }
          FOR(j, 128) e8put(o, (j << (n - k)) + x, s[j] ^ F1);
          continue;
        }
        E8 b[4];
        memcpy(b, B + (x << (k - 3)), 16L << k);
        FOR(j, 128) {
          A8 s = {};
          FOR(z, 1 << (k - 3)) s = a8x(s, e8p(b[z], e[z])), b[z] = g8s(b[z]);
          e8put(o, (j << (n - k)) + x, e8sum(g8r(s)) ^ F1);
        }
      }
    untab(e, k);
    return o;
  }
  template <class E> E8 *bit_table(int n, E e) { // bit j of e(x), j on top
    E8 *o = tab(n + 7);
#pragma omp parallel for
    FOR(i, 1L << (n - 3)) FOR(h, 8) {
      u128 x = e(8 * i + h);
      FOR(j, 127) e8put(o, (j << n) + 8 * i + h, uf(x >> j & 1));
    }
    return o;
  }
  // sends the values of B at p^(2^-j); q is the same point in the order of the merged table, on the subcube at off
  void powers(Claims &c, const E8 *B, const Pt &p, const Pt &q, long off, F om = F0, const F *s = 0) {
    int n = p.size();
    E8 *e = geq8(p.data(), n);
    F b[127] = {};
#pragma omp parallel
    {
      A8 *z = (A8 *)aligned_alloc(64, sizeof(A8) * 127);
      memset(z, 0, sizeof(A8) * 127);
#pragma omp for
      FOR(i, 1L << (n - 3)) {
        E8 x = B[i];
        FOR(j, 127) z[j] = a8x(z[j], e8p(x, e[i])), x = g8s(x);
      }
#pragma omp critical
      FOR(j, 127) b[j] ^= e8sum(g8r(z[j]));
      free(z);
    }
    untab(e, n);
    if (s && past(32)) {
      F w[128];
      geq(s, 7, w, F1);
      FOR(j, 128) om ^= gm(w[j], b[j % 127]);
      b[0] ^= gm(om, ginv(w[0] ^ w[127]));
    }
    FOR(j, 127) b[j] = gfrob(b[j], -j), c.c.push_back({off, frob(q, -j), b[j]});
    tr_send(t, b, 127);
  }
  F merge(Claims &c, const E8 *T, int n, Pt &y) {
    Pt s = gchs(t, lg2(c.c.size()));
    std::vector<F> w(1L << s.size());
    geq(s.data(), s.size(), w.data(), F1);
    E8 *om = tab(n), *x = tab(n);
    memcpy(x, T, 16L << n);
    F v = F0;
    FOR(i, c.c.size()) v ^= gm(w[i], c.c[i].v), add_eq(om, c.c[i].off, c.c[i].p, w[i]);
    y.resize(n);
    rounds(t, &v, om, x, n, n, 0, y.data());
    F o = past(33) ? gm(v, ginv(e8get(om, 0))) : e8get(x, 0);
    tr_send(t, &o, 1);
    untab(om, n), untab(x, n);
    return o;
  }
  template <class M> E8 *reindex(const E8 *s, int n, M m) {
    E8 *o = tab(n);
#pragma omp parallel for
    FOR(i, 1L << (n - 3)) FOR(h, 8) e8put(o, 8 * i + h, e8get(s, m(8 * i + h)));
    return o;
  }
  static F seven(const Pt &p, int o) { return gm(gm(p[o], p[o + 1]), p[o + 2]); }
  static int turn_u(int u) { return u >> 2 | (u & 2) | (u & 1) << 2; }
  void send_tops(Forest &f, int o, int n) {
    FOR(i, n) {
      F x = f.top(o + i);
      tr_send(t, &x, 1);
    }
  }
  F top_at(Forest &f, const Pt &p) { return mle(f.level[0], p); }
#include "prover_code.h"
#include "prover_run.h"
};
