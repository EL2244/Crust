// commit.h: prover of a two-level commitment with seeds (Theorem 3, Lemma 1(b), Proposition 1), for the history proof.
// fold_commit.h, with the fields, tables and trees, is build.sh's copy of sets/pruned-epoch-nonspend/child/reference/commit.h.
// B = k = GF(2^64), F = E = GF(2^192). Polynomials are in the basis P_I = prod s_b^(I_b), with s_(b+1) = s_b^2 + s_b, and sigma = s_lmu.
// A sumcheck round folds cells as f0 + r f1 and weights as r A0 + A1, so a weight (1, w) on one bit becomes r + w.
#pragma once
#define Shape FoldShape
#define Pcs FoldPcs
#include "fold_commit.h"
#undef Shape
#undef Pcs

// "t,d,g,lmu,rho,lx;t,d,g,lmu,rho,lk": points, depth of a stratum, ground bits, log mu, pairs of seeds; X_j = P_(j << lx) at level 0
// and P_j at level 1, whose rows have 2^lk cells. shapes.py certifies the errors that this constructor does not print.
struct Shape {
  int t[2], d[2], g[2], lmu[2], rho[2], lx[2], w[2], rb[2]; // w rows, rb bits of the row index
  int wr = 0, wf = 0, LS, lk, m[3];                         // m[l] = bits of a coefficient at level 0, of a cell of G at levels 1, 2
  long k[2], H[2], N[2], A[2];                              // N = cells handed down
  double bits = 140;
  Shape(Fmt f, const char *s) {
    if (sscanf(s, "%d,%d,%d,%d,%d,%d;%d,%d,%d,%d,%d,%d", t, d, g, lmu, rho, lx, t + 1, d + 1, g + 1, lmu + 1, rho + 1, &lk) != 12)
      puts("bad shape"), exit(1);
    LS = lgc(f.NS);
    lx[1] = 0;
    m[0] = f.LR + LS;
    k[0] = (long)f.NS << f.LR;
    k[1] = 1L << lk;
    w[0] = 16 * f.J;
    w[1] = (k[0] + (3L << lmu[0]) + ((long)rho[0] - 1 << lx[0]) + k[1] - 1) >> lk;
    N[0] = (long)w[1] << lk; // padded: every cell of the next table has a weight
    N[1] = k[1] + (3L << lmu[1]) + rho[1] - 1;
    for (int l = 0; l < 2; l++) {
      rb[l] = lgc(w[l]);
      H[l] = k[l] >> lmu[l];
      double n = (long)t[l] << d[l];
      A[l] = floor(n * exp2((g[l] - XT - 1e-6) / t[l])) + 1;
      if (getenv("SHV"))
        printf("level %d: w %d k %ld n %.0f t %d g %d A %ld mu %d rho %d e %d N %ld\n", l, w[l], k[l], n, t[l], g[l], A[l], 1 << lmu[l],
               rho[l], (rho[l] - 1 << lx[l]) + 1, N[l]);
      if (d[l] > 21 || g[l] > 24 || n >= ldexp(1, 32) || t[l] < 4 || t[l] > 64 || d[l] < f.LR - 4 || ncol(w[l]) < 3 || rho[l] > 16 || w[l] > 128)
        puts("bad shape"), exit(1);
    }
    m[1] = lk + rb[1];
    m[2] = lgc(N[1]);
    // sigma splits a row exactly and keeps idle bits idle; each deferred sum has enough rounds to ride on
    if (lmu[0] > f.LR || lmu[0] < f.LR - 4 || lx[0] > lmu[0] || lx[0] + 3 > lk || lmu[1] >= lk || m[0] - lmu[0] > rb[1] + lmu[1] ||
        rb[0] > rb[1] + lmu[1] || rb[1] > m[2] || lx[0] + lgc(rho[0]) > m[1] || lmu[0] + 1 >= m[1] || m[0] > 20 || m[1] > 20)
      puts("bad shape"), exit(1);
  }
  int per(int l) { return 64 / d[l]; }
  int nw(int l) { return (t[l] + per(l) - 1) / per(l); }
};

typedef vector<u64> Poly;
// a + s_b p in the basis P_I: s_b P_I is P_(I + 2^b) if bit b of I is clear, and P_I + s_(b+1) P_(I - 2^b) if it is set
static void add_times_s(Poly &a, const Poly &p, int b) {
  for (long i = 0; i < p.size(); i++)
    if (u64 v = p[i]) {
      long j = i;
      int c = b;
      for (; j >> c & 1; j -= 1L << c++) a[j] ^= v;
      a.at(j + (1L << c)) ^= v;
    }
}
static void s_chain(E x, int n, E *o) {
  for (int b = 0; b < n; b++) o[b] = x, x = x * x + x;
}
// What zeta fixes: [y](s) = Tr(y (d0 + d1 s + d2 s^2)), and m(s) = s^3 + e[2] s^2 + e[1] s + e[0]
struct Point {
  E z, d[3];
  u64 e[3];
  int ok;
  Point(E z) : z(z) {
    E a = fr64(z), b = fr64(a), n = (z + a) * (z + b);
    ok = !n.z();
    d[2] = inv(n);
    d[1] = d[2] * (a + b);
    d[0] = d[2] * (a * b);
    e[0] = (z * a * b).a[0];
    e[1] = (a * b + z * (a + b)).a[0];
    e[2] = (z + a + b).a[0];
  }
};
static u64 trace3(E x) { return (x + fr64(x) + fr64(fr64(x))).a[0]; }
// One sum of products in a sumcheck. It takes part in the first n rounds; each round folds one bit of the index.
struct Term {
  vector<E> f, A;
  int n;
  long lo = -1; // fold the bit with 2^lo entries below it; -1: the top bit
  template <class T> void each(T fn) {
    long z = f.size(), h = lo < 0 ? z / 2 : 1L << lo;
    for (long a = 0, o = 0; a < z; a += 2 * h)
      for (long i = a; i < a + h; i++) fn(o++, i, i + h);
  }
};

struct Pcs {
  Fmt F;
  Shape S;
  Tree T[2];
  int jd, mc; // idle low bits of a coefficient at level 0, and the bits left
  Pcs(Fmt f, Shape s) : F(f), S(s) {}
  static u64 maskword(const Fmt &f, const int *us) { return FoldPcs::maskword(f, us); }
  E tops(Tr &t, int l, int idle) {
    T[l].lv = l;
    T[l].t = S.t[l];
    T[l].d = S.d[l];
    T[l].w = S.w[l];
    T[l].jd = idle;
    T[l].build();
    vector<u64> o;
    T[l].tops(o);
    return t.send(o.data(), o.size());
  }
  void commit(Tr &t, const u64 *W, const int *us) { // as in fold_commit.h
    int u = 16, any = 0;
    for (int s = 0; s < F.J; s++)
      while (u < us[s]) u *= 2;
    int lu = lgc(u);
    jd = F.LR - lu;
    T[0].mc = mc = S.LS + lu;
    for (int s = 0; s < F.J; s++) {
      Part p;
      p.w = 16;
      if (us[s]) {
        int e = std::max(4, lgc(us[s]));
        p.dl = lu - e;
        p.kc = (long)F.NS << e;
        p.src = (u64 *)pbig(128 * p.kc);
        any = 1;
        vector<u32> rv(1 << e);
        for (int i = 1; i < 1 << e; i++) rv[i] = rv[i / 2] / 2 | (i & 1) << e - 1;
        for (int g = 0; g < F.NS; g++)
          for (int i = 0; i < 1 << e; i++)
            for (int l = 0; l < 16; l++) {
              u64 x = W[(((long)s * 16 + l) * F.NS + g) * u + i], y = 0;
              UN for (int b = 0; b < 8; b++) y ^= BTT[b][x >> 8 * b & 255];
              p.src[((g << e) + rv[i]) * 16 + l] = y;
            }
      }
      T[0].p.push_back(p);
    }
    if (!any) T[0].mc = 0;
    tops(t, 0, jd);
  }
  E round(Tr &t, vector<Term *> v) {
    E e[2];
    for (auto x : v)
      if (x->n) x->each([&](long, long i, long j) { e[0] += x->f[i] * x->A[j], e[1] += x->f[j] * x->A[i]; });
    E r = t.send(e, 2);
    for (auto x : v)
      if (x->n) {
        x->each([&](long o, long i, long j) { x->f[o] = x->f[i] + r * x->f[j], x->A[o] = r * x->A[i] + x->A[j]; });
        x->f.resize(x->f.size() / 2);
        x->A.resize(x->A.size() / 2);
        x->n--;
      }
    return r;
  }
  vector<u64> squeeze(Tr &t, int n) {
    vector<u64> o(n + 8);
    for (int j = 0; 8 * j < n; j++) t.sqz(j, &o[8 * j]);
    return o;
  }
  // G = M.f + m(sigma) z.f. y[i] is coefficient i << jy of the rows' combination over F; coefficient i << jo of G is returned at i
  Poly hand_down(int l, const vector<E> &y, int jy, int jo, const Point &P, const u64 *seed) {
    long L = S.N[l] >> jo;
    int rho = S.rho[l], row = 0;
    vector<Poly> c(rho, Poly(L));
    for (auto &p : T[l].p) {
      if (p.src)
        for (int j = 0; j < rho; j++) {
          alignas(64) u64 a[128], x = seed[2 * j];
          for (int i = 0; i < row; i++) x = km(x, seed[2 * j + 1]);
          for (int i = 0; i < p.w; i++) a[i] = x, x = km(x, seed[2 * j + 1]);
          for (long i = 0; i < p.kc; i++) {
            __m512i s = {}, *q = (__m512i *)(p.src + i * p.w), *b = (__m512i *)a;
            for (int v = 0; v < p.w / 8; v++) s ^= _mm512_clmulepi64_epi128(q[v], b[v], 0) ^ _mm512_clmulepi64_epi128(q[v], b[v], 17);
            __m256i h = _mm512_castsi512_si256(s) ^ _mm512_extracti64x4_epi64(s, 1);
            c[j][i << p.dl + T[l].jd - jo] ^= kr(_mm256_castsi256_si128(h) ^ _mm256_extracti128_si256(h, 1));
          }
        }
      row += p.w;
    }
    for (int b = 0; 1 << b < rho; b++)
      for (int j = 0; j + (1 << b) < rho; j += 2 << b) add_times_s(c[j], c[j + (1 << b)], S.lx[l] + b - jo);
    Poly &g = c[0], acc = g; // g = z.f; Horner's rule in sigma
    for (int a = 2; a >= 0; a--) {
      Poly q(L);
      u64 u[3] = {trace3(P.d[a]), trace3(P.d[a] * E(0, 1)), trace3(P.d[a] * E(0, 0, 1))};
      for (long i = 0; i < y.size() && i << jy < S.k[l]; i++) q[i << jy - jo] = kr(cl(u[0], y[i].a[0]) ^ cl(u[1], y[i].a[1]) ^ cl(u[2], y[i].a[2]));
      for (long i = 0; i < L; i++) q[i] ^= km(g[i], P.e[a]);
      add_times_s(q, acc, S.lmu[l] - jo);
      acc.swap(q);
    }
    return acc;
  }
  static void table(const vector<u64> &xs, int sh, int nb, vector<u64> &o) { // P_i(s_sh(x)) for i < 2^nb
    o.resize(xs.size() << nb);
    for (int j = 0; j < xs.size(); j++) {
      u64 *p = &o[(long)j << nb];
      p[0] = 1;
      for (int b = 0; b < nb; b++) {
        u64 s = om(xs[j] >> sh + b);
        for (long i = 0; i < 1 << b; i++) p[i + (1 << b)] = km(p[i], s);
      }
    }
  }
  vector<u64> xs[2], col[2];
  void points(Tr &t, int l) { // draws the points of level l and evaluates the rows there
    Tree &R = T[l];
    int n = R.t, wp = 0, o = 0;
    for (auto &p : R.p) wp += p.w;
    auto cw = squeeze(t, S.nw(l));
    for (int j = 0; j < n; j++)
      xs[l].push_back(((u64)j << R.d | cw[j / S.per(l)] >> j % S.per(l) * R.d & (1 << R.d) - 1) ^ (pcs_cheat == 5 || pcs_cheat == 9));
    u64 *cv = (u64 *)pbig(8L * n * wp);
    vector<u64> lo, hi;
    for (auto &p : R.p) {
      if (p.src) {
        int e = lgc(p.kc), a = std::min(e, 6), nv = p.w / NQ;
        table(xs[l], R.jd + p.dl, a, lo);
        table(xs[l], R.jd + p.dl + a, e - a, hi);
        for (long b = 0; b << a < p.kc; b++)
          for (int j = 0; j < n; j++)
            for (int v = 0; v < nv; v += 2) {
              UR x = {}, y = {};
              VQ *s = (VQ *)(p.src + (b << a) * p.w) + v, *d = (VQ *)(cv + j * wp + o) + v;
              for (int i = 0; i < 1 << a && (b << a) + i < p.kc; i++, s += nv) {
                TW w = tw(lo[(j << a) + i]);
                UR q = clv(s[0], w), r = clv(s[1], w);
                x.e ^= q.e, x.o ^= q.o, y.e ^= r.e, y.o ^= r.o;
              }
              TW w = tw(hi[((long)j << e - a) + b]);
              d[0] ^= mv(rdv(x), w);
              d[1] ^= mv(rdv(y), w);
            }
      }
      o += p.w;
    }
    for (int j = 0; j < n; j++) col[l].insert(col[l].end(), cv + j * wp, cv + j * wp + R.w);
    unbig(cv);
  }
  // adds sum_j gam^(j+2) P_(i << sh)(x_j) to A[i]
  void weigh_points(int l, E gam, int sh, vector<E> &A) {
    int n = S.t[l], nb = lgc(A.size()), a = std::min(nb, 6);
    vector<u64> lo, hi;
    table(xs[l], sh, a, lo);
    table(xs[l], sh + a, nb - a, hi);
    vector<E> g(n), q(n);
    for (int j = 0; j < n; j++) g[j] = (j ? g[j - 1] : gam) * gam;
    for (long b = 0; b < 1L << nb - a; b++) {
      for (int j = 0; j < n; j++) q[j] = ek(g[j], hi[((long)j << nb - a) + b]);
      for (int i = 0; i < 1 << a; i++) {
        U3 s;
        for (int j = 0; j < n; j++) s.mac(q[j], lo[(j << a) + i]);
        A[(b << a) + i] += s.r();
      }
    }
  }
  // The deferred sum over rows of sum_j gam^(j+2) psi_i(x_j) U_i(x_j): rho tensors for the seeds, three conjugates for M.
  // r: the challenges that folded the rows; k0, k1 weigh U and its conjugate over GF(2^32)
  Term columns(int l, E gam, const Point &P, const u64 *seed, const E *r, E k0, E k1) {
    int rho = S.rho[l], c = rho + 3, rb = S.rb[l], w = S.w[l];
    Term o = {vector<E>(c << rb), vector<E>(c << rb), rb};
    vector<E> u(1 << rb), rr(r, r + rb);
    for (int j = 0; j < rho; j++) {
      u64 x = seed[2 * j];
      for (int i = 0; i < 1 << rb; i++) o.A[i * c + j] = E(x), x = km(x, seed[2 * j + 1]);
    }
    for (int e = 0; e < 3; e++) {
      ten(rr.data(), rb, u.data());
      for (int i = 0; i < 1 << rb; i++) o.A[i * c + rho + e] = u[i];
      for (auto &x : rr) x = fr64(x);
    }
    vector<u64> X;
    table(xs[l], S.lx[l], lgc(rho), X);
    E g = gam;
    for (int j = 0; j < S.t[l]; j++) {
      g = g * gam;
      u64 s = om(xs[l][j] >> S.lmu[l]), s2 = km(s, s), m = km(s2, s ^ P.e[2]) ^ km(s, P.e[1]) ^ P.e[0], *U = &col[l][j * w];
      E D = P.d[0] + ek(P.d[1], s) + ek(P.d[2], s2), a = k0 * D, b = k1 * D;
      for (int q = 0; q < rho; q++) {
        E y = ek(g, km(m, X[(j << lgc(rho)) + q]));
        for (int i = 0; i < w; i++) o.f[i * c + q] += ek(y, U[i]);
      }
      for (int e = 0; e < 3; e++, a = fr64(a), b = fr64(b))
        for (int i = 0; i < w; i++) o.f[i * c + rho + e] += g * (ek(a, U[i]) + ek(b, bar(U[i])));
    }
    return o;
  }
  // The deferred checks on h: its weights y, and gp times the values at zeta
  static Term short_poly(vector<E> h, vector<E> y, E gp, E z) {
    int n = lgc(y.size());
    E s[24];
    vector<E> u(1 << n);
    s_chain(z, n, s);
    ten(s, n, u.data(), gp);
    for (int i = 0; i < 1 << n; i++) y[i] += u[i];
    h.resize(1 << n);
    return {h, y, n};
  }
#include "ring_switch.h"
  int open(Tr &t, const E *pt) {
    // Level 0: the ring switch, rounds on the rows, rounds on the low bits, then h
    int m = S.m[0], lm = S.lmu[0];
    E rr[7], r[24];
    vector<Tn> tn;
    Term X;
    if (!ring_switch(t, pt, rr, tn, X.f, X.A)) return 0;
    if (pcs_cheat == 2) X.f[0] += X.A[1], X.f[1] += X.A[0];
    vector<E> y0 = X.f, u(1 << m - lm), D(32), yb(1 << m - lm);
    X.n = lm - jd;
    for (int b = lm; b--;) {
      if (b >= jd) X.lo = b - jd, r[b] = round(t, {&X});
      else { // idle bit: the cells with it set are zero
        E e[2];
        if (b == jd - 1)
          for (int j = 0; j < 32; j++) {
            ten(tn[j].w + lm, m - lm, u.data());
            for (int i = 0; i < S.H[0]; i++) D[j] += u[i] * X.f[i];
          }
        for (int j = 0; j < 32; j++) e[0] += tn[j].k * tn[j].w[b] * D[j];
        r[b] = t.send(e, 2);
      }
      for (auto &x : tn) x.k = x.k * (r[b] + x.w[b]);
    }
    for (auto &x : tn) {
      ten(x.w + lm, m - lm, u.data(), x.k);
      for (int i = 0; i < u.size(); i++) yb[i] += u[i];
    }
    if (pcs_cheat == 4) X.f[0] += yb[1], X.f[1] += yb[0];
    Point P0(t.send(X.f.data(), S.H[0]));
    if (!P0.ok) return 0;
    auto seed0 = squeeze(t, 2 * S.rho[0]);
    int j1 = std::min(jd, S.lx[0]), lk = S.lk, m1 = S.m[1], l1 = S.lmu[1];
    Poly G = hand_down(0, y0, jd, j1, P0, seed0.data());
    if (pcs_cheat == 13) G[0] ^= 1;

    // Level 1: commit to G, one early value, the points of level 0
    Part p;
    p.w = S.w[1] + PW & ~PW;
    p.kc = 1L << lk - j1;
    p.src = (u64 *)pbig(8 * p.w * p.kc);
    for (long i = 0; i < G.size(); i++) p.src[(i & p.kc - 1) * p.w + (i >> lk - j1)] = G[i];
    T[1].p = {p};
    T[1].mc = lk - j1;
    tn.assign(2, Tn());
    s_chain(tops(t, 1, j1), m1, tn[0].w);
    Term Y = {vector<E>(1L << m1 - j1), vector<E>(1L << m1 - j1), S.rb[1]};
    ten(tn[0].w + j1, m1 - j1, Y.A.data());
    E v;
    for (long i = 0; i < G.size(); i++) Y.f[i] = E(G[i]), v += ek(Y.A[i], G[i]);
    if (pcs_cheat == 3) v += E(1);
    E gam = tn[0].k = grind(t, {v.a[0], v.a[1], v.a[2]}, pcs_cheat == 14 ? 0 : S.g[0]), g = gam;
    points(t, 0);
    for (u64 x : xs[0]) {
      Tn e;
      e.k = g = g * gam;
      s_chain(E(om(x)), m1, e.w);
      tn.push_back(e);
    }
    tn[1].k = g * gam; // Phi(G) = h(zeta)
    memcpy(tn[1].w, r, 24 * lm);
    s_chain(P0.z, m1 - lm, tn[1].w + lm);
    u.resize(Y.A.size());
    ten(tn[1].w + j1, m1 - j1, u.data(), tn[1].k);
    for (long i = 0; i < u.size(); i++) Y.A[i] = Y.A[i] * gam + u[i];
    weigh_points(0, gam, j1, Y.A);
    Term h0 = short_poly(X.f, yb, tn[1].k, P0.z), c0 = columns(0, gam, P0, seed0.data(), rr + 1, rr[0] + E(BT[32] ^ 1), rr[0] + E(BT[32]));
    E q[24];
    for (int b = m1; b-- > lk;) {
      q[b] = round(t, {&Y, &h0, &c0});
      for (auto &x : tn) x.k = x.k * (q[b] + x.w[b]);
    }
    vector<E> y1 = Y.f;
    Y.f.assign(1 << lk, E());
    Y.A = u = Y.f;
    for (long i = 0; i < y1.size(); i++) Y.f[i << j1] = y1[i];
    for (auto &x : tn) {
      ten(x.w, lk, u.data(), x.k);
      for (long i = 0; i < u.size(); i++) Y.A[i] += u[i];
    }
    if (pcs_cheat == 15) y1[0] += Y.A[1 << j1], y1[1] += Y.A[0], Y.f[0] = y1[0], Y.f[1 << j1] = y1[1];
    Y.n = l1;
    for (int b = l1; b--;) Y.lo = b, q[b] = round(t, {&Y, &h0, &c0});
    if (pcs_cheat == 16) Y.f[0] += Y.A[1], Y.f[1] += Y.A[0];
    Point P1(t.send(Y.f.data(), S.H[1]));
    if (!P1.ok) return 0;
    auto seed1 = squeeze(t, 2 * S.rho[1]);

    // The last row in the clear, the points of level 1, and rounds on all its bits
    int m2 = S.m[2];
    G = hand_down(1, y1, j1, 0, P1, seed1.data());
    if (pcs_cheat == 17) G[0] ^= 1;
    gam = grind(t, G, pcs_cheat == 6 ? 0 : S.g[1]);
    points(t, 1);
    Term Z = {vector<E>(1L << m2), vector<E>(1L << m2), m2};
    for (long i = 0; i < G.size(); i++) Z.f[i] = E(G[i]);
    s_chain(P1.z, m2 - l1, r + l1);
    memcpy(r, q, 24 * l1);
    ten(r, m2, Z.A.data(), gam);
    weigh_points(1, gam, 0, Z.A);
    Term h1 = short_poly(Y.f, Y.A, gam, P1.z), c1 = columns(1, gam, P1, seed1.data(), q + lk, E(1), E());
    while (Z.n) round(t, {&Z, &h1, &c1});
    for (int l = 0; l < 2; l++) {
      for (int j = 0; j < S.t[l]; j++) t.raw(&col[l][j * S.w[l]], S.w[l]), T[l].path(t, j, xs[l][j]);
      T[l].rel();
    }
    return 1;
  }
};
