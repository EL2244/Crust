// Forests whose leaves are 1 + bit (omega + 1) for the bits of a table of bytes. The index is (x, f, d, u2, u1, u0) from the
// lowest bit up: (x, f) names the tree, d the byte and u = u0 + 2 u1 + 4 u2 the bit. The weights omega depend on (f, d, u).
// Every layer binds the top KX bits of x first. The lower layers are never stored: a pass recomputes them from the bytes,
// and gathers the values for two rounds on the grid {0, 1, infinity}^2.
#pragma once
enum { KX = 6 };
struct Nib { // the products of the weights of a nibble: entries 0-7 and 8-15, low and high halves
  V l0, l1, h0, h1;
};
AI Nib nib_mul(const Nib &a, F c) {
  E8 z = e8b(c), p = g8m({a.l0, a.h0}, z), q = g8m({a.l1, a.h1}, z);
  return {p.l, q.l, p.h, q.h};
}
AI E8 look(const Nib &t, V i) { return {_mm512_permutex2var_epi64(t.l0, i, t.l1), _mm512_permutex2var_epi64(t.h0, i, t.h1)}; }
static void nib_make(Nib *o, const F *w) {
  FOR(h, 2) {
    F t[16] = {F1};
    FOR(u, 4)
      FOR(i, 1 << u) t[(1 << u) + i] = gm(t[i], w[4 * h + u]);
    E8 p = e8load(t), q = e8load(t + 8);
    o[h] = {p.l, q.l, p.h, q.h};
  }
}
struct Factor {
  const u8 *y;
  const Nib *t;
  V shift;
};
AI V index8(const Factor &c, long x) {
  return _mm512_srlv_epi64(_mm512_set1_epi64(*(const u64 *)(c.y + x)), c.shift); // only the low four bits are read
}
// o[x] = pre sum_b w[b] prod_c c(b m + x) for x < m
static void gather(E8 *o, const Factor *c, int n, long m, int k, const F *w, F pre) {
  if (!n) {
    FOR(i, m / 8) o[i] = e8b(pre);
    return;
  }
  Nib t[64];
  bool plain = !k && fe(pre, F1);
  FOR(b, 1 << k) t[b] = plain ? *c->t : nib_mul(*c->t, gm(pre, w[b]));
  if (n == 1) {
    FOR(b, 1 << k) {
      Nib s = t[b];
      if (b) FOR(i, m / 8) o[i] = e8x(o[i], look(s, index8(*c, b * m + 8 * i)));
      else FOR(i, m / 8) o[i] = look(s, index8(*c, 8 * i));
    }
    return;
  }
  FOR(i, m / 8) {
    A8 s = {};
    FOR(b, 1 << k) {
      long x = b * m + 8 * i;
      E8 p = look(t[b], index8(*c, x));
      for (int j = 1; j < n - 1; j++) p = g8m(p, look(*c[j].t, index8(c[j], x)));
      s = a8x(s, e8p(p, look(*c[n - 1].t, index8(c[n - 1], x))));
    }
    o[i] = g8r(s);
  }
}
struct ByteForest {
  int nx, nf, nd, keep = 2;                  // levels keep and above are stored
  std::function<const u8 *(long, long)> row; // the 2^nx bytes at (f, d), or null if all their leaves are 1
  std::function<const u8 *(long, long)> all; // the same bytes, or null if they are 0
  std::function<const Nib *(long, long)> nib;
  std::vector<E8 *> level;
  static V at(int s) { return _mm512_setr_epi64(s, s + 8, s + 16, s + 24, s + 32, s + 40, s + 48, s + 56); }
  // the factors of the node at level j >= 0 (2^j bytes) or of a nibble (-1); levels -2 and -3 are in bit_layers.h
  int factors(int j, long o, Factor *c) {
    long f = o & ((1L << nf) - 1), d = o >> nf;
    int n = 0;
    if (j >= 0) {
      FOR(s, 1 << j) {
        long e = d + (s << (nd - j));
        if (auto y = row(f, e)) c[n++] = {y, nib(f, e), at(0)}, c[n++] = {y, nib(f, e) + 1, at(4)};
      }
      return n;
    }
    int h = d >> nd;
    d &= (1L << nd) - 1;
    if (auto y = row(f, d)) c[n++] = {y, nib(f, d) + h, at(4 * h)};
    return n;
  }
  void build() {
    if (keep > nd) keep = nd;
    level.assign(nd + 1, 0);
    int no = nf + nd - keep;
    E8 *s = level[keep] = rawtab(nx + no);
#pragma omp parallel for schedule(dynamic, 8)
    FOR(o, 1L << no) {
      Factor c[64];
      F one = F1;
      gather(s + (o << (nx - 3)), c, factors(keep, o, c), 1L << nx, 0, &one, F1);
    }
    for (int j = keep + 1; j <= nd; j++) {
      long h = 1L << (nx + nf + nd - j - 3);
      E8 *o = level[j] = rawtab(nx + nf + nd - j), *p = level[j - 1];
#pragma omp parallel for if (h > 1024)
      FOR(i, h) o[i] = g8m(p[i], p[i + h]);
    }
  }
  E8 *top() { return level[nd]; }
  // Sums for two rounds, on the top two bits of rows of m entries. The left factors carry eq(r, o), so the products are
  // summed over the rows before they are weighted.
  struct Grid {
    long q;
    A8 *acc;
    F ones = F0;
    Grid(long m) : q(m / 32), acc((A8 *)aligned_alloc(64, sizeof(A8) * 9 * q)) { memset(acc, 0, sizeof(A8) * 9 * q); }
    void add(const E8 *L, const E8 *Rr, const E8 *M, const E8 *S) {
      FOR(i, q) {
        A8 *o = acc + 9 * i;
        E8 a0 = L[i], a1 = L[q + i], b0 = Rr[i], b1 = Rr[q + i], c0 = M[i], c1 = M[q + i], d0 = S[i], d1 = S[q + i];
        a8acc(o, e8p(a0, b0), e8p(c0, d0)), a8acc(o + 1, e8p(a1, b1), e8p(c1, d1));
        a8acc(o + 2, e8p(e8x(a0, a1), e8x(b0, b1)), e8p(e8x(c0, c1), e8x(d0, d1)));
        E8 a2 = L[2 * q + i], b2 = Rr[2 * q + i], c2 = M[2 * q + i], d2 = S[2 * q + i];
        a8acc(o + 3, e8p(a2, b2), e8p(c2, d2));
        a0 = e8x(a0, a2), b0 = e8x(b0, b2), c0 = e8x(c0, c2), d0 = e8x(d0, d2);
        a8acc(o + 6, e8p(a0, b0), e8p(c0, d0));
        E8 a3 = L[3 * q + i], b3 = Rr[3 * q + i], c3 = M[3 * q + i], d3 = S[3 * q + i];
        a8acc(o + 5, e8p(e8x(a2, a3), e8x(b2, b3)), e8p(e8x(c2, c3), e8x(d2, d3)));
        a1 = e8x(a1, a3), b1 = e8x(b1, b3), c1 = e8x(c1, c3), d1 = e8x(d1, d3);
        a8acc(o + 7, e8p(a1, b1), e8p(c1, d1));
        a8acc(o + 8, e8p(e8x(a0, a1), e8x(b0, b1)), e8p(e8x(c0, c1), e8x(d0, d1)));
      }
    }
    void close(F *G, const E8 *ex) {
      FOR(z, 9) {
        A8 s = {};
        FOR(i, q) s = a8x(s, e8p(g8r(acc[9 * i + z]), ex[i]));
        F g = e8sum(g8r(s)) ^ (z < 2 || z == 3 ? ones : F0);
#pragma omp critical
        G[z] ^= g;
      }
      free(acc);
    }
  };
  // pass(grid) runs in every thread; b is the number of bits left in a row
  template <class P> void two_rounds(Tr *t, F *v, int b, const Pt &r, Pt &y, P pass) {
    F G[9] = {};
    E8 *ex = geq8(r.data(), b - 2);
#pragma omp parallel
    {
      Grid g(1L << b);
      pass(g);
      g.close(G, ex);
    }
    untab(ex, b - 2);
    F r1 = r[b - 1], r2 = r[b - 2], h0 = G[0] ^ gm(r2, G[0] ^ G[1]);
    F h1 = gm(*v ^ h0, ginv(r1)) ^ h0; // the claim gives the value at (1, 1)
    G[4] = gm(h1 ^ G[3], ginv(r2)) ^ G[3];
    F x = y[b - 1] = send_round(t, v, h0, G[6] ^ gm(r2, G[6] ^ G[7]), &r1);
    auto at = [&](int c) { return G[c] ^ gm(x, G[c] ^ G[3 + c] ^ G[6 + c] ^ gm(x, G[6 + c])); };
    y[b - 2] = send_round(t, v, at(0), at(2), &r2);
  }
  static void fold4(E8 *o, const E8 *p, long n, const F *w, F c) { // o = c sum_b w[b] p[b n + .]
    E8 w0 = e8b(gm(c, w[0])), w1 = e8b(gm(c, w[1])), w2 = e8b(gm(c, w[2])), w3 = e8b(gm(c, w[3]));
    FOR(i, n) {
      A8 s = a8x(e8p(p[i], w0), e8p(p[n + i], w1));
      a8acc(&s, e8p(p[2 * n + i], w2), e8p(p[3 * n + i], w3));
      o[i] = g8r(s);
    }
  }
  // one layer, whose two factors are nodes of level j
  void layer(Tr *t, F *v, Pt &r, int j) {
    int n = r.size(), no = n - nx, k = 0, st = nx, lo = nx - KX, m = no + lo;
    Pt y(n);
    E8 *a = 0, *b, *eo = geq8(r.data() + nx, no), *c = rawtab(m + 1), *d = c + (1L << (m - 3));
    F w[64] = {F1};
    bool carries = j < keep;
    if (j < -1) {
      k = j == -3 && nx > 9 ? 6 : 4;
      plane_rounds(t, v, j, k, r, eo, y), geq(&y[nx - k], k, w, F1);
      if (k == 6) plane_fold(c, j, k, w, 0, 0);
      else {
        a = rawtab(n - k + 1), st = nx - k;
        two_rounds(t, v, st, r, y, [&](Grid &g) { plane_fold(a, j, k, w, eo, &g); });
        k = 6;
      }
    } else if (j < keep)
      for (int last = j < 0 ? 4 : 2; k <= last; k += 2) { // the last pass keeps what it gathers
        long z = 1L << (nx - k - 3);
        if (k == last) a = rawtab(n - k + 1), st = nx - k;
        two_rounds(t, v, nx - k, r, y, [&](Grid &g) {
          E8 *u = (E8 *)aligned_alloc(64, 512 * z), *p[4];
          int h = 0;
#pragma omp for schedule(dynamic, 16)
          FOR(o, 1L << no) {
            Factor c[64], d[64];
            int s0 = factors(j, o, c), s1 = factors(j, o + (1L << no), d);
            p[h] = a ? a + o * z : u + h * z, p[h + 1] = a ? a + (o + (1L << no)) * z : u + (h + 1) * z;
            if (s0 || s1 || a) gather(p[h], c, s0, 8 * z, k, w, e8get(eo, o)), gather(p[h + 1], d, s1, 8 * z, k, w, F1);
            if (!s0 && !s1) g.ones ^= e8get(eo, o);
            else if ((h += 2) == 4) g.add(p[0], p[1], p[2], p[3]), h = 0;
          }
          if (h) memset(u + 2 * z, 0, 256 * z), g.add(p[0], p[1], u + 2 * z, u + 3 * z);
          free(u);
        });
        geq(&y[nx - k - 2], k + 2, w, F1);
      }
    else
      a = level[j];
    if (a) {
      long S = 1L << (st - 3);
      b = a + (S << no);
      for (; k < KX; k += 2) {
        long z = 1L << (nx - k - 3);
        if (k) geq(&y[nx - k], 2, w, F1);
        two_rounds(t, v, nx - k, r, y, [&](Grid &g) {
          E8 *u = (E8 *)aligned_alloc(64, 256 * z);
#pragma omp for schedule(static)
          FOR(o, 1L << (no - 1)) {
            E8 *p = a + 2 * o * S, *q = b + 2 * o * S;
            if (!k) {
              FOR(h, 2) {
                E8 e = e8b(e8get(eo, 2 * o + h));
                FOR(i, z) u[h * z + i] = g8m(p[h * S + i], e);
              }
              g.add(u, q, u + z, q + S);
              continue;
            }
            FOR(h, 2) fold4(p + h * S, p + h * S, z, w, carries ? F1 : e8get(eo, 2 * o + h)), fold4(q + h * S, q + h * S, z, w, F1);
            g.add(p, q, p + S, q + S);
          }
          free(u);
        });
        carries |= k > 0;
      }
      geq(&y[lo], 2, w, F1);
#pragma omp parallel for
      FOR(g, ((1L << no) + 255) / 256) {
        F inv[256];
        long cnt = no < 8 ? 1L << no : 256, H = 1L << (lo - 3);
        FOR(i, cnt) inv[i] = e8get(eo, 256 * g + i);
        ginvn(inv, cnt);
        FOR(i, cnt) {
          long o = 256 * g + i;
          fold4(c + o * H, a + o * S, H, w, inv[i]), fold4(d + o * H, b + o * S, H, w, F1);
        }
      }
      untab(a, 0);
    }
    untab(eo, no);
    Pt s = sub(r, 0, lo) + sub(r, nx, no), z(m);
    rounds(t, v, c, d, m, m, s.data(), z.data());
    FOR(i, m) y[i < lo ? i : i + KX] = z[i];
    open_pair(t, v, e8get(c, 0), e8get(d, 0), y);
    untab(c, m + 1);
    r = y;
  }
  void down(Tr *t, F *v, Pt &r) {
    for (int j = nd - 1; j >= -3; j--) {
      double t0 = now();
      layer(t, v, r, j);
      if (getenv("VERB") && j < 3) fprintf(stderr, "  layer %d: %.0f ms\n", j, now() - t0);
    }
  }
#include "bit_layers.h"
};
