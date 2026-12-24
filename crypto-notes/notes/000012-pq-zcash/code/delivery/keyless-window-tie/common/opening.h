// The opening of Lemma 6, prover's side: Reed-Solomon rows over GF(2^128) in the Cantor basis, trees over columns, folds
// and stratified queries. Include after interface.h, blake3.h and f127.h. The transcript is proof-node's, with g_fd,
// g_rank and tr_gx = 0 set by the caller.
#pragma once
#include "shape.h"
#include <vector>
#include <omp.h>
#define FOR(i, n) for (long i = 0; i < (long)(n); i++)
// Tests: a false claim is carried past every check on the way to check LIE. The repairs change nothing on true claims.
static int LIE;
static bool past(int check) {
  static const int order[] = {30, 31, 32, 33, 36, 37, 22, 20};
  int a = 0, b = 0, end = LIE == 35 ? 32 : LIE == 34 ? 37 : LIE == 38 ? 22 : LIE == 21 ? 30 : LIE;
  while (LIE && order[a] != check) a++;
  while (LIE && order[b] != end) b++;
  return a < b;
}
// Large blocks are kept when they are freed, so that later ones meet no page faults. huge gives zeros, raw anything.
struct Block {
  void *p;
  size_t n;
  bool free;
};
static std::vector<Block> POOL;
static void *raw_block(size_t n, bool *fresh = 0) {
  Block *b = 0;
  for (auto &x : POOL)
    if (x.free && x.n >= n && x.n <= 4 * n && (!b || x.n < b->n)) b = &x;
  if (fresh) *fresh = !b;
  if (b) return b->free = false, b->p;
  void *p = mmap(0, n + 4096, 3, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
  if (p == MAP_FAILED) puts("out of memory"), exit(1);
  madvise(p, n, MADV_HUGEPAGE);
  POOL.push_back({p, n, false});
  return p;
}
static void *huge(size_t n) {
  bool fresh;
  u8 *p = (u8 *)raw_block(n, &fresh);
  if (fresh) return p;
#pragma omp parallel for if (n > 1 << 22)
  FOR(i, (n + 1048575) >> 20) memset(p + (i << 20), 0, n - (i << 20) < 1 << 20 ? n - (i << 20) : 1 << 20);
  return p;
}
static void unhuge(void *p, size_t = 0) {
  for (auto &x : POOL)
    if (x.p == p) x.free = true;
}
static void release_pool(void) {
  std::vector<Block> k;
  for (auto &x : POOL)
    if (x.free) munmap(x.p, x.n + 4096);
    else k.push_back(x);
  POOL.swap(k);
}
AI F cantor(u32 x) { // point number x
  F r = WF[x & 65535];
  for (x >>= 16; x; x &= x - 1) r ^= CB[16 + __builtin_ctz(x)];
  return r;
}
static void feq(const F *r, int n, F *o, F c) {
  o[0] = c;
  FOR(b, n)
    FOR(i, 1L << b) {
      F x = fm(o[i], r[b]);
      o[i + (1L << b)] = x;
      o[i] ^= x;
    }
}
// levels hi-1 .. lo of the transform on 2^(hi-lo) groups of w entries; p = index of the first point
static void butterflies(E8 *a, int hi, int lo, int w, u32 p) {
  for (int k = hi - 1; k >= lo; k--) {
    long h = (long)w << (k - lo);
    for (long s = 0; s < 1L << (hi - k - 1); s++) {
      F tw = cantor((p >> k) + 2 * s);
      E8 t = e8b(tw), *x = a + 2 * s * h, *y = x + h;
      if (fz(tw))
        FOR(i, h) y[i] = e8x(y[i], x[i]);
      else
        FOR(i, h) x[i] = e8x(x[i], f8m(t, y[i])), y[i] = e8x(y[i], x[i]);
    }
  }
}
struct Tree {
  int id, ng, lk, lr; // eight rows a group
  E8 *e;
  u8 *nd; // node i at 32 i, root 1, leaves from 2^(lk + lr)
  long n() const { return 1L << (lk + lr); }
  // row[r] has 2^lk words, or is null
  void build(int id_, const std::vector<const F *> &row, int lk_, int lr_) {
    id = id_, lk = lk_, lr = lr_, ng = (row.size() + 7) / 8;
    e = (E8 *)raw_block(128 * ng * n());
    nd = (u8 *)raw_block(64 * n());
    int lo = lk < 11 ? lk : 11, w = lk > 11 ? 4 : 1L << lo;
    long tiles = (1L << lo) / w;
    // the top levels on strided tiles, read from the rows
#pragma omp parallel
    {
      E8 *b = (E8 *)aligned_alloc(64, 128L * w << (lk - lo)), *c = (E8 *)aligned_alloc(64, 128L * w << (lk - lo));
#pragma omp for schedule(dynamic, 4)
      FOR(z, ng * tiles) {
        long g = z / tiles, i0 = z % tiles * w;
        FOR(h, 1L << (lk - lo))
          FOR(r, 8) {
            const F *p = 8 * g + r < (long)row.size() ? row[8 * g + r] : 0;
            FOR(i, w) e8put(b + h * w + i, r, p ? p[(h << lo) + i0 + i] : F0);
          }
        FOR(q, 1 << lr) {
          memcpy(c, b, 128L * w << (lk - lo));
          butterflies(c, lk, lo, w, q << lk);
          FOR(h, 1L << (lk - lo)) memcpy(e + g * n() + (q << lk) + (h << lo) + i0, c + h * w, 128 * w);
        }
      }
      free(b), free(c);
#pragma omp for schedule(dynamic, 4)
      FOR(z, ng * n() >> lo) butterflies(e + (z << lo), lo, 0, 1, (z << lo) & (n() - 1));
#pragma omp for schedule(dynamic, 64)
      FOR(z, n() / 16) {
        V k[16], m[16], t[16];
        gk16(k, id, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(16 * z)));
        FOR(j, 2 * ng) {
          b3t16((u8 *)(e + j / 2 * n() + 16 * z) + 64 * (j & 1), 128, m);
          G16(k, m, KL_K, j, k, 0);
        }
        FOR(j, 8) k[8 + j] = ZV;
        b3t16((u8 *)k, 64, t);
        FOR(j, 16) memcpy(nd + 32 * (n() + 16 * z + j), t + j, 32);
      }
      for (int s = 1; s <= lk + lr; s++) {
        long c0 = n() >> s;
#pragma omp for schedule(static)
        FOR(z, (c0 + 15) / 16) {
          V k[16], m[16], t[16];
          gk16(k, id | s << 8, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(16 * z)));
          b3t16(nd + 64 * (c0 + 16 * z), 64, m);
          G16(k, m, KN_K, 0, k, 0);
          FOR(j, 8) k[8 + j] = ZV;
          b3t16((u8 *)k, 64, t);
          FOR(j, c0 < 16 ? c0 : 16) memcpy(nd + 32 * (c0 + 16 * z + j), t + j, 32);
        }
      }
    }
  }
  void commit(Tr *t) { nd[32] ^= LIE == 21 && !id, tr_send(t, (F *)(nd + 32), 2); }
  virtual void column(Tr *t, long x, int steps) {
    FOR(g, ng) tr_raw(t, e + g * n() + x, 128);
    for (long i = n() + x; steps--; i >>= 1) tr_raw(t, nd + 32 * (i ^ 1), 32);
  }
  void drop() { unhuge(e, 128 * ng * n()), unhuge(nd, 64 * n()); }
};
// one sum round on the top variable of sum a f; returns the challenge, folds both arrays
static F sum_round(Tr *t, F *a, F *f, long h, F *v, int grind) {
  F m[2] = {F0, F0};
  if (h >= 4096) {
#pragma omp parallel for schedule(static)
    FOR(c, h / 1024) {
      A8 x = {}, y = {};
      for (long i = 1024 * c; i < 1024 * c + 1024; i += 8) {
        E8 a0 = e8load(a + i), f0 = e8load(f + i);
        x = a8x(x, e8p(a0, f0));
        y = a8x(y, e8p(e8x(a0, e8load(a + h + i)), e8x(f0, e8load(f + h + i))));
      }
      F p = e8sum(f8r(x)), q = e8sum(f8r(y));
#pragma omp critical
      m[0] ^= p, m[1] ^= q;
    }
  } else
    FOR(i, h) m[0] ^= fm(a[i], f[i]), m[1] ^= fm(a[i] ^ a[h + i], f[i] ^ f[h + i]);
  tr_send(t, m, 2);
  F r = tr_ch(t, grind);
  *v = m[0] ^ fm(r, *v ^ m[1] ^ fm(r, m[1]));
  V rv_ = _mm512_broadcast_i32x4(r);
  if (h >= 4) {
#pragma omp parallel for schedule(static) if (h >= 4096)
    for (long i = 0; i < h; i += 4) {
      VS(a + i, vx(VL(a + i), vm(rv_, vx(VL(a + i), VL(a + h + i)))));
      VS(f + i, vx(VL(f + i), vm(rv_, vx(VL(f + i), VL(f + h + i)))));
    }
  } else
    FOR(i, h) a[i] ^= fm(r, a[i] ^ a[h + i]), f[i] ^= fm(r, f[i] ^ f[h + i]);
  return r;
}
// the columns to open: position and length of the path, in the verifier's order
static int open_points(const F *w, int t, int depth, u32 *x, int *steps) {
  int i = 0;
  for (int g = 10; g >= 0; g--)
    if (t >> g & 1)
      for (int j = 0; j < 1 << g; j++, i++) {
        steps[i] = depth - g;
        x[i] = (u32)j << steps[i] | (((const u32 *)w)[i] & ((1u << steps[i]) - 1));
      }
  return i;
}
// Proves v = sum_J a(J) f(J), where f holds the rows of the trees of level 0 at their places. Destroys a and f.
static void open_prove(Tr *t, const OpenShape &s, std::vector<Tree *> tr, F *a, F *f, F v) {
  long n = 1L << s.vars();
  FOR(l, s.n) {
    F e0 = F1; // the weight of row 0 in a folded column
    FOR(i, s.mu[l]) e0 = fm(e0, sum_round(t, a, f, n >>= 1, &v, s.fold_bits(l)) ^ F1);
    Tree *nx = 0;
    if (l + 1 < s.n) {
      std::vector<const F *> row;
      FOR(r, 1 << s.mu[l + 1]) row.push_back(f + (r << s.lk[l + 1]));
      (nx = new Tree)->build(4 * (l + 1), row, s.lk[l + 1], s.lr[l + 1]);
      nx->commit(t);
    } else
      tr_send(t, f, n);
    F c[300], g = F1;
    u32 x[1024];
    int st[1024], q = s.t[l], k = s.lk[l], lo = k / 2;
    tr_xof(t, QUERY_BITS, c, 1 + (q + 3) / 4);
    open_points(c + 1, q, k + s.lr[l], x, st);
    FOR(i, q) {
      u64 *at = (u64 *)(t->pf + t->n);
      for (auto y : tr) y->column(t, x[i], st[i]);
      if (l || !past(22) || i != q - 1) continue;
      F z = v; // a false column makes up for the false claim
      FOR(j, n) z ^= fm(a[j], f[j]);
      v ^= z, z = fm(z, finv(e0));
      FOR(j, i + 1) z = fm(z, finv(c[0]));
      at[0] ^= z[0], at[8] ^= z[1];
    }
    // a += sum_i gamma^(i+1) (1, s_0(x_i)) (x) (1, s_1(x_i)) ..., which evaluates a polynomial at x_i
    E8 *L = (E8 *)aligned_alloc(64, 16L * q << lo);
    F *H = (F *)aligned_alloc(64, 16L * q << (k - lo)), *u = (F *)aligned_alloc(64, 16L << lo);
    FOR(i, q) {
      F *h = H + (i << (k - lo));
      h[0] = g = fm(g, c[0]), u[0] = F1;
      FOR(b, k) {
        F z = cantor(x[i] >> b), *o = b < lo ? u : h;
        long m = 1L << (b < lo ? b : b - lo);
        FOR(j, m) o[m + j] = fm(o[j], z);
      }
      FOR(j, 1L << (lo - 3)) L[j * q + i] = e8load(u + 8 * j);
    }
    F d = F0;
#pragma omp parallel for schedule(dynamic)
    FOR(h, 1L << (k - lo)) {
      A8 z = {};
      FOR(j, 1L << (lo - 3)) {
        A8 y = {};
        FOR(i, q) y = a8x(y, e8p(L[j * q + i], e8b(H[(i << (k - lo)) + h])));
        F *o = a + (h << lo) + 8 * j;
        E8 w = f8r(y);
        z = a8x(z, e8p(w, e8load(f + (h << lo) + 8 * j)));
        e8store(o, e8x(e8load(o), w));
      }
      F p = e8sum(f8r(z));
#pragma omp critical
      d ^= p;
    }
    v ^= d;
    free(L), free(H), free(u);
    if (l) tr[0]->drop(), delete tr[0];
    tr = {nx};
  }
  while (n > 1) sum_round(t, a, f, n >>= 1, &v, 0);
}
