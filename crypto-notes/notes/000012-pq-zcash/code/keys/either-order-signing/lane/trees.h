// The prover's steps 3 and 4: trees of products over K'.
#pragma once
#ifdef MANY
#include "ring_many.h"
#else
#include "ring.h"
#endif
#include "products.h"
#include <memory>
namespace sig {
// Sumcheck on tables in memory, top bit first.
struct Small {
  KV A, B, W; // W: the weights of a sum round, or eq of the coordinates still to come in an eq round
  long h;     // half the current length
  static void fold(KV &a, long h, u128 x) {
    long i = 0;
    E y = kbc(x);
    for (; i + 8 <= h; i += 8) kstore(&a[i], kmix(kload(&a[i]), kload(&a[i + h]), y));
    for (; i < h; i++) a[i] = kmix(a[i], a[i + h], x);
  }
  template <class T, class S> void run(T wide, S one) { long i = 0; for (; i + 8 <= h; i += 8) wide(i); for (; i < h; i++) one(i); }
  // eq round: the polynomial is q0 + m0 Y + m1 Y^2
  void begin_eq(const u128 *r, int k) { h = A.size() / 2; if (k) W = keq_fast(r + 1, k - 1); }
  void eq(u128 *m) {
    Ac s = A0, t = A0;
    m[0] = m[1] = 0;
    run([&](long i) { E a = kload(&A[i]), b = kload(&B[i]), c = kload(&A[i + h]), d = kload(&B[i + h]), w = kload(&W[i]); Ac p = A0;
          mac(&p, a, ex(b, d)), mac(&p, ex(a, c), b), mac(&s, kred(p), w), mac(&t, kmul(ex(a, c), ex(b, d)), w); },
        [&](long i) { u128 a = A[i] ^ A[i + h], b = B[i] ^ B[i + h]; m[0] ^= kmul(W[i], kmul(A[i], b) ^ kmul(a, B[i])), m[1] ^= kmul(W[i], kmul(a, b)); });
    m[0] ^= ksum(kred(s)), m[1] ^= ksum(kred(t));
  }
  void fold_eq(u128 x) { fold(A, h, x), fold(B, h, x), h /= 2; for (long i = 0; i < h; i++) W[i] ^= W[i + h]; }
  // sum round on W A B: coefficients 0, 2 and 3
  void begin_sum() { h = A.size() / 2; }
  void cubic(u128 *m) {
    Ac s0 = A0, s2 = A0, s3 = A0;
    m[0] = m[1] = m[2] = 0;
    run([&](long i) { E a = kload(&A[i]), b = kload(&B[i]), c = kload(&A[i + h]), d = kload(&B[i + h]), w = kload(&W[i]), u = ex(w, kload(&W[i + h])),
            p0 = kmul(a, b), p2 = kmul(ex(a, c), ex(b, d)), p1 = ex3(kmul(c, d), p0, p2);
          mac(&s0, w, p0), mac(&s2, w, p2), mac(&s2, u, p1), mac(&s3, u, p2); },
        [&](long i) { u128 p0 = kmul(A[i], B[i]), p2 = kmul(A[i] ^ A[i + h], B[i] ^ B[i + h]), p1 = kmul(A[i + h], B[i + h]) ^ p0 ^ p2, u = W[i] ^ W[i + h];
          m[0] ^= kmul(W[i], p0), m[1] ^= kmul(W[i], p2) ^ kmul(u, p1), m[2] ^= kmul(u, p2); });
    m[0] ^= ksum(kred(s0)), m[1] ^= ksum(kred(s2)), m[2] ^= ksum(kred(s3));
  }
  void fold_cubic(u128 x) { fold(A, h, x), fold(B, h, x), fold(W, h, x), h /= 2; }
  // sum round on A B: coefficients 0 and 2
  void quad(u128 *m) {
    Ac s = A0, t = A0;
    m[0] = m[1] = 0;
    run([&](long i) { E a = kload(&A[i]), b = kload(&B[i]); mac(&s, a, b), mac(&t, ex(a, kload(&A[i + h])), ex(b, kload(&B[i + h]))); },
        [&](long i) { m[0] ^= kmul(A[i], B[i]), m[1] ^= kmul(A[i] ^ A[i + h], B[i] ^ B[i + h]); });
    m[0] ^= ksum(kred(s)), m[1] ^= ksum(kred(t));
  }
  void fold_quad(u128 x) { fold(A, h, x), fold(B, h, x), h /= 2; }
};
// A tree above its leaves. Level k has the factors A[k], B[k] of its entries, entry 2 y and 2 y + 1 of the level below.
// In a twisted tree of seven levels, B[k] is entry 2 y + 1 raised to the power 2^(2^(6 - k)), so that the root is the product of leaf(beta)^(2^beta).
struct Tree {
  vector<KV> A, B;
  KV root;
  Tree(KV leaf, int levels, bool twisted) : A(levels), B(levels) {
    for (int k = levels; k--;) {
      long h = leaf.size() / 2;
      A[k].resize(h), B[k].resize(h);
      for (long i = 0; i < h; i++) A[k][i] = leaf[2 * i], B[k][i] = leaf[2 * i + 1];
      leaf.resize(h);
      long i = 0;
      for (; i + 8 <= h; i += 8) {
        E b = kload(&B[k][i]);
        if (twisted) { for (int j = 1 << 6 - k; j--;) b = ksq(b); kstore(&B[k][i], b); }
        kstore(&leaf[i], kmul(kload(&A[k][i]), b));
      }
      for (; i < h; i++) leaf[i] = kmul(A[k][i], B[k][i] = twisted ? kfrob(B[k][i], 1 << 6 - k) : B[k][i]);
    }
    root = leaf;
  }
  AI E ksq(E a) { V l0 = CL(a.l, a.l, 0), l1 = CL(a.l, a.l, 0x11), h0 = CL(a.h, a.h, 0), h1 = CL(a.h, a.h, 0x11); return kred((Ac){l0, l1, h0, h1, vx(l0, h0), vx(l1, h1)}); }
};
// The twisted tree over 2^15 instances base^word. Its top three levels are a Tree. On the four lower ones, a factor is
// a power of the base by at most eight bits of the word, and is looked up when it is needed.
struct Powers {
  typedef Products::Tab Tab;
  enum { X = 15 };
  struct Row { int base; u128 word; }; // base < 0: row number ~base of those whose base depends on the bit
  vector<Row> row;
  KV base, by_bit;
  vector<Tab> tab; // for each base a, the powers 0..15 of a^(2^j) for j = 0, 1, 2, 4, 8, 12
  std::unique_ptr<Tree> special, top;
  E *T;
  Powers() : T((E *)big(sizeof(E) << X + 3)) {}
  void build() {
    tab.resize(6 * base.size());
    for (size_t i = 0; i < base.size(); i++) {
      u128 a = base[i], b = kmul(a, a), c = kmul(b, b), d = kmul(c, c), lo[8] = {1, a, b, kmul(a, b), c, kmul(c, a), kmul(c, b), kmul(c, kmul(a, b))};
      Tab t = {kload(lo), kmul(kload(lo), kbc(d))};
      for (int j = 0, u = 0; j <= 12; j++, t = {Tree::ksq(t.a), Tree::ksq(t.b)}) if (j < 3 || j % 4 == 0) tab[6 * i + u++] = t;
    }
    KV f;
    for (auto &r : row) if (r.base < 0) for (int i = 0; i < 128; i++) f.push_back(r.word >> i & 1 ? by_bit[i] : 1);
    special.reset(new Tree(f, 7, true));
    KV n(8l << X);
    for (long x = 0; x < 1 << X; x++) { E a, b; factors(3, x, &a, &b), kstore(&n[8 * x], kmul(a, b)); }
    top.reset(new Tree(n, 3, true));
  }
  void factors(int k, long x, E *A, E *B) {
    int n = 1 << k - 3, w = 64 >> k;
    if (x >= (long)row.size()) { for (int j = 0; j < n; j++) A[j] = B[j] = kbc(1); return; }
    const Row &r = row[x];
    if (r.base < 0) { for (int j = 0; j < n; j++) A[j] = kload(&special->A[k][(~r.base * n + j) * 8]), B[j] = kload(&special->B[k][(~r.base * n + j) * 8]); return; }
    const Tab *t = &tab[6 * r.base];
    V y = _mm512_broadcast_i32x4(uf(r.word)), at = _mm512_mullo_epi64(_mm512_setr_epi64(0, 2, 4, 6, 8, 10, 12, 14), _mm512_set1_epi64(w)), m = _mm512_set1_epi64((1 << w) - 1);
    for (int j = 0; j < n; j++, at = _mm512_add_epi64(at, _mm512_set1_epi64(16 * w))) {
      V z = _mm512_srlv_epi64(_mm512_permutexvar_epi64(_mm512_srli_epi64(at, 6), y), _mm512_and_si512(at, _mm512_set1_epi64(63)));
      if (k == 3) A[j] = kmul(Products::look(t[0], z), Products::look(t[3], _mm512_srli_epi64(z, 4))), B[j] = kmul(Products::look(t[4], _mm512_srli_epi64(z, 8)), Products::look(t[5], _mm512_srli_epi64(z, 12)));
      else A[j] = Products::look(t[0], _mm512_and_si512(z, m)), B[j] = Products::look(t[7 - k], _mm512_and_si512(Products::down(z, w), m));
    }
  }
  // Entry (x, s) has the weight eq(r[s % 2], x) ws[s].
  struct Weights { KV r[2], ws; };
  // A layer on one of the lower levels. While the rounds fold x, the first factors carry ws.
  struct Layer : Small {
    Powers *I;
    int k, t = 0;
    Weights w;
    KV e[2];
    u128 pre[2] = {1, 1}, last;
    Layer(Powers *I, int k, const Weights &w) : I(I), k(k), w(w) {}
    void begin_sum() {}
    void source(long x, E *o) { int n = 1 << k - 3; I->factors(k, x, o, o + n); for (int j = 0; j < n; j++) o[j] = kmul(o[j], kload(&w.ws[8 * j])); }
    // row x of the table as it is after t rounds
    E *current(long x, E *o) {
      int n = 2 << k - 3;
      if (!t) return source(x, o), o;
      E y = kbc(last), *d = I->T + x * n, *u = d + ((long)n << X - t), *z = d;
      if (t == 1) z = o, u = o + n, source(x, z), source(x + (1 << X - 1), u);
      for (int j = 0; j < n; j++) d[j] = kmix(z[j], u[j], y);
      return d;
    }
    void cubic(u128 *m) {
      if (t >= X) return Small::cubic(m);
      int n = 1 << k - 3;
      long half = 1l << X - 1 - t;
      for (int i = 0; i < 2; i++) if (!t) e[i] = keq_fast(&w.r[i][1], X - 1); else for (long x = 0; x < half; x++) e[i][x] ^= e[i][x + half];
      Ac s[3] = {};
      E o[2][32];
      for (long x = 0; x < half; x++) {
        E *a = current(x, o[0]), *b = current(x + half, o[1]), y = kbc(e[0][x]), z = kbc(e[1][x]);
        Ac p[3] = {};
        for (int j = 0; j < n; j++) mac(p, a[j], a[n + j]), mac(p + 1, b[j], b[n + j]), mac(p + 2, ex(a[j], b[j]), ex(a[n + j], b[n + j]));
        y = (E){_mm512_mask_blend_epi64(0xaa, y.l, z.l), _mm512_mask_blend_epi64(0xaa, y.h, z.h)};
        for (int i = 0; i < 3; i++) mac(s + i, kred(p[i]), y);
      }
      m[0] = m[1] = m[2] = 0;
      for (int i = 0; i < 2; i++) { // (1 + r + Y) (q0 + q1 Y + q2 Y^2)
        u128 q[3] = {}, c = w.r[i][t] ^ 1;
        for (int j = 0; j < 3; j++) { E y = kred(s[j]); for (int l = i; l < 8; l += 2) q[j] ^= kget(y, l); q[j] = kmul(q[j], pre[i]); }
        m[0] ^= kmul(c, q[0]), m[1] ^= kmul(c, q[2]) ^ q[0] ^ q[1] ^ q[2], m[2] ^= q[2];
      }
    }
    void fold_cubic(u128 y) {
      if (t >= X) return Small::fold_cubic(y);
      for (int i = 0; i < 2; i++) pre[i] = kmul(pre[i], w.r[i][t] ^ y ^ 1);
      last = y;
      if (++t < X) return;
      E *d = current(0, 0);
      for (int s = 0; s < 1 << k; s++) A.push_back(kmul(kget(d[s / 8], s % 8), kinv(w.ws[s]))), B.push_back(kget(d[(1 << k - 3) + s / 8], s % 8)), W.push_back(kmul(pre[s % 2], w.ws[s]));
      Small::begin_sum();
    }
  };
  // The last rounds, on the weights times the leaves. The sum over the bits comes first while the rounds fold x.
  struct Leaves : Small {
    Powers *I;
    Weights w;
    Small s[2];
    KV x;
    Leaves(Powers *I, const Weights &w) : I(I), w(w) {
      if (!I) return;
      Powers &P = *I;
      for (int i = 0; i < 2; i++) {
        std::unique_ptr<LM> m(new LM), o(new LM);
        F c[128] = {}, d[128] = {};
        u128 all = 0;
        for (int j = i; j < 128; j += 2) all ^= w.ws[j], c[j] = uf(w.ws[j]), d[j] = uf(kmul(w.ws[j], P.by_bit[j] ^ 1));
        lm_make(m.get(), c), lm_make(o.get(), d);
        s[i].A = keq_fast(&w.r[i][0], X), s[i].B.assign(1 << X, all), s[i].begin_sum();
        u128 word = 0, sum = 0;
        for (size_t j = 0; j < P.row.size(); j++) {
          Row &r = P.row[j];
          if (r.base >= 0 && r.word != word) sum = fu(lm_ap(m.get(), uf(word = r.word)));
          s[i].B[j] ^= r.base < 0 ? fu(lm_ap(o.get(), uf(r.word))) : kmul(sum, P.base[r.base] ^ 1);
        }
      }
    }
    void quad(u128 *m) { if (x.size() >= X) return Small::quad(m); u128 y[2]; s[0].quad(m), s[1].quad(y), m[0] ^= y[0], m[1] ^= y[1]; }
    void fold_quad(u128 y) {
      if (x.size() >= X) return Small::fold_quad(y);
      s[0].fold_quad(y), s[1].fold_quad(y), x.push_back(y);
      if (x.size() < X) return;
      Powers &P = *I;
      KV e = keq_fast(&x[0], X), c(128);
      B.assign(128, 1);
      for (size_t j = 0, i; j < P.row.size(); j = i) { // rows with one word at a time
        Row &r = P.row[j];
        u128 z = 0;
        for (i = j; i < P.row.size() && (i == j || (r.base >= 0 && P.row[i].base >= 0 && P.row[i].word == r.word)); i++) z ^= r.base < 0 ? e[i] : kmul(e[i], P.base[P.row[i].base] ^ 1);
        for (int u = 0; u < 128; u++) (r.base < 0 ? c : B)[u] ^= z & -(r.word >> u & 1);
      }
      for (int u = 0; u < 128; u++) B[u] ^= kmul(c[u], P.by_bit[u] ^ 1), A.push_back(kmul(s[u % 2].A[0], w.ws[u]));
      begin_sum();
    }
  };
};
} // namespace sig
