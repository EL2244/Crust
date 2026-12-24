// The products over the bits of each slot: level k has the nodes p < 2^k, and node p covers 2^(18 - k) bits.
// Levels up to 14 are stored, eight slots to a vector. Lower nodes are looked up by the nibbles of their word, or summed from its bits.
#pragma once
#include "planes.h"
#include "layout.h"
namespace sig {
using std::vector;
static KV keq_fast(const u128 *r, int n, u128 s = 1) { // s eq(r, .)
  if (n < 8) { KV o = keq(r, n); for (auto &x : o) x = kmul(x, s); return o; }
  int lo = n / 2;
  KV a = keq(r, n - lo), b = keq(r + n - lo, lo), o(1ul << n);
  for (long i = 0; i < (long)a.size(); i++) { E x = kbc(kmul(a[i], s)); for (long j = 0; j < 1l << lo; j += 8) kstore(&o[(i << lo) + j], kmul(x, kload(&b[j]))); }
  return o;
}
struct Products {
  enum { STORED = 14, BLOCK = 16, UNITS = 16, ON_BITS = 5 };
  struct Tab { E a, b; }; // sixteen values
  int L, words, kb;
  long n, G, cnt[BITS + 1];
  const V *W;
  KV h; // g^kappa for each bit
  E *lev[STORED + 1], *T, *hold;
  Tab *nib; // the values of each node of level 16
  V *acc, *Y;
  Products(int L, int words, const u64 *W) : L(L), words(words), kb(L < 9 ? L - 3 : 6), n(1l << L), G(n / 8), W((const V *)W), h(1 << BITS, 1) {
    cnt[BITS] = 64l * words;
    for (int k = BITS; k--;) cnt[k] = (cnt[k + 1] + 1) / 2;
    for (int k = 0; k <= STORED; k++) lev[k] = (E *)big(sizeof(E) * G * (cnt[k] + 1));
    int s = std::min<int>(kb, ON_BITS);
    T = (E *)big(sizeof(E) * (cnt[BITS] + 4) * std::max(G >> s, G / 32)), hold = (E *)big(sizeof(E) * G * 14), nib = (Tab *)big(sizeof(Tab) * cnt[16]);
    acc = (V *)big(1024 * std::max(G, pow3(s) * (G >> s))), Y = (V *)big(512l * UNITS * pow3(s - 2));
  }
  AI E look(const Tab &t, V i) { return (E){_mm512_permutex2var_epi64(t.a.l, i, t.b.l), _mm512_permutex2var_epi64(t.a.h, i, t.b.h)}; }
  AI Tab scale(const Tab &t, E x) { return {kmul(t.a, x), kmul(t.b, x)}; }
  AI V down(V x, int s) { return _mm512_srlv_epi64(x, _mm512_set1_epi64(s)); }
  void build() {
    for (long p = 0; p < cnt[16]; p++) {
      const u128 *x = &h[4 * p], y = kmul(x[0], x[1]), lo[8] = {1, x[0], x[1], y, 1, x[0], x[1], y}, z = kmul(x[2], x[3]), c[8] = {1, 1, 1, 1, x[2], x[2], x[2], x[2]}, d[8] = {x[3], x[3], x[3], x[3], z, z, z, z};
      nib[p] = {kmul(kload(lo), kload(c)), kmul(kload(lo), kload(d))};
    }
    E *cur = hold + 13 * G;
    auto climb = [&](int k, long p) { // cur is node p of level k
      for (; p & 1; k--, p /= 2) for (long g = 0; g < G; g++) stream(&lev[k - 1][p / 2 * G + g], cur[g] = kmul(cur[g], hold[k * G + g]));
      memcpy(hold + k * G, cur, sizeof(E) * G);
    };
    for (long w = 0; w < words; w++) {
      const Tab *t = nib + 16 * w;
      for (long g = 0; g < G; g++) {
        V x = W[w * G + g];
        E a[8];
        U_ for (int i = 0; i < 8; i++) a[i] = kmul(look(t[2 * i], _mm512_srli_epi64(x, 8 * i)), look(t[2 * i + 1], _mm512_srli_epi64(x, 8 * i + 4)));
        U_ for (int i = 0; i < 4; i++) stream(&lev[14][(4 * w + i) * G + g], a[i] = kmul(a[2 * i], a[2 * i + 1]));
        U_ for (int i = 0; i < 2; i++) stream(&lev[13][(2 * w + i) * G + g], a[i] = kmul(a[2 * i], a[2 * i + 1]));
        stream(&lev[12][w * G + g], cur[g] = kmul(a[0], a[1]));
      }
      climb(12, w);
    }
    for (int k = 12; k; k--)
      if (cnt[k] & 1) { for (long g = 0; g < G; g++) lev[k][cnt[k] * G + g] = cur[g] = kbc(1); climb(k, cnt[k]); }
    _mm_sfence();
  }
  KV level(int k, long p) { KV o(n); for (long g = 0; g < G; g++) kstore(&o[8 * g], lev[k][p * G + g]); return o; }

  // One product layer, from level k at the point (rj, rp) to its factors on level k + 1. The rounds take the low kb bits of
  // the group of eight slots, then p, low bit first, then the remaining bits of the slot, low bit first.
  // One pass serves the first s1 rounds. A second pass folds them into T, and serves the other rounds on groups.
  int k, t, s1;
  long np; // pairs of factors
  KV rj, rp, wp, x, a, b;
  vector<E> ej;
  Grid grid;
  static int place(int L, int k, int t) { int kb = L < 9 ? L - 3 : 6; return t < kb ? L - 4 - t : t < kb + k ? L + k - 1 - (t - kb) : t < kb + k + 3 ? L - 1 - (t - kb - k) : L - 1 - (t - k); }
  void begin(int k_, const u128 *r) { k = k_, t = 0, rj.assign(r, r + L), rp.assign(r + L, r + L + k), wp = keq_fast(&rp[0], k), np = cnt[k], x.clear(), s1 = k < 16 ? 3 : std::min<int>(kb, ON_BITS); }
  // eq of the top bits and of the three lowest coordinates
  void lanes(int top) { KV r(&rj[0], &rj[top]); r.insert(r.end(), &rj[L - 3], &rj[L - 3] + 3); KV e = keq_fast(&r[0], top + 3); ej.resize(1 << top); for (long i = 0; i < 1 << top; i++) ej[i] = kload(&e[8 * i]); }
  // the weights of the groups that rounds from..t - 1 fold into one
  KV folded(int from) { KV r(x.rbegin(), x.rend() - from); return keq(&r[0], t - from); }
  void round(u128 v, u128 *m) {
    if (!t) lanes(L - 3 - s1), grid.reset(s1), k < STORED ? first_stored() : k == 14 ? first_looked_up<true>() : k == 15 ? first_looked_up<false>() : first_on_bits();
    if (t == s1) lanes(L - 3 - kb), grid.reset(kb - s1), second();
    if (t < kb) { u128 r[6]; for (int i = 1; i < grid.s; i++) r[i - 1] = rj[L - 4 - t - i]; return grid.message(r, m); }
    long g = G >> kb;
    if (t < kb + k) {
      int u = k - 1 - (t - kb);
      over_nodes(u, g, m);
      u128 q0 = m[0] ^ 1;
      for (long i = 0; i < (np + 1) / 2; i++) q0 ^= wp[i]; // absent nodes are 1
      m[0] = kmul(v ^ q0, kinv(rp[u])) ^ m[1];
      return;
    }
    if (t == kb + k) { E y = kbc(x.back()); a.resize(8 * g), b.resize(8 * g); for (long i = 0; i < g; i++) kstore(&a[8 * i], kmix(T[i], T[2 * g + i], y)), kstore(&b[8 * i], kmix(T[g + i], T[3 * g + i], y)); }
    int u = t - kb - k, left = L - kb - 1 - u;
    KV r(&rj[0], &rj[std::min(left, L - 3 - kb)]);
    for (int i = L - 3; (int)r.size() < left; i++) r.push_back(rj[i]);
    KV e = keq(&r[0], left);
    m[0] = m[1] = 0;
    for (long i = 0; i < 1l << left; i++) { u128 c = a[2 * i] ^ a[2 * i + 1], d = b[2 * i] ^ b[2 * i + 1]; m[0] ^= kmul(e[i], kmul(a[2 * i], d) ^ kmul(c, b[2 * i])), m[1] ^= kmul(e[i], kmul(c, d)); }
  }
  void fold(u128 y) {
    if (t < kb) grid.fold(y);
    if (t >= kb + k) for (long i = 0; i < 1l << L - 1 - t + k; i++) a[i] = kmix(a[2 * i], a[2 * i + 1], y), b[i] = kmix(b[2 * i], b[2 * i + 1], y);
    x.push_back(y), t++;
  }
  // A round on p. It first applies the folds still due, to two pairs of factors at a time. m gets the values at 0 and infinity.
  void over_nodes(int u, long g, u128 *m) {
    bool first = t == kb;
    int c = 1 << kb - s1;
    if (!first) np = (np + 1) / 2;
    for (long i = 0; i < 1l << u; i++) wp[i] = wp[2 * i] ^ wp[2 * i + 1];
    E f[8], y = kbc(x.back()), one = kbc(1);
    if (first) { KV w = folded(s1); for (int i = 0; i < c; i++) f[i] = kbc(w[i]); }
    vector<Ac> s(2 * g, A0);
    for (long p = 0; p < (np + 1) / 2; p++) {
      E *o = T + 4 * p * g, w = kbc(wp[p]);
      for (long j = 0; j < 4 * g; j++) {
        long q = 2 * p + j / (2 * g);
        if (q >= np) o[j] = one;
        else if (!first) { E *z = T + 4 * q * g + j % (2 * g); ahead(z), ahead(z + 2 * g), o[j] = kmix(z[0], z[2 * g], y); }
        else if (c == 2) { E *z = T + (4 * p * g + j) * 2; ahead(z), ahead(z + 1), o[j] = kmix(z[0], z[1], y); }
        else if (c > 1) { Ac z = A0; for (int i = 0; i < c; i++) ahead(T + (4 * p * g + j) * c + i), mac(&z, T[(4 * p * g + j) * c + i], f[i]); o[j] = kred(z); }
      }
      for (long i = 0; i < g; i++) mac(&s[2 * i], kmul(o[i], o[g + i]), w), mac(&s[2 * i + 1], kmul(ex(o[i], o[2 * g + i]), ex(o[g + i], o[3 * g + i])), w);
    }
    A3 z[2] = {};
    for (long i = 0; i < 2 * g; i++) mc3(z + i % 2, kred(s[i]), ej[i / 2]);
    m[0] = kred(z[0]), m[1] = kred(z[1]);
  }
#include "passes.h"
};
} // namespace sig
