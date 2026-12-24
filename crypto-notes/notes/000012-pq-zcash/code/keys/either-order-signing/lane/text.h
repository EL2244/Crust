// The lane's verifier, round by round, as one text. B runs it: on values (to prove or to check), or as constraints.
// When B proves, the functions passed to recv() compute the messages.
#pragma once
#include "trees.h"
#include <map>
#include <memory>
namespace sig {
template <class B> struct Text {
  typedef typename B::V V;
  typedef vector<V> LV;
  typedef vector<std::pair<V, V>> PV;
  B &b;
  Form form;
  const Matrix &A;
  int L;
  Ring *R = 0;   // the prover's state
  Products *S = 0;
  Powers *I = 0;
  Text(B &b, Form f, const Matrix &A, int L) : b(b), form(f), A(A), L(L) {}
  // the claim that the base takes over: sum over slots j and words w of eq(rc, j) word[w] sum_z bit[z] b_j(w, z) = v
  LV rc, nu, word, bit;
  V v0;

  u128 val(const V &a) { return kcan(b.val(a)); }
  KV vals(const LV &a) { KV o; for (auto &x : a) o.push_back(val(x)); return o; }
  V one() { return b.con(1); }
  V add(const V &x, const V &y) { return b.add(x, y); }
  V inc(const V &x) { return add(x, one()); }
  V mul(const V &x, const V &y) { return b.kdot({{x, y}}); }
  V mix(const V &x, const V &y, const V &c) { return add(x, mul(c, add(x, y))); }
  void same(const V &x, const V &y, const char *check) { b.zero(b.can(add(x, y)), check); }
  V dot(const V *x, const V *y, long n) { PV p; for (long i = 0; i < n; i++) p.push_back({x[i], y[i]}); return b.kdot(p); }
  LV eqt(const V *r, int n, long c = -1) { // the first coordinate is the top bit
    if (c < 0 || c > 1l << n) c = 1l << n;
    if (n < 2) { LV o{n ? inc(r[0]) : one()}; if (n && c > 1) o.push_back(r[0]); return o; }
    int lo = n / 2;
    LV x = eqt(r, n - lo, c + (1 << lo) - 1 >> lo), y = eqt(r + n - lo, lo, c), o;
    for (long i = 0; i < c; i++) o.push_back(mul(x[i >> lo], y[i & (1 << lo) - 1]));
    return o;
  }
  V eq(const V *r, const V *s, int n, V x) { for (int i = 0; i < n; i++) x = mul(x, inc(add(r[i], s[i]))); return x; }
  LV twist(const LV &r, int j) { LV o; for (auto &x : r) o.push_back(b.frob(x, j)); return o; }

  // ---- rounds over K'
  V eq_round(V &v, const V &r, const LV &m) { V x = b.coin(2); v = add(v, b.kdot({{r, add(m[0], m[1])}, {x, m[0]}, {b.frob(x, 1), m[1]}})); return x; }
  template <class S> V quad_round(V &v, S &s) {
    LV m = b.recv(2, [&](u128 *o) { s.quad(o); });
    V x = b.coin(2);
    v = add(m[0], b.kdot({{x, add(v, m[1])}, {b.frob(x, 1), m[1]}}));
    if (R) s.fold_quad(val(x));
    return x;
  }
  template <class S> V cubic_round(V &v, S &s) {
    LV m = b.recv(3, [&](u128 *o) { s.cubic(o); });
    V x = b.coin(3), y = b.frob(x, 1);
    v = add(m[0], b.kdot({{x, add(v, add(m[1], m[2]))}, {y, m[1]}, {mul(x, y), m[2]}}));
    if (R) s.fold_cubic(val(x));
    return x;
  }
  // the end of a product layer: the two factors, with the second one untwisted, and the new coordinate
  V factors(V &v, const V &w, bool weighted, u128 x, u128 y, int tw = 0) {
    LV m = b.recv(2, [&](u128 *o) { o[0] = x, o[1] = y; });
    V p = mul(m[0], m[1]);
    same(v, weighted ? mul(w, p) : p, "product");
    V c = b.coin(1);
    v = mix(m[0], tw ? b.frob(m[1], -tw) : m[1], c);
    return c;
  }
  void eq_layer(V &v, LV &r, Tree *T, int k) {
    Small s;
    if (R) s.A.swap(T->A[k]), s.B.swap(T->B[k]), s.begin_eq(vals(r).data(), r.size());
    for (auto &x : r) { x = eq_round(v, x, b.recv(2, [&](u128 *o) { s.eq(o); })); if (R) s.fold_eq(val(x)); }
    r.push_back(factors(v, one(), 0, R ? s.A[0] : 0, R ? s.B[0] : 0));
  }
  // a layer with a public table of weights, whose extension w() evaluates
  template <class S, class T> LV sum_layer(V &v, int n, S &s, T w, int tw = 0) {
    LV r;
    s.begin_sum();
    for (int i = 0; i < n; i++) r.push_back(cubic_round(v, s));
    V y = w(r);
    r.push_back(factors(v, y, 1, R ? s.A[0] : 0, R ? s.B[0] : 0, tw));
    return r;
  }
  // After a twisted layer, entry (x, 0) has the weight (1 + c) eq(r, x), and entry (x, 1) the weight c eq(r', x), with r' = r^(2^-tw).
  struct Split { LV r, s; V c; };
  Split split_at(LV r, int tw) { V c = r.back(); r.pop_back(); return {r, twist(r, -tw), c}; }
  KV table(const Split &p) {
    int n = p.r.size();
    KV x = keq_fast(vals(p.r).data(), n, 1 ^ val(p.c)), y = keq_fast(vals(p.s).data(), n, val(p.c)), o(2l << n);
    for (long i = 0; i < 1l << n; i++) o[2 * i] = x[i], o[2 * i + 1] = y[i];
    return o;
  }
  V weight(const Split &p, const LV &y) { int n = p.r.size(); return b.kdot({{eq(&p.r[0], &y[0], n, inc(p.c)), inc(y[n])}, {eq(&p.s[0], &y[0], n, p.c), y[n]}}); }
  Powers::Weights weights_of(const Split &p) {
    int n = p.r.size() - Powers::X;
    Powers::Weights w{{vals(p.r), vals(p.s)}};
    KV x = keq_fast(&w.r[0][Powers::X], n, 1 ^ val(p.c)), y = keq_fast(&w.r[1][Powers::X], n, val(p.c));
    for (long i = 0; i < 1l << n; i++) w.ws.push_back(x[i]), w.ws.push_back(y[i]);
    return w;
  }
  // layers from..to - 1 of a twisted tree
  Split twisted(V &v, Split p, Tree *T, int from, int to = 7) {
    for (int k = from; k < to; k++) {
      Small s;
      if (R) s.A.swap(T->A[k]), s.B.swap(T->B[k]), s.W = table(p);
      p = split_at(sum_layer(v, p.r.size() + 1, s, [&](const LV &y) { return weight(p, y); }, 64 >> k), 64 >> k);
    }
    return p;
  }

  // ---- the prime field in the exponent: [a] = g^a. An instance claims out = base^word.
  struct Word { int id; bool neg; Word operator~() const { return {id, !neg}; } }; // the complement of a word is its negative
  struct Inst { V base, out; Word w; bool bytes; };
  LV wd;
  vector<Inst> inst;
  std::map<u128, int> consts;
  Word name(const V &x) { wd.push_back(x); return {(int)wd.size() - 1, false}; }
  Word cw(u128 c) { auto i = consts.find(c); return i == consts.end() ? Word{consts[c] = name(b.con(c)).id, false} : Word{i->second, false}; }
  u128 bits_of(Word w) { u128 x = b.val(wd[w.id]) & M; return w.neg ? x ^ M : x; }
  u128 num(Word w) { return pcut(bits_of(w)); }
  void claim(const V &base, Word w, const V &out) { inst.push_back({base, out, w, false}); }
  V pw(const V &base, Word w) { V o = b.recv(1, [&](u128 *x) { *x = b.forge(kpow(val(base), bits_of(w)), "power"); })[0]; claim(base, w, o); return o; }
  V g() { return b.con(2); }
  Word sent(u128 x) { return name(b.recv(1, [&](u128 *o) { *o = x; })[0]); }
  Word opened(const V &y, u128 x) { Word w = sent(x); claim(g(), w, y); return w; } // the word a with [a] = y
  // A value with a sign: [a], or [-a] if neg. Signs save words, since [(1 - r) a] = [a] [-r a].
  struct Sg { V v; bool neg = false; };
  typedef vector<Sg> SV;
  V pw(const Sg &a, Word w) { return pw(a.v, a.neg ? ~w : w); }
  Word opened(const Sg &y, u128 x) { Word w = sent(x); claim(g(), y.neg ? ~w : w, y.v); return w; }
  std::pair<Sg, Sg> split(const Sg &s, Word r) { V p = pw(s.v, ~r); return {{mul(s.v, p), s.neg}, {p, !s.neg}}; } // (1 - r) s, and r s
  Sg emix(const Sg &x, const Sg &y, Word r) {
    if (x.neg != y.neg) return {mul(x.v, pw(mul(x.v, y.v), ~r)), x.neg};
    V a = split(x, r).first.v;
    return {mul(a, pw(y.v, r)), x.neg};
  }
  Sg efold(SV t, const Word *r) { // a missing entry is [0]
    for (; t.size() > 1; r++) { size_t n = t.size(); for (size_t i = 0; 2 * i < n; i++) t[i] = 2 * i + 1 < n ? emix(t[2 * i], t[2 * i + 1], *r) : split(t[2 * i], *r).first; t.resize((n + 1) / 2); }
    return t[0];
  }
  static bool odd(int i) { return __builtin_parity(i); } // the signs of eeq(), with which efold() takes one word a step
  SV eeq(const Word *r, int n) { SV t{{g()}}; for (int k = 0; k < n; k++) { t.resize(2 << k); for (int i = 0; i < 1 << k; i++) std::tie(t[i], t[i + (1 << k)]) = split(t[i], r[k]); } return t; }
  // the same for eight coordinates, without signs: [eq of the low four] to the power eq of the high four
  LV eeq8(const Word *r) {
    SV lo = eeq(r, 4), hi = eeq(r + 4, 4);
    LV t;
    KV u{num(r[4]), num(r[5]), num(r[6]), num(r[7])}, w = peq(&u[0], 4);
    for (int i = 0; i < 16; i++) { Word y = opened(hi[i], w[i]); for (auto &a : lo) t.push_back(pw(a, y)); }
    return t;
  }
  template <class C> Word eround(V &v, int d, C coef) {
    LV c = b.recv(d + 1, [&](u128 *o) { coef(o); for (int i = 0; i <= d; i++) o[i] = gpow(o[i]); });
    V s = b.frob(c[0], 1);
    for (int i = 1; i <= d; i++) s = mul(s, c[i]);
    same(s, v, "round");
    Word x = name(b.coin(3));
    v = c[d];
    for (int i = d; i--;) v = mul(pw(v, x), c[i]);
    return x;
  }
  LV byte_base; // [p(x)] for the polynomial p of a coin's signed bytes is the product of base(beta)^(2^beta) over its bits
  V bytes(const V &c, u128 x) { V o = b.recv(1, [&](u128 *y) { *y = gpow(pbytes(b.val(c), x)); })[0]; inst.push_back({one(), o, name(c), true}); return o; }
  // [H] for H = sum eq(m) eq(d) eta(m + d), by the carries of the sum
  V carries(const Word *n, const Word *m, const Word *d) {
    V s = g(), u = one(); // the sums without a carry, and minus those with one
    for (int t = 0; t < 8; t++) {
      V x[2][3] = {{}, {one(), one(), one()}}; // times (1 - m)(1 - d), 2 m d - m - d, and m d
      for (int c = 0; c < (t ? 2 : 1); c++) { V y = c ? u : s, p = pw(y, ~m[t]), q = mul(p, pw(y, ~d[t])), r = x[c][2] = pw(p, ~d[t]); q = mul(q, r), x[c][0] = mul(y, q), x[c][1] = mul(q, r); }
      s = mul(x[0][0], pw(mul(mul(x[0][0], x[0][1]), x[1][0]), ~n[t]));
      V y = mul(x[0][2], x[1][1]), z = pw(y, cw(M - 1));
      u = mul(z, pw(mul(y, x[1][2]), n[t]));
    }
    return mul(s, u);
  }

  // ---- steps 1 and 2 under a top. They end with [v], the words of the polynomials, the tables of bases and the words of y.
  Word pword[POLYS];
  LV tab[3];
  vector<Word> ya, yb;
  struct Head { SV c; V v; Sg *e1, *e2, *rho; Word rn[8]; };
  // step 1 and the rounds on the coefficients of the error
  Head head() {
    int na = 1 << L - 5;
    Head h;
    LV c = b.coins(3, na + 104), q = b.recv(76, [&](u128 *o) { KV y; for (auto &x : c) y.push_back(b.val(x)); auto t = R->quotient(&y[0]); for (int i = 0; i < 76; i++) o[i] = t[i] + ((i128)1 << 103); });
    for (auto &x : q) b.zero(b.high(x, 104), "quotient");
    Word x = name(b.coin(8));
    if (R) R->at(num(x));
    LV xp{g()}, less{one()}; // [x^k], and [-(1 + x + .. + x^(k - 1))]
    V more = one();
    u128 x16 = num(x);
    for (int k = 0; k < 16; k++) {
      V n = pw(xp[k], cw(M - 1));
      byte_base.resize(8 * k + 7, b.frob(xp[k], -8 * k)), byte_base.push_back(b.frob(n, -8 * k));
      less.push_back(mul(less[k], n)), more = mul(more, xp[k]), xp.push_back(pw(xp[k], x));
    }
    for (int i = 0; i < 4; i++) x16 = pmul(x16, x16);
    Word y16 = opened(xp[16], x16);
    for (int i = 0; i < na + 104; i++) { // the complement of a signed byte a is -a - 1
      bool neg = i >= na + 64 && odd(i < na + 72 ? i - na - 64 : i - na - 72 & 15);
      h.c.push_back({neg ? mul(bytes(add(c[i], b.con(~(u128)0)), num(x)), more) : bytes(c[i], num(x)), neg});
    }
    h.e1 = &h.c[0], h.e2 = h.e1 + na, h.rho = h.e2 + 64;
    Sg *om = h.rho + 8;
    V v = one();
    for (int k = 76; k--;) { // sixteen coefficients at a time, each less 2^103
      if (k == 75 || k % 16 == 15) v = mul(k == 75 ? v : pw(v, y16), b.frob(less[k % 16 + 1], 103));
      v = mul(v, pw(xp[k % 16], name(q[k])));
    }
    v = pw(v, cw(Q));
    for (auto &r : h.rn) { r = eround(v, 2, [&](u128 *o) { R->coef_pair(o); }); if (R) R->fold_i(num(r)); }
    u128 o2 = 0;
    if (R) { KV t(&R->om[16], &R->om[16] + 16); for (int i = 0; i < 4; i++) Ring::fold(t, num(h.rn[i])); o2 = t[0]; }
    Word w2 = opened(efold(SV(om + 16, om + 32), h.rn), o2), a = sent(R ? R->X[1][0] : 0);
    claim(pw(efold(SV(om, om + 16), h.rn + 4), w2), a, v);
    h.v = pw(g(), a);
    return h;
  }
  // the words of y, and [x] times the rows' weight at the point rj
  V times_e(const Head &h, Word *rj, const V &x) {
    auto ys = [&](vector<Word> &o, Word *r, int n) { SV y = eeq(r, n); KV u; for (int i = 0; i < n; i++) u.push_back(num(r[i])); KV w = peq(&u[0], n); for (int i = 0; i < 1 << n; i++) o.push_back(opened(y[i], w[i])); };
    ys(yb, rj + 1, 5), ys(ya, rj + 6, L - 5);
    V s[3] = {one(), one(), one()};
    u128 t[3] = {};
    for (int i = 0; i < 64; i++) s[i & 1] = mul(s[i & 1], pw(h.e2[i], i & 1 ? ~yb[i / 2] : yb[i / 2])), t[i & 1] = R ? padd(t[i & 1], pmul(R->e2[i], num(yb[i / 2]))) : 0;
    for (size_t i = 0; i < ya.size(); i++) s[2] = mul(s[2], pw(h.e1[i], ya[i])), t[2] = R ? padd(t[2], pmul(R->e1[i], num(ya[i]))) : 0;
    Word w1 = opened(s[2], t[2]), w0 = opened(emix({s[0]}, {s[1], true}, rj[0]), pmix(t[0], t[1], num(rj[0])));
    return pw(pw(x, w1), w0);
  }
  // the words of polynomial p in both rows, from [w] and the coordinate r of the row; again(): those of q times a constant
  std::pair<Sg, Sg> both(int p, const V &y, u128 w, Word r) {
    auto u = split({y}, r);
    pword[p] = opened(u.first, pmul(w, psub(1, num(r)))), pword[P_ROW + p] = opened(u.second, pmul(w, num(r)));
    return u;
  }
  void again(int p, int q, const std::pair<Sg, Sg> &u, u128 c) { for (int s = 0; s < ROWS; s++) pword[P_ROW * s + p] = opened(pw(s ? u.second : u.first, cw(c)), pmul(num(pword[P_ROW * s + q]), c)); }
  // g^kappa for the prover; e holds the exponents of the tables of bases
  void bases(const KV *e) {
    for (int p = 0; p < POLYS; p++) for (int i = 0; i < entries_of(p); i++) {
      u128 y = gpow(pmul(num(pword[p]), e[point_of(p)][i]));
      for (int u = 0; u < planes_of(p); u++, y = kmul(y, y)) S->h[bit_of(p, i, u)] = y;
    }
  }
  // ---- the same in the clear
  KV y, h_; // the weights of the slots, and g^kappa
  struct Clear { KV c; u128 v, *e1, *e2, *rho, rn[8]; };
  template <class C> u128 round(u128 &v, int d, C coef) { // the message leaves out coefficient 1
    LV m = b.recv(d, [&](u128 *o) { u128 t[4]; coef(t); o[0] = t[0]; for (int i = 1; i < d; i++) o[i] = t[i + 1]; });
    u128 r = pcut(b.coin(3)), c1 = psub(v, pcut(m[0])), s = 0;
    for (int i = 0; i < d; i++) c1 = psub(c1, m[i] = pcut(m[i]));
    for (int i = d; --i;) s = pmul(padd(s, m[i]), r);
    v = padd(m[0], pmul(r, padd(c1, s)));
    return r;
  }
  static u128 at(KV t, const u128 *r) { while (t.size() > 1) Ring::fold(t, *r++); return t[0]; }
  static KV folded_eta(const u128 *rn, const u128 *rm) {
    KV w = peq(rn, 8), eta(512);
    for (int i = 0; i < 256; i++) eta[i] = w[i], eta[256 + i] = pneg(w[i]);
    for (int t = 0; t < 8; t++) for (int i = 0; i + (1 << t) < 512; i++) eta[i] = pmix(eta[i], eta[i + (1 << t)], rm[t]);
    return eta;
  }
  Clear clear_head() {
    long na = (2l << L) / 64;
    Clear h;
    KV &c = h.c = b.coins(2, na + 328), q = b.recv(61, [&](u128 *o) { auto t = R->quotient(&c[0]); for (int i = 0; i < 61; i++) o[i] = t[i]; });
    u128 x = pcut(b.coin(7)), &v = h.v = 0;
    for (int k = 61; k--;) { i128 a = q[k]; bool ok = a <= (i128)1 << 100 && a >= -((i128)1 << 100); b.zero(!ok, "quotient"); v = padd(pmul(v, x), ok ? pint(a) : 0); }
    v = pmul(v, Q);
    if (R) R->at(x);
    for (auto &a : c) a = pbytes(a, x);
    h.e1 = &c[0], h.e2 = h.e1 + na, h.rho = h.e2 + 64;
    for (auto &r : h.rn) { r = round(v, 2, [&](u128 *o) { R->coef_pair(o); }); if (R) R->fold_i(r); }
    u128 a = pcut(b.recv(1, [&](u128 *o) { *o = R->X[1][0]; })[0]);
    b.zero(v != pmul(a, at(KV(h.rho + 8, h.rho + 264), h.rn)), "omega");
    v = a;
    return h;
  }
#ifdef MANY
#include "text_many.h"
#else
#include "text_one.h"
#endif

  // ---- step 3. powers(): from [v] = prod base^word to a claim on sum e (base + 1), where e is the table that it returns.
  LV powers(V &v, const LV &w, int n, const KV &base) {
    std::unique_ptr<Tree> T;
    if (R) { KV f(128l << n, 1); for (long i = 0; i < 127l << n; i++) if (b.val(w[i & (1 << n) - 1]) >> (i >> n) & 1) f[i] = base[i & (1 << n) - 1]; T.reset(new Tree(f, n, false)); }
    LV m = b.recv(127, [&](u128 *o) { memcpy(o, &T->root[0], 16 * 127); });
    V p = m[0];
    for (int i = 1; i < 127; i++) p = mul(p, b.frob(m[i], i));
    same(p, v, "powers");
    m.push_back(one());
    LV r = b.coins(4, 7), e = eqt(&r[0], 7);
    v = dot(&e[0], &m[0], 128);
    for (int k = 0; k < n; k++) eq_layer(v, r, T.get(), k);
    LV eb = eqt(&r[0], 7), o = eqt(&r[7], n);
    for (long i = 0; i < 1l << n; i++) o[i] = mul(o[i], b.bits(w[i], &eb[0], 0, 1, 127));
    return o;
  }
  V sum(const LV &a) { V s = b.con(0); for (auto &x : a) s = add(s, x); return s; }
  // from [v] to a claim on level 1 of the slots' trees
  LV to_slots(V &v) {
    Small s;
    KV G;
    if (R) S->build(), G = S->level(0, 0);
    if (form == PLAIN) {
      LV e = powers(v, LV(y.begin(), y.end()), L, G);
      v = add(inc(v), sum(e));
      if (R) s.W = vals(e), s.A = S->level(1, 0), s.B = S->level(1, 1);
      return sum_layer(v, L, s, [&](const LV &x) { LV t = eqt(&x[0], L); return dot(&t[0], &e[0], 1l << L); });
    }
    std::unique_ptr<Tree> T, U;
    if (R) { KV f(128l << L, 1); for (long i = 0; i < 128l << L; i++) if (bits_of(yb[i >> 7 & 31]) >> (i & 127) & 1) f[i] = G[i >> 7]; T.reset(new Tree(f, 7, true)), U.reset(new Tree(T->root, 5, false)); }
    LV w;
    for (auto &x : ya) w.push_back(wd[x.id]);
    LV e = powers(v, w, L - 5, R ? U->root : G);
    v = add(inc(v), sum(e));
    if (R) s.W = vals(e), s.A.swap(U->A[0]), s.B.swap(U->B[0]);
    LV r = sum_layer(v, L - 5, s, [&](const LV &x) { LV t = eqt(&x[0], L - 5); return dot(&t[0], &e[0], e.size()); });
    for (int k = 1; k < 5; k++) eq_layer(v, r, U.get(), k);
    Small z;
    if (R) z.A.swap(T->A[0]), z.B.swap(T->B[0]), z.begin_eq(vals(r).data(), L);
    for (auto &x : r) { x = eq_round(v, x, b.recv(2, [&](u128 *o) { z.eq(o); })); if (R) z.fold_eq(val(x)); }
    r.push_back(factors(v, one(), 0, R ? z.A[0] : 0, R ? z.B[0] : 0, 64));
    Split p = twisted(v, split_at(r, 64), T.get(), 1);
    LV c[2]; // e(a, b) = eq(r_a, a) c0(b) + eq(r'_a, a) c1(b)
    for (int u = 0; u < 2; u++) {
      const LV &q = u ? p.s : p.r;
      LV eb = eqt(&q[L], 6);
      c[u] = eqt(&q[L - 5], 5);
      for (int i = 0; i < 32; i++) c[u][i] = mul(mul(c[u][i], u ? p.c : inc(p.c)), b.bits(wd[yb[i].id], &eb[0], u, 2, 64 - u));
    }
    v = add(inc(v), add(sum(c[0]), sum(c[1])));
    if (R) {
      KV x = keq(vals(p.r).data(), L - 5), x1 = keq(vals(p.s).data(), L - 5);
      s.W.resize(1l << L), s.A = S->level(1, 0), s.B = S->level(1, 1);
      for (long j = 0; j < 1l << L; j++) s.W[j] = kmul(x[j >> 5], val(c[0][j & 31])) ^ kmul(x1[j >> 5], val(c[1][j & 31]));
    }
    return sum_layer(v, L, s, [&](const LV &x) { LV t = eqt(&x[L - 5], 5); return b.kdot({{eq(&p.r[0], &x[0], L - 5, one()), dot(&t[0], &c[0][0], 32)}, {eq(&p.s[0], &x[0], L - 5, one()), dot(&t[0], &c[1][0], 32)}}); });
  }

  // ---- under a top: the weight of bit i is the product over its 18 bits t of w[t][bit t of i]
  V w2[BITS][2];
  std::map<std::pair<int, long>, V> part;
  V above(int t, long i) { // the product for the bits from t up, which spell i
    if (t == BITS - 1) return w2[t][i];
    auto k = part.find({t, i});
    return k != part.end() ? k->second : part[{t, i}] = mul(above(t + 1, i >> 1), w2[t][i & 1]);
  }
  V below(int t, int i) { // the same for the bits below t
    if (t == 1) return w2[0][i];
    auto k = part.find({-t, i});
    return k != part.end() ? k->second : part[{-t, i}] = mul(below(t - 1, i & (1 << t - 1) - 1), w2[t - 1][i >> t - 1]);
  }
  // Entry i of plane q of polynomial p is at a bit whose index has i, or its low six bits, from bit low_bits on.
  static int low_bits(int p, int q) { return __builtin_ctzl(bit_of(p, 1, q) - bit_of(p, 0, q)); }
  static int span(int p, int q) { return entries_of(p) == 256 && bit_of(p, 64, q) - bit_of(p, 0, q) == 64l << low_bits(p, q) ? 8 : 6; }
  // sum over p, i, q of c[q] (weight of bit (p, i, q))^(2^-q) ep[p] eq(ri, i); without ri, the plain sum of the weights
  V weights(const LV &c, const LV &ep, const V *ri) {
    PV total;
    LV top = ri && POLYS < 97 ? eqt(ri, 2) : LV();
    for (int q = 0; q < (ri ? 23 : 1); q++) for (int n = 8; n >= 6; n -= 2) for (int t = 0; t <= 4; t++) {
      std::map<int, PV> by; // grouped by the low bits
      for (int p = 0; p < POLYS; p++) for (int u = ri ? q : 0; u < planes_of(p) && u <= (ri ? q : 22); u++)
        if (low_bits(p, u) == t && span(p, u) == n) for (int h = 0; h < entries_of(p) >> n; h++) {
          long i = bit_of(p, h << n, u);
          by[i & (1 << t) - 1].push_back({!ri ? one() : n == 8 ? ep[p] : scaled(ep, top, p, h), b.frob(above(t + n, i >> t + n), -q)});
        }
      if (by.empty()) continue;
      PV s;
      for (auto &x : by) s.push_back({b.keep(b.kdot(x.second)), t ? b.frob(below(t, x.first), -q) : one()});
      V y = b.kdot(s);
      for (int i = 0; i < n; i++) { V u = b.frob(w2[t + i][0], -q), d = add(u, b.frob(w2[t + i][1], -q)); y = mul(y, ri ? add(u, mul(ri[7 - i], d)) : d); }
      total.push_back({y, ri ? c[q] : one()});
    }
    return b.kdot(total);
  }
  std::map<int, V> quarter;
  V scaled(const LV &ep, const LV &top, int p, int h) { auto k = quarter.find(4 * p + h); return k != quarter.end() ? k->second : quarter[4 * p + h] = mul(ep[p], top[h]); }
  // all instances at once
  void instances(const LV &X) {
    long ni = inst.size(), np = POLYS + (ni + 255) / 256;
    if (np > 128) abort();
    LV r = b.coins(7, 16), c{one()};
    V mu = r.back();
    r.pop_back();
    while (c.size() < 24) c.push_back(mul(c.back(), mu));
    auto nested = [&](const LV &hi, const LV &lo, auto f) { PV s; for (long p = POLYS; p < np; p++) { PV t; for (long i = 0; i < 256 && 256 * (p - POLYS) + i < ni; i++) if (auto *y = f(256 * (p - POLYS) + i)) t.push_back({lo[i], *y}); s.push_back({hi[p], b.kdot(t)}); } return b.kdot(s); };
    LV eh = eqt(&r[0], 7), el = eqt(&r[7], 8), t(ni);
    for (long i = 0; i < ni; i++) t[i] = inc(inst[i].out);
    V v = add(dot(&c[0], &X[0], 23), mul(c[23], add(nested(eh, el, [&](long i) { return &t[i]; }), sum(LV(&eh[POLYS], &eh[0] + 128)))));
    Tree *T = 0;
    Small s;
    if (R) {
      KV e = keq_fast(vals(r).data(), 15, val(c[23]));
      int special = 0;
      I->row.clear(), I->base.clear(), I->by_bit = vals(byte_base);
      for (auto &x : tab) for (int i = 0; i < 256; i++) I->base.push_back(x.size() ? val(x[i]) : 1);
      for (int x = 0; x < 256 * POLYS; x++) I->row.push_back({256 * point_of(x / 256) + x % 256, bits_of(pword[x / 256])});
      for (auto &u : inst) if (u.bytes) I->row.push_back({~special++, b.val(wd[u.w.id])}); else I->row.push_back({(int)I->base.size(), bits_of(u.w)}), I->base.push_back(val(u.base));
      I->build(), T = I->top.get();
      for (int q = 0; q < 23; q++) { // the weights of all bits, twisted by 2^-q
        u128 hi[1024], lo[256], z[BITS][2];
        for (int i = 0; i < BITS; i++) z[i][0] = kfrob(val(w2[i][0]), -q), z[i][1] = kfrob(val(w2[i][1]), -q);
        lo[0] = val(c[q]), hi[0] = 1;
        for (int i = 0; i < 8; i++) for (int j = 0; j < 1 << i; j++) lo[j + (1 << i)] = kmul(lo[j], z[i][1]), lo[j] = kmul(lo[j], z[i][0]);
        for (int i = 0; i < 10; i++) for (int j = 0; j < 1 << i; j++) hi[j + (1 << i)] = kmul(hi[j], z[8 + i][1]), hi[j] = kmul(hi[j], z[8 + i][0]);
        for (int p = 0; p < POLYS; p++) for (int i = 0; i < 256; i++) { if (!q) e[256 * p + i] = 0; if (q < planes_of(p) && i < entries_of(p)) { long j = bit_of(p, i, q); e[256 * p + i] ^= kmul(lo[j & 255], hi[j >> 8]); } }
      }
      s.W = e, s.A.swap(T->A[0]), s.B.swap(T->B[0]);
    }
    LV y = sum_layer(v, 15, s, [&](const LV &x) { LV ep = eqt(&x[0], 7); return b.kdot({{weights(c, ep, &x[7]), one()}, {eq(&r[7], &x[7], 8, c[23]), dot(&eh[POLYS], &ep[POLYS], 128 - POLYS)}}); }, 64);
    Split p = twisted(v, split_at(y, 64), T, 1, 3);
    for (int k = 3; k < 7; k++) {
      Powers::Layer z(I, k, R ? weights_of(p) : Powers::Weights());
      p = split_at(sum_layer(v, 15 + k, z, [&](const LV &y) { return weight(p, y); }, 64 >> k), 64 >> k);
    }
    Powers::Leaves z(I, R ? weights_of(p) : Powers::Weights());
    y.clear();
    for (int i = 0; i < 22; i++) y.push_back(quad_round(v, z));
    eh = eqt(&y[0], 7), el = eqt(&y[7], 8);
    LV eb = eqt(&y[15], 7), ec(128), read(wd.size());
    V all = b.keep(sum(LV(&eb[0], &eb[127])));
    for (int i = 0; i < 128; i++) ec[i] = mul(eb[i], inc(byte_base[i]));
    vector<char> done(wd.size());
    auto rd = [&](Word w) { if (!done[w.id]++) read[w.id] = b.bits(wd[w.id], &eb[0], 0, 1, 127); return w.neg ? add(read[w.id], all) : read[w.id]; };
    for (long i = 0; i < ni; i++) t[i] = inst[i].bytes ? b.bits(wd[inst[i].w.id], &ec[0], 0, 1, 128) : mul(inc(inst[i].base), rd(inst[i].w));
    PV leaf{{nested(eh, el, [&](long i) { return &t[i]; }), one()}};
    for (int u = 0; u < 3; u++) if (tab[u].size()) {
      PV x, z;
      for (int i = 0; i < 256; i++) x.push_back({el[i], inc(tab[u][i])});
      for (int q = 0; q < POLYS; q++) if (point_of(q) == u) z.push_back({eh[q], rd(pword[q])});
      leaf.push_back({b.kdot(x), b.kdot(z)});
    }
    same(mul(weight(p, y), inc(b.kdot(leaf))), v, "instances");
  }

  // ---- the whole lane; nrb coins merge the base's constraints
  void run(int nrb) {
    if (L < 7 || L > 12) abort(); // every slot is filled, if need be with a copy
    V v;
    if (form == TOP) v = ring_top();
    else if constexpr (B::native) v = gpow(ring_plain());
    LV r = to_slots(v);
    for (int k = 1; k < BITS; k++) {
      if (R) S->begin(k, vals(r).data());
      for (int t = 0; t < L + k; t++) { V &x = r[Products::place(L, k, t)]; x = eq_round(v, x, b.recv(2, [&](u128 *o) { S->round(val(v), o); })); if (R) S->fold(val(x)); }
      r.push_back(factors(v, one(), 0, R ? S->a[0] : 0, R ? S->b[0] : 0));
    }
    v = inc(v);
    Small s;
    if (R) s.A = S->times_h(keq_fast(vals(r).data() + L, BITS), 1), s.B = S->bits_at(vals(r).data()), s.begin_sum();
    LV u, X;
    for (int i = 0; i < BITS; i++) u.push_back(quad_round(v, s));
    int nv = ((form == TOP ? 506 : 380) + 126 * L) / 128, words = LAY[form].words;
    V om;
    if (form == TOP) {
      for (int i = 0; i < BITS; i++) { const V &x = u[BITS - 1 - i], &c = r[L + BITS - 1 - i]; w2[i][1] = mul(x, c), w2[i][0] = add(w2[i][1], inc(add(x, c))); }
      X = b.recv(23, [&](u128 *o) {
        KV w{1};
        for (int i = BITS; i--;) { KV y(2 * w.size()); u128 c[2] = {val(w2[i][0]), val(w2[i][1])}; for (size_t j = 0; j < y.size(); j++) y[j] = kmul(w[j / 2], c[j % 2]); w.swap(y); }
        w = S->times_h(w, 0);
        for (int q = 0; q < 23; q++) { o[q] = 0; for (int p = 0; p < POLYS; p++) if (q < planes_of(p)) for (int i = 0; i < entries_of(p); i++) o[q] ^= w[bit_of(p, i, q)]; o[q] = kfrob(o[q], -q); } });
      om = weights({}, {}, 0);
      for (int q = 0; q < 23; q++) om = add(om, b.frob(X[q], q));
    } else if constexpr (B::native) {
      KV w = keq_fast(vals(u).data(), BITS), c = keq_fast(vals(r).data() + L, BITS);
      om = 0;
      for (long i = 0; i < 64l * words; i++) om ^= kmul(kmul(w[i], c[i]), h_[i] ^ 1);
    }
    // step 4
    LV ez = b.tensor(&u[12], 6, 64), el = form == TOP ? b.tensor(&u[6], 6, 64) : LV{one()}, eh = form == TOP ? b.tensor(&u[0], 6, (words + 63) / 64) : eqt(&u[0], 12, words);
    LV P = b.recv(nv, [&](u128 *o) { KV p = S->lifted(vals(ez), vals(el), vals(eh), vals(r).data(), nv); memcpy(o, &p[0], 16 * nv); });
    V red = b.can(P[nv - 1]);
    for (int i = nv - 1; i--;) red = add(mul(red, b.con(6)), b.can(P[i])); // X^128 = X^2 + X
    same(mul(red, om), v, "lift");
    V th = b.coin(nv > 16 ? 12 : 11);
    if (form == TOP) instances(X);
    nu = b.coins(5, nrb + 1);
    b.cross(*this, th, P, LV(&r[0], &r[L]), ez, el, eh);
  }
};
} // namespace sig
