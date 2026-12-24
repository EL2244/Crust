#include "../../../shared/ring-fold/kernels.h"
// The public side of the fold: instances, typing rules, verifier and decider.
//
// Columns, in order: 5 AR digit columns of the children's accumulators and FQ fresh ones (class Q, range-checked);
// AR gn pages of the children and 2 J columns of slots (class U, read mod q); KB binary columns (class B, read mod 2).
//
// Each build has one shape.
//   MODE 0: J named slots, each with an Ev record.
//   MODE 1: two slots linked to the children's pending commitments, and one pending output of Un, Quot or List.
//   MODE 2: three named slots with the record Un(slot 0, slot 1; slot 2).
static_assert(MODE == 1 ? NSET == 2 : MODE == 2 ? NSET == 3 : NSET != 1, "NSET is 2 in MODE 1, 3 in MODE 2, not 1");
#ifndef NAME // -DNAME=0 leaves the slots of MODE 0 and 2 without names, against rule T2, to time what names add
#define NAME (NSET && MODE != 1)
#endif
static const int AR = ARITY, FQ = NFQ, KB = NKB, J = NSET, HND = MODE == 1, NO = MODE == 2 ? 0 : J, NP = J ? NO + 1 : 0,
                 WT = 32, E_ = KA * D, NMAX = 4 * NJ;
// The fresh Q columns hold, in base 4, the quotients of (t1) and (c1), and from row NR0 on, for each name, the 2 KA
// ring elements of the slot's commitments, the first stage of the name (under one ring row of A) and its quotient.
static const int NR0 = AR * (KA + 4) * 18, NRS = (2 * KA + 2) * 18;
static int g1n, g2n, gn, kQ, oP, oS, kL, kk, ck[200];
static const u64 OFF = ((1ULL << 36) - 1) / 3;
static u64 *A1;
static K mult(K w) {
  K r;
  r.a[0] = w.a[3] * NR % Q;
  r.a[1] = w.a[0];
  r.a[2] = w.a[1];
  r.a[3] = w.a[2];
  return r;
}
// E=K[w]/(w^2-t)=F_q[w]/(w^8-2)
struct EE {
  K a, b;
  bool operator==(const EE &o) const { return a == o.a && b == o.b; }
};
static EE operator*(const EE &x, const EE &y) { return EE{x.a * y.a + mult(x.b * y.b), x.a * y.b + x.b * y.a}; }
static EE operator+(const EE &x, const EE &y) { return EE{x.a + y.a, x.b + y.b}; }
static EE operator-(const EE &x, const EE &y) { return EE{x.a - y.a, x.b - y.b}; }
static EE inv(const EE &x) {
  K n = kinv(x.a * x.a - mult(x.b * x.b));
  return EE{x.a * n, K() - x.b * n};
}
static const EE ONE{K(1), K()};
static EE reading(EE h, EE z) { return ONE + z * h; } // g(z) from h(z), for g = 1 + Y h
static const u64 ID[8] = {QQ, LOGN, KAPPA, B1 << 8 | B2, NFQ, NKB, MODE, NSET};
struct Name { // a pair (name, type); the only type here is a set with a size
  u64 d[4], size;
  bool operator==(const Name &o) const { return !memcmp(this, &o, sizeof o); }
};
static Name name(const u64 *stage, u64 size) {
  Tr t;
  t.ab("name....", 8);
  t.ab(ID, 64);
  t.ab(stage, 8 * D);
  return Name{{t.w(), t.w(), t.w(), t.w()}, size};
}
static bool has(const vector<Name> &l, const Name &x) {
  for (auto &y : l)
    if (x == y) return 1;
  return 0;
}
struct Set {
  vector<EE> list, f; // the values iota(x), and the coefficients of h
  i8 *col[2];
  vector<u64> C, P; // commitments; first stage of the name, then its quotient
  W *F[8] = {}; // the prover's tables of f
};
enum { UN, QUOT01, QUOT10, LIST }; // the record of MODE 1
struct Pub {
  // statement
  u64 rel = UN, link[2] = {1, 1}, size[J + 1] = {};
  vector<EE> list;
  vector<u64> stage;       // first stage of each slot's name
  EE zo[J + 1], uo[J + 1]; // Ev records: g(zo) = uo
  // messages
  vector<u64> Dc;
  K v, v2, rhs, dv;
  vector<K> msg;
  vector<G> gm, y;
  G app;
  u64 nonce = 0;
  EE vn[J + 1], vo; // h(zeta) for the slots and for the pending output
  // derived by the verifier
  K rj[LN], rt[14], xi, al[AR * KA], a2[2 * J * KA + 1], eta;
  EE ze;
  G rho[LN], ys;
  vector<i8> c;
  struct {
    u64 live = 0, erasable = 0, size = 0;
  } out; // the pending commitment; its one claim is h(ze) = vo
  vector<Name> header, log;
};
struct Obj {
  Pub p;
  vector<i8 *> Gc;
  vector<u64> C;
  vector<K> Vv;
  int16_t *z;
  const Set *hs = 0;
};
static void pack(i8 *const *col, size_t e, const u64 *v, int st) {
  for (int c = 0; c < D; c++) {
    u64 x = v[c * st] + OFF;
    if (x >= Q) x -= Q;
    if ((e & (NJ - 1)) + 18 <= NJ) {
      i8 *o = col[e >> LN] + c * NS + (e & (NJ - 1));
      const u64 m = 0x0303030303030303;
      _mm_storeu_si128((__m128i *)o,
                       _mm_sub_epi8(_mm_set_epi64x(_pdep_u64(x >> 16, m), _pdep_u64(x, m)), _mm_set1_epi8(1)));
      o[16] = (x >> 32 & 3) - 1;
      o[17] = (x >> 34) - 1;
      continue;
    }
    for (int t = 0; t < 18; t++) {
      size_t f = e + t;
      col[f >> LN][c * NS + (f & (NJ - 1))] = (x >> 2 * t & 3) - 1;
    }
  }
}
static constexpr u64 ipw(u64 b, int n) { return n ? b * ipw(b, n - 1) : 1; }
template <int B, int N> struct Dg {
  uint16_t T[B * B];
  Dg() {
    for (int i = 0; i < B * B; i++) T[i] = (u8)(i % B - B / 2) | (u8)(i / B - B / 2) << 8;
  }
  inline void operator()(u64 v, i8 *o) const {
    constexpr u64 of = B / 2 * ((ipw(B, N) - 1) / (B - 1)), h = ipw(B, N / 4 * 2);
    u64 x = v + of - (v > Q / 2 ? Q : 0);
    if (x >= ipw(B, N)) x -= Q;
    u64 a = x % h, b = x / h;
    for (int t = 0; t < N / 4 * 2; t += 2, a /= B * B) memcpy(o + t, &T[a % (B * B)], 2);
    int t = N / 4 * 2;
    for (; t + 1 < N; t += 2, b /= B * B) memcpy(o + t, &T[b % (B * B)], 2);
    if (t < N) o[t] = b - B / 2;
  }
};
template <int B, int N> static void packB(i8 *const *col, size_t e, const u64 *v, int st) {
  static Dg<B, N> g;
  if ((e & (NJ - 1)) + N <= NJ) {
    i8 *o = col[e >> LN] + (e & (NJ - 1));
    for (int c = 0; c < D; c++) g(v[c * st], o + c * NS);
    return;
  }
  for (int c = 0; c < D; c++) {
    i8 o[20];
    g(v[c * st], o);
    for (int t = 0; t < N; t++) {
      size_t f = e + t;
      col[f >> LN][c * NS + (f & (NJ - 1))] = o[t];
    }
  }
}
static K evp(const u64 *v, const K *xp) {
  u128 a[4] = {0};
  for (int c = 0; c < D; c++)
    for (int l = 0; l < 4; l++) a[l] += (u128)v[c] * xp[c].a[l];
  K r;
  for (int l = 0; l < 4; l++) r.a[l] = r128(a[l]);
  return r;
}
static vector<K> pows(K x) {
  vector<K> p(256, K(1));
  for (int i = 1; i < 256; i++) p[i] = p[i - 1] * x;
  return p;
}
struct Term {
  int c0, n;
  vector<K> cf, lam;
};
static void setd(vector<K> &l, size_t e, K w, int B = 4, int N = 18) {
  for (int t = 0; t < N; t++) {
    l[e + t] = w;
    for (int a = 0; a < 4; a++) w.a[a] = r128(w.a[a] * B);
  }
}
// 1: rhs, 2: dv
static int cls(int i) {
  return i < 5 * AR || ((HND || NAME) && i >= oS && i < kL) ? 1 : i >= oP && i < oS ? 2 : 0;
}
static K cw(const Pub &p, int i, int row) {
  if (i < 5 * AR) return p.al[i / 5 * KA + row] * K(1 << 2 * (i % 5));
  if (i >= oS) return p.a2[(i - oS) * KA + row];
  K e = p.al[row];
  for (int u = oP; u <= i; u++) e = e * p.eta;
  return e;
}
// s=-1: all sets with mu
struct Pt {
  EE z;
  K t0, t1, mu[J + 1];
  int s;
};
static K tau(const Pt &p, const EE &x) { return p.t0 * x.a + p.t1 * x.b; }
static K terms(Tr &t, const Pub &p, const Pub *const *ch, vector<Term> &T, Pt *pt) {
  auto xp = pows(p.xi);
  K ones, phi = xp[162] + xp[81] + K(1), cl = p.rhs;
  for (int c = 0; c < D; c++) ones = ones + xp[c];
  T.push_back({0, oS, xp, vector<K>((size_t)oS * NJ)});
  for (int I = 0; I < AR; I++) {
    auto &L = T[0].lam;
    const Pub &c = *ch[I];
    K be = t.k(), ga = t.k(), g2 = t.k(), de = t.k();
    size_t o1 = (size_t)(oP + I * gn) * NJ, o2 = o1 + (size_t)g1n * NJ, oq = (size_t)5 * AR * NJ + I * (KA + 4) * 18;
    for (int i = 0; i < kk; i++) {
      K x;
      for (int u = 0; u < D; u++) {
        if (c.c[i * D + u] > 0) x = x + xp[u];
        if (c.c[i * D + u] < 0) x = x - xp[u];
      }
      for (int r = 0; r < KA; r++) setd(L, o1 + (i * KA + r) * N1, x * p.al[I * KA + r], B1, N1);
      x = x * be;
      for (int a = 0; a < 4; a++, x = mult(x)) setd(L, o2 + (i * 4 + a) * N2, x, B2, N2);
    }
    if (HND)
      for (int r = 0; r < 2 * KA; r++) setd(L, o1 + (kk * KA + r) * N1, p.a2[I * 2 * KA + r], B1, N1);
    for (int r = 0; r < KA; r++) {
      setd(L, oq + r * 18, K() - phi * p.al[I * KA + r]);
      cl = cl - K(171) * p.al[I * KA + r] * evp(A1 + r * D, xp.data());
    }
    K x = K() - phi * be;
    for (int a = 0; a < 4; a++, x = mult(x)) setd(L, oq + (KA + a) * 18, x);
    auto e = eqt(c.rj, LN);
    for (int j = 0; j < NJ; j++) {
      K w = K() - e[j] * be;
      for (int u = 0; u < 5; u++) {
        L[(size_t)(I * 5 + u) * NJ + j] = w;
        w = w + w;
        w = w + w;
      }
    }
    cl = cl - K(171) * be * ones;
    Term B{oP + I * gn + g1n, (kL * 4 * N2 + NJ - 1) / NJ, eqt(c.rt, 8), {}};
    B.lam.resize((size_t)B.n * NJ);
    auto ec = eqt(c.rt + 8, 6);
    for (int i = 0; i < kL; i++) {
      K w = ec[i] * (i < kQ ? ga + g2 : g2);
      for (int a = 0; a < 4; a++, w = mult(w)) setd(B.lam, (i * 4 + a) * N2, w, B2, N2);
    }
    cl = cl + ga * c.v + g2 * c.v2;
    int nc = HND || NAME ? kL : oS;
    Term C{oP + I * gn, (nc * KA * N1 + NJ - 1) / NJ, pows(c.xi), {}};
    C.lam.resize((size_t)C.n * NJ);
    K d2 = t.k();
    for (int i = 0; i < nc; i++)
      if (cls(i))
        for (int r = 0; r < KA; r++) setd(C.lam, (i * KA + r) * N1, cw(c, i, r) * (cls(i) == 1 ? de : d2), B1, N1);
    cl = cl + de * c.rhs + d2 * c.dv;
    T.push_back(B);
    T.push_back(C);
  }
  if (NAME) {
    auto &L = T[0].lam;
    K tb[2 * KA * 18];
    for (int j = 0; j < 2 * KA * 18; j++) tb[j] = evp(A0 + (size_t)j * D, xp.data());
    for (int i = 0; i < J; i++) {
      K nu = t.k();
      size_t o = (size_t)5 * AR * NJ + NR0 + i * NRS;
      for (int r = 0; r < 2 * KA; r++) setd(L, o + r * 18, p.a2[i * 2 * KA + r]);
      for (int j = 0; j < 2 * KA * 18; j++) L[o + j] = L[o + j] + nu * tb[j];
      o += 2 * KA * 18;
      K pub = t.k(); // the first stage in the cells is the one in the statement
      setd(L, o, pub - nu);
      cl = cl + pub * evp(&p.stage[i * D], xp.data());
      setd(L, o + 18, K() - nu * phi);
    }
  }
  for (int u = 0; u < NP; u++) {
    Pt &x = pt[u];
    x.t0 = t.k();
    x.t1 = t.k();
    x.s = u - 1;
    if (u) {
      if (HND && !p.link[u - 1]) x.t0 = x.t1 = K();
      x.z = HND ? ch[u - 1]->ze : p.zo[u - 1];
      cl = cl + tau(x, HND ? ch[u - 1]->vo : (p.uo[u - 1] - ONE) * inv(x.z));
    } else {
      x.z = p.ze;
      for (int i = 0; i < J; i++) {
        x.mu[i] = t.k();
        cl = cl + x.mu[i] * tau(x, p.vn[i]);
      }
    }
  }
  return cl;
}
// succinct weights of the set columns after the row rounds: om[col][e*2+b]
static void sweights(const Pt *pt, const K *rj, K (*om)[4]) {
  for (int i = 0; i < 2 * J; i++)
    for (int u = 0; u < 4; u++) om[i][u] = K();
  for (int u = 0; u < NP; u++) {
    EE s = pt[u].z, P{K(1), K()};
    for (int b = 0; b < LN; b++) {
      s = s * s;
      P = P * EE{K(1) - rj[b] + rj[b] * s.a, rj[b] * s.b};
    }
    s = s * s;
    for (int h = 0; h < 2; h++) {
      EE x = h ? P * s : P;
      for (int e = 0; e < 2; e++) {
        if (e) x = x * pt[u].z;
        K w[2] = {tau(pt[u], x), tau(pt[u], EE{mult(x.b), x.a})};
        for (int i = 0; i < J; i++)
          if (pt[u].s < 0 || pt[u].s == i)
            for (int b = 0; b < 2; b++)
              om[2 * i + h][e * 2 + b] = om[2 * i + h][e * 2 + b] + (pt[u].s < 0 ? pt[u].mu[i] * w[b] : w[b]);
      }
    }
  }
}
static int cell(int u) { return u / 80 * 81 + u % 10 * 8 + u / 10 % 8; } // u=((e*2+b)*4+a)*10+t
static K *gad() {
  static K g[40];
  if (g[0] == K()) {
    K x(1);
    for (int a = 0; a < 4; a++, x = mult(x)) {
      K w = x;
      for (int t = 0; t < 10; t++, w = w * K(13)) g[a * 10 + t] = w;
    }
  }
  return g;
}
// Rules T2, T4 and T7 for this build's shape. Sets the descriptions in the output instance.
static bool typing(Pub &p, const Pub *const *ch) {
  bool ok = 1;
  p.header.clear();
  p.log.clear();
  for (int I = 0; I < AR; I++)
    for (auto &x : ch[I]->log)
      if (!has(p.log, x)) p.log.push_back(x);
  if (HND) {
    for (int I = 0; I < 2; I++) {
      auto &s = ch[I]->out;
      ok &= p.link[I] <= 1 && (p.link[I] ? s.live : !s.live || s.erasable);
    }
    u64 a = ch[0]->out.size, b = ch[1]->out.size;
    ok &= p.rel <= LIST && (p.rel == LIST || (p.link[0] && p.link[1]));
    p.out.live = 1;
    p.out.erasable = p.rel == UN || p.rel == LIST;
    p.out.size = p.rel == UN ? a + b : p.rel == QUOT01 ? a - b : p.rel == QUOT10 ? b - a : p.list.size();
    ok &= p.out.size <= NMAX;
    for (auto &x : p.list) {
      ok &= x.a.a[0] >> 32 == 1 && x.b.a[0] >> 32 == 0;
      for (int l = 1; l < 4; l++) ok &= (x.a.a[l] | x.b.a[l]) >> 32 == 0;
    }
  }
  if (NAME)
    for (int i = 0; i < J; i++) {
      Name x = name(&p.stage[i * D], p.size[i]);
      if (MODE == 2 && i == 2) ok &= p.size[2] == p.size[0] + p.size[1];
      else if (!has(ch[0]->header, x) && !has(ch[1]->header, x) && !has(p.log, x)) p.log.push_back(x);
      ok &= p.size[i] <= NMAX && (MODE == 2 || !(p.zo[i] == EE()));
      p.header.push_back(x);
    }
  return ok;
}
template <class T> static void absorb(Tr &t, const vector<T> &v) {
  vector<u64> w(1 + (v.size() * sizeof(T) + 7) / 8);
  w[0] = v.size();
  if (v.size()) memcpy(&w[1], v.data(), v.size() * sizeof(T));
  t.ab(w.data(), 8 * w.size());
}
template <class... T> static void fields(Tr &t, const T &...x) { (t.ab(&x, sizeof x), ...); }
// Rule T5: the identifier, the children's whole instances and the statement come before the first challenge.
static bool start(Tr &t, Pub &p, const Pub *const *ch) {
  t.ab("step....", 8);
  t.ab(ID, 64);
  for (int I = 0; I < AR; I++) {
    const Pub &c = *ch[I];
    fields(t, c.v, c.v2, c.rhs, c.dv, c.vo, c.rj, c.rt, c.xi, c.al, c.a2, c.eta, c.ze, c.rho, c.ys, c.out);
    absorb(t, c.Dc);
    absorb(t, c.c);
    absorb(t, c.header);
    absorb(t, c.log);
  }
  fields(t, p.rel, p.link, p.size, p.zo, p.uo);
  absorb(t, p.list);
  absorb(t, p.stage);
  t.ab(p.Dc.data(), 8 * g1n * E_);
  p.xi = t.k();
  p.eta = t.k();
  for (auto &a : p.al) a = t.k();
  if (HND || NAME)
    for (auto &a : p.a2) a = t.k();
  if (HND)
    for (int i = 0; i < 4 * KA; i++)
      if (!p.link[i / (2 * KA)]) p.a2[i] = K();
  p.ze = EE{t.k(), t.k()};
  return typing(p, ch);
}
// The value g(zeta) that the record of MODE 1 gives its output.
static EE output(const Pub &p) {
  EE a = reading(p.vn[0], p.ze), b = reading(p.vn[1], p.ze), g = ONE;
  if (p.rel == LIST)
    for (auto &x : p.list) g = g * (ONE - x * p.ze);
  return p.rel == UN ? a * b : p.rel == QUOT01 ? a * inv(b) : p.rel == QUOT10 ? b * inv(a) : g;
}
static void abv(Tr &t, Pub &p) {
  t.ab(&p.rhs, 32);
  if (J) t.ab(p.vn, 64 * J);
  if (HND) t.ab(&p.vo, 64);
}
static void ends(Tr &t, const Pub &p) {
  t.ab(&p.v, 64);
  t.ab(p.y.data(), 24 * kk);
  t.ab(&p.Dc[g1n * E_], 8 * g2n * E_);
}
static void chal(Tr t, Pub &p) {
  t.ab(&p.nonce, 8);
  p.c.assign(kk * D, 0);
  p.ys = G();
  for (int i = 0; i < kk; i++) {
    G b, s;
    if (i >= oP && i < kL) {
      u64 sg = t.w(), x = 0;
      int n = 0, m = 0;
      while (n < WT) {
        if (!m) {
          x = t.w();
          m = 8;
        }
        int u = x & 255;
        x >>= 8;
        m--;
        if (u < D && !p.c[i * D + u]) {
          p.c[i * D + u] = 1 - 2 * (int)(sg >> n & 1);
          b.a[u / 64] |= 1ULL << u % 64;
          n++;
        }
      }
    } else {
      b = t.g();
      s = t.g();
      b.a[2] &= 4095;
      for (int u = 0; u < 140; u++)
        p.c[i * D + u] = (b.a[u / 64] >> u % 64 & 1) * (1 - 2 * (int)(s.a[u / 64] >> u % 64 & 1));
    }
    p.ys = p.ys + b * p.y[i];
  }
}
static K pev(const K *c, int n, K r) {
  K s;
  for (int i = n - 1; i >= 0; i--) s = s * r + c[i];
  return s;
}
static G gones() {
  G o;
  o.a[0] = o.a[1] = ~0ULL;
  o.a[2] = (1ULL << 34) - 1;
  return o;
}
static int jo(int r) { return r < 3 ? r : LN + 2 - r; }
// The arithmetic and the packing of pages hold only for reduced values, so nothing else is read.
static bool reduced(const void *x, size_t words) {
  bool ok = 1;
  for (size_t i = 0; i < words; i++) ok &= ((const u64 *)x)[i] < Q;
  return ok;
}
static bool reduced(const vector<G> &v) {
  bool ok = 1;
  for (auto &x : v) ok &= !(x.a[2] >> 34);
  return ok;
}
static bool shaped(const Pub &p) {
  if (p.msg.size() != 6 * (LN + 14) || p.gm.size() != 3 * LN || p.y.size() != (size_t)kk ||
      p.Dc.size() != (size_t)gn * E_ || p.stage.size() != NAME * J * D)
    return 0;
  K k[] = {p.v, p.v2, p.rhs, p.dv, p.vo.a, p.vo.b};
  return reduced(k, 24) && reduced(p.msg.data(), 4 * p.msg.size()) && reduced(p.vn, 8 * J) && reduced(p.zo, 8 * J) &&
         reduced(p.uo, 8 * J) && reduced(p.stage.data(), p.stage.size()) && reduced(p.Dc.data(), p.Dc.size()) &&
         reduced(p.gm) && reduced(p.y) && reduced({p.app});
}
static bool verify(Pub &p, const Pub *const *ch) {
  Tr t;
  if (!shaped(p)) return 0;
  if (!start(t, p, ch)) return 0;
  auto xp = pows(p.xi);
  K dv;
  for (int I = 0; I < AR; I++)
    for (int g = 0; g < gn; g++)
      for (int r = 0; r < KA; r++) dv = dv + cw(p, oP + I * gn + g, r) * evp(&ch[I]->Dc[(g * KA + r) * D], xp.data());
  if (!(dv == p.dv)) return 0;
  if (J) {
    EE a = reading(p.vn[0], p.ze), b = reading(p.vn[1], p.ze), o = reading(HND ? p.vo : p.vn[J - 1], p.ze);
    if (MODE == 2 && !(a * b == o)) return 0;
    if (HND && !(p.rel == QUOT01 ? o * b == a : p.rel == QUOT10 ? o * a == b : o == output(p))) return 0;
  }
  abv(t, p);
  vector<Term> T;
  Pt pt[NP + 1];
  K cl = terms(t, p, ch, T, pt), tj[LN], tt[14], pref = t.k();
  for (auto &x : tj) x = t.k();
  for (auto &x : tt) x = t.k();
  G sg[LN], gc, mu[AR + 1], wb[KB];
  for (auto &x : sg) x = t.g();
  for (auto &x : wb) x = t.g();
  t.ab(&p.app, 24);
  for (auto &x : mu) x = t.g();
  for (int I = 0; I < AR; I++) gc = gc + mu[I] * (ch[I]->ys + gones());
  gc = gc + mu[AR] * p.app;
  for (int r = 0; r < LN + 14; r++) {
    K *m = &p.msg[r * 6];
    if (!(m[0] + pev(m, 6, K(1)) == cl)) return 0;
    t.ab(m, 192);
    if (r < LN) {
      G *g = &p.gm[r * 3];
      if (!(g[1] + g[2] == gc)) return 0;
      t.ab(g, 72);
      G x = t.g();
      p.rho[LN - 1 - r] = x;
      gc = g[0] + x * (g[1] + x * g[2]);
    }
    K x = t.k();
    cl = pev(m, 6, x);
    if (r < LN) {
      p.rj[jo(r)] = x;
      pref = pref * eq1(tj[jo(r)], x);
    } else {
      int b = 13 - (r - LN);
      p.rt[b] = x;
      pref = pref * eq1(tt[b], x);
    }
  }
  auto e = eqt(p.rj, LN), ec = eqt(p.rt + 8, 6), ef = eqt(p.rt, 8);
  K lam;
  for (auto &x : T) {
    K a, b;
    for (int c = 0; c < 256; c++) a = a + ef[c] * x.cf[c];
    for (int i = 0; i < x.n; i++) {
      K s;
      for (int j = 0; j < NJ; j++) s = s + e[j] * x.lam[(size_t)i * NJ + j];
      b = b + s * ec[x.c0 + i];
    }
    lam = lam + a * b;
  }
  if (J) {
    K om[2 * J + 1][4], g[4];
    sweights(pt, p.rj, om);
    for (int u = 0; u < 160; u++) g[u / 40] = g[u / 40] + ef[cell(u)] * gad()[u % 40];
    for (int i = 0; i < 2 * J; i++)
      for (int u = 0; u < 4; u++) lam = lam + ec[oS + i] * om[i][u] * g[u];
  }
  if (!(pref * Rng(p.v) + lam * p.v2 == cl)) return 0;
  G f;
  for (int I = 0; I <= AR; I++) {
    G w = mu[I], y;
    for (int b = 0; b < LN; b++) w = w * (g1() + p.rho[b] + (I < AR ? ch[I]->rho[b] : sg[b]));
    if (I < AR) y = p.y[5 * I];
    else
      for (int i = 0; i < KB; i++) y = y + wb[i] * p.y[kL + i];
    f = f + w * y;
  }
  if (!(f == gc)) return 0;
  ends(t, p);
  chal(t, p);
  return 1;
}
static void cmul(const Obj &o, u64 *rem, u64 *quo) {
  alignas(64) static __m512i w[2][324], x[2][D];
  memset(w, 0, sizeof w);
  int n = KA + 4;
  for (int i = 0; i < kk; i++) {
    for (int c = 0; c < D; c++)
      for (int r = 0; r < n; r++) x[r / 8][c][r % 8] = r < KA ? o.C[(i * KA + r) * D + c] : o.Vv[i * D + c].a[r - KA];
    for (int h = 0; h < 2; h++)
      for (int u = 0; u < D; u++) {
        int s = o.p.c[i * D + u];
        if (s > 0)
          for (int c = 0; c < D; c++) w[h][u + c] += x[h][c];
        if (s < 0)
          for (int c = 0; c < D; c++) w[h][u + c] -= x[h][c];
      }
  }
  for (int h = 0; h < 2; h++)
    for (int c = 323; c >= 162; c--) {
      w[h][c - 81] -= w[h][c];
      w[h][c - 162] -= w[h][c];
    }
  for (int r = 0; r < n; r++)
    for (int c = 0; c < D; c++) {
      rem[r * D + c] = md(w[r / 8][c][r % 8]);
      quo[r * D + c] = md(w[r / 8][c + 162][r % 8]);
    }
}
static bool digits(const int16_t *z, i8 *const *o) {
  int bad = 0;
  for (int t = 0; t < 5; t++) {
    i8 *p = o[t];
    for (size_t i = 0; i < CS; i++) p[i] = t < 4 ? ((z[i] + 512) >> 2 * t & 3) - 1 : ((z[i] + 512) >> 8) - 1;
  }
  for (size_t i = 0; i < CS; i++) bad |= (z[i] + 512) >> 10;
  return !bad;
}
static int rows1() { return (kk + 2 * HND) * KA * N1; }
static int rows2() { return kk * 4 * N2; }
static void packG(Obj &o, int w) {
  if (w == 0)
    for (int i = 0; i < (kk + 2 * HND) * KA; i++) packB<B1, N1>(o.Gc.data(), i * N1, &o.C[i * D], 1);
  else
    for (int i = 0; i < kk; i++)
      for (int a = 0; a < 4; a++) packB<B2, N2>(&o.Gc[g1n], (i * 4 + a) * N2, &o.Vv[i * D].a[a], 4);
}
static void mkD(Obj &o, int w, u64 *out) {
  packG(o, w);
  if (w == 0) commitN(o.Gc.data(), g1n, out, rows1());
  else commitN(&o.Gc[g1n], g2n, out + g1n * E_, rows2());
}
// The base instance, with its witness.
static Obj mk() {
  Obj o;
  for (int i = 0; i < gn; i++) o.Gc.push_back(al<i8>(CS));
  o.C.resize((kk + 2) * E_);
  o.Vv.resize(kk * D);
  o.z = al<int16_t>(CS);
  o.p.Dc.resize(gn * E_);
  o.p.y.resize(kk);
  o.p.c.assign(kk * D, 0);
  o.p.stage.resize(NAME * J * D);
  return o;
}
// The standard format: base-13 digits in two columns, and their commitments.
static double tdig, tcom;
static void digest(const vector<EE> &f, i8 *const *col, u64 *C) {
  double t0 = now();
  alignas(64) static i8 tb[64][176];
  for (int h = 0; h < 2; h++)
    for (int j = 0; j < NJ; j += 64) {
      for (int l = 0; l < 64; l++) {
        const u64 *x = (const u64 *)&f[h * 2 * NJ + 2 * (j + l)];
        V p = red(_mm512_cvtepi64_pd(_mm512_loadu_si512(x))), q = red(_mm512_cvtepi64_pd(_mm512_loadu_si512(x + 8)));
        for (int t = 0; t < 10; t++) {
          V a = p, b = q;
          if (t < 9) {
            p = _mm512_roundscale_pd(a * S(1. / 13), 0);
            q = _mm512_roundscale_pd(b * S(1. / 13), 0);
            a = _mm512_fnmadd_pd(p, S(13), a);
            b = _mm512_fnmadd_pd(q, S(13), b);
            // shorten the pair a + b omega, omega = X^81, by moving it into the hexagonal cell of 13 Z[omega]
            V m = a + a - b, n = b + b - a, am = _mm512_abs_pd(m), an = _mm512_abs_pd(n);
            __mmask8 k1 = _mm512_cmp_pd_mask(am, S(13), _CMP_GT_OQ) & _mm512_cmp_pd_mask(am, an, _CMP_GE_OQ),
                     k2 = _mm512_cmp_pd_mask(an, S(13), _CMP_GT_OQ) & ~k1;
            V sa = _mm512_maskz_roundscale_pd(k1, m * S(1. / 16), 0),
              sb = _mm512_maskz_roundscale_pd(k2, n * S(1. / 16), 0);
            a = _mm512_fnmadd_pd(sa, S(13), a);
            b = _mm512_fnmadd_pd(sb, S(13), b);
            p += sa;
            q += sb;
          }
          _mm_storel_epi64((__m128i *)(tb[l] + t * 8), _mm512_cvtepi64_epi8(_mm512_cvtpd_epi64(a)));
          _mm_storel_epi64((__m128i *)(tb[l] + 81 + t * 8), _mm512_cvtepi64_epi8(_mm512_cvtpd_epi64(b)));
        }
      }
      for (int lb = 0; lb < 64; lb += 16)
        for (int u = 0; u < 176; u += 16) {
          __m128i a[16], b[16];
          for (int i = 0; i < 16; i++) a[i] = _mm_load_si128((__m128i *)(tb[lb + i] + u));
          for (int p = 0; p < 4; p++) {
            for (int i = 0; i < 8; i++) {
              b[2 * i] = _mm_unpacklo_epi8(a[i], a[i + 8]);
              b[2 * i + 1] = _mm_unpackhi_epi8(a[i], a[i + 8]);
            }
            memcpy(a, b, 256);
          }
          for (int i = 0; i < 16 && u + i < D; i++) _mm_store_si128((__m128i *)(col[h] + (u + i) * NS + j + lb), a[i]);
        }
    }
  double t1 = now();
  commitT<2>(col, C, NJ);
  tdig = t1 - t0;
  tcom = now() - t1;
}
static void tables(const vector<EE> &f, W *const *F) { // the coefficients of h in the order of the row rounds
  for (int u = 0; u < 8; u++)
    for (int j = 0; j < NJ; j++) {
      const EE &x = f[u / 4 * 2 * NJ + 2 * j + u / 2 % 2];
      put(F[u], (j & 1) << (LN - 1) | (j >> 1 & 1) << (LN - 2) | (j >> 2 & 1) << (LN - 3) | j >> 3, u & 1 ? x.b : x.a);
    }
}
static void mkset(Set &s) {
  s.f.resize(4 * NJ);
  s.col[0] = al<i8>(CS);
  s.col[1] = al<i8>(CS);
  s.C.resize(2 * E_);
  digest(s.f, s.col, s.C.data());
  if (NAME) {
    static i8 *x = al<i8>(CS);
    for (int r = 0; r < 2 * KA; r++) pack(&x, r * 18, &s.C[r * D], 1);
    s.P.resize(2 * D);
    i64 w[324] = {0};
    for (int j = 0; j < 2 * KA * 18; j++)
      for (int a = 0; a < D; a++)
        for (int b = 0; b < D; b++) w[a + b] += (i64)A0[(size_t)j * D + a] * x[b * NS + j];
    for (int a = 323; a >= 162; a--) {
      w[a - 81] -= w[a];
      w[a - 162] -= w[a];
    }
    for (int a = 0; a < D; a++) {
      s.P[a] = md(w[a]);
      s.P[D + a] = md(w[a + 162]);
    }
  }
  for (auto &x : s.F) x = al<W>(NJ / 8);
  tables(s.f, s.F);
}
static EE horner(const vector<EE> &f, EE z) {
  EE s;
  for (int i = f.size() - 1; i >= 0; i--) s = s * z + f[i];
  return s;
}
static inline W mulT(const W &x) { return W{{x.a[3] * S(NR), x.a[0], x.a[1], x.a[2]}}; }
// returns z^(2NJ)
static EE ptab(EE z, W *P0, W *P1) {
  EE q[LN + 1], x{K(1), K()};
  q[0] = z * z;
  for (int b = 0; b < LN; b++) q[b + 1] = q[b] * q[b];
  for (int j = 0; j < 8; j++, x = x * q[3]) {
    put(P0, j, x.a);
    put(P1, j, x.b);
  }
  for (int m = 1, k = 3; m < NJ / 8; m *= 2, k++) {
    x = q[k < LN - 3 ? k + 3 : LN - 1 - k];
    W a = bc(x.a), b = bc(x.b), c = bc(x.a + x.b);
    for (int j = 0; j < m; j++) {
      W u = P0[j] * a, v = P1[j] * b;
      P0[j + m] = rd(u + mulT(v));
      P1[j + m] = rd((P0[j] + P1[j]) * c - u - v);
    }
  }
  return q[LN];
}
static void ycomb(const Set &s, EE z, EE Z, W *Y0, W *Y1) {
  EE c[3] = {z, Z, z * Z};
  W a[3], b[3], d[3];
  for (int i = 0; i < 3; i++) {
    a[i] = bc(c[i].a);
    b[i] = bc(c[i].b);
    d[i] = bc(c[i].a + c[i].b);
  }
  for (int j = 0; j < NJ / 8; j++) {
    W u = s.F[2][j] * a[0] + s.F[4][j] * a[1] + s.F[6][j] * a[2],
      v = s.F[3][j] * b[0] + s.F[5][j] * b[1] + s.F[7][j] * b[2],
      m = (s.F[2][j] + s.F[3][j]) * d[0] + (s.F[4][j] + s.F[5][j]) * d[1] + (s.F[6][j] + s.F[7][j]) * d[2];
    Y0[j] = rd(s.F[0][j] + u + mulT(v));
    Y1[j] = rd(s.F[1][j] + m - u - v);
  }
}
static EE edot(const W *P0, const W *P1, const W *Y0, const W *Y1) {
  W u, v, m;
  memset(&u, 0, 256);
  v = m = u;
  for (int j = 0; j < NJ / 8; j++) {
    u = u + P0[j] * Y0[j];
    v = v + P1[j] * Y1[j];
    m = m + (P0[j] + P1[j]) * (Y0[j] + Y1[j]);
  }
  K a = hsum(u), b = hsum(v);
  return EE{a + mult(b), hsum(m) - a - b};
}
static double thd;
static vector<Name> ledger; // the honest names of the lists that may be imported
// The decider reads C, V, z and the polynomial of a live pending commitment, and rebuilds the pages itself.
static bool decide(const Obj &o) {
  static Obj s = mk();
  static vector<i8 *> c;
  if (c.empty())
    for (int i = 0; i < 5; i++) c.push_back(al<i8>(CS));
  if (!digits(o.z, c.data())) return 0;
  if (!reduced(o.C.data(), (kk + 2 * HND) * E_)) return 0;
  if (!reduced(o.Vv.data(), 4 * kk * D)) return 0;
  s.C = o.C;
  s.Vv = o.Vv;
  vector<u64> C(5 * E_), Dd(gn * E_), rem((KA + 4) * D), q(rem);
  mkD(s, 0, Dd.data());
  mkD(s, 1, Dd.data());
  if (Dd != o.p.Dc) return 0;
  commit(c.data(), 5, C.data());
  cmul(o, rem.data(), q.data());
  for (int i = 0; i < E_; i++) {
    i64 x = -171 * (i64)A1[i];
    for (int t = 0; t < 5; t++) x += C[t * E_ + i] << 2 * t;
    if (md(x) != rem[i]) return 0;
  }
  auto e = eqt(o.p.rj, LN);
  static W *ew = al<W>(NJ / 8);
  for (int j = 0; j < NJ; j++) put(ew, j, e[j]);
  K v[5][D];
  for (int t = 0; t < 5; t++) evalV(c[t], ew, v[t]);
  for (int u = 0; u < D; u++) {
    K x(-171);
    for (int t = 0; t < 5; t++) x = x + v[t][u] * K(1 << 2 * t);
    for (int a = 0; a < 4; a++)
      if (x.a[a] != rem[(KA + a) * D + u]) return 0;
  }
  vector<G> pr(NJ);
  parity(c[0], pr.data());
  if (!(dotg(pr.data(), eqg(o.p.rho, LN).data()) + gones() == o.p.ys)) return 0;
  auto ec = eqt(o.p.rt + 8, 6), ef = eqt(o.p.rt, 8), xp = pows(o.p.xi);
  K x, x2, a, b;
  for (int i = 0; i < kL; i++) {
    K t;
    for (int u = 0; u < D; u++) t = t + ef[u] * o.Vv[i * D + u];
    t = t * ec[i];
    x2 = x2 + t;
    if (i < kQ) x = x + t;
  }
  for (int i = 0; i < kL; i++)
    if (cls(i))
      for (int r = 0; r < KA; r++) {
        K t = cw(o.p, i, r) * evp(&o.C[(i * KA + r) * D], xp.data());
        if (cls(i) == 1) a = a + t;
        else b = b + t;
      }
  if (!(x == o.p.v && x2 == o.p.v2 && a == o.p.rhs && b == o.p.dv)) return 0;
  for (auto &x : o.p.log)
    if (!has(ledger, x)) return 0;
  if (o.p.out.live) {
    double t0 = now();
    static W *w = al<W>(NJ / 2);
    static Set h;
    if (!h.F[0])
      for (auto &x : h.F) x = al<W>(NJ / 8);
    if (o.hs->f.size() != NMAX || !reduced(o.hs->f.data(), 8 * NMAX)) return 0;
    digest(o.hs->f, c.data(), C.data());
    if (memcmp(C.data(), &o.C[kk * E_], 16 * E_)) return 0;
    EE Z = ptab(o.p.ze, w, w + NJ / 8);
    tables(o.hs->f, h.F);
    ycomb(h, o.p.ze, Z, w + NJ / 4, w + 3 * NJ / 8);
    if (!(edot(w, w + NJ / 8, w + NJ / 4, w + 3 * NJ / 8) == o.p.vo)) return 0;
    thd = now() - t0;
  }
  return 1;
}
