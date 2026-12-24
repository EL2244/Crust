// verifier.cpp: the reference verifier. Run on one record it checks it, and it can write the program that check.cpp runs.
// usage: verifier circuit shape records index D [program]
extern "C" {
#include "field.h"
void b3(void *, size_t, const void *, size_t);
}
#include "layout.h"
#include "builder.h"
#include <set>
// hop records one phase-1 op in G.h and evaluates it on the lanes LN_. t0 reads c&15 record bytes at a, t1 XORs a
// constant, t2 runs the permutation ob1 on the input lanes of slot d into its output lanes, t3 is a conditional swap,
// t5 a bit field.
static void hop(u32 t, u32 d, u32 a, u32 b, u64 c) {
  G.h.push_back({t, d, a, b, c});
  u64 x = 0, s[25];
  if (!t) memcpy(&x, rec + a, c & 15), LN_[d] = x ^ lv(b);
  if (t == 1) LN_[d] = c ^ lv(a) ^ lv(b);
  if (t == 2) {
    for (int i = 0; i < 25; i++) s[i] = LN_[d * 50 + 2 * i];
    ob1(s);
    for (int i = 0; i < 25; i++) LN_[d * 50 + 2 * i + 1] = s[i];
  }
  if (t == 3 && lv(a) >> c & 1)
    for (int i = 0; i < 4; i++) std::swap(LN_[d + 2 * i], LN_[b + 2 * i]);
  if (t == 5) LN_[d] = c ^ (lv(a) >> (b & 63) & (1 << (b >> 8)) - 1);
}
// Transcript state: sc is the next free call slot, S_ the slot of the last step (-1 before any), stp the step counter.
// fo pairs two ties into one fixed row; mz, mg_ cache the maps for filler and grind checks; pp is the record read
// offset.
static int fo, sc, S_ = -1, stp, mz[8], mg_[32], me;
static long pp;
// Lane ids of input lane l and output lane l of call slot s.
static u32 il(int s, int l) { return (s * 25 + l) * 2; }
static u32 ol(int s, int l) { return il(s, l) + 1; }
// Sets lane d to c XOR lane a XOR lane b, and records it as half of a fixed row (two ties share one Fx).
static void tie(u32 d, u32 a, u32 b, u64 c) {
  hop(1, d, a, b, c);
  if (fo ^= 1)
    G.fx.push_back({{d, a, NOL, NOL, b, NOL}, {}, c});
  else {
    Fx &f = G.fx.back();
    f.ln[2] = d;
    f.ln[3] = a;
    f.ln[5] = b;
    f.c ^= (K)c << 64;
  }
}
// Views: v1 reads one lane, v2 joins two lanes into an element of K; dg is digest element e of the output of slot s.
static E v1(u32 a, int m) { return vw({{a, NOL, NOL, NOL}}, m); }
static E v2(u32 a, u32 b, int m = 0) { return vw({{a, NOL, b, NOL}}, m); }
static E dg(int s, int e) { return v2(ol(s, 2 * e), ol(s, 2 * e + 1)); }
// Reads n bytes of the record into lane d, XORs an optional constant, and for n < 8 asserts that the upper bytes are
// zero.
static void by(u32 d, int n, u64 c = 0) {
  hop(0, d, pp, NOL, n);
  if (c) hop(1, d, d, NOL, c);
  pp += n;
  if (n < 8) {
    if (!mz[n]) mz[n] = nmap([&](int i) { return i < 8 * n ? 0 : (K)1 << i; });
    az(v1(d, mz[n]) ^ E((K)c), "filler");
  }
}
// mo: message lanes of the last step; NN_: one entry per step (op index, slot, nonce offset, ground bits); EX: exported
// wires.
static vector<u32> mo, NN_, EX;
// Exports the wire of a (NOL if a is zero), using its committed hint copy when it has one.
static void ex(E &a) {
  u32 w = a.z() ? NOL : fz(a);
  EX.push_back(w != NOL && cmw[w] >= 0 ? cmw[w] : w);
}
// la_ remembers the last argument of gb, and rl_ counts steps by that argument and by the bits ground.
static int la_;
static std::map<int, int> rl_;
static int GB(int a) { return gb(la_ = a); }
#define gb GB
// One transcript step: a chain of compressions keyed by the previous state that absorbs nb record bytes as the message.
// The tag lane of the last call holds a 4-byte nonce from the record; the low g bits of its output lane TL must be
// zero.
static void step(int nb, int g, int lag = 0) {
  rl_[la_ << 8 | g]++;
  la_ = 0;
  int k = nblk((nb + 7) / 8) + lag;
  mo.clear();
  // The first step reads its key lanes from the record; later ones take them from output lanes 0..3 of the previous
  // step.
  for (int j = 0; j < k; j++) {
    int s = sc++;
    for (int l = 0; l < 4; l++)
      if (S_ < 0)
        by(il(s, l), 8);
      else
        tie(il(s, l), NOL, ol(S_, l), 0);
    for (int l = 4; l < 25; l++)
      if (nb > 0 && l < TL)
        by(il(s, l), nb > 8 ? 8 : nb), nb -= 8, mo.push_back(il(s, l));
      else if (l == TL && j == k - 1)
        by(il(s, l), 4, TAG(1, stp++));
      else
        tie(il(s, l), NOL, NOL, l == TL ? TAG(1, stp++) : 0);
    if (j == k - 1) NN_.insert(NN_.end(), {G.h.size(), s, pp - 4, g});
    hop(2, s, 0, 0, 0);
    S_ = s;
  }
  // Grinding check on the step's output.
  if (!mg_[g]) mg_[g] = nmap([&](int i) { return i < g ? (K)1 << i : 0; });
  az(v1(ol(S_, TL), mg_[g]), "grind");
}
// ms(i): element i of K sent by P in the last step's message; co(i): challenge i from the last step's output lanes.
static E ms(int i) { return v2(mo[2 * i], mo[2 * i + 1]); }
static E co(int i) { return v2(ol(S_, 4 + 2 * i), ol(S_, 5 + 2 * i)); }
// v is the running claim value; T is a vector of expressions.
static E v;
typedef vector<E> T;
// One round H: P sends the cross terms ms(0), ms(1), V draws x, and v gains ms(0)/x + x ms(1).
// The tensor factors (1, x) and (1, 1/x) are stored in x and y.
static void rH(T &x, T &y) {
  step(32, gb(2));
  x = {E(1), co(0)};
  y = {E(1), inv(x[1])};
  fz(v ^= y[1] * ms(0) ^ x[1] * ms(1));
}
// Runs b rounds H, filling consecutive tensor factors.
static void rR(T *x, T *y, int b) {
  for (; b; b--) rH(*x++, *y++);
}
// Butterfly transform over mb+1 levels on 2 MU elements with twiddles em16; iv selects the inverse order of the steps.
static void fe_(T &a, int iv) {
  int m = mb + 1;
  a.resize(2 * MU);
  for (int u = 0; u < m; u++) {
    int k = iv ? u : m - 1 - u, h = 1 << k;
    for (int i = 0; i < 2 * MU; i++)
      if (!(i & h)) {
        if (iv) sh(a[i + h] ^= a[i]);
        sh(a[i] ^= a[i + h] * E(em16(i >> k & ~1)));
        if (!iv) sh(a[i + h] ^= a[i]);
      }
  }
}
// Tensor product of a and b with a as the high index, truncated to its first n entries.
static T tn(T &a, T &b, int n = 1 << 30) {
  T o;
  for (auto &x : a)
    for (auto &y : b)
      if (o.size() < n) o.push_back(x * y), sh(o.back());
  return o;
}
static T tn(T &&a, T &&b, int n = 1 << 30) { return tn(a, b, n); }
// Commits every entry of a as a hint.
static T &Hs(T &a) {
  for (auto &x : a) H(x);
  return a;
}
static T bt(const vector<T> &f, int a, int b) {
  if (a == b) return {E(1)};
  if (b == a + 1) return f[a];
  int m = (a + b) / 2;
  return tn(bt(f, m, b), bt(f, a, m));
} // tensor of 2-vectors a..b-1, low bit first
// Inner product of a with b over n entries (all of a by default), skipping zero entries of b.
static E ip(T &a, E *b, int n = -1) {
  E s;
  for (int i = 0; i < (n < 0 ? a.size() : n); i++)
    if (!b[i].z()) s ^= a[i] * b[i];
  return sh(s);
}
// Lazy tensor: splits the factors into a low and a high half, and builds and caches each product entry on demand.
struct LZ {
  T h, l;
  std::map<int, E> c;
  LZ(const vector<T> &f, int a, int b) {
    int m = (a + b) / 2;
    l = bt(f, a, m);
    h = bt(f, m, b);
  }
  E &operator()(int i) {
    auto q = c.find(i);
    if (q != c.end()) return q->second;
    return sh(c[i] = H(h[i / l.size()]) * H(l[i % l.size()]));
  }
};
// Tensor of L[a..b-1] with the first factor as the highest bit, the opposite order to bt.
static T tz(T *L, int a, int b) {
  if (a == b) return {E(1)};
  if (b == a + 1) return L[a];
  int m = (a + b) / 2;
  return tn(tz(L, a, m), tz(L, m, b));
}
// Product of the n elements a[0..n-1], by halving.
static E pd(E *a, int n) { return n < 2 ? E(sh(*a)) : pd(a, n / 2) * pd(a + n / 2, n - n / 2); }
// Factors (1 + x, x) of eq(r, .) for each challenge x of r.
static vector<T> eqf(T &r) {
  vector<T> f;
  for (auto &x : r) {
    f.push_back({x ^ E(1), x});
    fz(f.back()[0]);
  }
  return f;
}
// Arguments: layout file, shape, record file, record index, depth D, and the program file to write.
int main(int c_, char **a_) {
  // Set up the field, load the shape and the circuit files, and bind the layer DAG into the circuit digest.
  f_init();
  consts();
  load(a_[1], a_[2]);
  dags();
  // Read the chosen proof record.
  long RL = reclen();
  rec = (u8 *)calloc(RL + 64, 1);
  FILE *f = fopen(a_[3], "rb");
  fseek(f, 48 + RL * atoi(a_[4]), 0);
  fread(rec, RL, 1, f);
  D = atoi(a_[5]);
  G.rec = RL;
  G.npub = NX;
  // Register constant 0, the identity map, the Frobenius maps FM[n] (a to a^(2^n)) and me, which embeds 64 bits into L.
  kx(0);
  nmap([](int i) { return (K)1 << i; });
  for (int n = 1; n < 128; n++) FM[n] = nmap([&](int i) { return fu(fsn(uf((K)1 << i), n)); });
  me = nmap([&](int i) { return i < 64 ? TH[i] : 0; });
  // ncc: compressions that hash a column of r symbols; nsq: squeeze calls for n elements.
  auto ncc = [](int r) {
    r = (r + 7) / 8 * 4;
    return 1 + nblk(std::max(1, r - TL)) - (r <= TL);
  };
  auto nsq = [](int n) { return (2 * n + SL - 1) / SL; };
  // nc is the total number of compressions of the program, checked at the end; hint lanes start after them (CHL).
  int nE = nblk(4 * mt2) * !OT, o0 = NX, ncap = nblk(o0 + 4 * mt),
      nc = ncap + 2 * nE + nsq(2 * rho) +
           (OT ? nblk(2 * rho) + nblk(K2 / 2)
               : nsq(2 * pE) + nsq(2 * pL) + nsq(2 * (pE + pL + M2)) + nblk(2 * pE) + nblk(2 * pL) + 1 +
                     nblk(2 * MU * mg + 2) + nblk(4 * J2) + nblk(2 * M2 - 2) + nblk(k2 - 1) +
                     q2 * (ncc(rE) + ncc(rL) + 2 * d2) + 2 * tx2) +
           LAG + ntop() + nrd() + nblk(NH / 2) + nblk(2 * MU - 2) * !mg + (2 * (rho + MU) + SL - 1) / SL +
           tq * (ncc(NS) + dd) + tx + nblk(2 * tq) + nh;
  CHL = nc;
  // The first ncap + nE slots are kept for absorbing the tree tops later.
  sc = stp = ncap + nE;
  // Public inputs: read the NX statement words into slot 0 and assert each equals public word i.
  for (int i = 0; i < NX; i++) {
    by(il(0, 4 + i), 8);
    Wire p = {2};
    p.k = i;
    az(v1(il(0, 4 + i), 0) ^ wr(put(p, lv(il(0, 4 + i)))), "public");
  }
  // Step that absorbs the answers y2 and LAG empty calls; its challenges weigh the constraints (ground as marked 10).
  step(16 * (pE + OT * rho), gb(10), LAG);
  T y2;
  for (int j = 0; j < pE + OT * rho; j++) y2.push_back(ms(j));
  // Squeezes n elements of K from the state at lanes a, with calls tagged by kind k, index j and step z.
  auto sqz = [&](int n, int k, u32 a, int z = stp) {
    T o;
    for (int j = 0; SL * j < 2 * n; j++) {
      int s = sc++;
      for (int l = 0; l < 25; l++) tie(il(s, l), l < 4 ? a + 2 * l : NOL, NOL, l == TL ? TAG(k, j, z) : 0);
      hop(2, s, 0, 0, 0);
      for (int l = 0; l < SL && o.size() < n; l += 2) o.push_back(v2(ol(s, l), ol(s, l + 1)));
    }
    return o;
  };
  // Squeezes p sample pairs and asserts that each point o differs from its conjugate o^(2^64), so no point lies in L.
  // Nonzero-ness is shown by inverting products of up to 16 of them.
  auto pins = [&](int p, u32 a, int z) {
    T o = sqz(2 * p, 4, a, z), q;
    for (int j = 0; j < p; j++) q.push_back(fr(o[2 * j], 64) ^ o[2 * j]);
    for (int j = 0; j < p; j += 16) inv(pd(&q[j], std::min(16, p - j)));
    return o;
  };
  // Samples answered by y2, squeezed from the state at which the answers' step starts.
  T s2 = pins(pE + OT * rho, il(ncap + nE, 0), ncap + nE);
  // Step (0) challenges: r (NI of them), eight for lambda, then c'' and c', in steps of empty messages.
  T c;
  for (int i = 0; i < NI + 10; i++) {
    if (i && i % (ML / 2) == 0) step(0, gb(10));
    c.push_back(co(i % (ML / 2)));
  }
  // L, Lp: tensor factors of the rounds H; U: weight of each constraint position.
  T r(c.begin(), c.begin() + NI), L[16], Lp[16], cs, U(NPS);
  // Step (1), remove the modulus: P sends mu0, mu1, V draws theta (eta), and v = m(theta)(mu0 + theta mu1).
  step(32, gb(4));
  E eta = co(0), et[3] = {E(1), eta, fr(eta, 1)};
  {
    E a = et[2] * eta ^ eta ^ E(1);
    H(a);
    E b = a * eta;
    v = a * ms(0) ^ b * ms(1);
  }
  // w: weights pulled back to the nodes of the layer DAG.
  vector<E> w(N0);
  // Table of eq(r, I): low kb bits stored, high bits lazy. With g set it gives the weight of a whole group of C calls.
  struct TZ {
    LZ h;
    T l;
    std::map<int, E> c;
    TZ(const vector<T> &f) : h(f, kb, f.size()), l(bt(f, 0, kb)) { Hs(l); }
    E &operator()(int i, int g) { return g ? h(i >> kb) : c.count(i) ? c[i] : sh(c[i] = h(i >> kb) * l[i % l.size()]); }
  };
  TZ *ez;
  int C = 1 << kb;
  T kap, wo;
  auto &dg_ = DG[0].g;
  // Step (0) weights: kap is lambda(j); glue constraint j gets c'' lambda(j) (nu), output o_t gets nu times theta^(t
  // mod 3). Adder and check positions get c' lambda(j) varpi^z; the glue positions at 64 GLC get nu.
  {
    vector<T> q;
    for (int i = 0; i < 8; i++) q.push_back({E(1), c[NI + i]});
    kap = tn(bt(q, 4, 8), bt(q, 0, 4), 181);
    T nu;
    for (int j = 0; j < 16; j++) nu.push_back(H(kap[j] * c[NI + 8]));
    for (int t = 0; t < 8; t++) wo.push_back(H(nu[8 + t / 3] * et[t % 3]));
    for (auto &x : kap) H(x = x * c[NI + 9]);
    for (int p = 0; p < 64 * 181; p++)
      if (dg_[2][p] >= 0 && p / 256 != 44) fz(U[p] = kap[p / 64] * E((K)1 << p % 64));
    for (int i = 0; i < 44; i++) U[64 * GLC + i] = nu[i < 32 ? i / 8 : i - 28];
  }
  {
    ph = 1;
    // Step (2): N rounds E_2 on the bits of I. P sends h1, h2, V draws x, and v gains (x + r_b) h1 + (x^2 + r_b) h2.
    for (int b = 0; b < NI; b++) {
      step(32, gb(2));
      E x = co(0), a = x ^ r[b];
      v ^= a * ms(0);
      a = fr(x, 1) ^ r[b];
      v ^= a * ms(1);
      fz(v);
      r[b] = x;
    }
    // eq table at the new point.
    ez = new TZ(eqf(r));
    // z is 1 plus the eq weights of the calls whose output o_1 (u = 1) or o_2, o_3 (u = 2) is unused.
    // The weights of those outputs are multiplied by z.
    for (int u = 1; u < 3; u++) {
      E z(1);
      for (int I = 0; I < NB; I += C) {
        int n = 0;
        for (int y = 0; y < C; y++) n += !!(UN[I + y] & u);
        for (int y = 0; y < (n < C ? C : 1); y++)
          if (UN[I + y] & u) z ^= (*ez)(I + y, n == C);
      }
      for (int t = u; t < 2 * u; t++) H(wo[t] = wo[t] * z);
    }
    // Output bit z of o_t gets its glue weight times the z-th basis element of L.
    for (int i = 0; i < 512; i++) U[OP(i / 64, i % 64)] = wo[i / 64] * E(TH[i % 64]);
    // Twelve rounds H on the inner product of A with U B.
    rR(L, Lp, 12);
    ph = 2;
    // P sends the three left factors A*_s, V draws c_s, and v gains the sum of c_s A*_s.
    step(48, gb(4));
    T lo[2], hi[2], wa(NPS), wb(NPS), hk, lx;
    // Weights on A (k = 0, c_s times x) and on B (k = 1, A*_s times x'): lo from rounds 6..11, hi from the rest and c_s
    // or A*_s.
    for (int k = 0; k < 2; k++) {
      T *q = k ? Lp : L, a = tz(q, 6, 9), b = tz(q, 9, 12), d = tz(q, 0, 6), z;
      lo[k] = tn(Hs(a), Hs(b));
      Hs(d);
      for (int i = 0; i < 3; i++) z.push_back(k ? ms(i) : co(i));
      hi[k] = tn(z, d);
      Hs(lo[k]);
    }
    Hs(hi[0]);
    for (int i = 0; i < 3; i++) v ^= co(i) * ms(i);
    // High B weights times lambda, except j from 168 to 171; lx is the low B weights times varpi^z.
    for (int i = 0; i < 174; i++) hk.push_back(i / 4 != 42 ? H(hi[1][i] * kap[i]) : E());
    for (int i = 0; i < 64; i++) lx.push_back(lo[1][i] * E((K)1 << i)), fz(lx[i]);
    // Step (2): weights on the A and B operands at each used position of the constraint list.
    // wa is c_s x(.), and wb is A*_s x'(.) U.
    for (int p = 0; p < NPS; p++)
      if (p < 64 * GLC ? std::max({dg_[0][p], dg_[1][p], dg_[3][p]}) >= 0 : p % 64 < 38)
        sh(wa[p] = hi[0][p / 64] * lo[0][p % 64]),
            sh(wb[p] =
                   p < 64 * 174 && p / 256 != 42 ? hk[p / 64] * lx[p % 64] : H(hi[1][p / 64] * lo[1][p % 64] * U[p]));
    ph = 3;
    // Pull the A, B and C weights back through the XORs of the layer DAG onto the bits of the call's words, in w.
    pull_dag(0, w, [&](int k, int p) {
      return k < 1 ? wa[p] : k < 2 ? wb[p] : k < 3 ? E(sh(U[p])) : wa[p] ^ wb[p] ^ U[p];
    });
    {
      // Collect the A, B and C weights of the 44 glue positions, 44 of each, for the glue rows below.
      for (int i = 0; i < 132; i++) cs.push_back((i < 44 ? wa : i < 88 ? wb : U)[64 * GLC + i % 44]);
      // Statement check: form i gets weight c4 c5^i0 c6^i1.
      // The public word h_i, read from slot 0, enters v with the same weight.
      for (auto &x : tn(bt({{E(1), co(5)}, {E(1), co(6)}}, 0, 2), T{co(4)}))
        v ^= x * v1(il(0, cs.size() - 128), me), cs.push_back(x);
      Hs(cs);
    }
    fz(v);
  }
  ph = 4;
  // Step (3): eight rounds H on the word index u.
  rR(L, Lp, 8);
  // ee will hold one weight per bit position z. Rh, Rl and Rw are tensor pieces of the H challenges in L.
  T ee(64), Rh[2] = {tn(tz(L, 0, 2), tz(L, 2, 6), 62)}, Rl = tz(L, 6, 8), Rw[2], Ap(RD);
  Rw[0] = tn(Hs(Rh[0]), Rl);
  {
    T a = tn(tz(Lp, 0, 2), tz(Lp, 2, 5), 31), b = tz(Lp, 5, 8);
    a = tn(Hs(a), Hs(b));
    // For each bit z, sum the weights of that bit over all words.
    // Carry words are taken in their committed order PI_, then the IO words.
    for (int z = 0; z < 64; z++) {
      for (int k = 0; k < NCW; k++)
        if (int p = PI_[64 * k + z]; p >= 0) ee[z] ^= w[4096 + 64 * CW0 + p] * a[k < IO0 ? k : k + 84];
      for (int k = IO0; k < 71; k++) {
        E &x = w[4096 + 64 * k + z];
        if (!x.z()) ee[z] ^= x * a[vwd(k)];
      }
      if (z < 60) ee[z] ^= a[68 + z];
      H(ee[z] ^= a[63] * E(TH[z]));
    }
  }
  TZ &e0 = *ez;
  // Step (3): the constant words CN enter v, weighted by eq(r,I).
  // Calls in aligned groups of C with the same constant share one weight.
  {
    std::set<std::array<u64, 3>> q(CN.begin(), CN.end());
    std::map<std::pair<u64, u64>, E> a;
    std::map<u64, E> d;
    T z(256);
    for (auto x : CN)
      if (q.count(x)) {
        int g = x[0] % C == 0;
        for (int y = 1; y < C; y++) g &= q.count({x[0] + y, x[1], x[2]});
        for (int y = 0; y < (g ? C : 1); y++) q.erase({x[0] + y, x[1], x[2]});
        a[{x[1], x[2]}] ^= e0(x[0], g);
      }
    int nk[256] = {};
    for (auto &x : a) nk[x.first.first]++;
    vector<T> zb(256, T(64));
    for (auto &x : a)
      if (nk[x.first.first] > 40) {
        sh(x.second);
        for (int i = 0; i < 64; i++)
          if (x.first.second >> i & 1) zb[x.first.first][i] ^= x.second;
      }
    for (int u = 0; u < 256; u++)
      if (nk[u] > 40) z[u] = ip(ee, &zb[u][0]);
    for (auto &x : a)
      if (nk[x.first.first] <= 40) {
        E &t = d[x.first.second];
        if (t.z())
          for (int i = 0; i < 64; i++)
            if (x.first.second >> i & 1) t ^= ee[i];
        z[x.first.first] ^= t * x.second;
      }
    fz(v ^= ip(Rw[0], &z[0]));
  } // constants of the virtual words
  // Rounds H on a slot's place in its row, ceil(log2 Cn) of them.
  rR(L, Lp, CB_);
  vector<T> cx(L, L + CB_), tf(Lp, Lp + CB_);
  std::reverse(cx.begin(), cx.end());
  std::reverse(tf.begin(), tf.end());
  TZ tt(tf);
  ph = 5;
  {
    // Substitute slots for words. Ap gets the weight of each row index, and tt gives the column weights.
    E k0 = H(ip(e0.l, &tt.l[0]));
    Rh[1] = tn(T(Rh[0]), T{k0});
    Rw[1] = tn(Rh[1], Rl);
    typedef std::array<u32, 5> Ky;
    std::set<Ky> q, g;
    // Words copied from one slot (RF): group them over C calls whose columns step along or stay the same.
    for (auto &x : RF) q.insert({x.I, x.vw, x.col, x.row});
    for (auto &x : RF)
      if (q.count({x.I, x.vw, x.col, x.row})) {
        u32 m = 0;
        for (int u = 1; u < 3 && !m && kb; u++) {
          int o = x.I % C == 0 && (u > 1 || x.col % C == 0);
          for (u32 y = 1; y < C; y++) o &= q.count({x.I + y, x.vw, x.col + y * (2 - u), x.row});
          m = o * u;
        }
        for (u32 y = 0; y < (m ? C : 1); y++) q.erase({x.I + y, x.vw, x.col + y * (2 - m), x.row});
        g.insert({x.I, x.vw, x.col, x.row, m});
      }
    std::map<Ky, E> pr, sq;
    // Merge runs of four consecutive words into one symbol, then weight each group by eq(r,I) and its column.
    while (g.size()) {
      Ky x = *g.begin();
      u32 o = (x[1] | x[3]) % 4 == 0;
      for (u32 y = 1; y < 4; y++) o &= g.count({x[0], x[1] + y, x[2], x[3] + y, x[4]});
      for (u32 y = 0; y < 1 + 3 * o; y++) g.erase({x[0], x[1] + y, x[2], x[3] + y, x[4]});
      E &p = pr[{x[0], x[2], x[4]}];
      if (p.z()) p = e0(x[0], x[4]) * tt(x[2], x[4] == 1);
      sq[{o, x[4] == 1, x[1], x[3]}] ^= p;
    }
    // Add the grouped weights to Ap.
    T z(RD);
    for (auto &x : sq) {
      auto &k = x.first;
      if (k[0])
        z[k[3] / 4] ^= x.second * Rh[k[1]][k[2] / 4];
      else
        Ap[k[3]] ^= x.second * Rw[k[1]][k[2]];
    }
    for (int i = 0; i < RD; i++)
      if (!z[i / 4].z()) Ap[i] ^= z[i / 4] * Rl[i % 4];
    typedef vector<std::pair<u32, u64>> Fo;
    std::map<Fo, E> fc;
    std::map<u32, E> ka, bk;
    auto ky = [](Ent &e, int q) { return e.blk << 15 | e.wd << 5 | e.sh << 4 | q; };
    vector<T> fv = {e0.l, e0.l, e0.l, e0.l};
    T sg(et, et + 3);
    sg.push_back(E(1));
    std::map<u32, u64 *> bm_;
    for (auto &b : BT) bm_[b[3]] = &b[0];
    std::map<int, E> kp;
    std::map<std::pair<u32, int>, E> km_;
    auto sk_ = [&](E &a, int c) -> E & {
      if (c < 1) return a;
      int q = c & 15;
      E &z = kp[c];
      if (z.z()) H(z = c & 16 ? ip(fv[q], &tt.l[0]) * (q < 3 ? sg[q] : sg[3]) : E(sg[q]));
      E &y = km_[{fz(a), c}];
      if (y.z()) sh(y = a * z);
      return y;
    };
    auto give = [&](const Fo &k, E &a, E &b) {
      if (a.z() || b.z()) return;
      std::map<int, Fo> m;
      for (auto &e : k) m[e.first & 31].push_back({e.first & ~15, e.second});
      for (auto &x : m) fc[x.second] ^= sk_(a, x.first) * b;
    };
    // Glue rows: each row's weight from cs, times eq(r,I) or 1, is spread over its cells through fc.
    for (auto &q : RW) {
      Fo k;
      for (auto &e : q.e)
        for (int j = 0; j < 3; j++)
          if (e.f[j]) k.push_back({ky(e, j), e.f[j]});
      E &a = cs[44 * q.kind + q.slot];
      give(k, a, q.kind > 2 ? sg[3] : e0(q.I, q.rep));
    } // class q: copy weights eq(r) eta^q (q < 3), eq(r) (q = 3)
    // fl moves each accumulated form in fc to ka, one term per cell, scaled by its field constant.
    auto fl = [&] {
      for (auto &f : fc) {
        std::map<u64, E> bc;
        std::map<u64, int> n;
        for (auto &e : f.first) n[e.second]++;
        for (auto &e : f.first) {
          if (f.first.size() < 2 && e.second < 2) {
            ka[e.first] ^= std::move(f.second);
            break;
          }
          E &t = bc[e.second];
          if (t.z())
            if (t = f.second * E(ek(e.second)), n[e.second] > 1) fz(t);
          ka[e.first] ^= t;
        }
      }
      fc.clear();
    };
    fl();
    {
      std::set<std::array<u64, 6>> q(RB.begin(), RB.end());
      std::map<std::pair<u64, u64>, E> o;
      for (auto x : RB)
        if (q.count(x)) {
          int g = kb && x[0] % C == 0 && x[3] / 1024 % C == 0;
          for (u64 y = 1; y < C; y++) g &= q.count({x[0] + y, x[1], x[2], x[3] + 1024 * y, x[4]});
          for (u64 y = 0; y < (g ? C : 1); y++) q.erase({x[0] + y, x[1], x[2], x[3] + 1024 * y, x[4]});
          E &t = o[{x[4], x[2]}];
          if (t.z())
            for (int i = 0; i < 64; i++)
              if (x[2] >> i & 1) t ^= w[4096 + 64 * x[4] + i];
          ka[x[3] << 5 | 16 * g] ^= sk_(H(t), 19 * g) * e0(x[0], g);
        }
    } // bits inside words that the layer reads
    std::map<u32, E> b2;
    // Distribute ka: the constant cell goes into v, and bit cells go through their words in BT.
    // Table cells go into bk, weighted by their column.
    for (auto &x : ka)
      if (x.first >> 15 == Cn)
        v ^= x.second * sg[x.first & 15];
      else if (x.first >> 15 > Cn) {
        u64 *b = bm_.at(x.first >> 5);
        b2[b[4] << 5 | x.first & 31] ^= x.second * Rw[0][68 + b[5]];
      } else
        bk[x.first & 32736] ^= x.second * tt(x.first >> 15, x.first & 16);
    for (auto &x : b2) bk[x.first & 32736 | 32768] ^= x.second * tt(x.first >> 15, x.first & 16);
    std::map<int, E> ek_;
    // Multiply each cell weight by its class factor and add it to Ap at the cell's row.
    for (auto &x : bk) {
      int q = x.first & 15;
      E &z = ek_[x.first & 32799];
      if (z.z())
        H(z = (x.first >> 15 ? sg[3] : Rw[0][63]) *
              (x.first & 16 ? H(ip(fv[q], &tt.l[0])) * (q < 3 ? sg[q] : sg[3]) : E(sg[q])));
      Ap[x.first >> 5 & 1023] ^= x.second * z;
    }
    Hs(Ap);
    H(v);
  }
  ph = 6;
  T g(128);
  {
    T a[2], x(128), cf = {E(1)};
    // Take the bit weights ee, 32 per slot, through the dual basis DU and its Frobenius powers.
    for (int m = 0; m < 64; m++) {
      E z;
      for (int i = 0; i < 32; i++) z ^= ee[m / 32 * 32 + i] * E(frk(trf(DU[i]), m % 32));
      a[m / 32].push_back(sh(z));
    }
    // Rounds S_h for h = 64 down to 1: P sends epsilon, V draws b and adds epsilon^(h) + b epsilon to v.
    for (int h = 64; h; h /= 2) {
      step(16, gb(1));
      E y = ms(0);
      v ^= fr(y, h) ^ (x[h] = co(0)) * y;
    }
    // g[o]: the weight for the o-th conjugate, built from the S challenges and the slot weights.
    for (int o = 0; o < 128; o++) {
      auto k = [&](int u) { return a[u % 2][o % 32] * E(frk(LQ[0][u], o)); };
      if (o) cf.push_back(cf[o & o - 1] * fr(x[o & -o], o));
      if (o % 8 == 0) H(cf[o]);
      H(g[o] = (k(0) ^ k(1) ^ (k(2) ^ k(3)) * cx[0][1]) * cf[o]);
    }
  }
  ph = 7;
  // Maps that extract slots, bytes and single bits of lanes, used to read positions and tags.
  int S2[2], S8[2][8], bm[64], pz = nmap([&](int i) { return svk(lm_ap(&CWI, uf((K)1 << i))[0]); });
  for (int u = 0; u < 2; u++) S2[u] = nmap([&](int i) { return i / 32 == u ? BS[i % 32] : 0; });
  std::map<int, int> mc;
  auto pmp = [&](int t, int u, int d, int k) {
    int &m = mc[t + 2 * u + 4 * d + 256 * k];
    if (!m)
      m = nmap([&](int i) {
        return t && i < 64                          ? (K)1 << i
               : i / 32 != 2 * t + u || i % 32 >= d ? 0
               : t                                  ? (K)(1u << i % 32 >> k)
                                                    : omk(1u << i % 32 >> k);
      });
    return m;
  };
  for (int j = 0; j < 16; j++)
    S8[j / 8][j % 8] = nmap([&](int i) { return i % 64 / 8 == j % 8 ? BS[j / 8 * 16 + i / 64 * 8 + i % 8] : 0; });
  for (int j = 0; j < 64; j++) bm[j] = nmap([&](int i) { return i == j; });
  // dc keeps record offsets and counts, which are written to the .dec file. stop appends the sizes at a cut.
  u32 dc[28] = {pp}, *dq = dc + 8;
  auto stop = [&] {
    for (u32 x : {G.h.size(), G.w.size(), (size_t)S_, EX.size()}) *dq++ = x;
  };
  // Fold (protocol step 3): export v, then absorb h, which has NH coefficients, with grinding before zeta.
  ex(v);
  stop();
  step(4 * NH, gz());
  T h, yq;
  // V checks that lambda_0(h) = v.
  for (int i = 0; i < NH; i++) h.push_back(v1(mo[i / 2], S2[i % 2])), v ^= h[i] * E(LA0[i]);
  az(v, "claim on h");
  // Draw zeta, refuse it if it lies in L, and evaluate h at zeta into hz.
  E ze = co(0), hz;
  inv(fr(ze, 64) ^ ze);
  vector<T> zf;
  for (int k = 0; k < 10; k++)
    zf.push_back({E(1), vw(cel(fz(ze)), nmap([&](int i) { return fu(sk(k, uf((K)1 << i))); }))});
  T zl = bt(zf, 0, 4), zh = tn(bt(zf, 7, 10), bt(zf, 4, 7), (NH + 15) / 16);
  for (int a = 0; a < NH; a += 16) hz ^= ip(zl, &h[a], std::min(16, NH - a)) * zh[a / 16];
  auto Xz = [&](int e) { return zl[e % 16] * zh[e / 16]; };
  if (!mg) step(16 * MU - 16, gp);
  int sY = S_;
  // Squeeze gm, the rho values of gamma, and de, MU more values for the residue.
  T gm = sqz(rho + MU, 14, ol(S_, 0)), de(gm.begin() + rho, gm.end());
  for (int i = 0; i < MU * !mg; i++) yq.push_back(i < MU - 1 ? ms(i) : H(hz));
  fe_(de, 0);
  // rm multiplies a by de through the transform fe_ and folds the result to MU entries with zeta.
  // With z set, the result must be 1 (the unit check).
  auto rm = [&](T &a, int z = 0) {
    fe_(a, 0);
    for (int i = 0; i < 2 * MU; i++) sh(a[i] = a[i] * de[i]);
    fe_(a, 1);
    for (int i = 0; i < MU; i++)
      if (a[i] ^= a[MU + i] * ze, z)
        az(a[i] ^ E(!i), "unit");
      else
        H(a[i]);
  };
  if (!mg) rm(yq);
  // sL and tL mark where tree B's steps go, which abs_ fills later.
  // The step absorbs the answers and grinds gq bits before the q positions.
  int sL = sc, tL = stp;
  sc += nE;
  stp += nE;
  if (!OT) S_ = -1;
  step(OT ? 4 * K2 : 16 * pL, gq);
  T gg, zs;
  for (int i = 0; i < K2 * OT; i++) gg.push_back(v1(mo[i / 2], S2[i % 2]));
  NN_.back() += 64 * !!UP_;
  stop();
  int sq = S_;
  // Read the l_B answers and squeeze their samples s2 from tree B's state.
  for (int j = 0; j < pL; j++) y2.push_back(ms(j));
  for (auto &x : pins(pL, il(sL + nE, 0), tL + nE)) s2.push_back(x);
  vector<T> sy(tq), xf[32], xl(tq), fn[128];
  T cj, lt, Xd, an, tn_;
  ph = 6;
  {
    // Values at zeta in the ring K[X]/(sigma+zeta): lt from LQ, and Xd, the dual basis X'_j at zeta.
    E s = H(Xz(J_)), s1 = fr(s, 1) ^ s, s3 = s * s1;
    for (int t = 0; t < 4; t++) lt.push_back(H(E(LQ[t][0]) ^ s * E(LQ[t][1]) ^ s1 * E(LQ[t][2]) ^ s3 * E(LQ[t][3])));
    T x;
    for (int j = 0; j < J_; j++) x.push_back(Xz(j));
    for (int j = 0; j < J_; j++) {
      E z;
      for (int i = 0; i < J_; i++)
        if (GI_[j] >> i & 1) z ^= x[i];
      Xd.push_back(H(z));
    }
  }
  // For each conjugate n, an[n] combines lt with g, and tn_[n] combines the challenges cx with Xd.
  for (int n = 0; n < 128; n++) {
    E a, t;
    for (int u = 0; u < 4; u++) a ^= fr(lt[u], 128 - n) * g[32 * u - n & 127];
    auto &f = fn[n];
    for (int b = 1; b < CB_; b++) f.push_back({E(1), fr(cx[b][1], n)});
    int e = std::min(mb + 2, CB_ - 1);
    if (!n) cj = tn(bt(f, e, CB_ - 1), bt(f, mb, e), J_);
    for (int j = 0; j < J_; j++) t ^= fr(cj[j], n) * Xd[j];
    an.push_back(a);
    tn_.push_back(t);
  }
  // xfn: the bits of position x_s, taken from the positions step, as 2-vectors for tensor products.
  auto xfn = [&](int sq, int i, int n) {
    int d = sdep(i) + tb_;
    u32 x = sbase(i) * !UP_;
    vector<T> f;
    for (int k = 0; k < n; k++)
      f.push_back({E(1), v1(ol(sq, 6 + i / 2), pmp(0, i % 2, d, k)) ^ E(omk(x >> k))}), fz(f[k][1]);
    return f;
  };
  T tp[3][2];
  // tops: read the mt tops of a tree from the record into tp, for the top checks.
  auto tops = [&](int t, int ts, int to, long o) {
    for (int i = 0; i < 4 * mt && UP_; i++) {
      u32 p = il(ts + (to + i) / ML, 4 + (to + i) % ML);
      hop(0, p, o + 8 * i, NOL, 8);
      if (i & 1) tp[t][i / 2 % 2].push_back(v2(p - 2, p));
    }
  };
  T sel;
  // opn: open column i of a tree. It reads the symbols, hashes the column, climbs the Merkle path and checks the top.
  auto opn = [&](int sq, int i, int ns, int id, int ts, int to, int pre = 0) {
    ph = 9;
    u32 pl = ol(sq, 6 + i / 2), x = sbase(i) * !UP_;
    int d = sdep(i), q = i % 2, a = -1, s0 = sc;
    vector<u32> cl;
    // sym: assemble the ns symbols of the column from its slots.
    auto sym = [&] {
      ph = 10;
      T y(ns);
      for (int k = 2 * (pre && id < 512); k < ns; k++) {
        u32 *p = &cl[k / 8 * 4];
        y[k] = v2(p[0], p[1], S8[0][k % 8]) ^ v2(p[2], p[3], S8[1][k % 8]);
      }
      return y;
    };
    if (pre) {
      for (int k = 0, n; n = std::min(8, ns - k / 4 * 8), n > 0; k++, pp += n)
        cl.push_back(k < TL ? il(sc, k) : il(sc + (k - 4) / ML, 4 + (k - 4) % ML)), hop(0, cl[k], pp, NOL, n);
      sc += ncc(ns) + d;
      pp += 32 * d;
      return sym();
    } // pre: the symbols only, for Dec
    // tag: set the counter of a call from the position bits, and check it against the expected tag.
    auto tag = [&](int s, int k, int hh) {
      u64 t = TAG(k, hh + id, x >> hh);
      hop(5, il(s, TL), pl, 32 * q + hh | d + tb_ - hh << 8, t);
      az(v2(il(s, TL), pl, pmp(1, q, d + tb_, hh)) ^ E((K)t), "tag");
    };
    // Column hash: a chain of calls of kind 2 (kind 13 for a short one) on the column's bytes.
    for (int j = 0; j < ncc(ns); j++) {
      int s = sc++;
      for (int l = 0; l < 25; l++)
        if (j && l < 4)
          tie(il(s, l), NOL, ol(a, l), 0);
        else if (cl.size() < (ns + 7) / 8 * 4 && l < TL)
          by(il(s, l), std::min<int>(8, ns - cl.size() / 4 * 8)), cl.push_back(il(s, l));
        else if (l != TL)
          tie(il(s, l), NOL, NOL, 0);
      if (j)
        tie(il(s, TL), il(s0, TL), NOL, (u64)j << 40 | (u64)(2 ^ ckd(j, (ns + 7) / 8 * 4)) << 32);
      else
        tag(s, ckd(0, (ns + 7) / 8 * 4), 0);
      hop(2, s, 0, 0, 0);
      a = s;
    }
    // Merkle path: at each level a position bit swaps the children, which are hashed with a node tag of kind 3.
    for (int k = 0; k < d;) {
      int s = sc++, o = 32 * q + k++;
      for (int l = 0; l < 25; l++)
        if (l < 4)
          hop(1, il(s, l), NOL, ol(a, l), 0);
        else if (l < 8)
          by(il(s, l), 8);
        else if (l != TL)
          tie(il(s, l), NOL, NOL, 0);
      hop(3, il(s, 0), pl, il(s, 4), o);
      tag(s, 3, k);
      hop(2, s, 0, 0, 0);
      E b0 = v1(pl, bm[o]);
      for (int e = 0; e < 4; e += 2) {
        u32 p = il(s, e);
        E t = b0 * vw({{p, p + 8, p + 2, p + 10}}, 0), y = vw({{p, ol(a, e), p + 2, ol(a, e + 1)}}, 0);
        az(y ^ std::move(t), "path");
      }
      a = s;
    }
    // With several tops, the bits above the path select the top, which must be in range, and the digest is compared.
    // Otherwise the root is passed to the transcript.
    if (UP_) {
      if (id < 512) {
        vector<T> f;
        for (int k = 0; k < tb_; k++) {
          E b = v1(pl, bm[32 * q + d + k]);
          f.push_back({E(1) ^ b, b});
        }
        // sel: selector of the top that the position falls under, a tensor of its bits just above the tree depth.
        // Only the first mt entries are kept.
        sel = tn(bt(f, tb_ / 2, tb_), bt(f, 0, tb_ / 2), mt);
        E z(1);
        for (auto &y : sel) z ^= y;
        // When mt is not a power of two, the selector entries must sum to 1: the check named range.
        if (mt < 1 << tb_) az(z, "range");
      }
      // Both halves of the last digest on the path must equal the top picked out by sel.
      for (int u = 0; u < 2; u++) az(dg(a, u) ^ ip(sel, &tp[id / 256][u][0]), "top");
    } else
      // Without tops on the wire, the last digest is tied into four message lanes of the absorbing steps.
      for (int l = 0, o = to + 4 * i; l < 4; l++) tie(il(ts + o / ML, 4 + o % ML + l), NOL, ol(a, l), 0);
    // Return the opened symbols of the column.
    return sym();
  };
  // abs_: n transcript steps from call s0 that absorb w lanes of tops. With pv < 0, the first step is keyed by cid,
  // the format digest; otherwise it is keyed by the state of call pv.
  auto abs_ = [&](int s0, int n, int w, int pv, int t) {
    ph = 9;
    for (int s = s0; s < s0 + n; pv = s++) {
      for (int l = 0; l < 4; l++) tie(il(s, l), NOL, pv < 0 ? NOL : ol(pv, l), pv < 0 ? cid[l] : 0);
      for (int l = 4; l < 25; l++)
        if (l >= TL || ML * (s - s0) + l - 4 >= w) tie(il(s, l), NOL, NOL, l == TL ? TAG(1, t++) : 0);
      hop(2, s, 0, 0, 0);
    }
    // The state after the last absorbing call must equal the key lanes of the call after it.
    for (int e = 0; e < 2 && (s0 || OT); e++) az(dg(pv, e) ^ v2(il(pv + 1, 2 * e), il(pv + 1, 2 * e + 1)), "root");
  }; // absorbs tops; the next state was sent
  // dc[1]: record offset where the openings of the first tree begin.
  dc[1] = pp;
  // op1: opens the tq columns of the first tree. For each position it keeps the position bits xf, the tensor xl
  // of its low mb bits, and the symbols sy. It then absorbs the tops.
  auto op1 = [&] {
    tops(0, 0, o0, pp + tq * qlen(0));
    for (int i = 0; i < tq; i++) {
      if (ph = 11, !OT) xf[i] = xfn(sq, i, 13);
      xl[i] = bt(xf[i], 0, mb), sy[i] = opn(sq, i, NS, 0, 0, o0);
    }
    pp += 32 * mt * !!UP_;
    abs_(0, ncap, o0 + 4 * mt, -1, 0);
  };
  // With two tables the first tree is opened here; with one tree it is opened after the export below.
  if (!OT) op1();
  ph = 7;
  // sw: the rho sample points on the second table, squeezed after the first tree. One tree reuses s2.
  T sw = OT ? s2 : pins(rho, ol(ncap - 1, 0), ncap), yj;
  if (OT) yj = y2;
  for (int i = 0; i < tq * OT; i++) {
    xf[i] = xfn(sq, i, 13);
    T a = bt(xf[i], 0, 5), b = tn(bt(xf[i], 9, mm), bt(xf[i], 5, 9), (K2 + 31) / 32);
    E z;
    for (int j = 0; j < K2; j += 32) z ^= ip(a, &gg[j], std::min(32, K2 - j)) * b[j / 32];
    zs.push_back(z);
  } // one tree: z(x_s)
  // Record in EX the wires that the decoder needs: zeta, the fold challenges, the claim data and the weights Ap.
  yq.resize(MU);
  gm.resize(rho);
  ex(ze);
  for (int b = 1; b <= mb; b++) ex(cx[b][1]);
  for (T *q : {&an, &tn_, &de, &yq, &gm, &sw, &zs, &yj, &Ap})
    for (auto &x : *q) ex(x);
  {
    // dc[4..7]: step counter, RD, NI + 16 S7, and the number of NN_ entries so far.
    u32 z[] = {stp, RD, NI + 16 * S7, NN_.size()};
    memcpy(dc + 4, z, 16);
  }
  stop();
  if (OT) op1();
  ph = 8;
  // Draw rho, marked <q>, with its powers ga. Sv holds the tq values that were sent in this step.
  step(16 * tq, gb(tq));
  T Sv, ga = {co(0)}, xi, Ps(MU);
  for (int i = 0; i < tq; i++) Sv.push_back(ms(i)), ga.push_back(H(ga[i] * ga[0]));
  // The running claim restarts at zero.
  v = E();
  // nh halving rounds marked <6>. Each round draws x, keeps its inverse in xi, stores the factors of x, x^2 in L,
  // and updates v with six sent coefficients.
  for (int i = 0; i < nh; i++) {
    step(96, gb(6));
    E x = co(0), y = inv(x);
    xi.push_back(y);
    for (int u = 0; u < 2; u++) {
      E &a = u ? x : y, b = fr(a, 1);
      L[2 * i] = {E(1), b};
      L[2 * i + 1] = {E(1), a};
      v ^= a * ms(2 + u) ^ b * ms(1 + 3 * u) ^ a * b * ms(5 * u);
    }
  }
  // mo2: tensor of the Frobenius powers of the inverse challenges xi in rounds a..b, truncated to m entries.
  auto mo2 = [&](int n, int a, int b, int m) {
    for (int i = 2 * a; i < 2 * b; i++) Lp[i] = {E(1), fr(xi[i / 2], n + 1 - i % 2)};
    return tn(tz(Lp, 2 * a, 2 * b - 2), tz(Lp, 2 * b - 2, 2 * b), m);
  };
  // Tensors that weigh a column symbol by the fold challenges: tl and th come from L, pl_ and ph_ from xi.
  T tl = tz(L, 2 * nh - 4, 2 * nh), th = tn(tz(L, 0, 2 * nh - 6), tz(L, 2 * nh - 6, 2 * nh - 4), (NS + 15) / 16),
    pl_ = mo2(0, nh - 2, nh, 16), ph_ = mo2(0, 0, nh - 2, (NS + 15) / 16);
  Hs(tl);
  Hs(th);
  // Drop the NN_ entries added after the count stored in dc[7].
  NN_.resize(dc[7]);
  // dua: in-place XOR butterfly over the powers of two below n.
  auto dua = [](T &a, int n) {
    for (int b = 1; b < n; b *= 2)
      for (int c = 0; c < n; c++)
        if (!(c & b)) {
          E t = a[c];
          sh(a[c] ^= a[c + b]);
          a[c + b] = t;
        }
  };
  // Two tables: a step marked <1> that also carries the MU*mg elements eh.
  if (!OT) step(16 * MU * mg + 16, gb(1));
  T eh;
  for (int i = 0; i < MU * mg; i++) eh.push_back(ms(i));
  // With mg, eh times de, reduced by X^MU = zeta, must equal 1: the check named unit.
  if (mg) {
    T a = eh;
    dua(a, MU);
    rm(a, 1);
  }
  E kz;
  // kz: the KA-weighted sum of the four pl_ values.
  for (int d = 0; d < 4; d++) kz ^= pl_[d] * E(KA[d]);
  ph = 6;
  // Over the 128 Frobenius conjugates, evaluate the claim weights Ap at the fold challenges, scale by an and tn_,
  // and collect the result into the MU coefficients Ps.
  T c0_ = bt(fn[0], 0, 2), c1_ = bt(fn[0], 2, mb);
  for (int n = 0; n < 128; n++) {
    T lo, hi;
    for (auto &x : pl_) lo.push_back(fr(x, 128 - n));
    for (int i = 0; 16 * i < RD; i++) hi.push_back(fr(ph_[i], 128 - n));
    E d;
    for (int i = 0; i < RD; i += 16) d ^= ip(lo, &Ap[i], std::min(16, RD - i)) * hi[i / 16];
    d = an[n] * d;
    lo.clear();
    hi.clear();
    for (auto &x : c0_) lo.push_back(fr(x, n));
    for (auto &x : c1_) hi.push_back(fr(x, n));
    lo = tn(T(lo), T{fr(d, n) * tn_[n]});
    for (int i = 0; i < MU; i++) Ps[i] ^= lo[i % 4] * hi[i / 4];
  }
  // Transform Ps and reduce it through rm with the de elements.
  Hs(Ps);
  dua(Ps, MU);
  rm(Ps);
  T wt[2], gs, Ms, cf(4, E(1)), Xe[4];
  E w2;
  // nr4(y, a): a times the product of y plus the three conjugates zeta^(2^32), zeta^(2^64), zeta^(2^96).
  auto nr4 = [&](E y, E a) { return a * (y ^ fr(ze, 64)) * ((y ^ fr(ze, 32)) * (y ^ fr(ze, 96))); };
  if (mg) w2 = nr4(ze, hz * E(LQ[0][0]));
  // Xe[t]: for each conjugate t, a tensor of 4J+5 values derived from the 32t-th conjugate of zeta.
  for (int t = 0; t < 4 * mg; t++) {
    vector<T> f;
    for (int k = 0; k < 9; k++)
      f.push_back({E(1), vw(cel(fz(ze)), nmap([&](int i) { return frk(fu(sk(k, uf((K)1 << i))), 32 * t); }))});
    Xe[t] = tn(bt(f, 4, 9), bt(f, 0, 4), 4 * J_ + 5);
  }
  // Agreement test at each position: t combines the opened symbols by the fold tensors. The quotient at x_s,
  // less Sv, is added to v with weight ga.
  for (int i = 0; i < tq; i++) {
    ph = 11;
    E t;
    for (int k = 0; k < NS; k += 16) t ^= ip(tl, &sy[i][k], std::min(16, NS - k)) * th[k / 16];
    H(t);
    v ^= ((ip(xl[i], &Ps[0], MU) * t ^ ip(xl[i], &yq[0], MU)) * inv(xf[i][mb][1] ^ ze) ^ Sv[i]) * ga[i];
    wt[0].push_back(t * ga[i]);
    // One tree: the sent value Sv must equal z(x_s), as the check named row z.
    if (OT) {
      az(zs[i] ^ vw(cel(fz(Sv[i])), pz), "row z");
      wt[1].push_back(ga[i]);
      continue;
    }
    // Two tables: accumulate into the second claim w2, weighted by ga and by the nr4 factor Ms.
    Ms.push_back(mg ? H(nr4(xf[i][mb][1], xf[i][mb][1] ^ ze)) : E(1));
    w2 ^= ga[i] * vw(cel(fz(Sv[i])), pz) * Ms[i];
  }
  ph = 12;
  // Two rounds S on the second claim w2, halving by 64 and then 32. cf keeps their challenges.
  for (int i = 0; i < 2 * !OT; i++) {
    if (i) step(16, gb(1));
    E y = ms(i ? 0 : MU * mg);
    w2 ^= fr(y, 64 >> i) ^ (cf[2 - i] = co(0)) * y;
  }
  if (!OT) H(cf[3] = cf[1] * fr(cf[2], 96));
  // gs: for each position, the conjugates of ga combined by cf. wt[1] gets it times Ms.
  for (int i = 0; i < tq * !OT; i++) {
    E z;
    for (int t = 0; t < 4; t++) z ^= cf[t] * fr(ga[i], -32 * t);
    gs.push_back(H(z));
    wt[1].push_back(z * Ms[i]);
  }
  typedef std::array<T, 3> P3;
  // pm_: product of two polynomials given by coefficient vectors.
  auto pm_ = [](T &o, T &a, T &b) {
    o.resize(a.size() + b.size() - 1);
    for (int i = 0; i < a.size(); i++)
      for (int j = 0; j < b.size(); j++) o[i + j] ^= a[i] * b[j];
  };
  // ft: product tree over the positions a..b, giving the denominator and the two weighted numerators.
  std::function<P3(int, int)> ft = [&](int a, int b) {
    if (b == a + 1) return P3{T{xf[a][0][1], E(1)}, T{wt[0][a]}, T{wt[1][a]}};
    P3 x = ft(a, (a + b) / 2), y = ft((a + b) / 2, b), o;
    pm_(o[0], x[0], y[0]);
    for (int k = 1; k < 3; k++) pm_(o[k], x[k], y[0]), pm_(o[k], y[k], x[0]);
    return o;
  };
  P3 pq = ft(0, tq);
  for (auto &x : pq) Hs(x); // Z, N1, N2: sum_s w_s/(X + x_s) = N/Z
  // pws: the first n entries of the tensor of x^(2^(a+i)).
  auto pws = [&](E &x, int a, int n) {
    vector<T> f;
    while (1 << f.size() < n) f.push_back({E(1), fr(x, a + f.size())});
    int b = f.size();
    return tn(bt(f, b / 2, b), bt(f, 0, b / 2), n);
  };
  T B2;
  {
    E z;
    // At each sample point x, evaluate Z, N1 and N2. w = gm / Z(x), and B2 keeps w N2 as a weight on the
    // second table. The product in q folds in the challenges xi.
    for (int j = 0; j < rho; j++) {
      E &x = sw[2 * j], x3 = H(x * fr(x, 1));
      T lo = {E(1), x, fr(x, 1), x3, fr(x, 2), x * fr(x, 2), fr(x3, 1), x * fr(x3, 1)}, e(3), q;
      for (int k = 0; k < 3; k++)
        for (int a = 0; a < pq[k].size(); a += 8)
          e[k] ^= ip(lo, &pq[k][a], std::min<int>(8, pq[k].size() - a)) *
                  (a ? a < 24 ? fr(x, 2 + a / 8) : fr(x3, 3) : E(1));
      E w = gm[j] * inv(e[0]);
      B2.push_back(H(w * e[2]));
      if (OT) v ^= B2[j] * yj[j];
      for (int b = 0; b < 2 * nh - 2 - dm2(); b++)
        q.push_back(E(1) ^ fr(sw[2 * j + 1], b) * fr(xi[nh - 2 - b / 2], b % 2));
      z ^= w * e[1] * pd(&q[0], q.size());
    }
    // The claim v plus z kz must vanish: the check named final.
    az(v ^ z * kz, "final");
  }
  if (OT)
    stop(), stop();
  else {
    ph = 13;
    // Second table. dc[2] marks the record offset. Export w2, then run the second fold.
    dc[2] = pp;
    ex(w2);
    stop();
    // Fold: P sends the H2 coefficients of h. Their LA2-weighted sum must cancel w2: the check named claim 2.
    step(4 * H2, gb(H2 + 2));
    h.clear();
    for (int i = 0; i < H2; i++) h.push_back(v1(mo[i / 2], S2[i % 2])), w2 ^= h[i] * E(LA2[i]);
    az(w2, "claim 2");
    // Draw the second zeta and refuse it if it lies in L, since zeta^(2^64) + zeta must be invertible.
    ze = co(0);
    inv(fr(ze, 64) ^ ze);
    // Rebuild the power tensors at the new zeta, and set hz to h(zeta).
    for (int k = 0; k < 7; k++) zf[k][1] = vw(cel(fz(ze)), G.w[fz(zf[k][1])].map);
    zl = bt(zf, 0, 4);
    zh = bt(zf, 4, 7);
    hz = E();
    for (int a = 0; a < H2; a += 16) hz ^= ip(zl, &h[a], std::min(16, H2 - a)) * zh[a / 16];
    // A step with grind gp carries the M2 - 1 answers yq. hz completes them.
    step(16 * M2 - 16, gp);
    yq.clear();
    for (int i = 0; i < M2 - 1; i++) yq.push_back(ms(i));
    yq.push_back(H(hz));
    // gl: squeezed gamma coefficients for the two projections. The next step carries the test polynomials z2 and
    // draws the positions of the second table, ground by g2_.
    int np = pE + pL;
    T gl = sqz(2 * (np + M2), 14, ol(S_, 0)), z2, lw, Dm[2], pe(rE * M2);
    step(8 * k2 - 8, g2_);
    NN_.back() += 64 * !!U2;
    sq = S_;
    for (int i = 0; i < 2 * k2 - 2; i++) z2.push_back(v1(mo[i / 2], S2[i % 2]));
    {
      // lt, Xd and lw: basis values of the second table at zeta, with J2 in place of J.
      E s = H(Xz(J2)), s1 = fr(s, 1) ^ s, s3 = s * s1;
      for (int t = 0; t < 4; t++) lt[t] = H(E(LQ[t][0]) ^ s * E(LQ[t][1]) ^ s1 * E(LQ[t][2]) ^ s3 * E(LQ[t][3]));
      T x;
      for (int j = 0; j < J2; j++) x.push_back(Xz(j));
      Xd.clear();
      for (int j = 0; j < J2; j++) {
        E z;
        for (int i = 0; i < J2; i++)
          if (GI2[j] >> i & 1) z ^= x[i];
        Xd.push_back(H(z));
        for (int t = 0; t < 4; t++) lw.push_back(H(z * lt[t] * E(LQ[t][0])));
      }
    }
    // pe: weights on part A from the sample weights B2, spread over the M2 components and the four conjugates.
    for (int j = 0; j < rho; j++)
      for (int t = 0; t < 4; t++) pe[j % M2 * rE + j / G2] ^= fr(B2[j], 32 * t) * lw[j % G2 / M2 * 4 + t];
    int ng = K2 / 4 / M2, np_ = K2 / 4 % M2;
    vector<T> Rs(tq), gx(M2), ap;
    T ps(np_); // L: weight of symbol (c, n) = sum_s G_s X_4c(x_s) X_(4 M n)(x_s)
    // Per position: Rs holds weights on the symbols of part B, and gx holds the component weights b times z.
    for (int s = 0; s < tq; s++) {
      T a = bt(xf[s], 0, 2), b = bt(xf[s], 2, 2 + m2),
        d = tn(bt(xf[s], (14 + m2) / 2, 13), bt(xf[s], 2 + m2, (14 + m2) / 2), ng + 1);
      E y, z;
      for (int i = 0; i < 4; i++) y ^= a[i] * E(LQ[0][i]);
      H(y = y * gs[s]);
      for (int t = 0; t < 4; t++) z ^= lt[t] * fr(y, 32 * t);
      H(z);
      Rs[s].resize(rL);
      for (int n = 0; n < ng; n++) Rs[s][n / J2] ^= d[n] * Xd[n % J2];
      for (int c = 0; c < M2; c++) {
        gx[c].push_back(b[c] * z);
        if (c < np_) ps[c] ^= gx[c][s] * d[ng];
      }
    }
    // With mg, add the residue terms that come from the sent elements eh, one group per conjugate t.
    for (int t = 0, nb = MU / 4 / M2; t < 4 * mg; t++) {
      T sg(4);
      for (int y = 0; y < 4; y++) {
        E z = lt[y] * fr(cf[y - t & 3], 32 * y);
        for (int a = 0; a < 4; a++) sg[a] ^= z * E(LQ[y][a]);
      }
      for (int b = 0; b < nb; b++) {
        Rs.push_back(T(rL));
        for (int n = b; n < ng; n += nb) Rs.back()[n / J2] ^= Xe[t][n / nb] * Xd[n % J2];
        for (int c = 0; c < M2; c++) {
          E z;
          for (int a = 0; a < 4; a++) z ^= sg[a] * fr(eh[4 * (c + M2 * b) + a], 32 * t);
          gx[c].push_back(sh(z));
          if (c < np_ && b == ng % nb) ps[c] ^= z * Xe[t][ng / nb];
        }
      }
    }
    for (auto &x : ps) H(x = x * Xd[ng % J2]); // merged residue: top(G/de)
    // For each projection l, Dm holds the products of its de elements with the basis X_c, reduced by X^M2 = zeta.
    for (int l = 0; l < 2; l++) {
      E *d = &gl[l * (np + M2) + np];
      Dm[l].resize(M2 * M2);
      for (int a = 0; a < M2; a++) {
        E z = d[a] * ze;
        for (int c = 0; c < M2; c++) {
          F p[32] = {}, q[32] = {};
          p[a] = q[c] = F1;
          fft(p, m2 + 1, 0);
          fft(q, m2 + 1, 0);
          for (int e = 0; e < 2 * M2; e++) p[e] = fm(p[e], q[e]);
          ifft(p, m2 + 1, 0);
          for (int e = 0; e < 2 * M2; e++)
            if (fu(p[e])) Dm[l][c * M2 + e % M2] ^= e < M2 ? d[a] : z;
        }
      }
    }
    // ap: for each sample of A and B, the power tensor of its combination element (not its point).
    for (int j = 0; j < np; j++) ap.push_back(pws(s2[2 * j + 1], 0, j < pE ? gE : gT));
    T p01[2], fin;
    // p01: the first two rows of pe for each component, after the butterfly.
    for (int u = 0; u < 2; u++) {
      for (int c = 0; c < M2; c++) p01[u].push_back(sh(pe[c * rE + u]));
      dua(p01[u], M2);
    }
    // Switch to the parameters of the second table.
    sw2();
    int s1 = sc;
    dc[3] = pp;
    // First pass over the second table: read the opened symbols of trees A and B at each position and compute the
    // test values fin. The hashes are checked in the second pass.
    for (int i = 0; i < tq; i++) {
      T a = opn(sq, i, rE, 256, 0, 0, 1), b = opn(sq, i, rL, 512, 0, 0, 1), kr(gT), W(M2), t, nu[4], dn;
      ph = 14;
      auto f = xfn(sq, i, 8);
      // kr packs the opened symbols into gT elements with the basis KA.
      for (int k = 0; k < rE + rL; k++) {
        int o = k < rE ? k : k - rE + 4 * gE;
        kr[o / 4] ^= (k < rE ? a[k] : b[k - rE]) * E(KA[o % 4]);
      }
      // W[c]: the residue-claim combination of the opened column, plus the answers yq.
      for (auto &y : Rs) t.push_back(ip(b, &y[0]));
      for (int c = 0; c < M2; c++) {
        W[c] = ip(a, &pe[c * rE]) ^ ip(t, &gx[c][0]);
        if (c < np_) W[c] ^= ps[c] * b[ng / J2];
      }
      dua(W, M2);
      for (int c = 0; c < M2; c++) W[c] ^= yq[c];
      // Sample quotients: the column value at each sample point minus the answer y2, divided by x + the point.
      for (int j = 0; j < np; j++) {
        E y = ip(ap[j], &kr[0]) ^ y2[j];
        dn.push_back(inv2(f[0][1], s2[2 * j]));
        nu[0].push_back(y * dn[j]);
      }
      T lo = bt(f, 0, 4), hi = tn(bt(f, 6, 8), bt(f, 4, 6), (k2 + 15) / 16);
      E iv = inv(f[m2][1] ^ ze);
      // For each projection: y is gamma of the quotients, z is the test polynomial z2 at the position, and g is
      // the remaining term.
      for (int l = 0; l < 2; l++) {
        E y, z, g;
        T k;
        for (int c = 0; c < M2; c++) k.push_back(ip(lo, &Dm[l][c * M2], M2) * iv);
        y = ip(k, &W[0]);
        y ^= ip(nu[0], &gl[l * (np + M2)]);
        g = ip(dn, &gl[l * (np + M2)]);
        for (int e = 0; e < k2 - 1; e += 16) z ^= ip(lo, &z2[l * (k2 - 1) + e], std::min(16, k2 - 1 - e)) * hi[e / 16];
        fin.insert(fin.end(), {z, y, g ^ ip(k, &p01[0][0]), g * E(KA[1]) ^ ip(k, &p01[1][0])});
      }
    }
    // Export the test values, then read the tops of trees A and B.
    for (auto &x : fin) ex(x);
    stop();
    tops(1, ncap, 0, pp);
    tops(2, sL, 0, pp + 32 * mt);
    // Second pass: rewind to the openings, check their paths, and require agreement: the check named row z2.
    sc = s1;
    pp = dc[3];
    for (int i = 0; i < tq; i++) {
      T a = opn(sq, i, rE, 256, ncap, 0);
      opn(sq, i, rL, 512, sL, 0);
      for (E *e = &fin[8 * i]; e < &fin[8 * i] + 8; e += 4)
        az(*e ^ vw(cel(fz(H(e[1] ^= e[2] * a[0] ^ e[3] * a[1]))), pz), "row z2");
    }
    // Skip the tops, restore the first table parameters, and absorb the tops of A and B.
    pp += 64 * mt * !!UP_;
    sw2();
    abs_(ncap, nE, 4 * mt2, ncap - 1, ncap);
    abs_(sL, nE, 4 * mt2, sY, tL);
  }
  // Close the NN_ list. The record and the call count must match their precomputed lengths.
  dc[7] = NN_.size();
  NN_.push_back(NOL);
  if (pp != RL || sc != nc) printf("length %ld %ld calls %d %d\n", pp, RL, sc, nc), abort();
  G.ncall = sc;
  // Without an output path, stop here as the reference check, failing if any row was false.
  if (c_ < 7) return !!nbad;
  // Mark every wire evaluated, take the largest depth as D, and write the program.
  for (auto &x : G.w) x.ev = 1, G.D = std::max(G.D, (u32)x.dep);
  G.file(fopen(a_[6], "wb"), 1);
  // Write the layout tables to .tab. Write to .dec the shape string, the BLAKE3 hash of the tables, dc, NN_ and EX.
  {
    char s[300] = {};
    vector<u8> b;
    tab(b, 1);
    sprintf(s, "%s.tab", a_[6]);
    f = fopen(s, "wb");
    fwrite(&b[0], b.size(), 1, f);
    fclose(f);
    sprintf(s, "%s.dec", a_[6]);
    f = fopen(s, "wb");
    strncpy(s, a_[2], 128);
    b3(s + 128, 32, &b[0], b.size());
    fwrite(s, 160, 1, f);
    fwrite(dc, 112, 1, f);
    Prog::io(f, NN_, 1);
    Prog::io(f, EX, 1);
    fclose(f);
  }
  // Print statistics: the counts of the program, each phase, and the ground rounds.
  printf("false rows %d; calls %d hints %d (slots %d) wires %zu az %zu fx %zu maps %zu consts %zu D %d; X %zu L %zu P "
         "%zu\nphase views sums hints P L X\n",
         nbad, sc, G.nhint, CHL + (G.nhint + 11) / 12, G.w.size(), G.az.size(), G.fx.size(), G.mp.size() / 128,
         G.kc.size(), G.D, G.X.size(), G.L.size(), G.P.size());
  for (int p = 0; p < 15; p++) {
    printf("%d", p);
    for (int i = 0; i < 6; i++) printf(" %ld", st_[p][i]);
    puts("");
  }
  printf("rounds a:g:n");
  for (auto &x : rl_) printf(" %d:%d:%d", x.first >> 8, x.first & 255, x.second);
  printf("\nNB %d NI %d RD %d S7 %d NS %d rec %ld wire %ld\n", NB, NI, RD, S7, NS, RL, wirelen());
  return !!nbad;
}
