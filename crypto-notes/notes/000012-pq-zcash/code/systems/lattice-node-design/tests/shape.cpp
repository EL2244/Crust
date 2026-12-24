// Tests of clause B's hypotheses (Appendix G, Section 3) on the provers as built, namely whether their claims hold
// at special challenges and what each message depends on. The challenges are supplied externally, like those of the
// interactive protocol, so that one item can vary while they stay fixed.
#include "views.h"

static bool good = 1;
static const char* yes(bool x, bool expected = 1) { return good &= x == expected, x ? "yes" : "no"; }
static bool equal(const F* a, const F* b, int n) { return !memcmp(a, b, 32 * n); }
static View v;
static O* other;

// Gives some challenges of one mode. The verifier gets them through the shifts, after the digests are fixed.
struct Given {
  int mode;
  std::map<int, F> value;
  F delta[32];
  void shift(O& o, std::function<void()> verifier) {
    for (int i = 0; i < RHO; i++) o.G1[SG + i] += delta[i];
    if (value.count(RHO)) verifier(), o.G1[SG + RHO] += value[RHO] - XE(X_S + M_RHO);
  }
  void operator()(At w, void* a, void* b) {
    if (w == AT_CHALLENGE && MD == mode) {
      int i = *(int*)b;
      delta[i] = value.count(i) ? value[i] - *(F*)a : F0;
      *(F*)a += delta[i];
    }
    if (w == AT_NORM && MD == 2 && mode == 1) shift(*OA, [&] { lower_half(*OA); });
    if (w == AT_DECIDE && mode == 2) shift(*(O*)a, [&] { lower_half(*(O*)a, 0); });
  }
  static void lower_half(O& child, int mb = 1) {
    const O* c[2] = {&child, DUM};
    F f[2] = {F1, F0}, none[128] = {};
    u64 norm[2] = {};
    circuit(c, f, App{}, VK, norm, none, mb, mb);
    memset(B.tD, 0, 32 * NX);
  }
};

// planted: a value at the end of the gate sumcheck is off by one, which passes only if a later point has a zero
static int special_challenges(int mode, bool planted) {
  int accepted = 0;
  for (int i = 0; i <= RHO; i++)
    for (F x : {F0, F1, -F1}) {
      if (i == TAU && x == F0) continue;
      Given g = {mode, {{i, x}}};
      auto h = [&](At w, void* a, void* b) {
        g(w, a, b);
        if (planted && w == AT_M && MD == mode) ((F*)a)[1] += F1;
      };
      const char* e = input[i & 1].release(*other, h);
      if (!e && mode == 2) e = run(h, [&] { return Decide(*other); });
      if (!e && mode == 1) {  // mode B has checked all but Az, from which it derives the first digit's commitment
        F u[256];
        commit16(c16 + jZ[0], 1, u);
        if (!equal(u, other->G1 + 256 * jZ[0], 256)) e = "Az";
      }
      if (e && !planted) printf("  challenge %d at %s: %s\n", i, x == F0 ? "0" : x == F1 ? "1" : "-1", e);
      accepted += !e;
    }
  return accepted;
}

// The seven values, the 90 coefficients, sigma, the 33 coefficients and the 16 readings of lanes
enum { SEVEN = 0, GATE = 7, SIGMA = 97, ROW = 98, LANE = 131, ITEMS = 147 };
typedef std::vector<F> Vec;
static Vec items(const Vec& change) {
  replay_b(v, *other, [&](At w, void* a, void* b) {
    if (w != AT_MASKS) return;
    memcpy(a, v.mk, 32 * NR), memcpy(b, v.mki, 8 * NR);
    for (int i = 0; i < 146; i++) masking_value(i, (F*)a) = v.values[i] + change[i];
    for (int s = 0; s < 6; s++) sampE(RG, B.E + s, SE, SX, OA->gm + s * NC);  // these six lanes come from mode A
  });
  Vec x(other->sc, other->sc + 7);
  x.insert(x.end(), other->m1[0], other->m1[0] + 90);
  x.push_back(other->sc[24]);
  x.insert(x.end(), other->m2[0], other->m2[0] + 33);
  for (int s = 0; s < SE; s++)
    if (cB[s] >= 0) x.push_back(pev(other->G3 + 64 * cB[s], 64, fu(16)));
  x.push_back(pev(other->G3 + 64 * jM, 64, fu(16)));
  return x;
}
static int rank_of(std::vector<Vec> m) {
  size_t r = 0;
  for (size_t c = 0; c < m[0].size() && r < m.size(); c++) {
    size_t p = r;
    while (p < m.size() && m[p][c] == F0) p++;
    if (p == m.size()) continue;
    std::swap(m[p], m[r]);
    F k = inv(m[r][c]);
    for (size_t i = r + 1; i < m.size(); i++) {
      F y = m[i][c] * k;
      for (size_t j = c; j < m[i].size(); j++) m[i][j] -= y * m[r][j];
    }
    r++;
  }
  return r;
}
// The linear part of the map from masking values first, ..., first + n - 1 to all items
static std::vector<Vec> linear_part(int first, int n) {
  Vec at0 = items(Vec(146, F0));
  std::vector<Vec> m;
  for (int i = first; i < first + n; i++) {
    Vec d(146, F0);
    d[i] = F1;
    m.push_back(items(d));
    for (int k = 0; k < ITEMS; k++) m.back()[k] -= at0[k];
  }
  return m;
}

// The terms of the row sumcheck in mode B, table by table and row by row, with all masking values moved by shift.
// Tables 1 and 3 belong to the empty slot, and 15 to 17 are the masks' own terms. planted: a table that gets a
// weight in row 2,047.
static Vec link_terms(const F& shift, int planted) {
  Vec terms;
  F* lanes = OA->G1 + 8190;  // a link reads lanes 2 and 3 from the inner proof
  F kept[2] = {lanes[0], lanes[1]};
  replay_b(v, *other, [&](At w, void* a, void* b) {
    if (w == AT_MASKS) {
      memcpy(a, v.mk, 32 * NR), memcpy(b, v.mki, 8 * NR);
      for (int i = 0; i < 146; i++) masking_value(i, (F*)a) = v.values[i] + shift;
      lanes[0] += shift, lanes[1] += shift;
    }
    if (w != AT_TABLES) return;
    auto weight = (F(*)[NR])a, form = (F(*)[NR])b;
    if (planted >= 0) weight[planted][2047] += F1;
    for (int n = 0; n < 19; n++)
      for (int i = 0; i < NR && n != 1 && n != 3 && (n < 15 || n > 17); i++) terms.push_back(weight[n][i] * form[n][i]);
    throw Stop();
  });
  lanes[0] = kept[0], lanes[1] = kept[1];
  return terms;
}
static int moved(int planted) {
  Vec x = link_terms(F0, planted), y = link_terms(rnd(), planted);
  int n = 0;
  for (size_t i = 0; i < x.size(); i++) n += x[i] != y[i];
  return n;
}

static void cells_read() {
  F rx[LX], mk[NR];
  for (auto& x : rx) x = rnd();
  int read = 0, lower = 0, upper = 0, linked = moved(-1), seen = 0;
  auto weight = [&](int i) { return lE0[&masking_value(i, mk) - B.E]; };
  lam(rx, rnd());
  for (int i = 0; i < 145; i++) (i < 7 ? upper : read) += weight(i) != F0;
  rx[14] = F0;
  lam(rx, rnd());
  for (int i = 0; i < 7; i++) lower += weight(i) != F0;
  for (int table : {8, 13, 18}) seen += moved(table) == 1;  // links on lanes 12 and 13, on lanes 2 and 3, and on mk
  printf("(t5): constraints read %d of the 138 cells of the gate mask and free cells of lanes; upper constraints read "
         "%d of the 7 wires u, lower ones %d\n",
         read, upper, lower);
  printf("  terms of the 14 tables of links that move with the 146 masking values: %d; links planted on free cells: "
         "%d of 3 seen\n",
         linked, seen);
  good &= !read && !linked && upper == 7 && !lower && seen == 3;
}

// Builds a release from its public part and the items that the simulator draws. omit leaves one item out.
static bool rebuilt(bool omit) {
  const O& real = *v.b;
  static O &s = *al<O>(1), &inner = *al<O>(1);
  memset(&s, 0, sizeof s), memset(&inner, 0, sizeof inner);
  F *ms = s.G1 + MO, words[NSG], ch[NSG], U[30][256], V[64];
  // drawn: 22 commitments and values, A's U_Y, its shown challenges with the words of c, the shifts, Y, the
  // coefficients, the seven values, sigma, (U0, V0) and z
  memcpy(U, real.G1, sizeof U), memcpy((F*)U + RZ, real.G1 + RL, 320);
  for (int j = 0; j < K; j++)
    if (j < jP || (j >= jS && j < jS + 4)) memcpy(s.G3 + 64 * j, real.G3 + 64 * j, 2048);
    else if (j < jY) memset(U[j], 0, 8192);
  for (int i = 0; i < M_F; i++)
    if (i != M_V && i != M_VB) ms[i] = real.G1[MO + i];
  squeezes(*OA, 1, words);
  for (int i = 33; i < NSG; i++) words[i] += OA->G1[SG + i];
  memcpy(s.G1 + SG, real.G1 + SG, 32 * NSG);
  memcpy(s.m1, real.m1, sizeof s.m1), memcpy(s.m2, real.m2, sizeof s.m2), memcpy(s.sc, real.sc, 32 * 7);
  s.sc[24] = real.sc[24];
  memcpy(s.G3 + O0, real.G3 + O0, 32 * 320), memcpy(s.z, real.z, sizeof s.z);
  if (omit) words[40] = F0;
  // public
  memcpy(s.set, real.set, sizeof s.set), memcpy(s.hd(), real.hd(), 512), ms[M_CNT] = real.G1[MO + M_CNT];
  // derived
  ms[M_F] = ms[M_ONE] = ms[M_MB] = F1, ms[M_VK] = VK;
  static Reg claims;
  static F lo[128], hi[256], t[128], forms[7][256], er[NR];
  claims.init(ms + M_R, ms[M_RHO], vJ[0]);
  rowsB(claims.er, V), ms[M_VB] = dot(V, claims.rp, 64);
  eqF(ms + M_RX, 7, lo), eqF(ms + M_RX + 7, 8, hi), claims.chi(hi, ms[M_AL], t), ms[M_V] = dot(t, lo, 128);
  // Q comes from the verifier's run on a blank proof with A's digests and the words of A's c
  F* digest[6] = {inner.T, inner.T + 64, inner.Tx, inner.Tx + 64, inner.T + 192, inner.Tx + 192};
  for (int k = 0; k < 6; k++) prehash(U[cB[k]], 256, k & 1 || k > 3 ? 1024 : 0, digest[k]);
  prehash(v.uy, 256, 0, inner.T + 128);
  squeezes(inner, 1, ch);
  for (int i = 33; i < NSG; i++) inner.G1[SG + i] = words[i] - ch[i];
  Given::lower_half(inner);
  static u64 P[4][NR], Y[NR];
  memcpy(P[0], U[cB[0]], 8192), memcpy(P[0] + 1024, U[cB[1]], 8192), memcpy(P[1], v.uy, 8192);
  memcpy(P[1] + 1024, U[cB[4]], 8192), memcpy(P[2], U[cB[2]], 8192), memcpy(P[2] + 1024, U[cB[3]], 8192);
  memcpy(P[3] + 1024, U[cB[5]], 8192);
  for (int i = 0; i < NR - 1; i++) Y[i] = v.y[i] & ((1ULL << YM) - 1);
  for (int j = 0; j < 4; j++) bitcol(col[jP + j], P[j]);
  cells(col[jS + 4], s.set, 8192), memset(col[jN], 0, NC), bitcol(col[jQ], B.Q), bitcol(col[jY], Y);
  commit((Col*)col + jP, 4, U[jP]), commit((Col*)col + jS + 4, 2, U[jS + 4]), commit((Col*)col + jQ, 1, U[jQ]);
  commit((Col*)col + jY, 1, s.Uy);
  memcpy(s.G1, U, sizeof U), memcpy(s.G1 + RL, s.G1 + RZ, 320), memset(s.G1 + RZ, 0, 320);
  cG1(gout, s);
  Col g[2] = {gout, gout + NC};
  commit(g, 2, s.UG), pre2(s.UG, s.T), prehash(s.Uy, 256, 0, s.T + 128);
  auto challenges = [&] {
    squeezes(s, 0, ch);
    for (int i = 0; i < RHO; i++) ch[i] += s.G1[SG + i];
  };
  challenges();  // eta does not depend on the scalars, and x not on the values that close the child's claim
  s.sc[23] = pev(s.set, 4096, ch[ETA]), s.sc[27] = pev(s.set + 4096, 4096, ch[ETA]);
  challenges();
  eqF(ch + POINT_X, 7, lo), eqF(ch + POINT_X + 7, 8, hi), claims.clo(lo, forms);
  for (int k = 0; k < 7; k++) s.sc[7 + k] = dot(hi, forms[k], 256);
  challenges();
  eqF(ch + POINT_R, LN, er);
  evalV((Col*)col + jP, 4, er, s.G3 + 64 * jP), evalV((Col*)col + jS + 4, 5, er, s.G3 + 64 * (jS + 4));
  lam(ch + POINT_X, ch[ALPHA]);
  for (int b = 0; b < LN; b++) {
    int np = NR >> (b + 1), nq = nqp(b);
    if (b == 9) q8();
    vfoldrows(lE, b ? lE : lE0, SE, np, ch[POINT_R + b]);
    fld(lQ, 64, 0, nq, ch[POINT_R + b]), memset(lQ + 64 * nq, 0, 2048), fld(lL, 2, 0, np, ch[POINT_R + b]);
  }
  F* mu = s.G3 + 64 * K;
  memcpy(mu, lE, 32 * SE);
  for (int i = 0; i < 64; i++) mu[SE + i] = lQ[i] + lL[i > 61], lL[i > 61] += lL[i > 61];
  for (int i = 0; i < NID; i++) mu[S + i] = dot(er, lV + i * NR, (SR[i].nw + 7) & ~7);
  for (int l = 0; l < NXL; l++) mu[S + NID + l] = dot(er, lX + l * LS, NR);
  rowsB(er, mu + SM);
  return !memcmp(&s, &real, offsetof(Obj, deg));
}

int main() try {
  init();
  two_inputs();
  other = al<O>(1);
  puts("(c): each of the 33 challenges set to 0, 1 and -1 in turn, except tau = 0");
  for (int mode : {1, 2}) {
    int honest = special_challenges(mode, 0), planted = special_challenges(mode, 1);
    printf("  mode %c: all claims true in %d of 98 runs; with one false value planted, accepted in %d\n", '@' + mode,
           honest, planted);
    good &= honest == 98 && planted == 11;
  }

  release(input[0], 0, v);
  cells_read();

  puts("(t1): mode A twice, at the same pads and challenges");
  O* a[2] = {al<O>(1), al<O>(1)};
  for (O* x : a) {
    replay_a(v, input[0], *x, [&](At w, void* p, void* q) {
      if (w == AT_ZWORDS) memcpy(p, v.zeta_a, 32 * NZ);
      if (w == AT_CHALLENGE) *(F*)p = v.chal_a[*(int*)q];
    });
    memcpy(x->G1 + RZ, x->G1 + RL, 320);
  }
  const F *y0 = a[0]->G3 + 64 * jY, *y1 = a[1]->G3 + 64 * jY;
  printf("  equal scalars: %s;", yes(equal(a[0]->m1[0], a[1]->m1[0], 90 + 32 + 33)));
  printf(" equal commitments and values of 30 columns: %s,", yes(equal(a[0]->G1, a[1]->G1, MO)));
  printf(" %s; equal values of the first 36 positions of Y: %s\n", yes(equal(a[0]->G3, a[1]->G3, 64 * jY)),
         yes(equal(y0, y1, YB)));
  printf("  equal idle positions of Y: %s;", yes(equal(y0 + YB, y1 + YB, 28), 0));
  printf(" equal shifts: %s;", yes(equal(a[0]->G1 + SG, a[1]->G1 + SG, NSG), 0));
  printf(" equal carries: %s;", yes(equal(a[0]->UX, a[1]->UX, 256), 0));
  printf(" equal column 0: %s\n", yes(equal(a[0]->UX + 1024, a[1]->UX + 1024, 256), 0));

  puts("(t2): mode B twice, at the same masking values and challenges");
  Vec zero(146, F0), first = items(zero);
  *a[0] = *other;
  int fresh = 0;
  printf("  equal scalars and readings, 147 in all: %s;", yes(items(zero) == first));
  for (int j = 0; j < jY; j++) fresh += !equal(a[0]->G1 + 256 * j, other->G1 + 256 * j, 246);
  printf(" equal Y: %s; %d commitments differ;", yes(equal(a[0]->Uy, other->Uy, 256)), fresh);
  printf(" equal shifts: %s\n", yes(equal(a[0]->G1 + SG, other->G1 + SG, NSG), 0));
  good &= fresh == 16;

  puts("Steps (5) to (7): the maps from the masking values to what mode B shows");
  struct {
    const char* name;
    int first, n, lo, hi;
  } part[3] = {{"u to the seven values", 0, 7, SEVEN, GATE},
               {"the gate mask to the 90 coefficients", 7, 90, GATE, SIGMA},
               {"free cells to sigma, the 33 coefficients and the readings", 97, 49, SIGMA, ITEMS}};
  std::vector<Vec> all = linear_part(0, 146);
  for (auto& p : part) {
    std::vector<Vec> m;
    bool apart = 1, affine = 1;  // the gate mask leaves the seven values alone only at fixed challenges, as here
    Vec d = zero;
    for (int i = p.first; i < p.first + p.n; i++) {
      m.push_back(Vec(all[i].begin() + p.lo, all[i].begin() + p.hi));
      apart &= z0(all[i].data(), p.lo);
      d[i] = rnd();
    }
    Vec x = items(d);
    for (int k = 0; k < ITEMS; k++) {
      F s = first[k];
      for (int i = p.first; i < p.first + p.n; i++) s += d[i] * all[i][k];
      affine &= s == x[k] || k >= p.hi;
    }
    int rank = rank_of(m);
    printf("  %s: rank %d of %d; affine at a random point: %s;", p.name, rank, p.n, yes(affine));
    printf(" items above unchanged: %s\n", yes(apart));
    good &= rank == p.n;
  }

  puts("(t3): the other input, at the same challenges of mode B");
  static View kept = v;
  release(input[1], 0, v);
  memcpy(v.chal, kept.chal, sizeof v.chal), memcpy(v.zeta_b, kept.zeta_b, sizeof v.zeta_b);
  std::fill(v.mki, v.mki + NR, 0), std::fill(v.mk, v.mk + NR, F0);  // the fit of Y to its range was for another zeta
  for (int control : {0, 1}) {
    if (control) v.chal[BATCH] += F1;
    std::vector<Vec> m = linear_part(97, 49);
    bool same = 1;
    for (int i = 0; i < 49; i++) same &= equal(&m[i][SIGMA], &all[97 + i][SIGMA], ITEMS - SIGMA);
    printf(control ? "; with one challenge changed: %s\n" : "  same linear part of the map from the free cells: %s",
           yes(same, !control));
  }

  puts("(t4): releases built again from the public part and the items that the simulator draws");
  for (int i : {0, 1}) {
    release(input[i], 0, v);
    printf("  input %d: equal in every byte: %s;", i, yes(rebuilt(0)));
    printf(" with one word of c left out: %s\n", yes(rebuilt(1), 0));
  }
  fflush(stdout);
  _exit(!good);
} catch (Err& e) {
  printf("FAILED: %s\n", e.e);
  return 1;
}
