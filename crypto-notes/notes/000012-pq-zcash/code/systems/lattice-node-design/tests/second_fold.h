// The second fold (Section F of the page on the hiding lattice release), for this fold's releases. The lists of
// commitments and values, and the response, become ten half columns, which are folded once more. Build with -DREAL
// -DHOOKS.
#pragma once
#include "views.h"

const int HR = NR / 2, HC = NC / 2, K2 = 10, L2 = LN - 1, C2_WORDS = (64 * K2 + 95) / 96, SET = jS + 4, LINKS = 21;
enum { H_U = 0, H_V = 4, H_ZLO = 5, H_ZHI = 7, H_Y = 9 };  // the half columns
enum { R_LINEAR, R_BITS, R_Z, READINGS = R_Z + 64 };       // what FIN2 reads of the values
enum { K_COMMIT, K_VALUE, K_LINKS, K_READ, K_SHORT, K_BITS2, K_NORM2, K_BITS1, CLAIMS2 };  // powers of theta_2
static bool test_high_half = 1;                                                            // a test switches this off
#define FAIL_IF(c, why) \
  if (c) return why

// sc[LINKS], which a release hashes and does not read, carries the right side of the links.
struct Folded {
  F msg[46], header[16], shift[NSG], Uy[256], U0[256], mu[SM + 64], m1[LX][6], sc[32], m2[LN][3], reading[READINGS];
  F U[K2][256], row2[L2][3], V[K2][64], alpha[256];
  u64 norm, nonce[2];
  int16_t z[NC];  // the high half of an honest response is zero
  F set[8192];
};

static int closing_row;
static F* hi_slots;                                           // the high rows of A in slots
static int hidden_col(int t) { return t < SET ? t : t + 2; }  // 28 commitments: all but the set's and Y's

// Splits the verifier, as sealsetup does, by what it reads of the half columns.
static void split() {
  const Nd* d = B.nd.data();
  for (int i = 1; i < Z.nn; i++) {
    const Nd& n = d[i];
    int e = (n.b >> 1 & 1) * 4096 + 2 * n.a + (n.b & 1), q = 0;
    if (n.op != O_VAR) q = std::max(Z.dg[n.a], n.op == O_CM || n.op == O_CA ? (signed char)0 : Z.dg[n.b]);
    else if (n.b < 4) q = e < MO ? e >> 9 != SET / 2 && (e < RZ || e >= 4096) : e >= RL && e < RL + 10;
    else if (n.b < 6) q = e < 64 * K || (e >= O0 && e < O0 + 320);
    else if (n.b >> 1 == 6 && e < X_Z) q = e >> 8 != X_Y >> 8;
    else if (Z.df[i] >= 0) {
      auto& r = Z.rw[Z.df[i]];
      RT(r, q = std::max(q, Z.dg[a] + Z.dg[b]);)
    }
    Z.dg[i] = q;
  }
  Z.pa.clear(), Z.pb.clear();
  int single = 0, groups = 0;  // the constraints on hidden values are FIN2 and the 320 groups of the fold
  for (size_t k = 0; k < Z.rw.size(); k++) {
    auto& r = Z.rw[k];
    int q = Z.dg[RC_(r)];
    r.p = Z.pa.size();
    RT(r, q |= Z.dg[a] | Z.dg[b]; if (Z.dg[a] && Z.dg[b])(Z.pa.push_back(a), Z.pb.push_back(b));)
    if (!q || Z.df[RC_(r)] == (int)k) continue;
    if (r.g) groups++;
    else closing_row = k, single++;
  }
  for (int x = 0; x < NX; x++)
    if (B.m[0][x] < Z.nn && Z.dg[B.m[0][x]]) abort();  // no hash input is hidden
  if (single != 1 || groups != 320 || Z.pa.size() > 2048) abort();
}
static void clear_weights() { memset(aG, 0, sizeof aG), memset(aX, 0, sizeof aX), memset(cf, 0, sizeof cf), cc = F0; }

// FIN2 as  constant + <onU, commitments> + <onV, values> + sum onZ[u] z_u^2 + sum onBit[e] (v_e^2 - v_e)
struct Closing {
  F constant, onU[8192], onV[2048], onBit[2048], onZ[64];
  int z_node[64];
  void read(const O& o) {
    run0(o);
    clear_weights();
    rap(Z.rw[closing_row], F1);
    back();
    constant = cc;
    memset(onU, 0, sizeof onU), memset(onV, 0, sizeof onV), memset(onBit, 0, sizeof onBit);
    for (int e = 0; e < 28 * 256; e++) onU[e] = ((F*)aG)[gpos(256 * hidden_col(e >> 8) + (e & 255))];
    memcpy(onV, aG[2], 32 * 64 * K);
    int n = 0;
    for (size_t k = 0; k < Z.pa.size(); k++) {
      int a = Z.pa[k];
      if (cf[k] == F0) continue;  // products that only modes P and A read
      if (a == Z.pb[k]) {
        if (n == 64) abort();
        z_node[n] = a, onZ[n++] = cf[k];
        continue;
      }
      F e = F1;  // a = e v, and the other factor is a - e
      if (Z.df[a] >= 0) {
        int x = Z.rw[Z.df[a]].x;
        a = B.m[1][x], e = B.v[B.m[2][x]];
      }
      onBit[2 * B.nd[a].a + (B.nd[a].b & 1)] = cf[k] * sqr(e);
    }
    if (n != 64) abort();
  }
  // weights on the values for the readings, batched by xi
  void batched(const F& xi, F* w) const {
    clear_weights();
    F p = xi;
    for (int u = 0; u < 64; u++, p *= xi) Z.g[z_node[u]] += p;
    back();
    for (int e = 0; e < 2048; e++) w[e] = onV[e] + (e < 64 * K ? aG[2][e] : F0);
  }
  // what is left of FIN2 for these readings and challenges
  F gap(const Folded& f, const F* ch) const {
    F s = constant + f.reading[R_LINEAR] + f.reading[R_BITS], k = fpow(ch[BATCH], 5);
    for (int b = 0; b < LN; b++) k *= ch[POINT_R + b];
    for (int u = 0; u < 64; u++) s += onZ[u] * sqr(f.reading[R_Z + u]);
    return s + k * f.sc[LINKS];
  }
};

// Messages of the first level. The shifts share a column with the commitments to two half columns.
static void first_message(const Folded& f, const F* set_U, int8_t* columns) {
  static F G[8192];
  memcpy(G, f.U[H_U], 16384), memcpy(G + 4096, f.U[H_U + 2], 16384), memcpy(G + 256 * SET, set_U, 16384);
  memcpy(G + MO, f.msg, sizeof f.msg), memcpy(G + HO, f.header, 512), memcpy(G + SG, f.shift, sizeof f.shift);
  cells(columns, G, 8192);
}
static void third_message(const Folded& f, int8_t* column) {
  static F G[4096];
  memcpy(G, f.U[H_V], 8192), memcpy(G + 256, f.reading, sizeof f.reading);
  memcpy(G + 384, f.mu, sizeof f.mu), memcpy(G + 768, f.U0, 8192);
  cells(column, G, 4096);
}
// The first level's challenges with their shifts, and the state after c
static Sp<F> first_level(const O& o, F* ch, int8_t* c) {
  Sp<F> sp = squeezes(o, 0, ch);
  u64 t;
  for (int i = 0; i < NSG; i++) ch[i] += o.G1[SG + i];
  for (int x = 0; x < NCE; x++) cdig(ch[33 + x], c + 96 * x, t);
  for (int i = 0; i < NCE * 96; i++) c[i] -= 2;
  return sp;
}
static void absorb_commitment(Sp<F>& sp, const F* U, const F* more = 0) {
  F T[64];
  prehash(U, 256, 0, T);
  sp.abT(T, more);
}

// The weights of the second sumcheck, which both sides compute
struct Tables2 {
  F eta, tau, theta, xi, k[CLAIMS2], ep[2048], zv[192], claim;
  F lanes[HR * 10], square[HR * 2], on_lo[HR], on_hi[HR], on_y[HR], wy[64];
  void init(Sp<F>& sp, const u64* zeta, const Folded& f, const Closing& v2, const F* ch, const int8_t* c,
            const F* set_U) {
    eta = sp.sq(), tau = sp.sq(), theta = sp.sq(), xi = sp.sq();
    pwF(theta, CLAIMS2, k);
    pwF(eta, 2048, ep);
    zeval(zeta, eta, zv);
    static F w[8192], v[2048], slot[K][256];
    for (int j = 0; j < K; j++) {  // eta^s times slot s of c_j
      F a[64];
      for (int u = 0; u < 64; u++) a[u] = fi(c[64 * j + u]);
      ntt64(a);
      for (int q = 0; q < 4; q++) vmul(slot[j] + 64 * q, a, ep + 64 * q, 64);
    }
    vscale(w, v2.onU, k[K_LINKS], 8192);
    for (int t = 0; t < 28; t++) vaxpy(w + 256 * t, w + 256 * t, slot[hidden_col(t)], -k[K_COMMIT], 256);
    v2.batched(xi, v);
    for (int j = 0; j <= K; j++) {  // (c_j X^u)(eta); the last 64 values are V_0
      F at = F1;
      if (j < K) {
        at = F0;
        for (int u = 63; u >= 0; u--) at = at * eta + fi(c[64 * j + u]);
      }
      for (int u = 0; u < 64; u++) {
        F& x = v[64 * j + u];
        x = k[K_READ] * x - k[K_VALUE] * at - k[K_BITS1] * v2.onBit[64 * j + u];
        at = at * eta - (j < K ? fi(c[64 * j + 63 - u]) * (ep[64] + F1) : F0);
      }
    }
    F er[HR], r10 = ch[POINT_R + L2];
    eqF(ch + POINT_R, L2, er, k[K_VALUE]);
    for (int i = 0; i < HR; i++) {
      for (int s = 0; s < 10; s++)
        lanes[10 * i + s] = s < 8 ? w[2048 * (s >> 1) + 2 * i + (s & 1)] : v[2 * i + (s & 1)];
      for (int h = 0; h < 2; h++) square[2 * i + h] = k[K_BITS1] * v2.onBit[2 * i + h];
      F t = k[K_SHORT] * ep[64 * (i & 1)] * zv[i >> 1 & 31];
      on_lo[i] = er[i] * (F1 - r10) - t * zv[32 + (i >> 6)];
      on_hi[i] = er[i] * r10 - t * zv[48 + (i >> 6)];
      on_y[i] = ep[2 * i];
    }
    for (int u = 0; u < 64; u++) wy[u] = k[K_SHORT] * ep[u >> 5] * fi((u & 31) < 31 ? 1LL << (u & 31) : -(1LL << 31));
    F clear = vdot(ep, f.U0, 256) - vdot(ep, f.U[H_ZLO], 256) - fu(256) * vdot(ep, f.U[H_ZLO + 1], 256);
    clear += vdot(slot[SET], set_U, 512) + vdot(slot[jY], f.Uy, 256);
    F on_links = fpow(ch[BATCH], 5), read = f.reading[R_LINEAR] + xi * pev2(f.reading + R_Z, 64, xi);
    for (int b = 0; b < LN; b++) on_links *= ch[POINT_R + b];
    claim = k[K_COMMIT] * clear + k[K_LINKS] * on_links * f.sc[LINKS] + k[K_READ] * read + k[K_NORM2] * fu(f.norm) +
            k[K_BITS1] * f.reading[R_BITS];
  }
  // the weights of the cells of a row under sum_s eta^s (slot s), from the row of A in slots
  void row_weights(const F* slots, F* o) const {
    F t[256];
    vmul(t, slots, ep, 256);
    for (int u = 0; u < 64; u++) o[u] = k[K_COMMIT] * (t[u] + t[64 + u] + t[128 + u] + t[192 + u]);
    ntt64T(o);
  }
};
static void high_key_at(const F* er, F* alpha) {  // sum_i er[i] A_hi[i]
  for (int q = 0; q < KAP; q++)
    for (int i = 0; i < HR; i += 64) {
      const F* a[64];
      for (int j = 0; j < 64; j++) a[j] = KA + 64 * (q * NR + HR + i + j);
      vlin(alpha + 64 * q, a, er + i, 64, 64, 1, i > 0);
    }
}
// move 4: the values and alpha* are hashed through a byte column, like G3
static bool values_digest(const Folded& f, F* T) {
  static F m[4096];
  F U[256];
  memcpy(m, f.V, sizeof f.V), memcpy(m + 64 * K2, f.alpha, sizeof f.alpha);
  cells(gout, m, 4096);
  Col g = gout;
  commit(&g, 1, U);
  prehash(U, 256, 1024, T);
  return top0(U, 256);
}
static bool last_challenges2(Sp<F> sp, const F* T, u64 nonce, F& rho, int8_t* c) {
  F n = fu(nonce);
  sp.abT(T, &n);
  rho = sp.sq();
  bool ok = 1;
  u64 t;
  for (int w = 0; w < C2_WORDS; w++) ok &= cdig(sp.sq(), c + 96 * w, t);
  for (int i = 0; i < 96 * C2_WORDS; i++) c[i] -= 2;
  return ok;
}

struct SecondProver {
  Folded* f;
  Closing v2;
  int8_t *half = al<int8_t>(K2 * NC), c1[NCE * 96];
  F lists[8192 + 2048], ch[NSG];
  u64 Y[NR] = {};
  enum Where { READINGS_DUE, RESPONSE, PROJECTION };
  void (*cheat)(Where, SecondProver&, O&) = 0;    // for the tests
  int16_t *z = al<int16_t>(2 * NC), *parked = 0;  // z_lo and z_hi, each padded to a column

  void commit_half(int j, int n) {
    Col c[K2];
    for (int i = 0; i < n; i++) c[i] = half + (j + i) * NC;
    commit(c, n, f->U[j]);
  }
  void readings(const O& o) {
    F* x = f->reading;
    x[R_LINEAR] = vdot(v2.onV, o.G3, 64 * K), x[R_BITS] = F0;
    for (int e = 0; e < 64 * K; e++) x[R_BITS] += v2.onBit[e] * o.G3[e] * (o.G3[e] - F1);
    for (int u = 0; u < 64; u++) {
      x[R_Z + u] = F0;
      for (int t = 5; t >= 0; t--) x[R_Z + u] = x[R_Z + u] * fu(16) + o.G3[64 * jZ[t] + u];
    }
  }
  // Changes to mode B: shorter messages and one more scalar.
  void operator()(At w, void* a, void* b) {
    if (MD != 2) return;
    O& o = *(O*)b;
    if (w == AT_MESSAGE) {
      memset(lists, 0, sizeof lists), memset(half, 0, K2 * NC);
      for (int e = 0; e < 28 * 256; e++) lists[e] = o.G1[gpos(256 * hidden_col(e >> 8) + (e & 255))];
      for (int j = 0; j < 4; j++) cells(half + j * NC, lists + 2048 * j, 2048);
      commit_half(H_U, 4);
      memcpy(f->msg, o.G1 + MO, sizeof f->msg), memcpy(f->header, o.hd(), 512);
      memcpy(f->shift, o.G1 + SG, sizeof f->shift);
      first_message(*f, o.G1 + 256 * SET, (int8_t*)a);
    }
    if (w == AT_CHALLENGE) ch[*(int*)b] = *(F*)a;
    if (w == AT_SETVAL) {  // the links of mode B read twelve of the 28 commitments
      static F ep[8192];
      pwF(ch[ETA], 8192, ep);
      const int at[6] = {2048, 2304, 2816, 4096, 4352, 4864};
      F& s = ((F*)a)[LINKS];
      for (int t = 0; t < 6; t++)
        s += fu(1 << 4 * t) * vdot(ep, lists + 256 * jZ[t], 256) + vdot(ep + at[t], lists + 256 * (jG + t), 256);
    }
    if (w == AT_G3) {
      v2.read(o);
      memcpy(f->sc, o.sc, sizeof o.sc), memcpy(f->mu, o.G3 + 64 * K, sizeof f->mu);
      o.sc[LINKS] = F0;  // for the parser, which Release runs on o
      if (cheat) cheat(READINGS_DUE, *this, o);
      readings(o);
    }
    if (w == AT_H3) {
      static int8_t* column = al<int8_t>(NC);
      memcpy(lists + 8192, o.G3, 32 * 64 * K), memcpy(lists + 8192 + 64 * K, o.G3 + O0 + 256, 2048);
      cells(half + H_V * NC, lists + 8192, 2048);
      commit_half(H_V, 1);
      memcpy(f->U0, o.G3 + O0, 8192);
      third_message(*f, column);
      commit((Col*)&column, 1, (F*)a);
    }
  }

  // the four further moves, after c
  const char* fold_again(O& o) {
    static Tables2 t;
    static F key[HC], cellsF[HC], lanes[HR * 10], a[NR], b[NR], y_row[NR], er[NR];
    memcpy(f->Uy, o.Uy, 8192), memcpy(f->m1, o.m1, sizeof o.m1), memcpy(f->m2, o.m2, sizeof o.m2);
    memcpy(f->set, o.set, sizeof o.set);
    o.sc[LINKS] = f->sc[LINKS];
    Sp<F> start = first_level(o, ch, c1), sp = start;
    memset(z, 0, 4 * NC);
    memcpy(z, o.z, NC), memcpy(z + NC, o.z + HC, NC);
    if (cheat) cheat(RESPONSE, *this, o);
    u64 n[2];
    for (int h = 0; h < 2; h++) digits(z + h * NC, half + (H_ZLO + 2 * h) * NC, half + (H_ZLO + 2 * h + 1) * NC, n[h]);
    f->norm = n[0] + n[1];
    if (parked) {
      static int8_t lo[NC], hi[NC];
      digits(parked, lo, hi, n[0]);
      memcpy(half + H_ZLO * NC + HC, lo + HC, HC), memcpy(half + (H_ZLO + 1) * NC + HC, hi + HC, HC);
    }
    commit_half(H_ZLO, 4);
    FAIL_IF(!top0(f->U[H_ZLO], 1024), "restart");
    F norm = fu(f->norm), h[NZ];
    absorb_commitment(start, f->U[H_ZLO], &norm);
    for (int j = 1; j < 3; j++) absorb_commitment(start, f->U[H_ZLO + j]);
    static int16_t* spread = al<int16_t>(2 * NC);
    for (int i = 0; i < 1024; i++) memcpy(spread + 256 * i, z + (i >> 9) * NC + 128 * (i & 511), 256);
    u64 zeta[3 * DD];
    for (f->nonce[0] = 0;; f->nonce[0]++) {  // another zeta_2 if the projection does not fit 32 bits
      FAIL_IF(f->nonce[0] == 256, "restart");
      F no = fu(f->nonce[0]);
      sp = start;
      absorb_commitment(sp, f->U[H_ZLO + 3], &no);
      for (auto& w : h) w = sp.sq();
      zbits(h, zeta);
      i64 y[NR + 8];
      shortness(spread, zeta, y);
      bool ok = top0(h, NZ);
      for (int l = 0; l < NR; l++) ok &= y[l] == (int32_t)y[l];
      for (int i = 0; i < HR; i++) Y[i] = (uint32_t)y[2 * i] | (u64)y[2 * i + 1] << 32;
      if (ok) break;
    }
    if (cheat) cheat(PROJECTION, *this, o);
    bitcol(half + H_Y * NC, Y);
    commit_half(H_Y, 1);
    FAIL_IF(!top0(f->U[H_Y], 256), "restart");
    absorb_commitment(sp, f->U[H_Y]);
    t.init(sp, zeta, *f, v2, ch, c1, o.G1 + 256 * SET);
    FAIL_IF(t.tau == F0, "restart");
    for (int i = 0; i < HR; i++) {
      t.row_weights(hi_slots + 256 * i, key + 64 * i);
      for (int s = 0; s < 10; s++) lanes[10 * i + s] = lists[2048 * (s >> 1) + 2 * i + (s & 1)];
    }
    for (int i = 0; i < HC; i++) cellsF[i] = z[NC + i] < 0 ? -raw(-z[NC + i]) : raw(z[NC + i]);
    vscale(cellsF, cellsF, R2, HC);
    lanes16(z, t.ep, a), lanes16(z + NC, t.ep, b), lanesb(Y, t.wy, y_row);
    static SqSC squares;
    static BoolSC booleans;
    F kn[2] = {t.k[K_NORM2], t.k[K_NORM2]}, r[LN];
    const u64* bits = Y;
    squares.init(z, kn);
    booleans.init(&bits, 1, t.k + K_BITS2, t.ep, t.tau);
    for (int l = 0; l < L2; l++) {
      int np = HR >> (l + 1);
      F c[4], q[3];
      booleans.round(c);
      squares.round(q);
      c[0] += q[0], c[2] += q[2];
      prs(key, cellsF, 64, 0, np, c[0], c[2]);
      prs(t.lanes, lanes, 10, 0, np, c[0], c[2]);
      prs(t.on_lo, a, 1, 0, np, c[0], c[2]);
      prs(t.on_hi, b, 1, 0, np, c[0], c[2]);
      prs(t.on_y, y_row, 1, 0, np, c[0], c[2]);
      for (int i = 0; i < 2 * np; i++) {  // weight times the square of a value
        int p = i >> 1, s = i & 1;
        F w = t.square[4 * p + s], dw = t.square[4 * p + 2 + s] - w;
        if (w == F0 && dw == F0) continue;
        F v = lanes[20 * p + 8 + s], d = lanes[20 * p + 18 + s] - v, vd = v * d, dd = sqr(d);
        c[0] += w * sqr(v), c[2] += w * dd + dw * (vd + vd), c[3] += dw * dd;
      }
      F* m = f->row2[l];
      m[0] = c[0], m[1] = c[2], m[2] = c[3];
      sp.ab(m, 3);
      F x = r[l] = sp.sq();
      booleans.bind(x), squares.bind(x);
      fld(key, 64, 0, np, x), fld(cellsF, 64, 0, np, x), fld(t.lanes, 10, 0, np, x), fld(lanes, 10, 0, np, x);
      fld(t.square, 2, 0, np, x);
      for (F* y : {t.on_lo, t.on_hi, t.on_y, a, b, y_row}) fld(y, 1, 0, np, x);
    }
    eqF(r, L2, er);
    memset(er + HR, 0, 32 * HR);
    Col c[K2];
    for (int j = 0; j < K2; j++) c[j] = half + j * NC;
    evalV(c, K2, er, f->V[0]);
    high_key_at(er, f->alpha);
    F T[64], rho;
    FAIL_IF(!values_digest(*f, T), "restart");
    static int32_t* z2 = al<int32_t>(NC);
    for (f->nonce[1] = 0; f->nonce[1] < 256; f->nonce[1]++) {
      int8_t c2[96 * C2_WORDS];
      if (!last_challenges2(sp, T, f->nonce[1], rho, c2)) continue;
      fold(c, K2, c2, z2);
      u64 length = 0;
      bool fits = 1;
      for (int i = 0; i < NC; i++) f->z[i] = z2[i], length += (i64)z2[i] * z2[i], fits &= abs(z2[i]) < ZL;
      if (fits && length <= BZ2) return 0;
    }
    return "restart";
  }
};
static SecondProver* second;

// A failure at the second level restarts the release.
static const char* ReleaseFolded(Input& in, Folded& f) {
  static O* o = al<O>(1);
  second->f = &f;
  for (int i = 0; i < NRUN; i++) {
    if (const char* e = in.release(*o, std::ref(*second))) return e;
    if (!second->fold_again(*o)) return 0;
  }
  return "bottom";
}

static const char* DecideFolded(const Folded& f) {
  static O& o = *al<O>(1);
  static Closing v2;
  static Tables2 t;
  static Reg claims;
  static F er[NR], ch[NSG], lw[128], hw[256];
  FAIL_IF(!canon(f.msg, offsetof(Folded, norm) / 32), "word>=p");
  FAIL_IF(f.norm > BZ2, "norm");
  MM.reset(), MM.nat = 1;  // keeps the permutations of first_level for the verifier's run
  // the first level, with the hidden lists left out
  memset(&o, 0, sizeof o);
  memcpy(o.set, f.set, sizeof f.set), memcpy(o.Uy, f.Uy, 8192), memcpy(o.G3 + 64 * K, f.mu, sizeof f.mu);
  memcpy(o.m1, f.m1, sizeof f.m1), memcpy(o.sc, f.sc, sizeof f.sc), memcpy(o.m2, f.m2, sizeof f.m2);
  memcpy(o.G1 + MO, f.msg, sizeof f.msg), memcpy(o.hd(), f.header, 512), memcpy(o.G1 + SG, f.shift, sizeof f.shift);
  FAIL_IF(f.msg[M_MB] != F1, "not a release");
  o.sc[LINKS] = F0;
  if (const char* e = parse0(o)) return e;
  o.sc[LINKS] = f.sc[LINKS];
  F* set_U = o.G1 + 256 * SET;
  cells(col[0], o.set, 8192), commit((Col*)col, 2, set_U);
  first_message(f, set_U, col[0]), third_message(f, col[2]);
  commit((Col*)col, 3, o.UG);
  FAIL_IF(!top0(o.UG, 768) || !top0(f.U[H_ZLO], 4 * 256) || !top0(f.U[H_Y], 256), "handle>=2^254");
  pre2(o.UG, o.T), prehash(o.Uy, 256, 0, o.T + 128), prehash(o.UG + 512, 256, 1024, o.T + 192);
  int8_t c1[NCE * 96];
  Sp<F> sp = first_level(o, ch, c1);
  v2.read(o);
  for (int i = 0; i <= C_N; i++) FAIL_IF(i != C_FIN2 && B.nfail[0][i], "a check on public words");
  FAIL_IF(v2.gap(f, ch) != F0, "FIN2");
  F b[128], wiring = XE(X_S + M_V), key_claim = XE(X_S + M_VB);
  claims.init(ch + POINT_R, ch[RHO], vJ[0]);
  rowsB(claims.er, b);
  FAIL_IF(vdot(b, claims.rp, 64) != key_claim, "key claim");
  eqF(ch + POINT_X, 7, lw), eqF(ch + POINT_X + 7, 8, hw), claims.chi(hw, ch[ALPHA], b);
  FAIL_IF(vdot(b, lw, 128) != wiring, "wiring claim");

  // the second level
  F norm = fu(f.norm), no = fu(f.nonce[0]), h[NZ], r[LN], T[64];
  absorb_commitment(sp, f.U[H_ZLO], &norm);
  for (int j = 1; j < 3; j++) absorb_commitment(sp, f.U[H_ZLO + j]);
  absorb_commitment(sp, f.U[H_ZLO + 3], &no);
  for (auto& w : h) w = sp.sq();
  FAIL_IF(!top0(h, NZ), "word of zeta_2");
  u64 zeta[3 * DD], norm2;
  zbits(h, zeta);
  absorb_commitment(sp, f.U[H_Y]);
  t.init(sp, zeta, f, v2, ch, c1, set_U);
  F claim = t.claim;
  for (int l = 0; l < L2; l++) {
    const F* m = f.row2[l];
    sp.ab(m, 3);
    F c[4] = {m[0], claim - m[0] - m[0] - m[1] - m[2], m[1], m[2]};
    claim = pev2(c, 4, r[l] = sp.sq());
  }
  eqF(r, L2, er);
  F w[10], sq[2], lo[64], hi[64], key[64], slots[256], c256 = fu(256), pw = F1, tq = t.tau;
  for (int k = 0; k < 12; k++) {
    Acc a;
    for (int i = 0; i < HR; i++) a.mac(er[i], k < 10 ? t.lanes[10 * i + k] : t.square[2 * i + k - 10]);
    (k < 10 ? w[k] : sq[k - 10]) = a.red();
  }
  for (int k = 0; k < 10; k++) {
    F v = pev2(f.V[k >> 1] + 32 * (k & 1), 32, c256) * raw(1);
    claim -= w[k] * v + (k < 8 ? F0 : sq[k - 8] * sqr(v));
  }
  vaxpy(lo, f.V[H_ZLO], f.V[H_ZLO + 1], c256, 64), vaxpy(hi, f.V[H_ZHI], f.V[H_ZHI + 1], c256, 64);
  memcpy(slots, f.alpha, 8192);
  for (int q = 0; q < KAP; q++) ntt64(slots + 64 * q);
  t.row_weights(slots, key);
  claim -= vdot(key, hi, 64) + vdot(er, t.on_lo, HR) * vdot(lo, t.ep, 64) + vdot(er, t.on_hi, HR) * vdot(hi, t.ep, 64);
  claim -= vdot(er, t.on_y, HR) * vdot(f.V[H_Y], t.wy, 64) + t.k[K_NORM2] * (vdot(lo, lo, 64) + vdot(hi, hi, 64));
  for (int l = 0; l < L2; l++, tq = sqr(tq)) pw *= F1 + r[l] * (tq - F1);
  for (int u = 0; u < 64; u++) claim -= t.k[K_BITS2] * pw * t.ep[2 * u] * f.V[H_Y][u] * (f.V[H_Y][u] - F1);
  FAIL_IF(claim != F0, "second sumcheck");

  // the closing claims
  int8_t c2[96 * C2_WORDS];
  F rho, alpha[256], U[256] = {}, V[64] = {}, got[128], phi[2];
  FAIL_IF(!values_digest(f, T) || !last_challenges2(sp, T, f.nonce[1], rho, c2), "word of c_2");
  high_key_at(er, alpha);
  FAIL_IF(pev2(alpha, 256, rho) != pev2(f.alpha, 256, rho), "alpha*");
  FAIL_IF(!digits(f.z, col[0], col[1], norm2) || norm2 > BZ2, "norm of z_2");
  for (int j = 0; j < K2; j++) {
    F a[64], x[64];
    for (int u = 0; u < 64; u++) a[u] = fi(c2[64 * j + u]);
    ntt64(a);
    for (int s = 0; s < 256; s++) U[s] += a[s & 63] * f.U[j][s];
    memcpy(x, f.V[j], 2048);
    ntt64(x);
    for (int u = 0; u < 64; u++) V[u] += a[u] * x[u];
  }
  intt64(V);
  chkcols((Col*)col, 2, phi);
  FAIL_IF(phi[0] + c256 * phi[1] != chkU(U), "A z_2");
  if (!test_high_half) rho = F0;
  vscale(er + HR, er, rho, HR);
  vscale(er, er, F1 - rho, HR);
  evalV((Col*)col, 2, er, got);
  for (int u = 0; u < 64; u++) FAIL_IF(got[u] + c256 * got[64 + u] != (F1 - rho) * V[u], "value of z_2");
  return 0;
}

// Packed are the field elements, the norm and nonces, the low half of z_2 Rice-coded, and the set
static void rice_encode(By& b, const int16_t* z, int n) {
  u64 s = 0, a = 0;
  for (int i = 0; i < n; i++) s += abs(z[i]);
  int k = 63 - __builtin_clzll(s * 14 / 10 / n + 1), bits = 0;
  b.push_back(k);
  size_t p = b.size();
  b.resize(p + 3 * n + 16);
  auto flush = [&] {
    for (; bits >= 8; bits -= 8) b[p++] = a, a >>= 8;
  };
  for (int i = 0; i < n; i++) {
    unsigned v = z[i] < 0 ? -2 * z[i] - 1 : 2 * z[i], q = v >> k;
    a |= (u64)(v & ((1u << k) - 1)) << bits;
    bits += k;
    flush();
    for (; q >= 40; q -= 40) bits += 40, flush();
    a |= 1ULL << (bits + q);
    bits += q + 1;
    flush();
  }
  b[p++] = a;
  b.resize(p);
}
// returns the number of bytes read, or 0; the buffer must be readable for 8 bytes past 'end'
static size_t rice_decode(const unsigned char* p, const unsigned char* end, int16_t* z, int n) {
  if (p >= end || *p > 15) return 0;
  int k = *p++;
  size_t at = 0, limit = 8 * (end - p);
  for (int i = 0; i < n; i++) {
    if (at > limit) return 0;
    u64 w;
    memcpy(&w, p + (at >> 3), 8);
    w >>= at & 7;
    unsigned v = w & ((1u << k) - 1), q = 0;
    w >>= k, at += k;
    while (!(w & ((1ULL << 40) - 1))) {
      q += 32, at += 32;
      if (at > limit) return 0;
      memcpy(&w, p + (at >> 3), 8);
      w >>= at & 7;
    }
    int t = __builtin_ctzll(w);
    q += t, at += t + 1;
    if (q >> (16 - k)) return 0;
    v |= q << k;
    z[i] = v & 1 ? -(int)(v >> 1) - 1 : v >> 1;
  }
  return at / 8 + 1 > limit / 8 ? 0 : at / 8 + 2;
}

static By pack(const Folded& f) {
  By b((const unsigned char*)&f, (const unsigned char*)&f + offsetof(Folded, z));
  rice_encode(b, f.z, HC);
  pu(b, f.set, top(f.set, 8192) + 1);
  return b;
}
static const char* unpack(const By& sent, Folded& f) {
  const size_t head = offsetof(Folded, z);
  if (sent.size() <= head) return "format";
  By b = sent;
  b.resize(b.size() + 8);
  memset(&f, 0, sizeof f), memcpy(&f, b.data(), head);
  size_t n = rice_decode(b.data() + head, b.data() + sent.size(), f.z, HC), rest = sent.size() - head - n;
  if (!n || rest % 32 || rest / 32 > 8192) return "format";
  memcpy(f.set, b.data() + head + n, rest);
  return pack(f) == sent ? 0 : "format";
}

static void setup_second() {
  split();
  hi_slots = al<F>(256 * HR);
  for (int i = 0; i < HR; i++)
    for (int q = 0; q < KAP; q++) memcpy(hi_slots + 256 * i + 64 * q, Z.AH + 64 * (q * NR + HR + i), 2048);
  second = new SecondProver;
}
