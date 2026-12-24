// prover.h: child prover. Row n sits in lane s = n>>4 & (J-1), i = n&15 | n>>(4+LJ)<<4
#pragma once
#include "relation.h"
#include "layers.h"
#include "commit.h"
#include <malloc.h>
#define PS_ _Pragma("omp parallel for schedule(dynamic, 4) if(N>255)")
template <class T> struct NA_ : std::allocator<T> {
  template <class U> struct rebind {
    typedef NA_<U> other;
  };
  T *allocate(size_t n) { return (T *)ar::get(n * sizeof(T), 0); }
  void deallocate(T *p, size_t) { ar::put(p); }
  template <class U> void construct(U *) {}
  template <class U, class A> void construct(U *p, A &&a) { new (p) U(a); }
};
template <class T> using vn = vector<T, NA_<T>>; // no zero fill
template <int n, class T> AI void xe(T *o, const T *x) {
  if constexpr (n == 0) *o = *x;
  else {
    constexpr int s = n == 1 ? 1 : n == 2 ? 3 : n == 3 ? 9 : 27;
    xe<n - 1>(o, x);
    xe<n - 1>(o + s, x + (1 << n - 1));
    for (int i = 0; i < s; i++) o[2 * s + i] = o[i] ^ o[s + i];
  }
}
static double tmf[8];
// Test hooks, off by default: common/negatives.h sets them to plant faults that the verifier must refuse.
static int fcheat = -1, fround, quiet, fixw; // fcheat = round whose first word is changed
static E e2(Tr &t, E &v, E r, E h1, E h2) {
  E h[2] = {h1, h2};
  if (fcheat == fround++) h[0] += E(1);
  E x = t.send(h, 2);
  v += (r + x) * h[0] + (r + x * x) * h[1];
  return x;
}
static E rabc(Tr &t, E &v, vector<E> &A, vector<E> &B, vector<E> &C, const E *r, int n, E sc = E(1)) {
  long m = A.size() / 2;
  vector<E> e(m);
  eql(r + 1, n - 1, e.data(), sc);
  E h1, h2;
  for (long i = 0; i < m; i++) {
    E a = A[2 * i], b = B[2 * i], c = A[2 * i + 1], d = B[2 * i + 1], q = (a + c) * (b + d);
    h2 += e[i] * q;
    h1 += e[i] * (a * b + c * d + q + C[2 * i] + C[2 * i + 1]);
  }
  E x = e2(t, v, r[0], h1, h2);
  for (auto *T : {&A, &B, &C}) {
    for (long i = 0; i < m; i++) (*T)[i] = (*T)[2 * i] + x * ((*T)[2 * i] + (*T)[2 * i + 1]);
    T->resize(m);
  }
  return x;
}
static void kaps(E th, E *ka) {
  for (int j = 0; j < 9; j++) ka[j] = j < 3 ? E(j == 0, j == 1, j == 2) : ka[j - 3] * th;
}
AI void mack(AC &s, const EV &x, VV y) { U_ for (int c = 0; c < 3; c++) s.e[c] ^= CLM(x.a[c], y, 0) ^ CLM(x.a[c], y, 0x11); }
#ifdef PORT
typedef lf::V KV;
AI void tv(VV *y) {
  VV a = UL(y[0], y[1]);
  y[1] = UH(y[0], y[1]);
  y[0] = a;
}
#else
#define tv t8
typedef V8 KV;
#endif
template <class Rows> static int child_prove(Tr &t, const Fmt &f, const Shape &sh, const St &st, const Rows &R) {
  ar::Use au;
  using lf::ac6;
  using lf::ms6;
  using lf::X6;
  using lf::x6;
  double t0 = now();
  auto lap = [&](int i) {
    double q = now();
    tmf[i] += q - t0;
    t0 = q;
  };
  lap(7);
  fround = 0;
  int J = f.J, LR = f.LR, LJ = f.LJ, o = LR + LJ, n = o + PLB, N = R.size(), u[4] = {}, U = 16, GB = N > 64 ? 6 : 4,
      M = N + (1 << GB) - 1 & -(1 << GB), ln = GB;
  if (N & 15 || J != 1 << LJ || N > J << LR) abort();
  while (1 << ln < M) ln++;
  for (int b = 0; b < N / 16; b++) u[b % J] += 16;
  U = u[0];
  static vector<Te> TE;
  static Wd pk0;
  if (TE.empty() || memcmp(PK, pk0.data(), 32)) TE = terms(), memcpy(pk0.data(), PK, 32);
  const u64 *sw = (const u64 *)&st;
  auto ls = [&](int m) { return m >> 4 & J - 1; };
  auto li = [&](int m) { return m & 15 | m >> 4 + LJ << 4; };
  u64 o0[25] = {};
  kp(o0);
  Pcs PC(f, sh);
  {
    u64 z[NST + 1];
    memcpy(z, sw, 8 * NST);
    z[NST] = Pcs::maskword(f, u);
    t.raw(z + NST, 1);
    t.absorb(z, NST + 1);
  }
  PC.nrow = N;
  PC.commit(t, (u64 *)R.data(), u);
  E p(t.o[4], t.o[5], t.o[6]);
  lap(1);
  vn<u64> W((size_t)J * NAX * U + 64, 0);
  vn<u64> In[4], Ou((size_t)N * 64);
  enum { KW = sizeof(KV) / 8 };
  PS_ for (int m = 0; m < N; m += 8) {
    int s = ls(m);
    u64 *p = &W[(size_t)s * NAX * U + li(m)];
    V8 c[NSL * 16];
    for (int k = 0; k < NSL * 16; k += VW) {
      for (int h = 0; h < 8; h += VW) {
        VV y[VW];
        U_ for (int e = 0; e < VW; e++) memcpy(y + e, R[m + h + e].w + k, 8 * VW);
        tv(y);
        U_ for (int e = 0; e < VW; e++)((VV *)(c + k + e))[h / VW] = y[e];
      }
      if (k >= AX) U_ for (int e = 0; e < VW; e++) memcpy(p + (size_t)(k + e - AX) * U, c + k + e, 64);
    }
    for (int a = 0; a < NC; a++) {
      if (a > DEP) {
        for (int e = 0; e < 32; e++) Ou[(size_t)(m + e / 4) * 64 + 4 * a + e % 4] = o0[e % 4];
        continue;
      }
      for (int h = 0; h < 8; h += KW) {
        KV y[25] = {};
        U_ for (int l = 0; l < 21; l++) y[l] = ((KV *)(c + in_src(a, l)))[h / KW];
        kp(y);
        for (int e = 0; e < 4 * KW; e++) Ou[(size_t)(m + h + e / 4) * 64 + 4 * a + e % 4] = y[e % 4][e / 4];
      }
    }
  }
  lap(0);
  E r[40], x[40], ka[9], wp[1 << PLB], ez[64], qv[20], qi[20], v, P(1);
  r[0] = p;
  for (int b = 1; b <= n; b++) r[b] = r[b - 1] * r[b - 1];
  kaps(r[n], ka);
  // The six coordinates that index a bit within its limb are public constants, here and in the verifier: they weigh bit z by X^z.
  // These weights are independent over GF(2), so errors in different bits cannot cancel and no challenge is needed (Appendix A.3).
  static E RZ[6];
  if (RZ[0].z())
    for (int b = 0; b < 6; b++) RZ[b] = rzc(b);
  memcpy(r + n, RZ, 144);
  eql(r + o, PLB, wp);
  eql(r + n, 6, ez);
  qi[0] = inv(p) + E(1);
  qv[0] = inv(qi[0]);
  if (p.z() || qv[0].z()) return 0;
  for (int b = 1; b < o; b++) qi[b] = qi[b - 1] * qi[b - 1], qv[b] = qv[b - 1] * qv[b - 1];
  auto k4 = [&](const u64 *w) { return E(w[0], w[1], w[2]) + ek(ka[3], w[3]); };
  int ix[128], NP = 0;
  memset(ix, -1, 512);
  for (auto &e : TE)
    if (!e.t && ix[16 * e.q + e.lam] < 0) ix[16 * e.q + e.lam] = NP++;
  int VP = (NP + 7 & ~7) / VW;
  enum { VB = 64 * NBR / VW, GW = 2 * NBR }; // GW: words of A and B in the bit rows of a row
  E B0[128], K0 = k4(o0);
  vector<E> cw(TE.size()), ck(TE.size());
  for (size_t k = 0; k < TE.size(); k++) {
    Te &e = TE[k];
    ck[k] = ek(ka[e.ka], e.co);
    cw[k] = wp[16 * e.q + e.lam] * ck[k];
    if (e.w < 0) B0[16 * e.q + e.lam] += ek(ck[k], e.w == -1 ? 1 : sw[-2 - e.w]);
  }
  vn<EV> A((size_t)M * VP), B(A.size()), GA, GB_;
  vector<EV> Z0(VP);
  vector<E> C(M), X(2 * M), PT(2 << ln), ei(1 << ln);
  int n3 = GB > 4 ? 729 : 81;
  vector<E> G((size_t)(M >> GB) * n3);
  u64 BE = 0;
  for (int j = 0; j < MR; j++) BE ^= km(st.r[j].be, 1 << j);
  v = ek(wp[47], BE);
  for (int k = 0; k < 128; k++)
    if (ix[k] >= 0) put(&Z0[0], ix[k], B0[k] + (k < 80 ? K0 : E()));
  PT[1] = E(1);
  for (int b = 0; b < o; b++) PT[1] = PT[1] * (qv[b] + E(1));
  for (int i = 1; i < 1 << ln; i++) {
    int z = __builtin_ctz(i);
    PT[2 * i + 1] = PT[2 * (i & i - 1) + 1] * qi[z];
    if (i & i - 1) PT[2 * i] = PT[2 << z];
    else {
      E y = qi[z];
      for (int b = 0; b < z; b++) y = y * qv[b];
      PT[2 * i] = y;
    }
  }
  vn<VV> ga((size_t)M * GW / VW);
  EV wz[NBR / VW];
  for (int k = 0; k < NBR; k++) put(wz, k, wp[bpl(k)] * ez[0]);
  struct Tm {
    int o, w, j;
    u64 m;
  };
  vector<Tm> ta, tb, tc;
  vector<int> tx;
  enum { PV = 128 / VW };
  EV CA[PV] = {}, CC[256 / VW] = {}, BV[PV] = {};
  int h2 = VP, nc = 0;
  if (VP > PV) abort();
  {
    std::map<int, int> id;
    for (size_t k = 0; k < TE.size(); k++) {
      Te &e = TE[k];
      if (e.w < 0) continue;
      int q = ix[16 * e.q + e.lam];
      Tm z = {q, e.w, e.vw ? e.j : 0, e.vw ? 1 : bm(e.j)};
      if (!e.t) {
        if (!e.vw) abort();
        ta.push_back(z);
        put(CA, q, cw[k]);
      } else if (e.t < 2) {
        if (e.co != 1) abort();
        z.o = ((e.ka / 3 * PV + q / VW) * 3 + e.ka % 3) * VW + q % VW;
        tb.push_back(z);
        if (e.ka > 5) h2 = std::min(h2, q / VW);
      } else if (e.rf) tx.push_back(k);
      else {
        int y = e.w << 9 | e.vw << 8 | e.j;
        if (!id.count(y)) z.o = id[y] = nc++, tc.push_back(z);
        put(CC, id[y], get(CC, id[y]) + cw[k]);
      }
    }
    for (int k = 0; k < 128; k++)
      if (ix[k] >= 0) {
        put(BV, ix[k], B0[k]);
        if (k < 80)
          for (int h = 0; h < 4; h++)
            tb.push_back({((h / 3 * PV + ix[k] / VW) * 3 + h % 3) * VW + ix[k] % VW, NSL * 16 + k % 16 * 4 + h, 0, ~0ull});
      }
    if (nc > 256) abort();
  }
  PS_ for (int m = 0; m < M; m++) {
    EV *a = &A[(size_t)m * VP], *b = &B[(size_t)m * VP];
    u64 *g = (u64 *)&ga[(size_t)m * GW / VW];
    if (m >= N) {
      memcpy(b, &Z0[0], sizeof(EV) * VP);
      memset(a, 0, sizeof(EV) * VP);
      memset(g, 0, 8 * GW);
      continue;
    }
    u64 w[NSL * 16 + 64];
    memcpy(w, R[m].w, 128 * NSL);
    memcpy(w + 16 * NSL, &Ou[64 * m], 512);
    EV p[3][PV] = {}, t1 = bc(ka[3]), t2 = bc(ka[6]);
    VV mk[PV] = {}, y[256 / VW] = {}, c[NBR / VW];
    for (auto &z : ta) ((u64 *)mk)[z.o] = -(w[z.w] >> z.j & 1);
    for (auto &z : tb) ((u64 *)p)[z.o] ^= w[z.w] >> z.j & z.m;
    for (auto &z : tc) ((u64 *)y)[z.o] = w[z.w] >> z.j & z.m;
    for (int k : tx) {
      Te &e = TE[k];
      X[2 * m + e.rf - 1] += ek(cw[k], e.vw ? w[e.w] >> e.j & 1 : w[e.w] & bm(e.j));
    }
    bitrows(R[m], g, g + NBR, (u64 *)c);
    for (int k = 0; k < VP; k++) {
      AC s = {};
      mac(s, p[1][k], t1);
      if (k >= h2) mac(s, p[2][k], t2);
      b[k] = red(s) ^ p[0][k] ^ BV[k];
      U_ for (int h = 0; h < 3; h++) a[k].a[h] = CA[k].a[h] & mk[k];
    }
    AC s = {};
    for (int k = 0; k < NBR / VW; k++) mack(s, wz[k], c[k]);
    for (int k = 0; k * VW < nc; k++) mack(s, CC[k], y[k]);
    C[m] += hs(s);
  }
  PS_ for (int q = 0; q < (M >> GB) * n3 / 81; q++) {
    int g = q / (n3 / 81), t = q % (n3 / 81);
    EV s[81] = {};
    for (int k = 0; k < NBR / VW; k++) {
      VV y[2][81], z[16];
      for (int h = 0; h < 2; h++) {
        for (int i = 0; i < 16; i++) z[i] = lf::xt(&ga[(((size_t)g << GB) + i) * GW / VW + NBR / VW * h + k], 16 * GW / VW, t % 3, t / 3);
        xe<4>(y[h], z);
      }
      EV w = wz[k];
      for (int j = 0; j < 81; j++) {
        VV d = y[0][j] & y[1][j];
        U_ for (int c = 0; c < 3; c++) s[j].a[c] ^= CLM(w.a[c], d, 0) ^ CLM(w.a[c], d, 0x11);
      }
    }
    for (int j = 0; j < 81; j++) G[(size_t)81 * q + j] = hs({{s[j].a[0], s[j].a[1], s[j].a[2]}, {}});
  }
  vn<EV> SM_((size_t)std::max(M, 64) * lf::SWB / sizeof(EV));
  auto smk = [&](const E *e, int n) { PS_ for (int a = 0; a < n / 8; a++) lf::smk((u8 *)&SM_[0] + 8l * lf::SWB * a, e + 8 * a); };
  for (int b = 0, cn = M; b < o; b++, cn /= 2) {
    E sc(1), h0, h2;
    int k = std::max(ln - b - 1, 0);
    for (int j = b + 1 + k; j < o; j++) sc = sc * (r[j] + E(1));
    eql(r + b + 1, k, ei.data(), sc);
    if (b >= ln) PT.resize(4), PT[2] = PT[0] + P * qi[b], PT[3] = PT[1] * qi[b];
    if (b == GB && cn) {
      E e[64];
      eql(x, GB, e);
      smk(e, 1 << GB);
      GA.reserve((cn + 1l) * VB);
      GB_.reserve((cn + 1l) * VB);
      GA.resize((size_t)cn * VB);
      GB_.resize(GA.size());
      EV wq[LV];
      vn<EV> y(VB);
      for (int z = 0; z < 64; z++) put(wq, z, ez[z]);
      for (int j = 0; j < VB; j++) y[j] = vmul(wq[j % LV], bc(wp[bpl(j / LV)]));
      PS_ for (int q = 0; q < cn * GW; q += lf::BW) {
        int g = q / GW, a = q % GW;
        EV *d = &(a < NBR ? GA : GB_)[(size_t)g * VB + a % NBR * LV];
        lf::bf(d, (u64 *)&ga[0] + ((size_t)g << GB) * GW + a, GW, 1 << GB, (u8 *)&SM_[0]);
        if (a < NBR)
          for (int j = 0; j < LV * lf::BW; j++) d[j] = vmul(d[j], y[a * LV + j]);
      }
      vn<VV>().swap(ga);
    }
    if (cn & 1) {
      cn++;
      A.resize(cn * VP, EV{});
      B.insert(B.end(), Z0.begin(), Z0.end());
      C.resize(cn);
      X.resize(2 * cn);
      GA.resize((size_t)cn * VB, EV{});
      GB_.resize((size_t)cn * VB, EV{});
    }
    int sp = b >= GB ? 8 : 1;
    _Pragma("omp parallel if(cn>(b<GB?63:3)&&N>255)") {
      AC t0 = {}, t2 = {};
      E f0, f2;
      _Pragma("omp for schedule(static)") for (int q = 0; q < cn / 2 * sp; q++) {
        int i = q % (cn / 2), l = q / (cn / 2);
        X6 s0 = {}, s2 = {};
        auto pv = [&](EV *a, EV *c, int m, int n) {
          for (int j = 0; j < n; j++) ms6(s0, x6(a[j]), x6(c[j])), ms6(s2, x6(a[j] ^ a[j + m]), x6(c[j] ^ c[j + m]));
        };
        if (b >= GB) pv(&GA[(size_t)2 * i * VB + l * VB / 8], &GB_[(size_t)2 * i * VB + l * VB / 8], VB, VB / 8);
        if (!l) {
          E y0 = C[2 * i], y2;
          for (int j = 4 * i; j < 4 * i + 2; j++) y0 += X[j] * PT[j], y2 += (X[j] + X[j + 2]) * (PT[j] + PT[j + 2]);
          pv(&A[(size_t)2 * i * VP], &B[(size_t)2 * i * VP], VP, VP);
          if (b < GB) {
            long q = (long)(i >> GB - b - 1) * n3;
            for (int j = 0, w = 3; j < GB - b - 1; j++, w *= 3) q += (i >> j & 1) * w;
            y0 += G[q];
            y2 += G[q + 2];
          }
          f0 += ei[i] * y0;
          f2 += ei[i] * y2;
        }
        EV e = bc(ei[i]);
        macs(t0, red(ac6(s0)), e);
        macs(t2, red(ac6(s2)), e);
      }
      _Pragma("omp critical") h0 += f0 + hs(t0), h2 += f2 + hs(t2);
    }
    E y = x[b] = e2(t, v, r[b], (v + h0) * (qi[b] + E(1)) + h2, h2);
    P = P * (y + E(1)) * qv[b];
    auto fo = [&](vector<E> &T, int m) {
      long c = T.size() / m / 2;
      for (long i = 0; i < c; i++)
        for (int j = 0; j < m; j++) T[i * m + j] = T[2 * i * m + j] + y * (T[2 * i * m + j] + T[2 * i * m + m + j]);
      T.resize(c * m);
    };
    auto fv = [&](vn<EV> &T, vn<EV> &Q, int m, int p) {
      long c = T.size() / m / 2;
      X6 Y = x6(bc(y));
      if (c) _Pragma("omp parallel for schedule(static) if(c*m*VW>8192&&N>255)") for (int l = 0; l < 2 * p; l++) {
          EV *t = &(l & 1 ? Q : T)[0];
          for (long i = 0; i < c; i++)
            for (int j = l / 2 * m / p; j < (l / 2 + 1) * m / p; j++)
              t[i * m + j] = t[2 * i * m + j] ^ lf::m1(Y, x6(t[2 * i * m + j] ^ t[2 * i * m + m + j]));
        }
      T.resize(c * m);
      Q.resize(c * m);
    };
    fo(PT, 2);
    fo(C, 1);
    fo(X, 2);
    fv(A, B, VP, 2);
    if (b >= GB) fv(GA, GB_, VB, 8);
    else {
      E y2 = y * y + y;
      for (size_t j = 0; j < G.size() / 3; j++) G[j] = G[3 * j] + y * (G[3 * j] + G[3 * j + 1]) + y2 * G[3 * j + 2];
      G.resize(G.size() / 3);
      n3 /= 3;
    }
  }
  // rows are folded: values by place, then z, lam, q
  for (auto *q : {&A, &B, &GA, &GB_}) vn<EV>().swap(*q);
  static E Sx[NN / 2 + 1][64], Om[NN / 2 + 1][64];
  auto fold = [&] {
    E sc(1);
    for (int j = ln; j < o; j++) sc = sc * (x[j] + E(1));
    eql(x, ln, ei.data(), sc);
    smk(&ei[0], N);
    if (!N) memset(Sx, 0, sizeof Sx);
    else PS_ for (int k = 0; k < NAX; k += lf::BW) {
        EV q[LV * lf::BW];
        lf::bf(q, R[0].w + AX + k, 16 * NSL, N, (u8 *)&SM_[0]);
        for (int j = 0; j < 64 * lf::BW; j++) Sx[k + j / 64][j % 64] = get(q, j);
      }
  };
  fold();
  static EV za[VB], zb[VB], zc[VB];
  vector<E> pa(1 << PLB), pb(1 << PLB), pc(1 << PLB), Wx(AX + 64);
  memset(za, 0, sizeof za), memset(zb, 0, sizeof zb), memset(zc, 0, sizeof zc);
  E rf[3] = {E(1), PT[0], PT[1]}, *S = (E *)Sx, zz[32];
  {
    E se(1);
    for (int m = 0; m < N; m++) se += ei[m];
    if (N) PS_ for (int l = 0; l < AX + 64; l += 16) {
        AC s[16 / VW] = {};
        for (int m = 0; m < N; m++) {
          EV c = bc(ei[m]);
          const u64 *p = l < AX ? R[m].w + l : &Ou[64 * m + l - AX];
          for (int k = 0; k < 16 / VW; k++) {
            VV y;
            memcpy(&y, p + k * VW, 8 * VW);
            U_ for (int j = 0; j < 3; j++) s[k].e[j] ^= CLM(c.a[j], y, 0), s[k].o[j] ^= CLM(c.a[j], y, 0x11);
          }
        }
        for (int k = 0; k < 16 / VW; k++) {
          EV q = red(s[k]);
          for (int i = 0; i < VW; i++) Wx[l + k * VW + i] = get(&q, i);
        }
      }
    for (int k = 0; k < 16; k++) {
      pb[k] = se * K0;
      for (int h = 0; h < 4; h++) pb[k] += ka[h] * Wx[AX + 4 * k + h];
    }
    for (int k = 127; k >= 0; k--) pb[k] = B0[k] + (k < 80 ? pb[k % 16] : E());
  }
  auto pz = [](EV *t, int j, E y) { put(t, j % 64 * NBR + j / 64, y); }; // [z][pi]
  {
    std::map<int, E> mv;
    for (size_t k = 0; k < TE.size(); k++) {
      Te &e = TE[k];
      if (e.w < 0) continue;
      E y;
      if (e.w < AX) y = Wx[e.w];
      else if (e.vw) y = Sx[e.w - AX][e.j];
      else {
        int q = e.w << 8 | e.j;
        if (!mv.count(q))
          for (int z = 0; z < 64; z++) mv[q] += ek(Sx[e.w - AX][z], bm(e.j) & 1ull << z);
        y = mv[q];
      }
      (e.t == 2 ? pc : e.t ? pb : pa)[16 * e.q + e.lam] += y * ck[k] * rf[e.rf];
    }
  }
  for (int k = 0; k < 228; k++) {
    auto &q = blake.n[k];
    for (int z = 0; z < 32; z++) S[32 * (2 * NAX + k) + z] = S[32 * q.x + (z + q.r & 31)] + S[32 * q.y + (z + q.r & 31)];
  }
  for (int i = 0; i < NAD; i++) {
    if (!adder(i)) continue;
    E *s = S + 32 * (H0 + i), *p = blake.a[i].p < 0 ? zz : S + 32 * blake.a[i].p, *q = blake.a[i].q < 0 ? zz : S + 32 * blake.a[i].q;
    E l, a, b;
    for (int z = 0; z < 32; z++) {
      E k = s[z] + p[z] + q[z];
      pz(zc, 32 * i + z, k + l);
      pz(za, 32 * i + z, a);
      pz(zb, 32 * i + z, b);
      a = k + p[z];
      b = k + q[z];
      l = k;
    }
  }
  for (int j = 0; j < 512; j++) {
    E D = S[64 * (wBW - AX) + j], k = j & 255 ? S[64 * (wBW - AX) + j - 1] : E(), y = j < 256 ? S[64 * (0) + j] : S[64 * (4) + j];
    pz(za, 7680 + j, (j < 256 ? S[64 * (4) + j] : S[64 * (0) + j - 256]) + k);
    pz(zb, 7680 + j, y + k);
    pz(zc, 7680 + j, y + D);
  }
  enum { ZV = NBR / VW };
  for (int k = 0; k < NBR; k++) put(wz, k, wp[bpl(k)]);
  for (int j = 0; j < 6; j++) {
    E e[32];
    eql(r + n + j + 1, 5 - j, e);
    AC g1 = {}, g2 = {};
    if (N)
      for (int i = 0; i < 32 >> j; i++) {
        X6 s1 = {}, s2 = {};
        for (int k = 2 * i * ZV; k < (2 * i + 1) * ZV; k++) {
          X6 w = x6(wz[k % ZV]);
          ms6(s1, w, x6(lf::m2(x6(za[k]), x6(zb[k + ZV]), x6(za[k + ZV]), x6(zb[k])) ^ zc[k] ^ zc[k + ZV]));
          ms6(s2, w, x6(vmul(za[k] ^ za[k + ZV], zb[k] ^ zb[k + ZV])));
        }
        macs(g1, red(ac6(s1)), bc(e[i]));
        macs(g2, red(ac6(s2)), bc(e[i]));
      }
    X6 Y = x6(bc(x[n + j] = e2(t, v, r[n + j], hs(g1), hs(g2))));
    if (N)
      for (EV *T : {za, zb, zc})
        for (int k = 0; k < ZV * 32 >> j; k++) {
          EV *q = T + k / ZV * ZV + k;
          T[k] = *q ^ lf::m1(Y, x6(*q ^ q[ZV]));
        }
  }
  for (int j = 0; j < NBR; j++) pa[bpl(j)] = get(za, j), pb[bpl(j)] = get(zb, j), pc[bpl(j)] = get(zc, j);
  for (int j = 0; j < PLB; j++) x[o + j] = rabc(t, v, pa, pb, pc, r + o + j, PLB - j);
  E m[2] = {pa[0], pb[0]};
  if (fcheat == fround++) m[0] += E(1);
  E c1 = t.send(m, 2), ct[3] = {c1, c1 * c1, E(1)}, bq, wo;
  eql(x + o, PLB, wp);
  eql(x + n, 6, ez);
  for (int k = 0; k < 128; k++) {
    if (!B0[k].z()) bq += wp[k] * B0[k];
    if (k < 80) wo += wp[k];
  }
  v += m[0] * m[1] + ct[0] * m[0] + ct[1] * (m[1] + bq);
  // weights on the table; rider
  memset(Om, 0, sizeof Om);
  vector<E> cx_(NSL * 16);
  E *O_ = (E *)Om, ws[3][64];
  for (size_t k = 0; k < TE.size(); k++) {
    Te &e = TE[k];
    if (e.w < 0) continue;
    E y = ct[e.t] * wp[16 * e.q + e.lam] * ck[k] * rf[e.rf];
    if (e.vw) Om[e.w - AX][e.j] += y;
    else if (e.j == 255) cx_[e.w] += y;
    else
      for (int z = 0; z < 64; z++) Om[e.w - AX][z] += ek(y, bm(e.j) & 1ull << z);
  }
  for (int k = 0; k < NAX; k++)
    if (!cx_[AX + k].z())
      for (int z = 0; z < 64; z++) Om[k][z] += ek(cx_[AX + k], 1ull << z);
  for (int z = 0; z < 64; z++) {
    E y = z % 32 < 31 ? ez[z + 1] : E();
    ws[0][z] = ez[z] + y;
    ws[1][z] = ct[0] * y;
    ws[2][z] = ct[1] * y;
  }
  {
    EV q[3][LV];
    for (int j = 0; j < 192; j++) put(q[j / 64], j % 64, ws[j / 64][j % 64]);
    for (int i = 0; i < NAD / 2; i++) {
      if (!adder(2 * i)) continue;
      EV c = bc(wp[bpl(i)]), y[3][LV];
      for (int j = 0; j < 3 * LV; j++) y[j / LV][j % LV] = vmul(c, q[j / LV][j % LV]);
      for (int z = 0; z < 64; z++) {
        E k = get(y[0], z), a = get(y[1], z), b = get(y[2], z);
        auto &d = blake.a[2 * i + z / 32];
        O_[32 * H0 + 64 * i + z] += k + a + b;
        if (d.p >= 0) O_[32 * d.p + z % 32] += k + b;
        if (d.q >= 0) O_[32 * d.q + z % 32] += k + a;
      }
    }
  }
  for (int k = 228; k--;) {
    auto &q = blake.n[k];
    for (int z = 0; z < 32; z++) {
      E y = O_[32 * (2 * NAX + k) + z];
      O_[32 * q.x + (z + q.r & 31)] += y;
      O_[32 * q.y + (z + q.r & 31)] += y;
    }
  }
  for (int j = 0; j < 512; j++) {
    E y = wp[248 + j / 64] * ez[j % 64], a = y * ct[0], b = y * ct[1];
    O_[64 * (wBW - AX) + j] += y;
    if (j & 255) O_[64 * (wBW - AX) + j - 1] += a + b;
    (j < 256 ? O_[64 * (4) + j] : O_[64 * (0) + j - 256]) += a;
    (j < 256 ? O_[64 * (0) + j] : O_[64 * (4) + j]) += b + y;
  }
  vector<E> rho[4];
  static lf::WB wb;
  if (N) {
    wb.mk(NAX, O_);
    long of[NAX];
    for (int k = 0; k < NAX; k++) of[k] = (long)k * U;
    for (int s = 0; s < J; s++) rho[s].resize(u[s]);
    int c = (u[0] + wb.N - 1) / wb.N;
    PS_ for (int q = 0; q < J * c; q++) {
      int s = q / c, i = q % c * wb.N, l = std::min<int>(wb.N, u[s] - i);
      EV y[48 / VW];
      if (l > 0) wb.run(y, &W[(size_t)s * NAX * U + i], of, NAX, l);
      for (int j = 0; j < l; j++) rho[s][i + j] = get(y, j);
    }
  }
  {
    EV c[AX / VW];
    for (int k = 0; k < AX; k++) put(c, k, cx_[k]);
    PS_ for (int m = 0; m < N; m++) {
      AC s = {};
      for (int k = 0; k < AX / VW; k++) {
        VV y;
        memcpy(&y, R[m].w + k * VW, 8 * VW);
        mack(s, c[k], y);
      }
      rho[ls(m)][li(m)] += hs(s);
    }
  }
  E wl[25], rI[32];
  for (int h = 0; h < 4; h++) wl[h] = ct[1] * wo * ka[h];
  auto pos = [&](int b) { return b < 4 ? 2 + b : b < 4 + LJ ? LR + b : 2 + b - LJ; };
  rI[0] = x[o];
  rI[1] = x[o + 1];
  rI[LR + 2] = x[o + 2];
  rI[LR + 3] = x[o + 3];
  for (int b = 0; b < o; b++) rI[pos(b)] = x[b];
  lap(2);
  vn<u64>().swap(W);
  vn<u64>().swap(Ou);
  for (int s = 0; s < J; s++) In[s].resize((size_t)NC * u[s] * 25 + 8);
  PS_ for (int m = 0; m < N; m++) for (int a = 0; a < NC; a++) {
    u64 *q = &In[ls(m)][((size_t)a * u[ls(m)] + li(m)) * 25];
    U_ for (int l = 0; l < 25; l++) q[l] = l > 20 || a > DEP ? 0 : R[m].w[in_src(a, l)];
  }
  lap(0);
  LayIn lq = {J, LJ, 4, LR, NC};
  for (int s = 0; s < J; s++) lq.u[s] = u[s], lq.In[s] = In[s].data(), lq.rho[s] = rho[s].data();
  static LayOut lo;
  lay_prove(t, lq, rI, wl, v, lo);
  for (auto &q : In) vn<u64>().swap(q);
  lap(3);
  for (int b = 0; b < o; b++) x[b] = rI[pos(b)];
  fold();
  E rl[4] = {rI[0], rI[1], rI[LR + 2], rI[LR + 3]}, el[16];
  eql(rl, 4, el);
  vector<EV> O(32768 / VW), Q(32768 / VW), UV(NV), XZ(LV);
  for (int j = 0; j < 1600; j++) put(&UV[0], j, lo.Uin[j]);
  for (int z = 0; z < 64; z++) put(&XZ[0], z, E(1ull << z));
  for (int k = 0; k < AX; k++) {
    EV c = bc(cx_[k]);
    for (int j = 0; j < LV; j++) O[LV * k + j] = vmul(c, XZ[j]);
  }
  for (int j = 0; j < 64 * NAX; j++) put(&O[0], 64 * AX + j, O_[j]), put(&Q[0], 64 * AX + j, S[j]);
  for (int a = 0; a < NC; a++)
    for (int l = 0; l < 21; l++) {
      int k = in_src(a, l);
      if (k < 0) continue;
      EV c = bc(el[a]);
      for (int j = 0; j < LV; j++) O[LV * k + j] = O[LV * k + j] ^ vmul(c, UV[LV * l + j]);
      if (k < AX)
        for (int z = 0; z < 64; z++) put(&Q[0], 64 * k + z, lo.Sin[1600 * a + 64 * l + z]);
    }
  E pt[15], Sw[8];
  for (int b = 14; b >= 0; b--) {
    int m = 1 << b;
    E h[2];
    if (b == 2)
      for (int j = 0; j < 8; j++) O_[j] = get(&O[0], j), Sw[j] = get(&Q[0], j);
    if (b > 2) {
      m /= VW;
      X6 s0 = {}, s2 = {};
      if (N)
        for (int k = 0; k < m; k++) ms6(s0, x6(O[k]), x6(Q[k])), ms6(s2, x6(O[k] ^ O[k + m]), x6(Q[k] ^ Q[k + m]));
      h[0] = hs(ac6(s0));
      h[1] = hs(ac6(s2));
    } else
      for (int k = 0; k < m; k++) h[0] += O_[k] * Sw[k], h[1] += (O_[k] + O_[k + m]) * (Sw[k] + Sw[k + m]);
    if (fcheat == fround++) h[0] += E(1);
    E y = pt[b] = t.send(h, 2);
    v = h[0] + y * (v + h[1]) + y * y * h[1];
    EV Y = bc(y);
    for (int k = 0; k < m; k++)
      if (b > 2) O[k] = O[k] ^ vmul(O[k] ^ O[k + m], Y), Q[k] = Q[k] ^ vmul(Q[k] ^ Q[k + m], Y);
      else O_[k] += y * (O_[k] + O_[k + m]), Sw[k] += y * (Sw[k] + Sw[k + m]);
  }
  if (fixw) Sw[0] = v * inv(O_[0]);
  if (!quiet && !(v == O_[0] * Sw[0])) fputs("front: end check fails\n", stderr);
  t.raw(Sw[0].a, 3);
  lap(4);
  E pq[40];
  memcpy(pq, pt, 240);
  memcpy(pq + 10, rI + LR + 4, 24 * LJ);
  memcpy(pq + 10 + LJ, pt + 10, 120);
  memcpy(pq + 15 + LJ, rI + 2, 24 * LR);
  int ok = PC.open(t, pq);
  lap(5);
  return ok;
}
