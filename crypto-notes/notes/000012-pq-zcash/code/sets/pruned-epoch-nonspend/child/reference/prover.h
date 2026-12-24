// prover.h: child prover. Row n sits in lane s = n>>4 & (J-1), i = n&15 | n>>(4+LJ)<<4
#pragma once
#include "relation.h"
#include "layers.h"
#include "commit.h"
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
static int child_prove(Tr &t, const Fmt &f, const Shape &sh, const St &st, const vector<Rw> &R) {
  double t0 = now();
  auto lap = [&](int i) {
    double q = now();
    tmf[i] += q - t0;
    t0 = q;
  };
  fround = 0;
  int J = f.J, LR = f.LR, LJ = f.LJ, o = LR + LJ, n = o + 8, N = R.size(), u[4] = {}, U = 16, GB = N > 64 ? 6 : 4,
      M = N + (1 << GB) - 1 & -(1 << GB), ln = GB;
  if (N & 15 || J != 1 << LJ || N > J << LR) abort();
  while (1 << ln < M) ln++;
  for (int b = 0; b < N / 16; b++) u[b % J] += 16;
  while (U < u[0]) U *= 2;
  static vector<Te> TE = terms();
  const u64 *sw = (const u64 *)&st;
  auto ls = [&](int m) { return m >> 4 & J - 1; };
  auto li = [&](int m) { return m & 15 | m >> 4 + LJ << 4; };
  vector<u64> W((size_t)J * 16 * NSL * U), In[4], Ou((size_t)N * 64);
  for (int m = 0; m < N; m += 8)
    for (int k = 0; k < NSL * 16; k++) {
      u64 *p = &W[((size_t)(ls(m) * 16 + k % 16) * NSL + k / 16) * U + li(m)];
      for (int e = 0; e < 8; e++) p[e] = R[m + e].w[k];
    }
  for (int s = 0; s < J; s++) In[s].assign((size_t)NC * u[s] * 25 + 8, 0);
  for (int m = 0; m < N; m += 8)
    for (int a = 0; a < NC; a++) {
      V8 y[25] = {};
      int s = ls(m);
      for (int l = 0; l < 21; l++) {
        int k = in_src(a, l);
        if (k >= 0)
          for (int e = 0; e < 8; e++) In[s][((size_t)a * u[s] + li(m) + e) * 25 + l] = y[l][e] = R[m + e].w[k];
      }
      kp(y);
      for (int e = 0; e < 32; e++) Ou[(size_t)(m + e / 4) * 64 + 4 * a + e % 4] = y[e % 4][e / 4];
    }
  u64 o0[25] = {};
  kp(o0);
  lap(0);
  Pcs PC(f, sh);
  {
    u64 z[NST + 1];
    memcpy(z, sw, 8 * NST);
    z[NST] = Pcs::maskword(f, u);
    t.raw(z + NST, 1);
    t.absorb(z, NST + 1);
  }
  PC.commit(t, W.data(), u);
  E p(t.o[4], t.o[5], t.o[6]);
  lap(1);
  E r[40], x[40], ka[9], wp[256], ez[64], qv[20], qi[20], v, P(1);
  r[0] = p;
  for (int b = 1; b <= n; b++) r[b] = r[b - 1] * r[b - 1];
  kaps(r[n], ka);
  static E RZ[6];
  if (RZ[0].z())
    for (int b = 0; b < 6; b++) RZ[b] = rzc(b);
  memcpy(r + n, RZ, 144);
  eql(r + o, 8, wp);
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
  enum { VB = 8192 / VW };
  E B0[128], K0 = k4(o0);
  vector<E> cw(TE.size()), ck(TE.size());
  for (size_t k = 0; k < TE.size(); k++) {
    Te &e = TE[k];
    ck[k] = ek(ka[e.ka], e.co);
    cw[k] = wp[16 * e.q + e.lam] * ck[k];
    if (e.w < 0) B0[16 * e.q + e.lam] += ek(ck[k], e.w == -1 ? 1 : sw[-2 - e.w]);
  }
  vector<EV> A((size_t)M * VP), B(A.size()), GA, GB_, Z0(VP);
  vector<E> C(M), X(2 * M), PT(2 << ln), ei(1 << ln), K4((size_t)16 * N);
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
  vector<VV> ga((size_t)M * 256 / VW);
  EV wz[128 / VW];
  for (int k = 0; k < 128; k++) put(wz, k, wp[128 + k] * ez[0]);
  for (int m = 0; m < M; m++) {
    if (m >= N) {
      memcpy(&B[(size_t)m * VP], &Z0[0], sizeof(EV) * VP);
      continue;
    }
    const u64 *w = R[m].w;
    E a[128], b[128];
    for (int k = 0; k < 16; k++) K4[16 * m + k] = k4(&Ou[64 * m + 4 * k]);
    for (int k = 0; k < 128; k++) b[k] = k < 80 ? B0[k] + K4[16 * m + k % 16] : B0[k];
    for (size_t k = 0; k < TE.size(); k++) {
      Te &e = TE[k];
      if (e.w < 0) continue;
      u64 y = e.vw ? w[e.w] >> e.j & 1 : w[e.w] & bm(e.j);
      if (!y) continue;
      int q = 16 * e.q + e.lam;
      if (e.t == 2) (e.rf ? X[2 * m + e.rf - 1] : C[m]) += e.vw ? cw[k] : ek(cw[k], y);
      else if (!e.t) a[q] = cw[k];
      else if (e.ka < 3) b[q].a[e.ka] ^= y;
      else b[q] += ek(ka[e.ka], y);
    }
    for (int k = 0; k < 128; k++)
      if (ix[k] >= 0) put(&A[(size_t)m * VP], ix[k], a[k]), put(&B[(size_t)m * VP], ix[k], b[k]);
    VV c[128 / VW];
    u64 *g = (u64 *)&ga[(size_t)m * 256 / VW];
    bitrows(R[m], g, g + 128, (u64 *)c);
    AC s = {};
    for (int k = 0; k < 128 / VW; k++) mack(s, wz[k], c[k]);
    C[m] += hs(s);
  }
  {
    vector<AC> s(n3);
    vector<VV> y(2 * n3);
    int src[729];
    for (int j = 0; j < n3; j++) {
      int d = 0, z = 0;
      for (int b = 0, q = j, w = 1; b < GB; b++, q /= 3, w *= 3)
        if (q % 3 == 2 && !d) d = w;
        else z |= (q % 3 & 1) << b;
      src[j] = d ? -d : z;
    }
    for (int g = 0; g < M >> GB; g++) {
      memset(&s[0], 0, sizeof(AC) * n3);
      for (int k = 0; k < 128 / VW; k++)
        for (int j = 0; j < n3; j++) {
          int d = src[j];
          for (int h = 0; h < 2; h++)
            y[2 * j + h] = d < 0 ? y[2 * (j + d) + h] ^ y[2 * (j + 2 * d) + h] : ga[(((size_t)g << GB) + d) * 256 / VW + 128 / VW * h + k];
          mack(s[j], wz[k], y[2 * j] & y[2 * j + 1]);
        }
      for (int j = 0; j < n3; j++) G[(size_t)n3 * g + j] = hs(s[j]);
    }
  }
  static WA wa;
  for (int b = 0, cn = M; b < o; b++, cn /= 2) {
    E sc(1), h0, h2;
    int k = std::max(ln - b - 1, 0);
    for (int j = b + 1 + k; j < o; j++) sc = sc * (r[j] + E(1));
    eql(r + b + 1, k, ei.data(), sc);
    if (b >= ln) PT.resize(4), PT[2] = PT[0] + P * qi[b], PT[3] = PT[1] * qi[b];
    if (b == GB && cn) {
      E e[64];
      eql(x, GB, e);
      wa.mk(e, 1 << GB);
      GA.resize((size_t)cn * VB);
      GB_.resize(GA.size());
      EV wq[LV];
      for (int z = 0; z < 64; z++) put(wq, z, ez[z]);
      for (int a = 0; a < 256; a++) {
        EV y[LV];
        if (a < 128)
          for (int j = 0; j < LV; j++) y[j] = vmul(wq[j], bc(wp[128 + a]));
        for (int g = 0; g < cn; g++) {
          E q[64];
          wa.run((u64 *)&ga[0] + ((size_t)g << GB) * 256 + a, 256, q);
          EV *d = &(a < 128 ? GA : GB_)[(size_t)g * VB + a % 128 * LV];
          for (int z = 0; z < 64; z++) put(d, z, q[z]);
          if (a < 128)
            for (int j = 0; j < LV; j++) d[j] = vmul(d[j], y[j]);
        }
      }
      vector<VV>().swap(ga);
    }
    if (cn & 1) {
      cn++;
      A.resize(cn * VP);
      B.insert(B.end(), Z0.begin(), Z0.end());
      C.resize(cn);
      X.resize(2 * cn);
      GA.resize((size_t)cn * VB);
      GB_.resize((size_t)cn * VB);
    }
    for (int i = 0; i < cn / 2; i++) {
      E y0 = C[2 * i], y2;
      for (int j = 4 * i; j < 4 * i + 2; j++) y0 += X[j] * PT[j], y2 += (X[j] + X[j + 2]) * (PT[j] + PT[j + 2]);
      AC s0 = {}, s2 = {};
      auto pv = [&](EV *a, EV *c, int m) {
        for (int j = 0; j < m; j++) macs(s0, a[j], c[j]), macs(s2, a[j] ^ a[j + m], c[j] ^ c[j + m]);
      };
      pv(&A[(size_t)2 * i * VP], &B[(size_t)2 * i * VP], VP);
      if (b >= GB) pv(&GA[(size_t)2 * i * VB], &GB_[(size_t)2 * i * VB], VB);
      else {
        long q = (long)(i >> GB - b - 1) * n3;
        for (int j = 0, w = 3; j < GB - b - 1; j++, w *= 3) q += (i >> j & 1) * w;
        y0 += G[q];
        y2 += G[q + 2];
      }
      h0 += ei[i] * (y0 + hs(s0));
      h2 += ei[i] * (y2 + hs(s2));
    }
    E y = x[b] = e2(t, v, r[b], (v + h0) * (qi[b] + E(1)) + h2, h2);
    P = P * (y + E(1)) * qv[b];
    auto fo = [&](vector<E> &T, int m) {
      long c = T.size() / m / 2;
      for (long i = 0; i < c; i++)
        for (int j = 0; j < m; j++) T[i * m + j] = T[2 * i * m + j] + y * (T[2 * i * m + j] + T[2 * i * m + m + j]);
      T.resize(c * m);
    };
    auto fv = [&](vector<EV> &T, int m) {
      long c = T.size() / m / 2;
      EV Y = bc(y);
      for (long i = 0; i < c; i++)
        for (int j = 0; j < m; j++) T[i * m + j] = T[2 * i * m + j] ^ vmul(T[2 * i * m + j] ^ T[2 * i * m + m + j], Y);
      T.resize(c * m);
    };
    fo(PT, 2);
    fo(C, 1);
    fo(X, 2);
    fv(A, VP);
    fv(B, VP);
    if (b >= GB) fv(GA, VB), fv(GB_, VB);
    else {
      E y2 = y * y + y;
      for (size_t j = 0; j < G.size() / 3; j++) G[j] = G[3 * j] + y * (G[3 * j] + G[3 * j + 1]) + y2 * G[3 * j + 2];
      G.resize(G.size() / 3);
      n3 /= 3;
    }
  }
  // rows are folded: values by place, then z, lam, q
  static E Sx[NN / 2 + 1][64], Om[NN / 2 + 1][64];
  auto fold = [&] {
    memset(Sx, 0, sizeof Sx);
    E sc(1);
    for (int j = ln; j < o; j++) sc = sc * (x[j] + E(1));
    eql(x, ln, ei.data(), sc);
    vector<E> y(U);
    for (int s = 0; s < J; s++)
      if (u[s]) {
        for (int m = 0; m < N; m++)
          if (ls(m) == s) y[li(m)] = ei[m];
        wa.mk(y.data(), u[s]);
        for (int k = 0; k < NAX; k++) wa.run(&W[((size_t)(s * 16 + k % 16) * NSL + XA + k / 16) * U], 1, Sx[k]);
      }
  };
  fold();
  vector<E> za(8192), zb(8192), zc(8192), pa(256), pb(256), pc(256), Wx(AX);
  E rf[3] = {E(1), PT[0], PT[1]}, *S = Sx[0], zz[32];
  {
    vector<AC> s(AX / VW);
    for (int k = 0; k < 80; k++) pb[k] = K0;
    for (int m = 0; m < N; m++) {
      EV c = bc(ei[m]);
      for (int k = 0; k < AX / VW; k++) {
        VV y;
        memcpy(&y, R[m].w + k * VW, 8 * VW);
        U_ for (int j = 0; j < 3; j++) s[k].e[j] ^= CLM(c.a[j], y, 0), s[k].o[j] ^= CLM(c.a[j], y, 0x11);
      }
      for (int k = 0; k < 16; k++) pb[k] += ei[m] * (K4[16 * m + k] + K0);
    }
    for (int k = 0; k < AX; k++) {
      EV q = red(s[k / VW]);
      Wx[k] = get(&q, k % VW);
    }
    for (int k = 127; k >= 0; k--) pb[k] = B0[k] + (k < 80 ? pb[k % 16] : E());
  }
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
  for (int i = 0; i < 240; i++) {
    E *s = S + 32 * (H0 + i), *p = blake.a[i].p < 0 ? zz : S + 32 * blake.a[i].p, *q = blake.a[i].q < 0 ? zz : S + 32 * blake.a[i].q;
    for (int z = 0; z < 32; z++) {
      E k = s[z] + p[z] + q[z];
      zc[32 * i + z] += k;
      if (z < 31) za[32 * i + z + 1] = k + p[z], zb[32 * i + z + 1] = k + q[z], zc[32 * i + z + 1] = k;
    }
  }
  for (int j = 0; j < 512; j++) {
    E D = Sx[wBW - AX][j], k = j & 255 ? Sx[wBW - AX][j - 1] : E(), y = j < 256 ? Sx[0][j] : Sx[4][j];
    za[7680 + j] = (j < 256 ? Sx[4][j] : Sx[0][j - 256]) + k;
    zb[7680 + j] = y + k;
    zc[7680 + j] = y + D;
  }
  E rr[13];
  memcpy(rr, r + n, 144);
  memcpy(rr + 6, r + o, 168);
  for (int j = 0; j < 6; j++) x[n + j] = rabc(t, v, za, zb, zc, rr + j, 13 - j, r[n - 1]);
  for (int j = 0; j < 128; j++) pa[128 + j] = za[j], pb[128 + j] = zb[j], pc[128 + j] = zc[j];
  for (int j = 0; j < 8; j++) x[o + j] = rabc(t, v, pa, pb, pc, r + o + j, 8 - j);
  E m[2] = {pa[0], pb[0]};
  if (fcheat == fround++) m[0] += E(1);
  E c1 = t.send(m, 2), ct[3] = {c1, c1 * c1, E(1)}, bq, wo;
  eql(x + o, 8, wp);
  eql(x + n, 6, ez);
  for (int k = 0; k < 128; k++) {
    if (!B0[k].z()) bq += wp[k] * B0[k];
    if (k < 80) wo += wp[k];
  }
  v += m[0] * m[1] + ct[0] * m[0] + ct[1] * (m[1] + bq);
  // weights on the table; rider
  memset(Om, 0, sizeof Om);
  vector<E> cx_(NSL * 16);
  E *O_ = Om[0], ws[3][64];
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
    for (int j = 0; j < 192; j++) put(q[0], j, ws[0][j]);
    for (int i = 0; i < 120; i++) {
      EV c = bc(wp[128 + i]), y[3][LV];
      for (int j = 0; j < 3 * LV; j++) y[0][j] = vmul(c, q[0][j]);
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
    Om[wBW - AX][j] += y;
    if (j & 255) Om[wBW - AX][j - 1] += a + b;
    (j < 256 ? Om[4][j] : Om[0][j - 256]) += a;
    (j < 256 ? Om[0][j] : Om[4][j]) += b + y;
  }
  vector<E> rho[4], ro(N);
  if (N) wsum(R[0].w + AX, NSL * 16, 1, N, NAX, O_, ro.data());
  {
    EV c[AX / VW];
    for (int k = 0; k < AX; k++) put(c, k, cx_[k]);
    for (int s = 0; s < J; s++) rho[s].resize(u[s]);
    for (int m = 0; m < N; m++) {
      AC s = {};
      for (int k = 0; k < AX / VW; k++) {
        VV y;
        memcpy(&y, R[m].w + k * VW, 8 * VW);
        mack(s, c[k], y);
      }
      rho[ls(m)][li(m)] = ro[m] + hs(s);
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
  LayIn lq = {J, LJ, 4, LR, NC};
  for (int s = 0; s < J; s++) lq.u[s] = u[s], lq.In[s] = In[s].data(), lq.rho[s] = rho[s].data();
  static LayOut lo;
  lay_prove(t, lq, rI, wl, v, lo);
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
      AC s0 = {}, s2 = {};
      for (int k = 0; k < m; k++) macs(s0, O[k], Q[k]), macs(s2, O[k] ^ O[k + m], Q[k] ^ Q[k + m]);
      h[0] = hs(s0);
      h[1] = hs(s2);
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
