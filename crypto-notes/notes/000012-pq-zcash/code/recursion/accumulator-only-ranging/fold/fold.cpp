// The prover of the fold, a chain of honest steps with timings, and tests that tamper with a step. See ../README.md.
#include "relation.h"
static double TM[13];
static const char *NM[] = {"digits+quot", "commit", "packG+D", "weights", "contract", "range123", "rounds",
                           "tail",        "V(B)",   "gf2",     "fold",    "r4",       "setlin"};
static int att = 0, tries;
static int lieK, lieG; // for so many rounds, the prover fits its message to the verifier's running claim
#define TK(i)                                                                                                          \
  {                                                                                                                    \
    double n_ = now();                                                                                                 \
    TM[i] += n_ - t0;                                                                                                  \
    t0 = n_;                                                                                                           \
  }
// 2^36 = 347 mod q, so the result is u + 347 mod q, and a page in base 8 packs it as it packs u.
static u64 unreduced(u64 u) {
  return u + (1ULL << 36) + (u > Q / 2 || (u + 4 * ((1ULL << 36) / 7)) >> 36 ? Q : 2 * Q);
}
static void prove(Obj &o, const Obj *const *ch, i8 *const *fresh, const Set *const *st) {
  static vector<i8 *> zc;
  if (zc.empty())
    for (int i = 0; i < 5 * AR; i++) zc.push_back(al<i8>(CS));
  double t0 = now();
  Pub &p = o.p;
  const Pub *cp[AR];
  vector<i8 *> s(zc), nw(zc);
  for (int I = 0; I < AR; I++) {
    cp[I] = &ch[I]->p;
    digits(ch[I]->z, &zc[5 * I]);
    vector<u64> rem((KA + 4) * D), q(rem);
    cmul(*ch[I], rem.data(), q.data());
    for (int r = 0; r < KA + 4; r++) pack(fresh, (I * (KA + 4) + r) * 18, &q[r * D], 1);
  }
  if (NAME)
    for (int i = 0; i < J; i++) {
      const Set *x = (att == 12 || att == 20) && !i ? st[1] : st[i];
      for (int r = 0; r < 2 * KA; r++) pack(fresh, NR0 + i * NRS + r * 18, &x->C[r * D], 1);
      if (att == 13 || (att == 20 && !i)) x = st[1];
      for (int r = 0; r < 2; r++) pack(fresh, NR0 + i * NRS + (2 * KA + r) * 18, &x->P[r * D], 1);
    }
  if (att == 14) {
    i8 *x = fresh[0] + NR0;
    int i = 0;
    while (!(x[i] == -1 && x[i + 1] > -1 && i % 18 < 17)) i += i % 18 > 15 ? NS - i % 18 : 1;
    x[i] = 3;
    x[i + 1]--;
  }
  if (att == 1) {
    for (size_t i = 0;; i++)
      if (zc[0][i] == -1 && zc[1][i] > -1) {
        zc[0][i] = 3;
        zc[1][i]--;
        break;
      }
  }
  if (att == 2 || att == 26) fresh[1][77] = -2;
  if (att == 3) fresh[0][3] = 1 - fresh[0][3];
  for (int i = 0; i < FQ + KB; i++) nw.push_back(fresh[i]);
  for (int i = 0; i < FQ; i++) s.push_back(fresh[i]);
  for (int I = 0; I < AR; I++)
    for (auto x : ch[I]->Gc) s.push_back(x);
  for (int i = 0; i < 2 * J; i++) s.push_back(st[i / 2]->col[i & 1]);
  for (int i = 0; i < KB; i++) s.push_back(fresh[FQ + i]);
  TK(0)
  vector<u64> C(nw.size() * KA * D);
  commit(nw.data(), nw.size(), C.data());
  const int E = KA * D;
  memcpy(&o.C[0], &C[0], 8 * kQ * E);
  for (int I = 0; I < AR; I++) memcpy(&o.C[(oP + I * gn) * E], cp[I]->Dc.data(), 8 * gn * E);
  for (int i = 0; i < J; i++) memcpy(&o.C[(oS + 2 * i) * E], st[i]->C.data(), 16 * E);
  memcpy(&o.C[kL * E], &C[kQ * E], 8 * KB * E);
  if (HND) memcpy(&o.C[kk * E], o.hs->C.data(), 16 * E);
  if (att == 8 && J) o.C[oS * E + 5] ^= 1;
  if (att == 15 || att == 16) o.C[oP * E + 9] ^= 1;
  if (att == 21) o.C[kk * E + 5] ^= 1;
  TK(1)
  if (att == 27) o.C[kL * E] = md(o.C[kL * E] - 347);
  mkD(o, 0, p.Dc.data());
  if (att == 27) o.C[kL * E] = unreduced(o.C[kL * E]);
  TK(2)
  Tr t;
  start(t, p, cp);
  auto xp = pows(p.xi);
  p.rhs = p.dv = K();
  for (int i = 0; i < kL; i++)
    if (cls(i))
      for (int r = 0; r < KA; r++) {
        K x = cw(p, i, r) * evp(&o.C[i * E + r * D], xp.data());
        if (cls(i) == 1) p.rhs = p.rhs + x;
        else p.dv = p.dv + x;
      }
  if (att == 16) p.dv = p.dv + cw(p, oP, 0) * xp[9] * K((i64)cp[0]->Dc[9] - (i64)o.C[oP * E + 9]);
  if (att == 20)
    for (int r = 0; r < 2 * KA; r++)
      p.rhs = p.rhs + p.a2[r] * (evp(&st[1]->C[r * D], xp.data()) - evp(&st[0]->C[r * D], xp.data()));
  TK(3)
  const int N8 = NJ / 8;
  static W *PP = al<W>(2 * N8), *YY = al<W>(2 * N8 * (J + 1)), *SA0 = al<W>(2 * N8 * (NP + 1)),
           *SL0 = al<W>(2 * N8 * (NP + 1));
  K ka[2 * NP + 1][8], kl[2 * NP + 1][8];
  if (J) {
    EE Z = ptab(p.ze, PP, PP + N8);
    for (int i = 0; i < J; i++) {
      W *y = YY + 2 * N8 * i;
      ycomb(*st[i], p.ze, Z, y, y + N8);
      p.vn[i] = edot(PP, PP + N8, y, y + N8);
    }
    if (att == 7) p.vn[0].b.a[2] ^= 1;
    if (att == 10 && MODE == 2) p.vn[2] = (reading(p.vn[0], p.ze) * reading(p.vn[1], p.ze) - ONE) * inv(p.ze);
    if (HND) p.vo = att == 22 ? horner(o.hs->f, p.ze) : (output(p) - ONE) * inv(p.ze);
  }
  TK(12)
  abv(t, p);
  vector<Term> T;
  Pt pt[NP + 1];
  K cl = terms(t, p, cp, T, pt);
  K tj[LN], tt[14], pref = t.k();
  for (auto &x : tj) x = t.k();
  for (auto &x : tt) x = t.k();
  TK(3)
  int nt = 0;
  for (auto &x : T) nt += x.n;
  int m2 = (nt + 7) / 8, M = kQ * D, m = (M + 7) / 8;
  static W *TA = al<W>(NJ * m2), *TL = al<W>(NJ * m2), *tmp = al<W>(NJ / 8), *A = al<W>((size_t)NJ / 16 * m),
           *lw = al<W>(m);
  {
    int u = 0;
    for (auto &x : T)
      for (int i = 0; i < x.n; i++, u++) {
        contract(s[x.c0 + i], x.cf.data(), tmp);
        for (int j = 0; j < NJ; j++) {
          int ps = (j & 1) << (LN - 1) | (j >> 1 & 1) << (LN - 2) | (j >> 2 & 1) << (LN - 3) | j >> 3;
          W &a = TA[ps * m2 + u / 8], &b = TL[ps * m2 + u / 8];
          for (int l = 0; l < 4; l++) {
            a.a[l][u % 8] = tmp[j / 8].a[l][j % 8];
            b.a[l][u % 8] = cen(x.lam[(size_t)i * NJ + j].a[l]);
          }
        }
      }
  }
  TK(4)
  for (int u = 0; u < NP; u++) {
    Pt &x = pt[u];
    W *SA = SA0 + 2 * N8 * u, *SL = SL0 + 2 * N8 * u;
    if (u) {
      EE Z = ptab(x.z, PP, PP + N8);
      ycomb(*st[u - 1], x.z, Z, SA, SA + N8);
    } else {
      W mu[J + 1];
      for (int i = 0; i < J; i++) mu[i] = bc(x.mu[i]);
      for (int j = 0; j < 2 * N8; j++) {
        W a = YY[j] * mu[0];
        for (int i = 1; i < J; i++) a = a + YY[2 * N8 * i + j] * mu[i];
        SA[j] = rd(a);
      }
    }
    W a = bc(x.t0), b = bc(x.t1), c = bc(mult(x.t0));
    for (int j = 0; j < N8; j++) {
      SL[j] = rd(PP[j] * a + PP[j + N8] * b);
      SL[j + N8] = rd(PP[j + N8] * c + PP[j] * b);
    }
  }
  TK(12)
  G sg[LN], mu[AR + 1], wb[KB];
  for (auto &x : sg) x = t.g();
  for (auto &x : wb) x = t.g();
  static vector<G> par((size_t)kk * NJ);
  for (int i = 0; i < kk; i++) parity(s[i], &par[(size_t)i * NJ]);
  vector<G> ga[AR + 1], gb[AR + 1];
  ga[AR].resize(NJ);
  for (int j = 0; j < NJ; j++) {
    u64 w[7] = {0};
    for (int i = 0; i < KB; i++) gmac(w, wb[i], par[(size_t)(kL + i) * NJ + j]);
    ga[AR][j] = gred(w);
  }
  gb[AR] = eqg(sg, LN);
  p.app = dotg(ga[AR].data(), gb[AR].data());
  if (att == 4) p.app.a[0] ^= 1;
  t.ab(&p.app, 24);
  for (auto &x : mu) x = t.g();
  for (int I = 0; I < AR; I++) {
    ga[I].assign(&par[5 * I * NJ], &par[5 * I * NJ] + NJ);
    gb[I] = eqg(cp[I]->rho, LN);
  }
  G gc = mu[AR] * p.app;
  for (int I = 0; I < AR; I++) gc = gc + mu[I] * (cp[I]->ys + gones());
  TK(9)
  // histogram of 8-digit patterns
  static uint16_t *ix = al<uint16_t>((size_t)NJ / 8 * m * 8 + 64);
  static __m256i *H = al<__m256i>(65536);
  static W *HW = al<W>(8192);
  static double *val = al<double>(65536 * 4);
  memset(H, 0, 65536 * 32);
  auto eo = eqt(tt, 14);
  for (int i = 0; i < M; i++) put(lw, i, eo[i / D * 256 + i % D]);
  auto e3 = eqt(tj + 3, LN - 3);
  static i8 *zr = al<i8>(NJ);
  for (int i = 0; i < m; i += 4)
    for (int jb = 0; jb < NJ / 8; jb += 8)
      for (int l = 0; l < 32 && i * 8 + l < m * 8; l++) {
        int e = i * 8 + l;
        const u64 *x = (u64 *)(e < M ? s[e / D] + e % D * NS : zr);
        for (int j = jb; j < jb + 8; j++)
          ix[(size_t)j * m * 8 + e] = _pext_u64((x[j] & 0x0303030303030303) + 0x0101010101010101, 0x0303030303030303);
      }
  for (int j = 0; j < NJ / 8; j++) {
    W e = bc(e3[j]);
    for (int i = 0; i < m; i++) {
      W w = lw[i] * e;
      w = t44(w.a[0], w.a[1], w.a[2], w.a[3]);
      uint16_t *x = ix + ((size_t)j * m + i) * 8;
      for (int l = 0; l < 8; l++) _mm_prefetch((char *)(H + x[l + 32]), _MM_HINT_T0);
      for (int l = 0; l < 4; l++) {
        __m512i a = _mm512_cvtpd_epi64(w.a[l]);
        H[x[l]] += _mm512_castsi512_si256(a);
        H[x[l + 4]] += _mm512_extracti64x4_epi64(a, 1);
      }
    }
  }
  static K h0[256], h1[256];
  for (int i = 0; i < 65536; i++)
    for (int l = 0; l < 4; l++) HW[i / 8].a[l][i % 8] = H[i][l] % (i64)Q;
  {
    W a[32];
    memset(a, 0, sizeof a);
    for (int b = 0; b < 256; b++) {
      W c;
      memset(&c, 0, sizeof c);
      for (int i = 0; i < 32; i++) {
        a[i] = a[i] + HW[b * 32 + i];
        c = c + HW[b * 32 + i];
      }
      h1[b] = hsum(c);
    }
    for (int i = 0; i < 256; i++) h0[i] = get(a, i) * (K(1) - tj[2]) + h1[i] * tj[2];
  }
#ifdef IFMA
  Wi *Ai = (Wi *)A;
  static Wi *li = al<Wi>(m);
#endif
  K rc, v1[16];
  W v2[32], g6[6];
  p.msg.clear();
  p.gm.clear();
  static W *X = al<W>(2048), *X2 = al<W>(2048), *L = al<W>(2048);
  int rows = 0;
  TK(5)
  for (int r = 0; r < LN + 14; r++) {
    K g[5], ln[3], tau = r < LN ? tj[jo(r)] : tt[13 - (r - LN)];
    memset(g6, 0, sizeof g6);
    if (r == 0) {
      K w[16];
      for (int i = 0; i < 256; i++) {
        w[i & 15] = w[i & 15] + h0[i] * (K(1) - tj[1]);
        w[i >> 4] = w[i >> 4] + h0[i] * tj[1];
      }
      W a[2], b[2], c[2];
      for (int i = 0; i < 16; i++) {
        put(a, i, K((i & 3) - 1));
        put(b, i, K((i >> 2) - 1));
        put(c, i, w[i]);
      }
      rng5(a[0], b[0], c[0], g6);
      rng5(a[1], b[1], c[1], g6);
      fin(g6, g);
    } else if (r == 1) {
      W a[32], b[32], c[32];
      for (int i = 0; i < 256; i++) {
        put(a, i, v1[i & 15]);
        put(b, i, v1[i >> 4]);
        put(c, i, h0[i]);
      }
      for (int i = 0; i < 32; i++) rng5(a[i], b[i], c[i], g6);
      fin(g6, g);
    } else if (r == 2) {
      for (int b = 0; b < 256; b++) {
        W y = bc(get(v2, b));
        for (int i = 0; i < 32; i++) rng5(v2[i], y, HW[b * 32 + i], g6);
      }
      fin(g6, g);
    }
#define GA(o) ga8((u8 *)(ix + (o) * 8), (__m256d *)val)
#ifdef IFMA
    else if (r == 3) {
      for (int i = 0; i < m; i++) li[i] = toI(lw[i]);
      iround([&](size_t i) { return toI(GA(i)); }, NJ / 16, m, li, eqt(tj + 3, LN - 4).data(), g);
    } else if (r < LN) {
      rows = NJ >> r;
      iround([&](size_t i) { return Ai[i]; }, rows / 2, m, li, eqt(tj + 3, LN - 1 - r).data(), g);
    }
#endif
    else if (r == 3) {
      auto rw = eqt(tj + 3, LN - 4);
      size_t h = (size_t)NJ / 16 * m;
      for (int j = 0; j < NJ / 16; j++) {
        W q[6];
        memset(q, 0, sizeof q);
        for (int i = 0; i < m; i++) rng5(GA((size_t)j * m + i), GA(h + (size_t)j * m + i), lw[i], q);
        W x = bc(rw[j]);
        for (int i = 0; i < 6; i++) g6[i] = g6[i] + rd(q[i]) * x;
      }
      fin(g6, g);
    } else if (r < LN) {
      rows = NJ >> r;
      rround(A, rows, m, lw, eqt(tj + 3, LN - 1 - r).data(), g);
    } else if (r < LN + 11) {
      rows = 2048 >> (r - LN);
      W w;
      auto e = eqt(tt, 3);
      for (int i = 0; i < 8; i++) put(&w, i, e[i]);
      rround(X, rows, 1, &w, eqt(tt + 3, 10 - (r - LN)).data(), g);
      lround(X2, L, rows / 2, ln);
    } else {
      int h = 4 >> (r - LN - 11);
      auto e = eqt(tt, LN + 13 - r);
      W w, a = X[0], b = L[0], a2 = X2[0];
      memset(&w, 0, sizeof w);
      memset(X, 0, 512);
      memset(X2, 0, 512);
      memset(L, 0, 512);
      for (int i = 0; i < h; i++) {
        put(&w, i, e[i]);
        put(X, i, get(&a, i));
        put(X + 1, i, get(&a, i + h));
        put(X2, i, get(&a2, i));
        put(X2 + 1, i, get(&a2, i + h));
        put(L, i, get(&b, i));
        put(L + 1, i, get(&b, i + h));
      }
      rng5(X[0], X[1], w, g6);
      fin(g6, g);
      lround(X2, L, 1, ln);
      rows = 2;
    }
    if (r < LN) lround(TA, TL, (size_t)(NJ >> (r + 1)) * m2, ln);
    if (NP && r < LN) {
      double t1 = now();
      for (int v = 0; v < 2 * NP; v++) {
        if (r < LN - 3) lround(SA0 + v * N8, SL0 + v * N8, N8 >> (r + 1), ln);
        else {
          if (r == LN - 3)
            for (int i = 0; i < 8; i++) {
              ka[v][i] = get(SA0 + v * N8, i);
              kl[v][i] = get(SL0 + v * N8, i);
            }
          int h = NJ >> (r + 1);
          for (int i = 0; i < h; i++) {
            K a = ka[v][i] * kl[v][i], c = (ka[v][i + h] - ka[v][i]) * (kl[v][i + h] - kl[v][i]);
            ln[0] = ln[0] + a;
            ln[1] = ln[1] + ka[v][i + h] * kl[v][i + h] - a - c;
            ln[2] = ln[2] + c;
          }
        }
      }
      t1 = now() - t1;
      TM[12] += t1;
      t0 += t1;
    }
    g[1] = (rc - (K(1) - tau) * g[0]) * kinv(tau) - g[0] - g[2] - g[3] - g[4];
    K e0 = pref * (K(1) - tau), e1 = pref * (tau + tau - K(1)), mm[6];
    for (int i = 0; i < 5; i++) {
      mm[i] = mm[i] + g[i] * e0;
      mm[i + 1] = g[i] * e1;
    }
    for (int i = 0; i < 3; i++) mm[i] = mm[i] + ln[i];
    if (r < lieK) mm[1] = mm[1] + cl - mm[0] - pev(mm, 6, K(1));
    if (att == 23 && r == 3) mm[5].a[0] += Q;
    p.msg.insert(p.msg.end(), mm, mm + 6);
    t.ab(mm, 192);
    if (r < LN) {
      int h = NJ >> (r + 1);
      G q[3];
      for (int I = 0; I <= AR; I++) {
        u64 a[7] = {0}, b[7] = {0}, c[7] = {0};
        G *x = ga[I].data(), *y = gb[I].data();
        for (int j = 0; j < h; j++) {
          gmac(a, x[j], y[j]);
          gmac(b, x[j + h], y[j + h]);
          gmac(c, x[j] + x[j + h], y[j] + y[j + h]);
        }
        G u = gred(a), w = gred(c);
        q[0] = q[0] + mu[I] * u;
        q[1] = q[1] + mu[I] * (u + w + gred(b));
        q[2] = q[2] + mu[I] * w;
      }
      if (r < lieG) q[1] = q[2] + gc;
      p.gm.insert(p.gm.end(), q, q + 3);
      t.ab(q, 72);
      G z = t.g();
      p.rho[LN - 1 - r] = z;
      gc = q[0] + z * (q[1] + z * q[2]);
      for (int I = 0; I <= AR; I++)
        for (int j = 0; j < h; j++) {
          ga[I][j] = ga[I][j] + z * (ga[I][j] + ga[I][j + h]);
          gb[I][j] = gb[I][j] + z * (gb[I][j] + gb[I][j + h]);
        }
    }
    K x = t.k();
    rc = pev(g, 5, x);
    if (lieK) cl = pev(mm, 6, x);
    pref = pref * eq1(tau, x);
    if (r < LN) {
      p.rj[jo(r)] = x;
      size_t h = (size_t)(NJ >> (r + 1)) * m2;
      bnd(TA, h, x);
      bnd(TL, h, x);
      if (NP) {
        double t1 = now();
        for (int v = 0; v < 2 * NP; v++) {
          if (r < LN - 3) {
            bnd(SA0 + v * N8, N8 >> (r + 1), x);
            bnd(SL0 + v * N8, N8 >> (r + 1), x);
          } else
            for (int i = 0, h = NJ >> (r + 1); i < h; i++) {
              ka[v][i] = ka[v][i] + x * (ka[v][i + h] - ka[v][i]);
              kl[v][i] = kl[v][i] + x * (kl[v][i + h] - kl[v][i]);
            }
        }
        t1 = now() - t1;
        TM[12] += t1;
        t0 += t1;
      }
    } else p.rt[13 - (r - LN)] = x;
    if (r == 0)
      for (int i = 0; i < 16; i++) v1[i] = K((i & 3) - 1) + x * K((i >> 2) - (i & 3));
    else if (r == 1)
      for (int i = 0; i < 256; i++) put(v2, i, v1[i & 15] + x * (v1[i >> 4] - v1[i & 15]));
    else if (r == 2) {
      for (int b = 0; b < 256; b++) {
        K y = get(v2, b), w = y * x;
        y = y - w;
        for (int c = 0; c < 4; c++) {
          val[b * 4 + c] = cen(y.a[c]);
          val[1024 + b * 4 + c] = cen(w.a[c]);
        }
      }
      TK(5)
    }
#ifdef IFMA
    else if (r < LN) {
      Sh y(toI(bc(x)));
      size_t h = (size_t)(NJ >> (r + 1)) * m;
      if (r == 3) {
        for (size_t i = 0; i < h; i++) Ai[i] = ibind(toI(GA(i)), toI(GA(h + i)), y);
        TK(11)
      } else
        for (size_t i = 0; i < h; i++) Ai[i] = ibind(Ai[i], Ai[i + h], y);
      if (r == LN - 1)
        for (int i = 0; i < m; i++)
          for (int c = 0; c < 4; c++) A[i].a[c] = _mm512_cvtepi64_pd(Ai[i].a[c]);
    }
#endif
    else if (r == 3) {
      W y = bc(x);
      size_t h = (size_t)NJ / 16 * m;
      for (size_t i = 0; i < h; i++) {
        W a = GA(i);
        A[i] = rd(a + (GA(h + i) - a) * y);
      }
      TK(11)
    } else if (r < LN) bnd(A, (size_t)rows / 2 * m, x);
    else {
      bnd(X, rows / 2, x);
      bnd(X2, rows / 2, x);
      bnd(L, rows / 2, x);
    }
    if (r == LN - 1) {
      TK(6) auto e = eqt(p.rj, LN);
      for (int j = 0; j < NJ; j++) put(tmp, j, e[j]);
      for (int i = kQ; i < kk; i++) evalV(s[i], tmp, &o.Vv[i * D]);
      TK(8) memset(X, 0, 2048 * 256);
      memset(L, 0, 2048 * 256);
      for (int i = 0; i < M; i++) {
        o.Vv[i] = get(A, i);
        if (att == 26 && i == (5 * AR + 2) * D - 1) evalV(s[5 * AR + 1], tmp, &o.Vv[i + 1 - D]);
      }
      for (int i = 0; i < M; i++) put(X, i / D * 256 + i % D, o.Vv[i]);
      memcpy(X2, X, 2048 * 256);
      for (int i = M; i < kL * D; i++) put(X2, i / D * 256 + i % D, o.Vv[i]);
      if (J) {
        K om[2 * J + 1][4];
        sweights(pt, p.rj, om);
        W g[5];
        for (int u = 0; u < 40; u++) put(g, u, gad()[u]);
        for (int i = 0; i < 2 * J; i++)
          for (int u = 0; u < 20; u++) {
            W x = bc(om[i][u / 5]) * g[u % 5];
            for (int l = 0; l < 8; l++) {
              int c = cell(u * 8 + l);
              for (int a = 0; a < 4; a++) L[(oS + i) * 32 + c / 8].a[a][c % 8] = x.a[a][l];
            }
          }
      }
      int u = 0;
      for (auto &y : T) {
        W cf[32];
        for (int c = 0; c < 256; c++) put(cf, c, y.cf[c]);
        for (int i = 0; i < y.n; i++, u++) {
          W w = bc(get(TL, u));
          for (int c = 0; c < 32; c++) L[(y.c0 + i) * 32 + c] = L[(y.c0 + i) * 32 + c] + w * cf[c];
        }
      }
    }
  }
  p.v = get(X, 0);
  p.v2 = get(X2, 0);
  if (att == 17) p.v = K(1) - p.v;
  if (att == 18) p.v2 = (cl - pref * Rng(p.v)) * kinv(get(L, 0));
  TK(7)
  auto eg = eqg(p.rho, LN);
  for (int i = 0; i < kk; i++) p.y[i] = dotg(&par[(size_t)i * NJ], eg.data());
  if (att == 5) p.y[2].a[0] ^= 1;
  if (att == 6) o.Vv[kL * D].a[0] ^= 1;
  if (att == 9 && J) o.Vv[oS * D + 3].a[0] ^= 1;
  if (att == 11 && J) p.y[oS].a[0] ^= 1;
  if (att == 24) p.y[oP].a[0] ^= 1, p.y[oP].a[1] ^= 1 << 17, p.y[oP].a[2] ^= 1ULL << 34;
  TK(9)
  u64 &cellV = o.Vv[kL * D].a[0], trueV = cellV;
  if (att == 19 || att == 25) cellV = md(trueV - 347);
  mkD(o, 1, p.Dc.data());
  if (att == 25) cellV = unreduced(cellV);
  if (att == 19) cellV = trueV;
  TK(2) ends(t, p);
  for (p.nonce = 0;; p.nonce++) {
    chal(t, p);
    fold(s.data(), kk, p.c.data(), o.z, ck);
    tries++;
    if (p.nonce > 40) break;
    int bad = 0;
    for (size_t i = 0; i < CS; i++) bad |= (o.z[i] + 512) >> 10;
    if (!bad) break;
  }
  TK(10)
}
static void mulroot(vector<EE> &g, EE x) { // g *= 1 - x Y
  g.push_back(EE());
  for (int i = g.size() - 1; i > 0; i--) g[i] = g[i] - g[i - 1] * x;
}
static EE relt() { // iota(x) for a random x of 256 bits
  EE x;
  for (int a = 0; a < 4; a++) {
    x.a.a[a] = rnd() >> 32;
    x.b.a[a] = rnd() >> 32;
  }
  x.a.a[0] += 1ULL << 32;
  return x;
}
static EE rE() {
  EE x;
  for (int a = 0; a < 4; a++) {
    x.a.a[a] = rnd() % Q;
    x.b.a[a] = rnd() % Q;
  }
  return x;
}
int main() {
  for (kk = 8;; kk++) {
    g1n = (rows1() + NJ - 1) / NJ;
    g2n = (rows2() + NJ - 1) / NJ;
    gn = g1n + g2n;
    kQ = oP = AR * 5 + FQ;
    oS = oP + AR * gn;
    kL = oS + 2 * J;
    if (kL + KB == kk) break;
    if (kk > 200) return puts("no fixed point"), 1;
  }
  if (kL > 64) return puts("kL>64"), 1;
  for (int i = 0; i < kk; i++)
    ck[i] = i < kQ ? 42 : i >= kL ? -127 : i >= oS ? -15 : (i - oP) % gn < g1n ? -127 / (B1 / 2) : -127 / (B2 / 2);
  setup();
  {
    i8 *one = al<i8>(CS);
    memset(one, 1, CS);
    A1 = al<u64>(KA * D);
    commit(&one, 1, A1);
    i8 *x = al<i8>(CS);
    for (size_t i = 0; i < CS; i++) x[i] = (rnd() >> 9) % 23 - 11;
    u64 c[KA * D];
    commitN(&x, 1, c, NJ);
    __int128 w[324] = {0};
    for (int j = 0; j < NJ; j++)
      for (int a = 0; a < D; a++)
        for (int b = 0; b < D; b++) w[a + b] += (i64)A0[((size_t)NJ + j) * D + a] * x[b * NS + j];
    for (int a = 323; a >= 162; a--) {
      w[a - 81] -= w[a];
      w[a - 162] -= w[a];
    }
    int ok = 1;
    for (int a = 0; a < D; a++) ok &= md((i64)(w[a] % (i64)Q)) == c[D + a];
    printf("commitN check %s ", ok ? "ok" : "BAD");
    if (!ok) return 1;
  }
  // Sets: 0 is L, of 4,095 elements; 1 is R, of 4,096; 2 is L + R; 3 and 8 are L + R with the last element changed;
  // 4 is the zero column of a dead slot; 9 has extreme digits, and is not the polynomial of a list.
  static Set st[10];
  const int real[] = {0, 1, 2, 3, 8}, used[] = {0, 1, 2, 3, 4, 8, 9};
  if (J) {
    u64 sv = s0;
    s0 = 12345;
    for (int i = 0; i < NMAX - 1; i++) st[i >= NMAX / 2 - 1].list.push_back(relt());
    for (int i : {2, 3, 8}) {
      st[i].list = st[0].list;
      st[i].list.insert(st[i].list.end(), st[1].list.begin(), st[1].list.end());
      if (i != 2) st[i].list.back() = relt();
    }
    s0 = sv;
    FILE *fp = fopen("sets.bin", "rb");
    if (!fp) {
      vector<EE> common{ONE};
      for (int i = 0; i < NMAX - 2; i++) mulroot(common, st[2].list[i]);
      fp = fopen("sets.bin", "w+b");
      if (!fp) return perror("sets.bin"), 1;
      for (int i : real) {
        vector<EE> g{ONE};
        if (i < 2)
          for (auto &x : st[i].list) mulroot(g, x);
        else mulroot(g = common, st[i].list.back());
        g.resize(NMAX + 1);
        fwrite(&g[1], 64, NMAX, fp);
      }
      rewind(fp);
    }
    for (int i : real) {
      st[i].f.resize(NMAX);
      if (fread(st[i].f.data(), 64, NMAX, fp) != NMAX) return puts("short sets.bin"), 1;
    }
    if (fgetc(fp) != EOF) return puts("long sets.bin"), 1;
    fclose(fp);
    st[4].f.resize(NMAX);
    st[9].f.resize(4 * NJ);
    for (int j = 0; j < 2 * NJ; j++) {
      int g[162];
      for (int u = 0; u < 81; u++) { g[u] = rnd() >> 9 & 1 ? 1 : -1; }
      u64 *x = (u64 *)&st[9].f[2 * j];
      for (int l = 0; l < 16; l++) {
        i64 m = 0;
        for (int t = 9; t >= 0; t--)
          m = m * 13 + g[l % 8 * 10 + t] *
                           (t < 9
                                ? (l < 8 ? 5 : -3)
                                : (l < 8 ? 3 : -3) * (g[l % 8 * 10 + 8] * g[l % 8 * 10 + 9] < 0 || l > 7 ? 3 : 2) / 3);
        x[l] = md(m);
      }
    }
    double b1 = 9, b2 = 9;
    for (int r = 0; r < 3; r++)
      for (int i : used) {
        mkset(st[i]);
        if (i != 2 && i != 3 && i != 8) continue;
        b1 = fmin(b1, tdig);
        b2 = fmin(b2, tcom);
      }
    if (NAME)
      for (int i : real) ledger.push_back(name(st[i].P.data(), st[i].list.size()));
    if (NAME) { // what a receiver adds to the digest: both stages of the name, the second under 67 rows mod q
      const int R2 = 67, N2B = 36 * D;
      i8 *x = al<i8>(CS);
      u64 *B2m = al<u64>(R2 * N2B), c[KA * D], second[R2];
      for (int i = 0; i < R2 * N2B; i++) B2m[i] = rnd() % Q;
      double b3 = 9;
      for (int r = 0; r < 20; r++) {
        double t0 = now();
        for (int i = 0; i < 2 * KA; i++) pack(&x, i * 18, &st[2].C[i * D], 1);
        commitN(&x, 1, c, 2 * KA * 18);
        u64 bit[N2B];
        for (int j = 0; j < N2B; j++) bit[j] = -(c[j / 36] >> j % 36 & 1);
        for (int i = 0; i < R2; i++) {
          u64 y = 0;
          for (int j = 0; j < N2B; j++) y += B2m[i * N2B + j] & bit[j];
          second[i] = y % Q;
        }
        asm volatile("" : : "r"(second) : "memory");
        b3 = fmin(b3, now() - t0);
      }
      printf("name stages %.2f ms, first stage %s; ", b3, memcmp(c, st[2].P.data(), 8 * D) ? "BAD" : "ok");
      if (memcmp(c, st[2].P.data(), 8 * D)) return 1;
    }
    EE root = inv(st[0].list[0]);
    printf("digest: digits %.2f + commit %.2f ms; member evaluates to 0: %d ", b1, b2,
           reading(horner(st[2].f, root), root) == EE());
  }
  vector<i8 *> f;
  for (int i = 0; i < FQ + KB; i++) f.push_back(al<i8>(CS));
  auto fill = [&](int w) {
    for (int i = 0; i < FQ + KB; i++)
      for (size_t j = 0; j < CS; j++)
        f[i][j] = w ? (j / NS < 81 ? (rnd() >> 9 & 1 ? (i < FQ ? 2 : 1) : (i < FQ ? -1 : 0)) : 1 - f[i][j - 81 * NS])
                  : i < FQ ? (rnd() >> 9 & 3) - 1
                           : rnd() >> 9 & 1;
  };
  Obj o[3] = {mk(), mk(), mk()}, base = mk();
  printf("base %d\nMODE %d J %d AR %d rank %d n'=%d k=%d kQ=%d g=%d+%d (base %d,%d rows %d,%d) kB=%d\n", decide(o[0]),
         MODE, J, AR, KA, NJ, kk, kQ, g1n, g2n, B1, B2, rows1(), rows2(), KB);
  const Set *use[J + 2], *const full[3] = {&st[2], &st[3], &st[8]};
  auto honest = [&] {
    for (int i = 0; i < J; i++) use[i] = MODE ? &st[i] : full[i];
  };
  honest();
  int lie = 0, atZero = 0, grow[3] = {};
  const Set *swp = 0, *cited = 0;
  int n = NIT, ok = 0, mx = 0;
  double best = 1e9, pm[13], dt = 1e9, vt = 1e9, sq = 0, hd = 1e9;
  for (auto &x : pm) x = 1e9;
  // One step from two children into w. Returns 2 if the verifier accepts, plus 1 if the decider does.
  auto run = [&](Obj &w, const Obj &c0, const Obj &c1, u64 rel, u64 link0, u64 link1) {
    const Obj *c[2] = {&c0, &c1};
    if (HND) {
      w.p.rel = rel, w.p.link[0] = link0, w.p.link[1] = link1;
      w.p.list = rel == LIST ? (cited ? cited : w.hs)->list : vector<EE>();
      use[0] = swp ? swp : link0 && c0.hs ? c0.hs : &st[4];
      use[1] = link1 && c1.hs ? c1.hs : &st[4];
    }
    for (int u = 0; u < NAME * J; u++) {
      memcpy(&w.p.stage[u * D], (cited && !u ? cited : use[u])->P.data(), 8 * D);
      w.p.size[u] = use[u]->list.size() + grow[u];
    }
    if (MODE == 0)
      for (int u = 0; u < J; u++) {
        w.p.zo[u] = atZero && !u ? EE() : rE();
        w.p.uo[u] = reading(horner(use[u]->f, w.p.zo[u]), w.p.zo[u]);
        if (lie || (atZero && !u)) w.p.uo[u].a.a[0] ^= 1;
      }
    memset(TM, 0, sizeof TM);
    prove(w, c, f.data(), use);
    const Pub *cp[2] = {&c0.p, &c1.p};
    Pub v = w.p;
    double t = now();
    bool a = verify(v, cp);
    if (a) w.p = v, vt = fmin(vt, now() - t);
    thd = 0;
    t = now();
    bool b = decide(w);
    if (b) dt = fmin(dt, now() - t - thd), hd = fmin(hd, thd);
    return a * 2 + b;
  };
  // In MODE 1 the chain starts with List(L) and List(R) on base children, and then o[i] always ends with set i:
  // L + R, then (L + R) - R, then (L + R) - L.
  auto step = [&](int i) { return run(o[(i + 2) % 3], o[(i + 1) % 3], o[i % 3], i % 3, 1, 1); };
  if (HND) {
    for (int i = 0; i < 3; i++) o[i].hs = &st[i];
    for (int i = 0; i < 2; i++) {
      fill(0);
      printf("list %d: %d\n", i, run(o[i], base, base, LIST, 0, 0));
    }
    tries = 0;
  }
  auto sig = [&](int i) {
    sq = 0;
    for (size_t j = 0; j < CS; j++) {
      int z = o[(i + 2) % 3].z[j];
      mx = max(mx, abs(z));
      sq += z * z;
    }
    return sqrt(sq / CN);
  };
  double sg = 0;
  for (int i = 0; i < n; i++) {
    fill(0);
    ok += step(i) == 3;
    double s = 0;
    for (double x : TM) s += x;
    if (i > 2) {
      for (int u = 0; u < 13; u++) pm[u] = fmin(pm[u], TM[u]);
      best = fmin(best, s);
    }
    sg = fmax(sg, sig(i));
  }
  double sp = 0;
  for (double x : pm) sp += x;
  printf("accepted %d/%d tries %d max|z| %d max sigma %.1f\nfft err %.1e %.1e; prove best %.1f ms; sum of phase minima "
         "%.2f:",
         ok, n, tries, mx, sg, maxerr, maxerr2, best, sp);
  for (int i = 0; i < 13; i++) printf(" %s %.2f", NM[i], pm[i]);
  printf("\nverify %.1f ms; decide %.1f ms (+handle %.1f); bytes z %.0f (entropy %.0f) C %.0f V %.0f KB\n", vt, dt, hd, CN * 10 / 8e3,
         CN * (log2(sg) + 2.05) / 8e3, (kk + 2 * HND) * KA * D * 4.5e-3, kk * 4 * D * 4.5e-3);
  if (ok < n) return 1;
  if (getenv("TIMING")) return 0;
  tries = 0;
  int r = 0;
  for (int u = 0; u < 5; u++) {
    fill(1);
    r += step(n) == 3;
  }
  printf("worst-case fresh: %d/5 tries %d sigma %.1f\n", r, tries, sig(n));
  if (MODE == 0 && NAME) ledger.push_back(name(st[9].P.data(), 0)); // admitted only to test the range of z
  if (MODE == 0)
    for (int w = 1; w <= J; w++) {
      use[w - 1] = &st[9];
      for (int q = 0; q < 2; q++) {
        tries = r = 0;
        for (int u = 0; u < 5; u++) {
          fill(q);
          r += step(n) == 3;
        }
        printf("%d extreme-digit sets, fresh %s: %d/5 tries %d sigma %.1f\n", w, q ? "worst" : "random", r, tries,
               sig(n));
      }
    }
  if (MODE == 0 && NAME) ledger.pop_back();
  honest();
  printf("attacks (3=accepted):");
  for (att = 1; att <= (J ? 9 : 6); att++) {
    fill(0);
    printf(" a%d:%d", att, step(n));
  }
  att = 0;
  Obj &c = o[(n + 1) % 3];
  // Each test changes something, runs a step, prints the verdict and undoes the change.
#define TEST(nm, change, undo) (change, fill(0), printf(" %s:%d", nm, step(n)), undo)
#define FLIP(nm, x) TEST(nm, x ^= 1, x ^= 1)
#define RUN(nm, ...) (fill(0), printf(" %s:%d", nm, run(__VA_ARGS__)))
  TEST("z+1", c.z[5]++, c.z[5]--);
  TEST("z+2", c.z[5] += 2, c.z[5] -= 2);
  FLIP("v", c.p.v.a[1]);
  FLIP("v2", c.p.v2.a[1]);
  FLIP("rhs", c.p.rhs.a[1]);
  FLIP("dv", c.p.dv.a[1]);
  FLIP("ys", c.p.ys.a[1]);
  FLIP("G", c.Gc[0][9]);
  TEST("C", (c.C[9] ^= 1, mkD(c, 0, c.p.Dc.data())), (c.C[9] ^= 1, mkD(c, 0, c.p.Dc.data())));
  FLIP("D", c.p.Dc[9]);
  TEST("D+trueC", (att = 15, c.p.Dc[9] ^= 1), (att = 0, c.p.Dc[9] ^= 1));
  TEST("D+trueC+lie", (att = 16, c.p.Dc[9] ^= 1), (att = 0, c.p.Dc[9] ^= 1));
  TEST("v@12", (lieK = 12, c.p.v.a[1] ^= 1), (lieK = 0, c.p.v.a[1] ^= 1));
  TEST("v@end", (lieK = 25, c.p.v.a[1] ^= 1), (lieK = 0, c.p.v.a[1] ^= 1));
  TEST("v@end+v2", (lieK = 25, att = 18, c.p.v.a[1] ^= 1), (lieK = att = 0, c.p.v.a[1] ^= 1));
  TEST("ys@5", (lieG = 5, c.p.ys.a[1] ^= 1), (lieG = 0, c.p.ys.a[1] ^= 1));
  TEST("ys@end", (lieG = 11, c.p.ys.a[1] ^= 1), (lieG = 0, c.p.ys.a[1] ^= 1));
  TEST("otherRoot", att = 17, att = 0);
  TEST("pageOfOtherV", att = 19, att = 0);
  TEST("pageOfOtherV+unreduced", att = 25, att = 0);
  TEST("pageOfOtherC+unreduced", att = 27, att = 0);
  TEST("a2+trueV", att = 26, att = 0);
  TEST("unreducedK", att = 23, att = 0);
  TEST("unreducedF", att = 24, att = 0);
  if (KB) {
    fill(0);
    for (int u = 0; u < D; u++) f[FQ][u * NS] = 100;
    ck[kL] = -1;
    printf(" zOutOfRange:%d", step(n));
    ck[kL] = -127;
  }
  if (J) TEST("yS", att = 11, att = 0);
  if (NAME) {
    TEST("nameOfOtherSet", att = 12, att = 0);
    TEST("wrongLink", att = 13, att = 0);
    TEST("copyDigitOutOfRange", att = 14, att = 0);
    TEST("citesOtherName", cited = use[1], cited = 0);
    TEST("citesOtherName+lie", (att = 20, cited = use[1], grow[0] = grow[2] = MODE == 2),
         (att = 0, cited = 0, grow[0] = grow[2] = 0));
    TEST("sizeAboveN", (grow[0] = NMAX, grow[2] = NMAX * (MODE == 2)), grow[0] = grow[2] = 0);
    TEST("importWrongSize", (grow[0] = -1, grow[2] = -(MODE == 2)), grow[0] = grow[2] = 0);
  }
  if (MODE == 0 && J) {
    TEST("falseEval", lie = 1, lie = 0);
    TEST("importUnknown", use[0] = &st[9], honest());
    if (NAME) ledger.push_back(name(st[4].P.data(), 0));
    Name unknown = name(st[9].P.data(), 0);
    TEST("childImportUnknown", c.p.log.push_back(unknown), c.p.log.pop_back());
    TEST("falseEvalAtZero", (use[0] = &st[4], atZero = 1), (honest(), atZero = 0));
  }
  if (MODE == 2) {
    TEST("wrongO", use[2] = &st[8], 0);
    TEST("wrongO+lie", att = 10, (att = 0, honest()));
    TEST("outputWrongSize", grow[2] = -1, grow[2] = 0);
  }
  if (HND) { // n is a multiple of 3, so o[0] and o[1] hold quotients, and step(n) makes their union in o[2]
    FLIP("inputValue", c.p.vo.a.a[1]);
    TEST("swapInput", swp = &st[3], swp = 0);
    EE claim = c.p.vo;
    TEST("swapInput+trueInputClaim", (swp = &st[3], c.p.vo = horner(st[3].f, c.p.ze)), (swp = 0, c.p.vo = claim));
    Obj w = mk();
    w.hs = &st[0];
    TEST("wrongOut@producer", o[2].hs = &st[8], 0);
    RUN("@consumer", w, o[2], o[1], QUOT01, 1, 1);
    TEST("wrongOut+trueClaim", att = 22, att = 0);
    static Set mixed = st[8];
    memcpy(mixed.F, st[2].F, sizeof mixed.F);
    TEST("wrongOut+rightTables", o[2].hs = &mixed, o[2].hs = &st[2]);
    TEST("outCommitment", att = 21, att = 0);
    RUN("linkDead", w, o[0], base, UN, 1, 1);
    RUN("inputNotLinked", w, o[0], base, UN, 1, 0);
    RUN("dropQuotient", w, o[0], base, LIST, 0, 0);
    cited = &st[1];
    RUN("wrongList", w, base, base, LIST, 0, 0);
    cited = 0;
    static Set odd;
    w.hs = &odd;
    for (int limb : {0, 1}) {
      EE x{K(1LL << 32), K()};
      x.a.a[limb] ^= 1ULL << 32;
      x.b.a[0] = 5;
      odd.list = {x}, odd.f = {EE() - x};
      mkset(odd);
      RUN(limb ? "listLimbTooLong" : "listNotEncoded", w, base, base, LIST, 0, 0);
    }
    w.hs = &st[4];
    RUN("unknownRecord", w, o[0], o[1], LIST + 1, 1, 1);
    w.hs = &st[2];
    RUN("linkFlag2", w, o[0], o[1], UN, 2, 1);
    step(n);
    att = 22;
    RUN("wrongQuot", w, o[2], o[1], QUOT01, 1, 1);
    RUN("wrongQuot'", w, o[0], o[2], QUOT10, 1, 1);
    att = 0;
    RUN("quotOfSmaller", w, o[1], o[2], QUOT01, 1, 1);
    w.hs = &st[0];
    RUN("dropUnion(harmless)", w, o[2], base, LIST, 0, 0);
  }
  TEST("pageDigitOutOfRangeSameValue(harmless)",
       (c.Gc[0][1] += B1, c.Gc[0][2]--, commitN(c.Gc.data(), g1n, c.p.Dc.data(), rows1())), mkD(c, 0, c.p.Dc.data()));
  TEST("honest", 0, puts(""));
  // Rule T5: changing any word of a child's instance, the statement or a message changes the challenge that follows.
  Pub a = o[(n + 2) % 3].p, b = c.p;
  b.header.push_back({}), b.log.push_back({}), a.list.push_back({});
  const Pub *two[2] = {&o[n % 3].p, &b};
  auto next = [&] {
    Tr t;
    Pub x = a;
    start(t, x, two);
    abv(t, x);
    t.k();
    ends(t, x);
    chal(t, x);
    return x.c;
  };
  auto before = next();
  int words = 0, bound = 0;
  auto probe = [&](void *x, size_t bytes) {
    for (size_t i : {(size_t)0, bytes - 1}) {
      ((u8 *)x)[i] ^= 1;
      words++, bound += next() != before;
      ((u8 *)x)[i] ^= 1;
    }
  };
#define P(x) probe(&x, sizeof x);
#define PV(x) probe(x.data(), x.size() * sizeof x[0]);
  P(b.v) P(b.v2) P(b.rhs) P(b.dv) P(b.vo) P(b.rj) P(b.rt) P(b.xi) P(b.al) P(b.a2) P(b.eta) P(b.ze) P(b.rho) P(b.ys)
  P(b.out) PV(b.Dc) PV(b.c) PV(b.header) PV(b.log)
  P(a.rel) P(a.link) P(a.size) P(a.zo) P(a.uo) PV(a.list) PV(a.Dc) P(a.rhs) P(a.v) P(a.v2) PV(a.y) P(a.nonce)
  if (NAME) PV(a.stage)
  if (J) probe(a.vn, 64 * J);
  if (HND) P(a.vo)
  printf("hashed: %d of %d\n", bound, words);
}
