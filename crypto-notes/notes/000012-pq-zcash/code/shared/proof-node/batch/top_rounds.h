// the top: list claim, one merged claim, client rounds
static F grd(Tr *t, F *v, F *m, F r) {
  tr_send(t, m, 2);
  F x = tr_ch(t, 1);
  *v ^= fm(r ^ x, m[0]) ^ fm(r ^ fs(x), m[1]);
  return x;
}
int gk_dl, gk_lc = -1, gk_ly;
F (*gk_pi)(const F *);
const u8 *gk_tab;
long gk_nt; // tests: deleted check, last layer at which a false product is solved, lift adjustments, the verifier's
            // start value; then the anchor table
int gk_pos;   // block proof: the list is given by position
int gk_bound; // block proof: slot 16 of each cell holds twice the bound on its index, which joins the list's factor
static F *T, *A, *e;
static void play(Tr *t, int j, F *c, F *v) {
  long h = 1L << j;
  F *a = A, *b = A + h, m[2];
  _Pragma("omp parallel for if(h>9999)")
  R(i, h) a[i] = T[2 * h + 2 * i], b[i] = T[2 * h + 2 * i + 1];
  R(i, j) {
    h /= 2;
    eqv(c + i + 1, j - 1 - i, e);
    m[0] = m[1] = F0;
    _Pragma("omp parallel for if(h>9999)")
    for (long o = 0; o < h; o += 2048) {
      long u = o, z = h < 2048 ? h : o + 2048;
      V q[6] = {ZV, ZV, ZV, ZV, ZV, ZV};
      for (; u + 4 <= z; u += 4) {
        V a0 = vm(VL(a + u), VL(e + u)), a1 = vm(VL(a + u + h), VL(e + u)), b0 = VL(b + u), b1 = VL(b + u + h);
        MAC(q, a0, b1) MAC(q, a1, b0) MAC(q + 3, vx(a0, a1), vx(b0, b1))
      }
      F x = vh(red3(q)), y = vh(red3(q + 3));
      for (; u < z; u++)
        x ^= fm(e[u], fm(a[u], b[u + h]) ^ fm(a[u + h], b[u])), y ^= fm(e[u], fm(a[u] ^ a[u + h], b[u] ^ b[u + h]));
      _Pragma("omp critical")
      m[0] ^= x, m[1] ^= y;
    }
    c[i] = grd(t, v, m, c[i]);
    _Pragma("omp parallel for if(h>9999)")
    R(u, 2) fold(u ? a : b, h, c[i]);
  }
  m[0] = *a;
  m[1] = *b;
  if (j <= gk_lc) m[0] = fm(*v, finv(*b));
  tr_pair(t, m);
  c[j] = tr_ch(t, 0);
  *v = m[0] ^ fm(c[j], m[0] ^ m[1]);
}
void gk_top(Tr *t, const Pg *P, const V *IN, Wt *w, F *s) {
  double t0 = now();
  Px *x = gk_px(P);
  int g = Gg, n = P->sp, la = P->pad[12], l2 = P->pad[14], sw = la ? 4 : 2, lb = lg(P->cls[13] / sw), lN = g + lb;
  long K = 1 << g, B = 1 << lb, N = K * B, nx = P->nx, xo = P->pad[1];
  static F *kap;
  if (!T) {
    long z = (N << 4 * !!la) + (2 << la) + (512 << g);
    T = big(32 * z), A = big(16 * z + 64), e = big(16 * z + 64), kap = big(16 * nx + 64);
  }
  F c[32], cs[32], nu[32], *r0 = nu + n, rp[8], m[8], ga[3] = {0}, de, v, vy = F0, vi = F0, f[3][64] = {0}, fy[64],
                           tq[3][32], pre[3] = {F1}, *om;
#define SV(o, i) fm(o[x->oa[i]], o[x->ob[i]] ^ fm(de, o[x->ob[i + 1]]))
  if (gk_pos)
    tr_xof(t, 5, c, lN + 1), de = c[lN];
  else
    tr_xof(t, lN, ga, 2 + l2), de = ga[1];
  PF R(k, K) R(i, B) T[N + k * B + i] = ga[2 * (i & l2)] ^ SV((OPV + k * x->nop), sw * i);
  F lane = ga[0] ^ ga[2];
  if (gk_bound) PF R(k, K) R(i, B / 2) T[N + k * B + 2 * i] ^= fm(lane, XS[k * nx + 32 * i + 16]);
  if (gk_pos) {
    eqv(c, lN, e);
    v = gk_pi ? gk_pi(c) : fdot(e, T + N, N);
  } else {
    for (long i = N; --i;) T[i] = fm(T[2 * i], T[2 * i + 1]);
    v = gk_pi ? gk_pi(ga) : T[1];
    R(j, lN) play(t, j, c, &v);
  }
  if (l2) *ga ^= fm(c[lN - 1], *ga ^ ga[2]);
  v ^= *ga;
  eqv(c + g, lb, e);
  R(k, K) f[1][k] = fdot(e, T + N + k * B, B) ^ *ga;
  eqt(c, g, A);
  if (la) {
    long h = 1 << la;
    F *Tb = T, *M = T + h, u[16];
    R(j, h) memcpy(m, gk_tab + 32 * (j < gk_nt ? j : 0), 32), Tb[j] = m[0] ^ fm(de, m[1]), M[j] = F0;
    R(k, K) {
      fy[k] = F0;
      R(i, B) {
        const F *y = XS + k * nx + 16 * i;
        u32 j = 0;
        R(q, la) j = 2 * j + y[q][0];
        if (y[15][0]) M[j] ^= fm(A[k], e[i]);
        fy[k] ^= fm(e[i], SV((OPV + k * x->nop), 4 * i + 2));
      }
      vy ^= fm(A[k], fy[k]);
    }
    if (gk_ly & 1) vy = fdot(Tb, M, h);
    tr_send(t, &vy, 1);
    vi = vy;
    R(i, 16) u[i] = i < 15 ? F1 : F0;
    R(i, la) {
      h /= 2;
      m[0] = m[1] = F0;
      q2(Tb, M, h, m);
      tr_send(t, m, 2);
      F r = tr_ch(t, 1);
      vi = qd(vi, m, r);
      u[i] ^= r;
      fold(Tb, h, r);
      fold(M, h, r);
    }
    vi = gk_ly & 2 ? fm(vi, finv(*Tb)) : *M;
    tr_send(t, &vi, 1);
    PF R(k, K) R(i, 16 * B) T[16 * (N + k * B) + i] = u[i & 15] ^ XS[k * nx + i];
    for (long z = 8 * N; z > N; z /= 2) {
      _Pragma("omp parallel for")
      for (long i = z; i < 2 * z; i++) T[i] = fm(T[2 * i], T[2 * i + 1]);
    }
    memcpy(cs, c, 16 * lN);
    R(j, 4) play(t, lN + j, cs, &vi);
    eqt(cs + lN, 4, e);
    vi ^= fdot(e, u, 16);
    eqv(cs + g, lb + 4, kap);
    PF R(k, K) f[2][k] = fdot(kap, XS + k * nx, 16 * B);
  }
  TM(4)
#if FORM == 4 // the kept claims move to pads of the row P; the residuals join the merged claim through the pads' weights
  void replay_front(F *, F *);
  int terms = gk_pos ? 19 : 19 + lN;
  tr_pl = 2;
  tr_send(t, eb_v + 2, 4);
  tr_xof(t, lg(g + (terms > n ? terms : n)), nu, n + g + 1);
  replay_front(kap + xo, pre + 1);
#else
  tr_xof(t, lg(g + n), nu, n + g + 1);
  pre[1] = r0[g];
#endif
  if (gk_dl == 31) pre[1] = F0;
  pre[2] = gk_dl == 34 ? F0 : fm(pre[1], fs(r0[g]));
  om = gk_om(P, nu);
  eqv(c + g, lb, e);
  m[0] = F1;
  m[1] = de;
  m[2] = r0[g];
  m[3] = fm(de, m[2]);
  R(i, sw * B) om[i] = fm(e[i / sw], m[i % sw]);
  memset(om + sw * B, 0, 16 * (P->cls[12] - sw * B));
  if (la)
    R(k, K) f[1][k] ^= fm(m[2], fy[k]);
  v = fm(v ^ fm(vy, m[2]), pre[1]) ^ fm(vi, pre[2]) ^ fdot(kap + xo, XS + xo, nx - xo);
  B *= sw / 2;
  R(k, K) {
    F y = fdot(kap + xo, XS + k * nx + xo, nx - xo);
    R(i, NE_[k] < 64 ? NE_[k] : 64) y ^= fm(om[ER[128 * k + 2 * i][0]], ER[128 * k + 2 * i + 1]);
    f[0][k] = y;
  }
  R(i, g) {
    long h = K >> i + 1;
    int cz = h < 16 ? 16 : 2;
    memset(tq, 0, sizeof tq);
    PF R(j, h * cz) {
      long k = j / cz;
      const F *a = OPV + k * x->nop, *b = a + h * x->nop;
      W3 y = {F0, F0, F0}, z = y;
      R(q, 13) {
        long p0 = P->cls[q], nr = (q ? P->cls[q - 1] : P->ns) - p0 >> q;
        for (long p = p0 + (nr * (j % cz) / cz << q), pe = p0 + (nr * (j % cz + 1) / cz << q); p < pe; p += 1 << q)
          if (x->oa[p]) {
            W3 u = {F0, F0, F0};
            for (long o = p; o < p + (1 << q); o++) mc(&u, a[x->oa[o]] ^ b[x->oa[o]], a[x->ob[o]] ^ b[x->ob[o]]);
            mc(&y, rd(u), om[p]);
          }
      }
      for (long o = 2 * B * (j % cz) / cz; o < 2 * B * (j % cz + 1) / cz; o++)
        mc(&z, om[o], fm(a[x->oa[o]] ^ b[x->oa[o]], a[x->ob[o]] ^ b[x->ob[o]]));
      F u = rd(y), q = rd(z);
      _Pragma("omp critical")
      tq[0][k] ^= u, tq[1][k] ^= q;
    }
    m[0] = m[1] = m[2] = F0;
    R(u, 2 + !!la) {
      const F *r = (F *[]){r0, c, cs}[u];
      F q[3] = {F0, F0, F0};
      eqt(r + i + 1, g - 1 - i, e);
      R(k, h) q[0] ^= fm(e[k], f[u][k]), q[1] ^= fm(e[k], f[u][k] ^ f[u][k + h] ^ tq[u][k]), q[2] ^= fm(e[k], tq[u][k]);
      m[0] ^= fm(pre[u], fm(r[i] ^ F1, q[0]));
      m[1] ^= fm(pre[u], fm(r[i] ^ F1, q[2]) ^ q[1]);
      m[2] ^= fm(pre[u], q[2]);
    }
    tr_send(t, m, 3);
    F r = rp[i] = tr_ch(t, 2);
    v = qd(v, m, r) ^ fm(m[2], r ^ fm(r, fs(r)));
    pre[0] = fm(pre[0], r ^ r0[i] ^ F1);
    pre[1] = fm(pre[1], r ^ c[i] ^ F1);
    pre[2] = fm(pre[2], r ^ cs[i] ^ F1);
    R(u, 3)
      R(k, h) f[u][k] ^= fm(r, f[u][k] ^ f[u][k + h]) ^ fm(r ^ fs(r), tq[u][k]);
    if (h > 1) {
      long z = h * x->nop;
      V r0_ = BF(r);
      _Pragma("omp parallel for")
      for (long o = 0; o < z; o += 4) VS(OPV + o, vx(VL(OPV + o), vm(r0_, vx(VL(OPV + o), VL(OPV + o + z)))));
    }
  }
  _Pragma("omp parallel for")
  for (long o = 0; o < P->ns; o += 4) VS(om + o, vm(VL(om + o), BF(pre[o < 2 * B])));
  R(i, nx) kap[i] = fm(kap[i], pre[i < xo ? 2 : 0]);
  if (gk_bound) {
    eqv(c + g, lb, e);
    R(i, 1 << lb - 1) kap[32 * i + 16] ^= fm(fm(pre[1], lane), e[2 * i]);
  }
  m[0] = F1;
  memset(m + 1, 0, 64);
  TM(5) gk_tail(t, P, 0, IN, v, rp, g, om, kap, m, w, s);
}
