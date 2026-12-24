// ring_switch.h: a member of Pcs. The first steps of the history proof's opening, as in fold_commit.h: the switch to 32-bit symbols
// and the rounds on the rows. It returns their challenges rr, the 32 conjugate tensors tn, the rows' combination f and its weights A.
int ring_switch(Tr &t, const E *pt, E *rr, vector<Tn> &tn, vector<E> &f, vector<E> &A) {
  int nb = 5 + F.LJ, NR = 32 * F.J, m = S.m[0];
  E ur[7], uc[20];
  auto nm = [](E x) { return x * inv(x + E(1)); };
  for (int b = 5; b < 5 + nb + m; b++)
    if (pt[b] == E(1)) return 0;
  for (int b = 0; b < nb; b++) ur[b] = nm(pt[5 + b]);
  for (int b = 0; b < m; b++) uc[b] = nm(b < F.LR ? pt[5 + nb + S.LS + F.LR - 1 - b] : pt[5 + nb + b - F.LR]);
  A.assign(1L << mc, E());
  f = A;
  ten(uc + jd, mc, A.data());
  vector<E> D(32 << nb), P(32 << nb); // a word is x0 + BT[32] x1, two rows over GF(2^32); D[2 row + h][j] = sum wt^(2^j) x_h
  for (int s = 0; s < F.J; s++) {
    Part &p = T[0].p[s];
    if (!p.src) continue;
    enum { nv = 16 / NQ };
    static VQ bk[256][nv], w[384][nv];
    int nb_ = p.kc < 2048 ? 4 : 8;
    for (int y = 0; y < 192; y += nb_) {
      memset(bk, 0, 128 << nb_);
      for (long i = 0; i < p.kc; i++) {
        VQ *b = bk[A[i << p.dl].a[y / 64] >> y % 64 & (1 << nb_) - 1], *q = (VQ *)(p.src + 16 * i);
        UN for (int v = 0; v < nv; v++) b[v] ^= q[v];
      }
      for (int e = nb_; e--;)
        for (int v = 0; v < nv; v++) {
          VQ x = {};
          for (int i = 0; i < 1 << e; i++) x ^= bk[i + (1 << e)][v], bk[i][v] ^= bk[i + (1 << e)][v];
          w[y + e][v] = x;
        }
    }
    for (int i = 0; i < 3072; i++) {
      u64 *x = (u64 *)w + i;
      x[3072] = *x ^ bar(*x);
      *x ^= km(x[3072], BT[32]);
    }
    for (int h = 0; h < 2; h++) {
      E y1(0, 1), y2(0, 0, 1);
      for (int j = 0; j < 32; j++) {
        VQ z[3][nv];
        for (int k = 0; k < 3 * nv; k++) {
          UR x = {};
          for (int i = 0; i < 64; i++) {
            UR q = clv(w[192 * h + k / nv * 64 + i][k % nv], tw(FX[j][i]));
            x.e ^= q.e;
            x.o ^= q.o;
          }
          z[k / nv][k % nv] = rdv(x);
        }
        for (int l = 0; l < 16; l++) {
          u64 a = ((u64 *)z[1])[l], b = ((u64 *)z[2])[l];
          D[(16 * s + l) * 64 + 32 * h + j] = E(((u64 *)z[0])[l], (a & -y1.a[1]) ^ (b & -y2.a[1]), (a & -y1.a[2]) ^ (b & -y2.a[2]));
        }
        y1 = y1 * y1;
        y2 = y2 * y2;
      }
    }
  }
  E y[64], s[64], tr[128];
  tn.assign(32, Tn());
  for (int j = 0; j < 32; j++) {
    ten(ur, nb, tr);
    for (int r = 0; r < 1 << nb; r++) {
      P[r * 32 + j] = tr[r];
      if (r < NR) y[j] += tr[r] * D[r * 32 + j];
    }
    for (int b = 0; b < nb; b++) ur[b] = ur[b] * ur[b];
    for (int b = 0; b < m; b++) tn[j].w[b] = uc[b], uc[b] = uc[b] * uc[b];
    if (j) {
      for (int i = j; i < 64; i++) y[j] = y[j] * y[j];
      y[j] = fr64(fr64(y[j]));
    }
  }
  for (int z = 0; z < 32; z++) {
    U3 a;
    for (int j = 0; j < 32; j++) a.mac(y[j], BD[z][j]);
    s[z] = a.r();
  }
  if (pcs_cheat == 1) {
    E e[64];
    eql(pt, 5, e);
    s[0] += e[1];
    s[1] += e[0];
  }
  E sg = t.send(s, 32);
  for (int j = 0; j < 32; j++) {
    for (int r = 0; r < 1 << nb; r++) P[r * 32 + j] = P[r * 32 + j] * sg;
    sg = sg * sg;
  }
  E cr[64], cb[64];
  Term R = {D, P, nb};
  for (int b = nb; b--;) rr[b] = round(t, {&R});
  P = R.A;
  ten(rr + 1, nb - 1, cr);
  for (int i = 0; i < 1 << nb - 1; i++) cb[i] = cr[i] * (rr[0] + E(BT[32])), cr[i] += cb[i], cb[i] = bar(cb[i]);
  static E LT[24][256];
  {
    vector<E> u(P.begin(), P.begin() + 32);
    for (int k = 0; k < 3; k++) {
      for (int i = 0; i < 64; i++) {
        U3 a;
        for (int j = 0; j < 32; j++) a.mac(u[j], FX[j][i]);
        E *L = LT[8 * k + i / 8], v = a.r();
        for (int e = 0; e < 1 << i % 8; e++) L[e + (1 << i % 8)] = L[e] + v;
      }
      E h(0, 1);
      for (int j = 0; j < 32; j++) u[j] = u[j] * h, h = h * h;
    }
  }
  for (int j = 0; j < 32; j++) tn[j].k = P[j];
  for (long i = 0; i < 1L << mc; i++) {
    E a;
    u8 *b = (u8 *)&A[i];
    for (int k = 0; k < 24; k++) a += LT[k][b[k]];
    A[i] = a;
  }
  for (int s = 0; s < F.J; s++) {
    Part &p = T[0].p[s];
    if (p.src)
      for (long i = 0; i < p.kc; i++) {
        U3 a, b;
        for (int l = 0; l < 16; l++) a.mac(cr[16 * s + l], p.src[16 * i + l]), b.mac(cb[16 * s + l], p.src[16 * i + l]);
        f[i << p.dl] += a.r() + bar(b.r());
      }
  }
  return 1;
}
