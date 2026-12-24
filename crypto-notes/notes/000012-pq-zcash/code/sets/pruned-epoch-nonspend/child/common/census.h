// census.h (modes m, u of child.cpp): plain() evaluates terms() and bitrows() row by row and names the false places; every changed witness
// is also proved and checked. Wanted: the two verdicts agree, every place is the ONLY false place of some refused witness
if (md == 'm') {
  auto TE = terms();
  quiet = 1;
  typedef std::map<int, int> MI;
  auto plain = [&] {
    MI bad;
    int m = ch.r.size();
    Rw z = {};
    u64 sum = 0, *pt = (u64 *)&ch.st;
    for (int j = 0; j < MR; j++) sum ^= km(1 << j, ch.st.r[j].be);
    for (int i = 0; i < m; i++) {
      static u64 T[3][16][8][9], A[128], B[128], C[128];
      memset(T, 0, sizeof T);
      for (int c = 0; c < 16; c++) {
        u64 s[25];
        for (int k = 0; k < 25; k++) s[k] = in_src(c, k) < 0 ? 0 : ch.r[i].w[in_src(c, k)];
        kp(s);
        for (int q = 0; q < 5; q++) memcpy(T[1][c][q], s, 32);
      }
      for (auto &e : TE) {
        u64 y = e.w == -1 ? 1 : e.w < 0 ? pt[-2 - e.w] : (e.rf == 1 ? i + 1 < m ? ch.r[i + 1] : z : ch.r[i]).w[e.w];
        (e.rf == 2 ? sum : T[e.t][e.lam][e.q][e.ka]) ^= km(e.co, e.vw ? y >> e.j & 1 : y & bm(e.j));
      }
      for (int c = 0; c < 128; c++)
        for (int k = 0; k < 9; k++)
          if (-T[0][c / 8][c % 8][0] & T[1][c / 8][c % 8][k] ^ T[2][c / 8][c % 8][k]) bad[c * 16 + k]++;
      bitrows(ch.r[i], A, B, C);
      for (int c = 0; c < 256; c++)
        if (((u32 *)A)[c] & ((u32 *)B)[c] ^ ((u32 *)C)[c]) bad[4096 + c]++;
    }
    if (sum) bad[122 * 16]++;
    return bad;
  };
  MI all, one, fre;
  for (auto &e : TE)
    if (e.t) all[(e.lam * 8 + e.q) * 16 + e.ka];
  for (int c = 0; c < 256; c++) all[4096 + c];
  int n = 0, df = 0, ac = 0, pt = atoi(a[5]), np = atoi(a[6]), ct = 0;
  auto go = [&](int w) {
    if (ct++ % np != pt) return;
    auto b = plain();
    auto pf = prove(ch);
    int ok = !gadget(ch.st.hr, 0, in, ch.st, pf, 0);
    fast = 1;
    n++;
    ac += ok;
    if (ok != b.empty()) df++, printf("DIFFER word %d\n", w);
    if (b.size() == 1) one[b.begin()->first]++;
    if (ok) fre[w]++;
  };
  Wd k[8];
  for (auto &x : k) x = rw4();
  w.make(9, 40);
  File F;
  {
    F.w = F.lo = 9;
    F.D = DEP;
    memcpy(&F.prev, w.hr, 32);
  } // a file of full depth: one path, other nodes random
  auto deep = [&](u64 a, int D, int u, int j) {
    Rw r = {};
    row_tag(r, k[j], 9);
    for (int i = 0; i < 16 * XA; i++) r.w[i] = rn();
    r.w[4 * u + 3] = r.w[wG + 3] / 2;
    r.w[4 * u + 7] = r.w[wG + 3] / 2 | 1ull << 63;
    for (int h = 0; h < D; h++) {
      Wd y = Hh(PK, r.w + 16 * h, h ? cN : cL);
      memcpy(r.w + 16 * (h + 1 < D ? h + 1 : DEP) + 4 * (a >> 2 * h & 3), &y, 32);
    }
    row_fin(r, D, a & (1ull << 2 * D) - 1, u, F.pos(), &F.prev[0]);
    Wd c = Hh(&F.prev[0], r.w + 16 * DEP, F.pos());
    auto q = w.rows(k[j], 3);
    q.insert(q.begin(), r);
    ch = Ch();
    ch.add(j, &c[0], k[j], q);
  };
  auto fix = [&](int h, int D, u64 a) {
    u64 *r = ch.r[0].w;
    for (; h < D; h++) {
      Wd y = Hh(PK, r + 16 * h, h ? cN : cL);
      memcpy(r + 16 * (h + 1 < D ? h + 1 : DEP) + 4 * (a >> 2 * h & 3), &y, 32);
      if (h + 1 == D) memcpy(r + wTT, &y, 32);
    }
    Wd c = Hh(r + wPV, r + 16 * DEP, r[wPC]);
    memcpy(ch.st.hr, &c, 32);
  };
  for (int q = 0; q < 4; q++) {
    u64 a = 0x5555555555555555 * q;
    for (int h = 1; h <= DEP; h++)
      for (int l = 0; l < 4; l++) {
        deep(a, DEP, q % 3, q);
        ch.r[0].w[16 * h + 4 * q + l] ^= 1ull << rn() % 64;
        fix(h, DEP, a);
        go(-1);
        deep(a, h, q % 3, q);
        ch.r[0].w[wTT + l] ^= 2;
        ch.r[0].w[16 * DEP + 4 * q + l] ^= 2;
        fix(h, h, a);
        go(-2);
      }
    for (int h = 0; h < DEP; h++) {
      deep(a, h + 1, 0, q);
      ch.r[0].w[wS2] ^= 1 << h;
      go(-3);
    }
  } // one word of one link
  for (int u = 0; u < 3; u++)
    for (int l = 0; l < 8; l++) {
      deep(rn(), 1, u, u);
      u64 *r = ch.r[0].w;
      r[wLO + l] ^= 1;
      borrow(r + wLO, r + wG, r + wBW);
      borrow(r + wG, r + wHI, r + wBW + 4);
      go(-4);
    }
  for (int j = 0; j < MR; j++) {
    for (int i = 0; i < NST; i++) {
      deep(0, 2, 1, j);
      ((u64 *)&ch.st)[i] ^= 1;
      go(-100 - i);
    }
    auto R = [&](int i) { return ch.r[i].w; };
    u64 b = 1 << j;
    deep(0, 2, 1, j);
    R(4)[wRID] = R(4)[wEN] = b;
    R(4)[wPC] = R(3)[wPC] & bm(0x38);
    memset(ch.st.r[j].ka, 0, 32);
    for (int i = 0; i < 4; i++) R(i)[wRID] = R(i)[wST] = 0;
    R(4)[wST] = 0;
    R(3)[wEN] = b;
    ch.st.r[j].be = 0;
    go(-5); // id on a dead row
    deep(0, 2, 1, j);
    R(0)[wRID] = R(0)[wST] = 0;
    R(1)[wST] = b;
    go(-6);
    deep(0, 2, 1, j);
    {
      Rw s = ch.r[0];
      ch.r[1] = s;
      memcpy(R(1) + wO, s.w + wPV, 32);
      R(1)[wRID] = 0;
      R(0)[wST] = 0;
      ch.r[2] = ch.r[3] = ch.r[4] = {};
      memcpy(R(2) + wO, s.w + wPV, 32);
      go(-7);
    }
  } // start on a continued row; start that ends the id
  for (int l = 0; l < 4; l++) {
    deep(1, 2, 0, l);
    ch.r[0].w[wPV + l] = ch.r[1].w[wO + l] ^= 8;
    fix(2, 2, 1);
    go(-9);
  }
  for (int l = 0; l < 2; l++) {
    deep(1, 2, 0, l);
    u64 *r = ch.r[0].w;
    memcpy(r + 4 * l, r + wG, 32);
    memcpy(r + wLO, r, 64);
    borrow(r + wLO, r + wG, r + wBW);
    borrow(r + wG, r + wHI, r + wBW + 4);
    fix(0, 2, 1);
    go(-10);
  } // false prev; member at either end
  for (int i = 0; i < 244; i++) {
    deep(0, 1, 1, 0);
    u64 *x = ch.r[5].w;
    if (i > 239) x[i < 242 ? wD0 + i - 240 : wC0 + i - 242] = 5;
    u32 v[NN + 1] = {}, *V = v + 1;
    memcpy(V, x + AX, 8 * NAX);
    int kk = 0;
    auto nd = [&] {
      auto &q = blake.n[kk];
      u32 y = V[q.x] ^ V[q.y];
      V[2 * NAX + kk++] = y >> q.r | y << 32 - q.r;
    };
    auto ad = [&](int t) {
      int p = blake.a[t].p;
      if (p >= H0 + 232) V[p] = V[blake.a[p - H0].p] + (p - H0 == i) * 16;
      V[H0 + t] = V[p] + V[blake.a[t].q] + (t == i) * 16;
    };
    if (i == 239) V[H0 + i] = 16;
    for (int u = 0; u < 29; u++)
      for (int g = 0; g < 4; g++) {
        ad(8 * u + g);
        nd();
        ad(8 * u + 4 + g);
        if (u < 28) nd();
      }
    memcpy(x + wS, V + H0, 960);
    for (auto &e : TE)
      if (e.lam == 15 && e.q == 3 && e.w >= wS) x[wG + e.ka] ^= km(e.co, x[e.w] & bm(e.j));
    memcpy(x + wLO, x + wG, 32);
    memcpy(x + wHI, x + wG, 32);
    go(-8);
  } // one false sum, carried on
  for (int r : {0, 1, 3, 4, 5})
    for (int i = AX; i < 16 * NSL; i++)
      if (i < wS || i >= wBW)
        for (int z = 0; z < 64; z += i >= wPC && i <= wEN ? 1 : 21) {
          if (r == 5 && i >= wLO && i < wTT || i >= wRID && i <= wEN && z > 9 || i == wSEL && z > 9 && z < 50 || i == wWW && z % 8 ||
              i == wPC && z % 4)
            continue;
          deep(6, 2, 1, 3);
          u64 *x = ch.r[r].w;
          x[i] ^= 1ull << z;
          if (i < wLO && r > 3) x[i + 4] = x[i + 8] = x[i];
          go(r * 1000 + i - AX);
        }
  printf("n %d accepted %d differ %d\nsingle", n, ac, df);
  for (auto &x : one) printf(" %d", x.first);
  printf("\nall");
  for (auto &x : all) printf(" %d", x.first);
  printf("\nfree");
  for (auto &x : fre) printf(" %d", x.first);
  puts("");
}
if (md == 'u') {
  int J = atoi(a[6]), n = atoi(a[7]), D = 13;
  Wd k[4], c = {};
  for (auto &x : k) x = rw4();
  vector<Rw> q[4];
  for (int w = 0; w < n; w++) {
    u64 R[16], p[4];
    for (auto &x : R) x = rn();
    for (int j = 0; j < J; j++) {
      Rw r = {};
      row_tag(r, k[j], w);
      for (int i = 0; i < 16 * D; i++) r.w[i] = rn();
      r.w[3] = r.w[wG + 3] / 2;
      r.w[7] = r.w[3] | 1ull << 63;
      p[j] = rn() >> 40 | (u64)j << 24;
      for (int h = 0; h < D; h++) {
        Wd y = Hh(PK, r.w + 16 * h, h ? cN : cL);
        memcpy((h + 1 < D ? r.w + 16 * h + 16 : R) + 4 * (p[j] >> 2 * h & 3), &y, 32);
      }
      q[j].push_back(r);
    }
    u64 ps = w | (u64)w << 24 | cC;
    for (int j = 0; j < J; j++) memcpy(q[j][w].w + 16 * DEP, R, 128), row_fin(q[j][w], D, p[j], 0, ps, &c[0]);
    c = Hh(&c[0], R, ps);
  } // mode u reps J n: times on rows of depth 13 (random siblings)
  for (int j = 0; j < J; j++) std::reverse(q[j].begin(), q[j].end()), ch.add(j, &c[0], k[j], q[j]), vector<Rw>().swap(q[j]);
  vector<double> t;
  vector<u64> pf;
  for (int i = atoi(a[5]); i--;) {
    ch.st.z[1]++;
    double z = now();
    pf = prove(ch);
    t.push_back(now() - z);
  }
  double f0 = t[0];
  std::sort(t.begin(), t.end());
  u64 hs = 0;
  for (u64 y : pf) hs = hs * 0x9e3779b97f4a7c15 + y;
  rusage ru;
  getrusage(RUSAGE_SELF, &ru);
  printf("sum %016lx rows %d cold %.1f min %.1f med %.1f MB %ld bad %d\n", hs, ch.n, f0, t[0], t[t.size() / 2], ru.ru_maxrss >> 10,
         gadget(&c[0], 0, in, ch.st, pf, 0));
}
