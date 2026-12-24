// negatives.h: modes n, c, G of child.cpp
if (md == 'n') { // false statements and witnesses; a[5] = directory for circuit witnesses
  Wd k0 = rw4(), k1 = rw4(), k2 = rw4();
  u64 x = 40;
  w.make(x, 40, {{k1, 30}});
  int acc = 0, tot = 0, em = 0, m = 3 + 9;
  quiet = 1;
  auto base = [&](Wd k, int n, u64 b) {
    ch = Ch();
    in.clear();
    ch.add(5, w.hr, k2, w.rows(k2, 3));
    ch.add(2, w.hr, k, w.rows(k, n));
    ch.add(0, w.hr, k2, w.rows(k2, 2));
    in = {act(k2, w.fl[w.fl.size() - 3].lo, 5), act(k, b, n ? 2 : -1)};
    while (in.size() < CA) in.push_back(act(rw4(), 0, -1, 0));
  };
  auto run = [&](const char *nm, int want = 0, const char *skip = 0) {
    auto pf = prove(ch);
    int b = gadget(w.hr, w.lo0, in, ch.st, pf, c > 5 && !em, skip, 1);
    if (c > 5 && !skip) emit(a[5], em++, pub);
    int ok = !b;
    if (!want) acc += ok, tot++;
    printf("%-34s %s%s", nm, ok ? "ACCEPT" : "refused", ok == want ? "" : "  <<<< UNEXPECTED");
    for (auto &q : cx.why) printf(" %s", q.first);
    puts("");
  };
  auto R = [&](int i) { return ch.r[i].w; };
  auto M = [&] { base(k1, 20, 20); }; // row m reads w = 30
  base(k0, 20, 20);
  run("honest", 1);
  base(k0, 40, 0);
  run("honest to genesis", 1);
  base(k0, 0, 40);
  run("honest young", 1);
  base(k0, 25, 20);
  run("more reads than owed", 1);
  base(k1, 9, 31);
  run("born after the spend", 1);
  ch = Ch();
  in = {act(k0, 40, -1), act(k1, 41, -1)};
  while (in.size() < CA) in.push_back(act(rw4(), 0, -1, 0));
  run("null child", 1);
  in[0].b = 39;
  run("null child, one file owed");
  in[0].j = 0;
  run("  picks a dead run");
  ch.st.r[0] = {{k0[0], k0[1], k0[2], k0[3]}, 0, 0};
  memcpy(ch.st.hr, w.hr, 32);
  run("  with its key");
  ch.st.r[0].be = 1;
  run("  be = 1");
  ch.st.r[0].be = 2;
  ch.st.r[1] = ch.st.r[0];
  ch.st.r[1].be = 1;
  in[0].j = 1;
  run("  be words cancel");
  run("  control: no bit row", 1, "be");
  base(k0, 20, 19);
  run("birth below lo");
  run("  control", 1, "owed");
  base(k1, 9, 20);
  in[1].j = 5;
  run("other run picked");
  run("  control", 1, "pick owed");
  M();
  run("member");
  run("  control: no end check", 1, "end");
  fixw = 1;
  run("  value solved");
  run("  control: no value check", 1, "value");
  fixw = 0;
  R(m)[wBW + 7] |= 1ull << 63;
  run("member, last borrow set");
  int u = __builtin_ctz(R(m)[wS2] >> bU), D = w.fl[30].D;
  auto hi = [&] {
    M();
    R(m)[wHI]++;
    borrow(R(m) + wG, R(m) + wHI, R(m) + wBW + 4);
  };
  hi();
  run("member, hi moved");
  R(m)[wS2] ^= 1 << bU + u;
  run("  no gap bit");
  hi();
  R(m)[4 * u + 4]++;
  run("  leaf moved");
  R(m)[wSEL] = 0;
  run("  unlinked");
  R(m)[wS2] &= ~0xffff;
  run("  no top link");
  hi();
  R(m)[4 * u + 4]++;
  Wd y;
  for (int h = 0; h < D; h++) {
    y = Hh(PK, R(m) + 16 * h, h ? cN : cL);
    memcpy(h + 1 < D ? R(m) + 16 * h + 16 + 4 * __builtin_ctz(R(m)[wSEL] >> 4 * h) : R(m) + wTT, &y, 32);
  }
  run("  path rehashed");
  {
    u64 s = R(m)[wS2];
    R(m)[wS2] &= ~(15 << bE);
    run("  no record pick");
    R(m)[wS2] = s;
    memcpy(R(m) + 16 * DEP + 4 * __builtin_ctz(s >> bE), &y, 32);
    run("  record changed");
    R(m)[wS2] ^= 1 << bCT;
    run("  record unlinked");
    R(m)[wS2] = s;
    y = Hh(R(m) + wPV, R(m) + 16 * DEP, R(m)[wPC]);
    memcpy(R(m) + wO, &y, 32);
    run("  and o");
    memcpy(R(m - 1) + wPV, &y, 32);
    run("  and prev above");
  }
  auto put_ = [&](Wd k, u64 ww) {
    M();
    Rw o = {};
    File g = w.fl[30];
    u64 ps = g.pos();
    g.w = ww;
    row_read(o, k, g);
    o.w[wPC] = ps;
    o.w[wRID] = 4;
    memcpy(o.w + wO, R(m) + wO, 32);
    ch.r[m] = o;
  };
  put_(k0, 30);
  run("other key in a row");
  R(m)[wRID] = 0;
  run("  run id off");
  R(m - 1)[wEN] = 4;
  R(m + 1)[wST] = 4;
  run("  end and start around it");
  put_(k0, 30);
  R(m)[wA0] = k1[0], R(m)[wA0 + 1] = k1[1], R(m)[wB0] = k1[2], R(m)[wB0 + 1] = k1[3];
  run("other sums, right key");
  {
    Rw o = ch.r[m];
    row_tag(ch.r[m], k1, 30);
    memcpy(R(m) + wG, o.w + wG, 32);
    run("right sums, other tag");
  }
  put_(k1, 31);
  run("tag of another epoch");
  R(m)[wWW] = 30 | 30ull << 32;
  run("  w matched");
  put_(k1, 30 + (1 << 24));
  run("w + 2^24");
  M();
  ch.r.erase(ch.r.begin() + m);
  ch.r.push_back({});
  run("file skipped");
  memcpy(R(m) + wO, R(m - 1) + wPV, 32);
  run("  o matched");
  R(m)[wS2] ^= 3 << bCT;
  run("  as a start");
  M();
  {
    Rw o = {};
    memcpy(o.w + wPV, R(m) + wPV, 64);
    o.w[wRID] = 4;
    ch.r[m] = o;
    run("dead row in a run");
  }
  base(k1, 9, 20);
  ch.st.r[2].lo = 20;
  run("early end, false lo");
  R(11)[wPC] ^= (31 ^ 20) << 24;
  run("  record too");
  R(11)[wPC] ^= (31 ^ 20) << 24;
  R(11)[wEN] = 0;
  run("  no end");
  R(12)[wST] ^= 4;
  run("  start as end");
  R(12)[wST] ^= 4;
  R(12)[wRID] ^= 4;
  R(13)[wRID] ^= 4;
  R(14)[wRID] = R(14)[wEN] = 4;
  R(14)[wPC] = 20 << 24;
  run("  end on a dead row");
  M();
  ch.r.erase(ch.r.begin() + 3, ch.r.begin() + 13);
  ch.r.resize(32);
  R(3)[wST] = 4;
  memcpy(R(3) + wO, R(2) + wPV, 32);
  run("run starts below hr");
  R(3)[wS2] ^= 1 << bCT;
  run("  unlinked");
  {
    World v;
    v.make(x, 40);
    M();
    ch = Ch();
    ch.add(2, v.hr, k1, v.rows(k1, 20));
    in[0].act = 0;
    in[0].j = -1;
    run("another chain");
    run("  control", 1, "hr");
    memcpy(ch.st.hr, w.hr, 32);
    run("  hr renamed");
  }
  for (int k : vector<int>{wPN, wPL, wPC, wP, wD0, wD0 + 1, wC0}) {
    base(k0, 20, 20);
    R(29)[k] = 0x9full << 56;
    run("constant on an idle row");
  }
  w.rule = 2;
  w.make(61, 40, {{k1, 41}});
  base(k0, 20, 20);
  run("two-word honest", 1);
  base(k0, 0, 60);
  run("two-word young", 1);
  base(k0, 19, 21);
  run("two-word one short");
  M();
  run("two-word member");
  w.rule = 1;
  w.make(x, 40);
  {
    base(k0, 20, 20);
    int D = w.fl[37].D;
    for (int k = 0; k < NSL * 16; k++)
      if (k < 16 * D || k >= 16 * DEP) {
        u64 d = 1ull << rn() % 64;
        R(5)[k] ^= d;
        auto pf = prove(ch);
        if (!gadget(w.hr, w.lo0, in, ch.st, pf, 0)) printf("free %d.%d %lx\n", k / 16, k % 16, d);
        R(5)[k] ^= d;
      }
    int n = 0;
    auto pf = prove(ch);
    int nr = fround;
    for (fcheat = 0; fcheat < nr; fcheat++) {
      auto q = prove(ch);
      n += !gadget(w.hr, w.lo0, in, ch.st, q, 0);
    }
    fcheat = -1;
    printf("a lie in each of %d front rounds: accepted %d\n", nr, n);
    n = 0;
    fast = 1;
    for (size_t i = 0; i < pf.size(); i += 5) {
      pf[i] ^= 1ull << i % 64;
      n += !gadget(w.hr, w.lo0, in, ch.st, pf, 0);
      pf[i] ^= 1ull << i % 64;
    }
    printf("flips %zu accepted %d\n", (pf.size() + 4) / 5, n);
    n = 0;
    for (int d : {-1, 1}) {
      auto q = pf;
      q.resize(pf.size() + d);
      n += !gadget(w.hr, w.lo0, in, ch.st, q, 0);
    }
    printf("cut or extended by a word: accepted %d\n", n);
  }
  printf("false accepted %d of %d\n", acc, tot);
}
if (md == 'c') {
  mk();
  quiet = 1;
  for (int k = 1; k < 13; k++) { // 11, 12 skip the grinding at the ring switch and at folds
    if (k == 11 && !sh->wr || k == 12 && !sh->wf) continue;
    pcs_cheat = k;
    auto pf = prove(ch);
    int b = gadget(w.hr, w.lo0, in, ch.st, pf, 0);
    printf("cheat %d: %s", k, b ? "refused" : "ACCEPT");
    for (auto &q : cx.why) printf(" %s:%d", q.first, q.second);
    puts("");
  }
}
if (md == 'G') {
  mk();
  quiet = 1;
  pcs_cheat = 12;
  long s = 0, N = atoi(a[5]);
  for (int i = 0; i < N; i++) {
    ch.st.z[1]++;
    auto pf = prove(ch);
    s += 15 - gadget(w.hr, w.lo0, in, ch.st, pf, 0);
    fast = 1;
  }
  printf("%ld %ld\n", s, 15 * N);
}
