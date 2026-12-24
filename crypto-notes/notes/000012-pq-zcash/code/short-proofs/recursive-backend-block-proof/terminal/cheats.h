// The tests, included inside main() of terminal.cpp: cheating provers, and the ranks of the masked views.
// "accepted a of b false, c of d untouched" means that the cheat took effect in b runs, of which a were accepted,
// and changed nothing that matters in d runs, of which c were accepted.
ld(v[4], v[5]);
int nt = atoi(v[6]), k = 0, z = 0;
lgv = 0;
Cheat g;
g.s = getenv("SEED") ? atol(getenv("SEED")) : time(0);
printf("seed %lu\n", g.s);
auto V = [&] { return run(im, l, pf, 0); };
auto P = [&](long f = -1, int c2 = 0, Cheat ct = Cheat()) { return run(im, l, pf, 1, f, c2, ct); };
#ifdef TOY
if (getenv("JDEL")) JDEL = atoi(getenv("JDEL"));
if (*v[1] == 'y') {
  FIXC = 2;
  MOFF = nt;
  wit();
  P(-1, 2);
  const GF &K = field(128);
  size_t n = pf.size() / 16, r = 0, m = n + 40;
  BV y = pf;
  vector<vector<F>> B(n);
  for (size_t s = 0; s < m; s++) {
    P(-1, 2);
    vector<F> x(n + 4);
    for (size_t i = 0; i < 16 * n; i++) ((u8 *)&x[0])[i] = pf[i] ^ y[i];
    for (size_t i = 0; i < n; i++)
      if (x[i]) {
        if (B[i].empty()) {
          K.tabm(K.inv(x[i]), &x[0], &x[0], n);
          B[i] = x;
          r++;
          break;
        }
        H0::axp(x[i], &B[i][0], &x[0], n);
      }
  }
  Params p(im.f[0].par);
  auto &a = p.ly[0];
  printf("masks off %d: view %zu words, %zu samples, rank over K %zu, expected %zu\n", MOFF, n, m, r,
         n - 21 - 2 - a.I("jq") - a.I("jnp"));
  return 0;
} // Y and the pad of ya fixed; 21 ring words and R of the shut column are constant
if (*v[1] == 'z') {
  FIXC = 1;
  MOFF = nt;
  setbuf(stdout, 0);
  printf("false rows %ld\n", wit());
  P(-1, 4);
  BV y = pf;
  double t = now();
  int ok = P(-1, 2);
  printf("run %d %s %.1f ms\n", ok, why, 1e3 * (now() - t));
  long n = hit_, w = n / 512 + 1, r = 0;
  printf("ya moves with its pad: %d\n", memcmp(&y[n / 8 - 121], &pf[n / 8 - 121], 8) != 0);
  Params p(im.f[0].par);
  auto &a = p.ly[0];
  string fn = "d/rank." + to_string(MOFF);
  if (!getenv("RANK")) {
    FILE *f = fopen(fn.c_str(), "ab");
    for (int i = 0; i < 1000; i++) P(-1, 2), fwrite(&pf[0], 1, pf.size(), f);
    return 0;
  } // samples in slices, then RANK=1
  y = rd(fn.c_str());
  vector<Z *> B(n, 0);
  long m = y.size() / pf.size();
  for (long s = 1; s < m; s++) {
    Z *x = amalloc<Z>(w);
    memset(x, 0, 64 * w);
    for (size_t i = 0; i < pf.size(); i++) ((u8 *)x)[i] = y[s * pf.size() + i] ^ y[i];
    for (long i = 0; i < n; i++)
      if (((u8 *)x)[i / 8] >> i % 8 & 1) {
        if (!B[i]) {
          B[i] = x;
          r++;
          break;
        }
        for (long j = i / 512; j < w; j++) x[j] ^= B[i][j];
      }
  }
  printf("masks off %d: view %ld bits, %ld samples, rank %ld, expected %ld\n", MOFF, n, m, r,
         n - 256 - 2 * a.I("s") - 2 * a.I("q") * a.I("L"));
  return 0;
}
#endif
if (*v[1] == 'c') {
  for (int i = 7; i + 1 < c; i += 2) {
    ld(v[i], v[i + 1]);
    long b = wit(-1, g.r64(), nt);
    k = 0;
    for (int e = 0; e < 2; e++) P(-1, e), k += V();
    printf("%s cheat %d: false rows %ld, accepted %d/2 %s\n", v[i], nt, b, k, why ? why : "");
    fflush(stdout);
  }
  return 0;
} // cycle: false inputs, proved all the same
if (*v[1] == 'w') {
  F s[2] = {};
  BV y = q->cy->wit(in, s, sdP, 0, 0);
  auto u = pubs(l, *q);
  for (size_t j = 8 * nt; j < y.size(); j += 8 * atoi(v[7])) {
    size_t i = j + g.r64() % 8;
    if (i >= y.size()) break;
    u8 m = 1 << g.r64() % 8;
    y[i] ^= m;
    if (!q->run(&y[0], &u[0])) printf("free %zu %d\n", i, m);
    y[i] ^= m;
    z++;
  }
  printf("flips %d\n", z);
  return 0;
} // census: one flip in each stride of 8*v[7] bytes of the program's input, from byte 8*nt
if (getenv("HM")) {
  for (int i = 0; i < 24; i++) {
    Cheat ct;
    ct.mode = 1;
    ct.s = g.r64();
    ct.dl = i;
    wit();
    P(-1, 0, ct);
    int h = hit_;
    printf("message %d: flipped %d accepted %d\n", i, h, V());
  }
  return 0;
}
if (q->top) {
  ctd = 16;
  int dl = getenv("DL") ? atoi(getenv("DL")) : 0;
  struct {
    int c, e, d;
    const char *s;
  } M[] = {{0, 1, 54, "leafless D"},
           {0, 2, 54, "leafless item S"},
           {32, 1, 30, "leafless D, first layer solved"},
           {96, 2, 30, "leafless S, six layers solved"},
           {64, 1, 31, "leafless D, tree solved"},
           {64, 3, 31, "cell listed once more than held, tree solved"},
           {576, 2, 6, "leafless S, tree and last slot word solved"},
           {576 | 5 << 20, 2, 50, "and the value of TP solved"},
           {576 | 3 << 20, 1, 51, "and carried through the suffix"},
           {576 | 4 << 20, 1, 99, "and a false table value"},
           {1, 0, 54, "live bit flipped"},
           {65, 0, 31, "live bit flipped, tree solved"},
           {2, 0, 32, "false index"},
           {130, 0, 31, "false index, y solved"},
           {258, 0, 33, "false index, w solved"},
           {322, 0, 34, "false index, w and tree solved"},
           {3, 4, 32, "anchor off the table"},
           {323, 4, 34, "anchor off the table, solved"},
           {4, 4, 53, "proved on the old table"},
           {5, 4, 52, "tables switched in the suffix"},
           {0, 5, 4, "batch byte"},
           {512, 5, 6, "batch byte, slot word solved"},
           {0, 6, 4, "D and list changed alike"},
           {0, 7, 4, "item S and list changed alike"}};
  BV sl = l, st = tb, si = in;
  size_t n = l.size() / 64, B = nt_len(), N = 1 << q->H[12], Z = B - 66 * N;
  for (auto &m : M)
    if (!dl || m.d == dl) {
      k = z = 0;
      for (int i = 0; i < nt; i++) {
        u64 r = g.r64() >> 1 | 1ULL << 60;
        size_t j = r % n, c = r / n % (in.size() / B * N);
        u8 *p = &in[c / N * B];
        c %= N;
        if (m.e == 1 || m.e == 2) l[64 * j + 32 * m.e - 9] ^= 4;
        if (m.e == 3)
          for (size_t x = 0; x < n; x++) memcpy(&l[64 * x], &sl[64 * j], 64);
        if (m.e == 4) {
          if (m.c % 8 == 3)
            for (size_t x = 0; x < in.size() / B * N; x++)
              if (u8 *y = &in[x / N * B + Z + x % N * 66]; !memcmp(y, &l[64 * j], 32))
                r += *(uint16_t *)(y + 64) - r % (tb.size() / 32);
          tb[r % (tb.size() / 32) * 32] ^= 1;
        }
        if (m.e == 5) p[64 * N + r / 7 % (Z - 64 * N)] ^= 2;
        if (m.e > 5) {
          for (size_t x = 0; x < n; x++)
            if (!memcmp(&l[64 * x], p + Z + 66 * c, 32)) j = x; // a listed slot keeps its place
          (m.e > 6 ? p[64 * c + 40] : p[Z + 66 * c + 3]) ^= 1;
          memcpy(&l[64 * j], p + Z + 66 * c, 32);
          memcpy(&l[64 * j + 32], p + 64 * c + 32, 32);
        }
        z += wit(-1, r, 16 | m.c | dl << 10) > 0;
        if (m.d > 98) fT_ = ws, q->run(0, ws, -1, 0, ws);
        if (i < 2) {
          P(-1, i & !dl);
          if (!dl) fT_ = 0;
          k += V();
        }
        fT_ = 0;
        l = sl;
        tb = st;
        in = si;
      }
      printf("%s (check %d): false rows in %d of %d, accepted %d of %d\n", m.s, m.d, z, nt, k, min(nt, 2));
      fflush(stdout);
    }
  k = z = 0;
  if (dl) return 0;
}
if (q->node && *v[1] == 'n') {
  wit();
  P();
  BV p0 = pf;
  int u = V();
  for (int i = 0; i < 4; i++) {
    u8 &x = (q->cy ? l : tb)[8 * i];
    x ^= 8;
    k += V();
    x ^= 8;
  }
  wit();
  P();
  printf("honest %d, anchor changed: accepted %d/4; two proofs of one input share their points %d\n", u, k,
         !memcmp(&pf[0], &p0[0], 14));
  for (int m : {1, 3, 4, 5, 6, 7, 8, 14})
    if (m < 2 || !q->cy && (q->top ? m < 9 : m % 10 < 6)) {
      k = z = 0;
      for (int i = 0; i < nt; i++) {
        z += wit(-1, g.r64(), m % 10) > 0;
        if (m % 10 == 4) fT_ = ws, q->run(0, ws, -1, 0, ws);
        P(-1, i & 1);
        if (m < 9) fT_ = 0;
        k += V();
        fT_ = 0;
      }
      printf(
          "suffix cheat %d (1 error carried, 3 claim shifted and carried, 4 and a false table value, 5 claim shifted, 6-8 anchor word, 14 control: V takes the table values): %d false, accepted %d/%d\n",
          m, z, k, nt);
      fflush(stdout);
    }
  k = z = 0;
  if (!q->cy && !q->top) {
    BV s = l, t = tb;
    keep_ = 1;
    for (int i = 0; i < nt; i++) {
      l[l.size() - 1 - g.r64() % 64] ^= 4;
      z += wit() > 0;
      P(-1, i & 1);
      k += V();
      l = s;
    }
    keep_ = 0;
    printf("last run proved on its old statement under another list: %d false, accepted %d/%d\n", z, k, nt);
    k = z = 0;
    wit();
    P();
    if (t.size() > 32) {
      u16 *c = (u16 *)&tb[32];
      c[0]--;
      c[1]++;
      k += V();
      z += wit() > 0;
      P();
      k += V();
      tb = t;
      wit();
      P();
      tb.resize(32);
      k += V();
      tb = t;
      tb[62] = 1;
      k += V();
      tb = t;
      swap(tb[34], tb[62]);
      k += V();
      tb = t;
    } else {
      tb.resize(64);
      k += V();
      tb[32] = l.size() / 64;
      tb[33] = l.size() >> 14;
      k += V();
      tb[32]--;
      tb[34] = 1;
      k += V();
      tb = t;
    }
    printf("runs moved, dropped, padded (%d reproved false): accepted %d; honest %d\n", z, k, V());
    k = z = 0;
  }
  if (getenv("LIFT")) return 0;
}
if (q->H[14] && *v[1] == 'n' && !getenv("JN")) {
  wit();
  P();
  BV s = tb, p0 = pf;
  int u = V();
  for (int i = 0; i < 4; i++) tb[g.r64() % tb.size()] ^= 8, k += V(), tb = s;
  tb.resize(tb.size() - 32);
  k += V();
  tb = s;
  tb.insert(tb.end(), 32, 1);
  k += V();
  tb = s;
  P();
  printf("honest %d, table changed, cut, extended: accepted %d/6; two proofs of one input differ %d\n", u, k, pf != p0);
  k = 0;
  size_t N1 = (q->sh ? 1 : q->H[15]) << q->H[12], N = N1 * q->kc, e = 16 << q->cut, o = q->H[11] - (64 + e / 8) * N1,
         n = l.size() / 64;
  auto X = [&](size_t c) { return c / N1 * q->H[11] + o + (512 + e) * (c % N1 / 8) + 64 + c % 8 * 2; };
  auto Y = [&](size_t c) { return c / N1 * q->H[11] + o + 64 * (c % N1) + e * ((c % N1 + 7) / 8); };
  auto lv = [&](size_t c) { return q->cut ? in[X(c) + 1] >> 7 : c < n; };
  for (int m = 0; m < 3 + 3 * q->cut; m++) {
    k = z = 0;
    for (int i = 0; i < nt / 2; i++) {
      size_t c, d;
      do c = g.r64() % N, d = g.r64() % N;
      while (!lv(c) || m == 5 && (lv(d) || !memcmp(&in[Y(c)], &in[Y(d)], 64)));
      size_t j = Y(c), x = X(c);
      BV s2 = in;
      if (!m) tb[32 * (in[x] | in[x + 1] % 64 << 8)] ^= 1;
      if (m == 1) in[x] ^= 1;
      if (m == 2) in[x] ^= 1, memcpy(&in[j + 32], &tb[32 * (in[x] | in[x + 1] % 64 << 8)], 32);
      if (m == 3) in[x + 16] ^= 1;
      if (m > 3) in[x + 1] ^= 128;
      if (m == 5) in[X(d) + 1] ^= 128, memcpy(&in[X(d) + 16], &in[x + 16], 2);
      int b = wit() > 0;
      z += b;
      P(-1, i & 1);
      k += V();
      tb = s;
      in = s2;
    }
    const char *nm[] = {"anchor off the table", "anchor index moved", "anchor and index moved to another entry",
                        "list index moved",     "live bit dropped",   "live bit and list index given to a dead cell"};
    printf("%s, reproved: %d false, accepted %d/%d\n", nm[m], z, k, nt / 2);
    fflush(stdout);
  }
  for (size_t c = 0; c < N; c++)
    if (!lv(c)) {
      in[X(c)] ^= 5;
      printf("index of a dead slot moved: false rows %ld\n", wit());
      in[X(c)] ^= 5;
      break;
    }
  k = z = 0;
  if (getenv("LIFT")) return 0;
}
if (*v[1] == 'f') {
  for (int i = 0; i < nt; i++) {
    size_t j = g.r64() % in.size();
    u8 m = 1 << g.r64() % 8;
    in[j] ^= m;
    if (!wit()) k++, printf("byte %zu mask %d passes\n", j, m);
    in[j] ^= m;
  }
  printf("batch flips passing the rows %d/%d\n", k, nt);
  return 0;
}
if (*v[1] == 'u') {
  wit();
  const char *nm[] = {"word hashed under another tag", "Out lane 4 flipped", "digest not ground, top bits cleared",
                      "word of the node layer flipped, rehashed", "Out lanes 0-3 or In lanes flipped (no control)", "paths of the last layer over the cap", "frame byte or capacity of an inner block changed"};
  for (int m = 0; m < (getenv("MORE") ? 7 : 5); m++)
    for (int d = 0; d < 2 - (m == 4) && (m != 5 || im.f[0].par.find(" maxpath=") + 1); d++) {
#ifdef HOOKS
      TDEL = d * (m + 6 - m / 5);
#endif
      k = z = 0;
      for (int i = 0; i < nt; i++) {
        Cheat ct;
        ct.mode = m > 4 ? 12 + m : m > 3 ? 8 : m > 2 ? 1 : 7 + m;
        ct.s = g.r64();
        ct.dl = m == 1 ? 0 : m > 5 ? i % 8 : m > 3 ? 1 + i % 8 * 3 : g.r64() % (m > 2 ? 10 : 24);
        TGX = -1;
        int u = P(-1, 0, ct) && hit_;
        FRX = 0;
        z += u;
        k += u && V();
      }
      TGX = -1;
      printf("%s, TDEL %d: accepted %d of %d\n", nm[m], TDEL, k, z);
      fflush(stdout);
    }
  return 0;
}
if (*v[1] == 'k') {
  wit();
  const char *nm[] = {"seed not ground", "false seed", "chain start moved", "equal junction errors in two units",
                      "false first row"};
  Params p(im.f[0].par);
  for (int m = 0; m < 5; m++)
    for (int d = 0; d < 2; d++) {
#ifdef HOOKS
      TDEL = d * (m + 1);
#endif
      k = z = 0;
      for (int i = 0; i < nt; i++) {
        Cheat ct;
        ct.mode = 3 + m - (m > 3);
        ct.s = g.r64();
        ct.dl = m < 2 ? g.r64() % 32 : m == 2 ? i & 1 : 0;
        if (m == 3) ct.mode = 0, KER = atoi(getenv("KER"));
        int u = P(-1, 0, ct) && (hit_ || m == 3);
        KER = -1;
        z += u;
        k += u && V();
      }
      printf("%s, TDEL %d: accepted %d of %d\n", nm[m], TDEL, k, z);
      fflush(stdout);
    }
  return 0;
}
long b0 = wit();
P();
printf("false rows %ld, honest run accepted %d\n", b0, V());
if (*v[1] == 'x') return 0;
for (int i = 0; i < 20 * nt; i++) {
  size_t j = i < 5 * nt ? g.r64() % 560 : g.r64() % pf.size();
  u8 m = 1 << g.r64() % 8;
  pf[j] ^= m;
  k += V();
  pf[j] ^= m;
}
printf("proof flips accepted %d/%d\n", k, 20 * nt);
k = 0;
for (int i = 0; i < 6; i++) {
  size_t j = g.r64() % l.size();
  l[j] ^= 16;
  k += V();
  l[j] ^= 16;
}
{
  BV s = l;
  int w = 8 * q->H[13];
  l.insert(l.end(), s.end() - w, s.end());
  k += V();
  l = s;
  if (l.size() > w) {
    l.resize(l.size() - w);
    k += V();
    l = s;
    swap_ranges(&l[0], &l[32], &l[32]);
    k += V();
    l = s;
  }
}
pf.push_back(0);
k += V();
pf.pop_back();
pf.pop_back();
k += V();
printf("list changed, extended by its filler, cut, permuted; length changed: accepted %d/%d\n", k,
       9 + 2 * (l.size() > 8 * q->H[13]));
fflush(stdout);
auto T = [&](const char *nm, auto f) {
  k = z = 0;
  int u = 0;
  for (int i = 0; i < nt; i++) {
    int b = f(i) > 0;
    z += b;
    (b ? k : u) += V();
  }
  printf("%s: accepted %d of %d false, %d of %d untouched\n", nm, k, z, u, nt - z);
  fflush(stdout);
};
if (im.f[0].par.find(" jc=") + 1)
  for (int md = 10; md < 17; md++) {
    T(md == 10   ? "cell changed in the tree (odd: there only)"
      : md == 11 ? "false row, G adjusted to meet the claim"
      : md == 12 ? "del = 1"
      : md == 13 ? "G moved on a tail"
      : md == 14 ? "G moved by a word that is 0 at the pins"
      : md == 15 ? "false pin part"
                 : "false cross term, G adjusted",
      [&](int i) {
        Cheat ct;
        ct.mode = md;
        ct.s = g.r64();
        ct.dl = i;
        long b = md != 11;
        while (!b) b = wit(q->npub + g.r64() % (q->pad0 - q->npub), g.r64() | 1ULL << 40);
        P(-1, 0, ct);
        return md == 10 && JW0 && ~i & 1 ? 0 : b;
      });
    wit();
  }
if (getenv("JN")) return 0;
T("batch byte flipped, reproved", [&](int i) {
  size_t j = g.r64() % in.size();
  in[j] ^= 4;
  long b = wit();
  in[j] ^= 4;
  P(-1, i & 1);
  return b;
});
{
  BV s = l;
  T("leafless item in the list, reproved", [&](int i) {
    l = s;
    l[q->cy ? 36 + g.r64() % 64 : g.r64() % l.size()] ^= 2;
    long b = wit();
    P(-1, i & 1);
    return b;
  });
  l = s;
}
T("word shifted at its definition", [&](int i) {
  long b = wit(q->npub + g.r64() % (q->pad0 - q->npub), g.r64() | 1ULL << 40);
  P(-1, i & 1);
  return b;
});
wit();
T("trace or call bit flipped", [&](int i) {
  long f;
  do f = g.r64() >> 2;
  while (f / 32 % q->NU >= 40 && f / 32 % q->NU < q->TR);
  P(f, i & 1);
  return 1;
});
for (int md : {1, 2, 3})
  T(md == 1   ? "hidden message flipped, rehashed"
    : md == 2 ? "state bit of a Keccak call flipped"
              : "seed not ground (seed mode)",
    [&](int i) {
      Cheat ct;
      ct.mode = md;
      ct.s = g.r64();
      ct.dl = md == 2 ? i : g.r64() % 13;
      P(-1, 0, ct);
      return md == 2 || hit_;
    });
T("grinding skipped in one round", [&](int i) {
  skip_ = i < nt / 2 ? g.r64() % 20 : g.r64() % 200;
  P();
  skip_ = -1;
  return hit_ || pf.empty();
});
if (getenv("MORE") && im.f[0].par.find(" maxpath=") + 1)
  T("paths of the last layer over the cap", [&](int) {
    Cheat ct;
    ct.mode = 17;
    P(-1, 0, ct);
    return hit_;
  });
T("honest", [&](int) {
  P();
  return 0;
});
