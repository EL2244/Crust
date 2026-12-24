// resident front.  terminal s img prog|- pin threads [secretfile [fm]].  Frames: u8 op, u32 n, n x (u32 length, bytes);
// reply u8 status (0 ok, 1 refused, 2 malformed, 3 fault: no verdict), u32 us, u32 n, parts i -> JSON; v list table
// proof (lifted formats: no 32 B word of the list repeats); B stm stamp (open forms: anchor, then u32 n and n words a
// bundle; nodes: stamp = runs m | lg m bits a bundle | proof); c list table child -> proof (only with prog and secret;
// checked before release). No other operation outside test builds (f under HOOKS), no path or parameter in a frame; the
// caller's environment is cleared
if (*v[1] == 's') {
  const size_t CAP = 24576;
  if (strcmp(fd, v[4])) return 4;
  bool pr = strcmp(v[3], "-");
  if (pr && count(sec_, sec_ + 8, 0) > 7) return 5;
  int th = atoi(v[5]);
  FILE *O = fdopen(dup(1), "wb");
  freopen("/dev/null", "w", stdout);
  omp_set_num_threads(th);
  lgv = 0;
  int m0 = memfd_create("a", 0), m1 = memfd_create("b", 0);
  string n0 = "/proc/self/fd/" + to_string(m0), n1 = "/proc/self/fd/" + to_string(m1);
  try {
    for (int i = 0; i < im.nf; i++) im.pick(8 * im.f[0].np * im.f[i].room, im.f[i].k);
  } catch (Reject &) {
    return 4;
  } // every format is loaded and certified at the start
  auto put = [](int f, const BV &b) {
    if (ftruncate(f, 0) || pwrite(f, b.data(), b.size(), 0) != (long)b.size()) exit(9);
  };
  for (u8 h[5]; fread(h, 1, 5, stdin) == 5;) {
    u32 n, z;
    memcpy(&n, h + 1, 4);
    if (n > 8) return 9;
    vector<BV> a(n), r;
    for (u32 i = 0; i < n; i++) {
      if (fread(&z, 4, 1, stdin) != 1 || z >> 26) return 9;
      a[i].resize(z);
      if (fread(a[i].data(), 1, z, stdin) != z) return 9;
    }
    double t = now();
    u8 st = 2;
    try {
      if (*h == 'i' && !n) {
        string s = string("{\"terminal\": \"") + fd + "\", \"formats\": " + to_string(im.nf) +
                   ", \"cap\": " + to_string(CAP) + ", \"closer\": " + to_string(pr) + "}";
        r = {BV(s.begin(), s.end())};
        st = 0;
      }
      auto V = [&](BV &l, BV &p) { return p.size() < 1024 || p.size() > CAP || l.empty() || !run(im, l, p, 0); };
      if (*h == 'v' && n == 3) {
        tb = a[1];
        vector<array<u64, 4>> w(im.f[0].la ? a[0].size() / 32 : 0);
        memcpy(w.data(), a[0].data(), 32 * w.size());
        sort(w.begin(), w.end());
        st = unique(w.begin(), w.end()) != w.end() || V(a[0], a[2]);
      }
      if (*h == 'B' && n == 2 && im.f[0].q->cy)
        tb.clear(), st = V(a[0], a[1]);
      else if (*h == 'B' && n == 2 && im.f[0].p[3] == 53) {
        BV &s = a[0], &e = a[1], R[16];
        size_t o = 32, i = 0, m = e.size() > 1024 ? e[0] : 0, b = 0, k = 0;
        while (m > 1u << b) b++;
        e.push_back(0);
        auto bits = [&] {
          size_t p = 1 + i * b / 8;
          return p + 1 < e.size() ? (e[p] | e[p + 1] << 8) >> i * b % 8 : ~0u;
        };
        for (st = m - 1 > 15; o + 4 <= s.size(); i++) {
          memcpy(&z, &s[o], 4);
          o += 4;
          if (!z || z & 1 || z > (s.size() - o) / 32) {
            o = 0;
            break;
          }
          size_t r = bits() & (1 << b) - 1;
          st |= r > k;
          k += r == k;
          R
            [r & 15].insert(R[r & 15].end(), &s[0] + o, &s[0] + o + 32 * z);
          o += 32 * z;
        } // runs are numbered by their first bundle, none is empty, spare bits are 0
        size_t y = i * b + 15 >> 3;
        if (o != s.size() || !i)
          st = 2;
        else if (!(st |= k != m || y + 1024 > e.size() || i * b % 8 && e[y - 1] >> i * b % 8)) {
          tb.assign(&s[0], &s[32]);
          BV x, p(&e[y], &e.back());
          if (m > 1) tb.resize(64);
          for (i = 0; i < m; i++) {
            st |= R[i].size() >> 22 > 0;
            if (m > 1) ((u16 *)&tb[32])[i] = R[i].size() / 64;
            x.insert(x.end(), R[i].begin(), R[i].end());
          }
          st = st || V(x, p);
        }
      }
      if (*h == 'c' && n == 3 && (st = 3, pr) && (st = 1, a[0].size() && a[2].size() > 32)) {
        tb = a[1];
        put(m0, a[2]);
        put(m1, a[0]);
        ld(&n0[0], &n1[0]);
        att = 0;
        for (int u = 0; u < 4 && !wit(); u++, att += !q->npad) {
          st = 3;
          if (run(im, l, pf, 1) && pf.size() <= CAP && run(im, l, pf, 0)) {
            r = {pf};
            st = 0;
            break;
          }
        }
        put(m0, {});
        fill(in.begin(), in.end(), 0);
      }
#ifdef HOOKS
      if (*h == 'f' && n == 4 && pr && a[3].size() == 9) {
        tb = a[1];
        put(m0, a[2]);
        put(m1, a[0]);
        ld(&n0[0], &n1[0]);
        att = 0;
        int m = a[3][0];
        Cheat g, ct;
        memcpy(&g.s, &a[3][1], 8);
        long b, f = -1; // tests: a proof forced past false rows. 0 the child as given; 1, 3, 4, 5 suffix cheats; 2 word
                        // shifted; 6 trace bit; 7, 8 hidden message, Keccak state; 9 grinding skipped
        if (m == 2)
          b = wit(q->npub + g.r64() % (q->pad0 - q->npub), g.r64() | 1);
        else {
          b = wit(-1, g.r64(), m < 6 ? m : 0);
          if (m == 4 && q->node && !q->cy) fT_ = ws, q->run(0, ws, -1, 0, ws);
        }
        if (m == 6) do
            f = g.r64() >> 2;
          while (f / 32 % q->NU >= 40 && f / 32 % q->NU < q->TR);
        if (m == 7 || m == 8) ct.mode = m - 6, ct.s = g.r64(), ct.dl = g.r64() % 10;
        if (m == 9) skip_ = g.r64() % 40;
        run(im, l, pf, 1, f, m < 7 ? g.r64() & 1 : 0, ct);
        fT_ = 0;
        skip_ = -1;
        r = {pf, BV{(u8)(b > 0 || m > 5 && (m < 9 || hit_))}};
        st = 0;
      }
#endif
    } catch (Reject &e) {
      st = 1;
      r.clear();
    } catch (exception &) {
      st = 3;
      r.clear();
    }
    u32 y[2] = {(u32)(1e6 * (now() - t)), (u32)r.size()};
    fwrite(&st, 1, 1, O);
    fwrite(y, 4, 2, O);
    for (auto &x : r) z = x.size(), fwrite(&z, 4, 1, O), fwrite(x.data(), 1, z, O);
    fflush(O);
  }
  return 0;
}
