// extractor.h: straight-line extractor of the child's commitment, with a quasi-linear erasure decoder (additive FFT; locator by a product
// tree over aligned cosets); counts products in GF(2^64). Inputs: an unordered oracle log, and coins, tops, mask, last word read off the
// proof.
#include <unordered_map>
#include <omp.h>
static std::unordered_multimap<u64, u32> IX;
static const LE_ *look(u64 T, const u64 *dg) {
  auto r = IX.equal_range(T);
  for (auto p = r.first; p != r.second; ++p)
    if (!memcmp(LG_[p->second].o, dg, 32)) return &LG_[p->second];
  return 0;
}
struct Lv {
  int l, d, w;
  u64 M;
  vector<u64> a, c;
  struct Gr {
    int G, h, n;
  };
  vector<Gr> g;
  void down(int i, u64 x, const u64 *dg) {
    if (i < 0) {
      vector<u64> y(4 + 8 * ncol(w));
      for (int b = ncol(w); b--;) {
        auto e = look(TG(K_COL, l, b) | x, dg);
        if (!e) return;
        memcpy(&y[4 + 8 * b], e->in + 4, 64);
        dg = e->in;
      }
      memcpy(&y[0], dg, 32);
      a.push_back(x);
      c.insert(c.end(), y.begin(), y.begin() + w);
      return;
    }
    auto q = g[i];
    auto e = look(TG(K_NODE, l, 2 * q.G + (q.n > 1)) | x, dg);
    if (!e) return;
    for (u64 k = 0; k < 1u << q.n; k++)
      if (!(k << q.h & ~M)) {
        if (q.n == 1) {
          down(i - 1, x | k << q.h, e->in + 4 * k);
          continue;
        }
        int u = k % 4 == 3 ? 2 : k / 4, v = k % 4 == 3 ? k / 4 : k % 4;
        auto z = look(TG(K_NODE, l, 2 * q.G) | x | (u64)(u > 1 ? 5 : u) << q.h, e->in + 4 * u);
        if (z) down(i - 1, x | k << q.h, z->in + 4 * v);
      }
  }
  void walk(int t, const vector<u64> &top) {
    int cp = cap(d);
    for (int h = d, G = 0; h > cp; G++) {
      int n = h < 3 ? 1 : 3;
      h -= n;
      g.push_back({G, h, n});
    }
    for (u64 j = 0; j < t; j++)
      for (u64 b = 0; b <= cp; b++)
        if (!(b & ~M)) down(g.size() - 1, j << d | b, &top[4 * ((j << cp) + b)]);
  }
};
static vector<E> evall(const vector<E> &f, long n) {
  int e = lgc(f.size());
  vector<E> o(n);
  _Pragma("omp parallel for") for (long s = 0; s < n; s += 1L << e) {
    E *g = &o[s];
    std::copy(f.begin(), f.end(), g);
    for (int b = e; b--;)
      for (long x = 0; x < 1L << e; x++)
        if (!(x >> b & 1)) g[x] += ek(g[x + (1L << b)], omf((s | x) >> b)), g[x + (1L << b)] += g[x];
  }
  return o;
}
static double NP[5];
static void ft(u64 *g, int e, u64 s, int iv) {
  for (int q = 0; q < e; q++) {
    int b = iv ? q : e - 1 - q;
    long h = 1L << b;
    for (long o = 0; o < 1L << e; o += 2 * h) {
      u64 c = omf((s | o) >> b), *p = g + o;
      if (iv)
        for (long x = 0; x < h; x++) p[x + h] ^= p[x], p[x] ^= km(c, p[x + h]);
      else
        for (long x = 0; x < h; x++) p[x] ^= km(c, p[x + h]), p[x + h] ^= p[x];
    }
  }
}
static int extract(Shape &S, Fmt f, vector<Rw> &out, int mode) {
  IX.clear();
  IX.reserve(LG_.size());
  for (u32 i = 0; i < LG_.size(); i++) IX.insert({LG_[i].T, i});
  vector<E> cur = EX_.f;
  vector<u64> co;
  for (int l = S.nl; l--;) {
    Lv L;
    L.l = l;
    L.d = S.d[l];
    int w = L.w = S.w[l];
    L.M = EX_.mk | (1 << L.d) - (1 << f.LR - 4);
    L.walk(S.t[l], EX_.top[l]);
    long n = (long)S.t[l] << L.d, K = S.k[l], nc = L.a.size();
    u64 fr = ~L.M & (1 << L.d) - 1;
    long cs = 1L << __builtin_popcountll(fr), A = S.ag[l], keep = (A + cs - 1) / cs;
    if (mode == 2 && !l) keep = (K - 1) / cs;
    vector<long> pm(nc);
    for (long i = 0; i < nc; i++) pm[i] = i;
    for (long i = nc; i > 1; i--) std::swap(pm[i - 1], pm[rn() % i]);
    for (long i = keep; i < nc; i++) L.c[pm[i] * w + rn() % w] ^= rn() | 1; // all but the least agreement is junked
    auto &cr = EX_.cr[l];
    if (mode == 1 && l == 1) {
      u64 *y = &L.c[pm[0] * w];
      E d(rn(), rn(), rn()), e = d * cr[1];
      for (int i = 0; i < 3; i++) y[i] ^= e.a[i], y[3 + i] ^= d.a[i];
    } // control: an error in the kernel of the fold (a bad coin)
    auto ev = evall(cur, n);
    vector<std::pair<u64, long>> P;
    for (long i = 0; i < nc; i++) {
      u64 *y = &L.c[i * w];
      E v, h;
      if (l)
        for (int r = 0; r < w / 3; r++) v += cr[r] * E(y[3 * r], y[3 * r + 1], y[3 * r + 2]);
      else {
        for (int r = 0; r < w; r++) v += ek(cr[r], y[r]), h += ek(cr[r], y[r] ^ bar(y[r]));
        v += h * (EX_.r0 + E(BT[32]));
      }
      for (long s = 0; s < cs; s++) {
        u64 x = L.a[i] | _pdep_u64(s, fr);
        if (ev[x] == v) P.push_back({x, i});
      }
    }
    printf(" level %d: n %ld columns found %ld x %ld, agreement %zu (a %ld, k %ld)\n", l, n, nc, cs, P.size(), A, K);
    if (P.size() < K) return 1;
    int e = lgc(K), b = e;
    long s0 = -1;
    for (; s0 < 0; b++) {
      vector<long> c((n >> b) + 1);
      for (auto &p : P)
        if (++c[p.first >> b] >= K) s0 = p.first >> b << b;
    }
    long M = 1L << --b, s1 = s0 ^ M;
    vector<int> id(M, -1);
    for (auto &p : P)
      if (p.first >> b == s0 >> b) id[p.first - s0] = p.second; // least aligned coset with k agreeing points
    vector<u64> A_(M), B_(M);
    vector<u8> al(M);
    for (long x = 0; x < M; x++)
      A_[x] = id[x] >= 0, B_[x] = 1, al[x] = id[x] < 0; // locator of a block of 2^j points: A on the block, B on its sibling
    for (int j = 1; j <= b; j++) {
      long h = 1L << j - 1;
      _Pragma("omp parallel for") for (long o = 0; o < M; o += 2 * h) {
        for (long x = 0; x < h; x++) {
          u64 y = km(A_[o + x], B_[o + h + x]);
          A_[o + h + x] = km(A_[o + h + x], B_[o + x]);
          A_[o + x] = y;
        }
        u64 *g = &B_[o];
        if (al[o] &= al[o + h]) std::fill(g, g + 2 * h, 1);
        else memcpy(g, &A_[o], 16 * h), ft(g, j, s0 + o, 1), ft(g, j, s0 + o ^ 2 * h, 0);
      }
      NP[2] += M + M * j;
    }
    {
      vector<u64> p(1L << e);
      u64 a = 1;
      for (long x = 0; x < 1L << e; x++) p[x] = a, a = km(a, B_[x]);
      a = kinv(a);
      for (long x = 1L << e; x--;) {
        u64 y = km(a, p[x]);
        a = km(a, B_[x]);
        B_[x] = y;
      }
      NP[2] += (3L << e) + 126;
    }
    co.assign((size_t)w << e, 0);
    long hi = 0;
    _Pragma("omp parallel for reduction(+:hi)") for (int r = 0; r < w; r++) {
      vector<u64> g(M);
      for (long x = 0; x < M; x++)
        if (id[x] >= 0) g[x] = km(A_[x], L.c[(long)id[x] * w + r]);
      ft(&g[0], b, s0, 1);
      for (int j = b; j-- > e;) {
        u64 c = omf(s1 >> j);
        for (long x = 0; x < 1L << j; x++) g[x] ^= km(c, g[x + (1L << j)]);
      }
      ft(&g[0], e, s1, 0);
      for (long x = 0; x < 1L << e; x++) g[x] = km(g[x], B_[x]);
      ft(&g[0], e, s1, 1);
      for (long x = K; x < 1L << e; x++) hi += !!g[x];
      memcpy(&co[(size_t)r << e], &g[0], 8L << e);
    }
    NP[0] += 3 * n * e / 2;
    NP[1] += nc * (l ? 2 * w : 6 * w + 6);
    NP[3] += w * (2 * M + M * b / 2 + (e + 1L << e));
    NP[4] += 3 * n * e / 2 + 3 * w * (P.size() + (1L << e));
    printf("  coset 2^%d, high coefficients %ld\n", b, hi);
    vector<E> mix(1L << e), rc(w);
    for (int r = 0; r < w; r++) {
      vector<u64> g(&co[(size_t)r << e], &co[(size_t)r << e] + (1L << e));
      std::copy(g.begin(), g.end(), &co[(size_t)r << e]);
      rc[r] = E(rn(), rn(), rn());
      for (long i = 0; i < 1L << e; i++) mix[i] += ek(rc[r], g[i]);
    }
    ev = evall(mix, n);
    long bad = 0;
    for (auto &p : P) {
      E v;
      for (int r = 0; r < w; r++) v += ek(rc[r], L.c[p.second * w + r]);
      bad += !(v == ev[p.first]);
    }
    if (bad) {
      printf("  rows miss the agreement set at %ld points\n", bad);
      return 2;
    }
    if (l) {
      cur.assign(1L << lgc(S.k[l - 1]), E());
      for (int r = 0; r < w; r++)
        for (long i = 0; i < K; i++) cur[r / 3 * K + i].a[r % 3] = co[((size_t)r << e) + i];
    }
  }
  printf("products lg: evaluate %.1f, fold columns %.1f, locator %.1f, rows %.1f, sum %.2f; optional check %.1f\n", log2(NP[0]),
         log2(NP[1]), log2(NP[2]), log2(NP[3]), log2(NP[0] + NP[1] + NP[2] + NP[3]), log2(NP[4]));
  u64 a[64], b[64];
  for (int i = 0; i < 64; i++) a[i] = BT[i], b[i] = 1ull << i;
  for (int c = 0; c < 64; c++) {
    int p = c;
    while (!(a[p] >> c & 1)) p++;
    std::swap(a[p], a[c]);
    std::swap(b[p], b[c]);
    for (int i = 0; i < 64; i++)
      if (i != c && a[i] >> c & 1) a[i] ^= a[c], b[i] ^= b[c];
  }
  out.assign(f.J << f.LR, Rw{});
  int e = lgc(S.k[0]);
  for (int m = 0; m < f.J << f.LR; m++) {
    int s = m >> 4 & f.J - 1, i = m & 15 | m >> 4 + f.LJ << 4, rv = 0;
    for (int j = 0; j < f.LR; j++) rv |= (i >> j & 1) << f.LR - 1 - j;
    for (int k = 0; k < NSL * 16; k++) {
      u64 y = co[((size_t)(s * 16 + k % 16) << e) + ((k / 16) << f.LR) + rv], z = 0;
      for (; y; y &= y - 1) z ^= b[__builtin_ctzll(y)];
      out[m].w[k] = z;
    }
  }
  return 0;
}
