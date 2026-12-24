// layered AND circuits. Coefficient vectors are in S-form.
#pragma once
#include "encoder.h"
static inline void shrS(const GF &f, const F *a, F *o, size_t n) {
#ifdef GFX
  if (!f.small) {
    Z h = _mm512_set1_epi64(f.SH);
    for (size_t i = 0; i < n; i += 4) {
      Z x = LD(a + i);
      STO(o + i, _mm512_shrdv_epi64(x, _mm512_bsrli_epi128(x, 8), h));
    }
    return;
  }
#endif
  for (size_t i = 0; i < n; i++) o[i] = a[i] >> f.SH;
}
struct And {
  int s8 = 0;
  void ph(const F *a, F *o, size_t n) const { phi.many(a, o, n); }
  const GF *f;
  Map phi;
  vector<F> wy, wu; // weights of the packed symbols
  int cucy(size_t p0, size_t len, F *CU, F *CY) const {
    if (s8) {
      for (size_t p = p0 / 64; p < (p0 + len) / 64; p++)
        for (size_t b = p / s8 * 8, i = p % s8 * 8; b < p / s8 * 8 + 8; b++, CU += 8, CY += 8)
          f->tabm(wu[b] >> f->SH, &f->beS[i], CU, 8), f->tabm(wy[b] >> f->SH, &f->bsS[i], CY, 8);
      return 0;
    }
    int s = f->s;
    size_t b0 = p0 / s, b1 = (p0 + len - 1) / s;
    for (size_t b = b0; b <= b1; b++) {
#ifdef GFX
      if (!f->small) {
        F *u = CU + (b - b0) * s, *y = CY + (b - b0) * s;
        int lo = 64 - __builtin_clzll(f->low) + 3 & -4, h = (s + 7) / 8 * 4;
        Z p = _mm512_broadcast_i32x4(toX(wu[b])), q = _mm512_broadcast_i32x4(toX(wy[b])),
          a = f->mulX(p, LD(&f->bsS[s - 4])), c = f->mulX(p, LD(&f->bsS[s - 4 - h])), d = f->mulX(q, LD(&f->beS[0])),
          e = f->mulX(q, LD(&f->beS[h]));
        for (int i = 0; i < h; i += 4) {
          STO(u + s - 4 - i, a);
          if (s - h - i > lo) STO(u + s - 4 - h - i, c);
          STO(y + i, d);
          STO(y + h + i, e);
          a = f->x4(a);
          c = f->x4(c);
          d = f->x4(d);
          e = f->x4(e);
        }
        f->tabm(wu[b], f->bsS.data(), u, lo);
        continue;
      }
#endif
      f->dual(wu[b], CU + (b - b0) * s);
      f->prim(wy[b], CY + (b - b0) * s);
    }
    return p0 - b0 * s;
  }
};
struct Circ {
  size_t W;
  int J;
  vector<u64> w;
  const GF *f;
  string desc;
  virtual ~Circ() {}
  virtual size_t ny(int d) = 0;
  virtual F top(Xof &, const GF &) = 0;
  virtual F pre(int d) = 0;
  virtual void yu(int d, u64 *y, F *u) = 0;
  virtual F pull(int d, const And &) = 0;
  virtual F *flat() = 0;
  virtual F truth() = 0;
  // verifier only: all layers at once (E[d]); sink receives pieces (coefficients, first bit, count) of the final
  // vector; returns the constant
  typedef function<void(const F *, size_t, size_t)> Sink;
  // verifier only: a circuit may add the weights of some symbols directly, given the map on the weights of bits
  virtual void symbols(const Map &, const GF &, vector<F> &) {}
  virtual F fused(vector<And> &E, const Sink &k) {
    F v = 0;
    for (int d = J; d >= 1; d--) v ^= pre(d), v ^= pull(d, E[d]);
    F *a = flat();
    for (size_t i = 0; i < W; i += 1600) k(a + i, i, min<size_t>(1600, W - i));
    return v;
  }
};
static inline void tpow(const GF &f, F a, F *o, int n) { // o[i]=a*t^i, S-form, n multiple of 4
#ifdef GFX
  if (!f.small) {
    if (n < 32) return f.tabm(a >> f.SH, f.beS.data(), o, n);
    int h = (n + 11) / 12 * 4;
    Z p = _mm512_broadcast_i32x4(toX(a >> f.SH)), x = f.mulX(p, LD(&f.beS[0])), y = f.mulX(p, LD(&f.beS[h])),
      z = f.mulX(p, LD(&f.beS[n - h]));
    for (int i = 0; i < h; i += 4)
      STO(o + i, x), STO(o + h + i, y), STO(o + n - h + i, z), x = f.x4(x), y = f.x4(y), z = f.x4(z);
    return;
  }
#endif
  for (int i = 0; i < n; i++) o[i] = a, a = f.xS(a);
}
#define SEL(l, z, a) ((a) & -(F)((l) >> (z) & 1))
struct Job {
  vector<u8> data;
  size_t bits;
  vector<u8> tag;
  int par = -1, off = 0;
  Dig dig{};
  int c0 = 0, nb = 0;
  string kind;
  const u64 *iv = 0;
  int prev = -1, ob = 256, fr = 0;
  u64 tg = 0;
  u64 nc = 0;
  int pn = 0, fz = 0, zg = 0, fx = 0;
  bool has() const { return iv || !SP_ && prev >= 0; }
  bool co() const { return SP_ && prev >= 0; }
  size_t cap() const { return RB * nb + (has() ? 0 : 256) - 312 * SP_; }
}; // prev: the job whose state this one continues; ob output bits are constrained; a free nonce fills fz low tag bits
   // or pn last data bits; fr: a step that ends a round
// coefficients of the bit equations: s equations are packed into one field equation, coefficient tau_u t^i (error
// 1/|F|)
struct Pk {
  Xof &x;
  const GF &f;
  F a = 0;
  int c = 0;
  F fresh() { return f.rndS(x); }
  inline F operator()() {
    if (c--) return a = f.xS(a);
    c = f.s - 1;
    return a = f.rndS(x);
  }
  void fill(F *o, int n) {
    while (n) {
      F b = (*this)();
      int m = min(n, c + 1);
      tpow(f, b, o, (m + 3) & ~3);
      a = o[m - 1];
      c -= m - 1;
      o += m;
      n -= m;
    }
  }
}; // may write 3 extra
struct Op {
  F w, v;
  const void *a;
  int n, p, k;
};
struct Add {
  function<void(int, F, F, UV<u64> &)> col;
  vector<F *> p;
  inline void operator()(int j, size_t i, F c) const { p[j][i] ^= c; }
};
typedef function<F(Pk &, const Add &)> Extra;
const int ST = 1600;
static void fgp(F *p, int e) {
  alignas(64) F q[640];
  int a = e % 5, b = (5 - e % 5) % 5, d = e % 64;
  for (int x = 0; x < 5; x++)
    for (int z = 0; z < 64; z += 4) {
      Z t = LD(p + x * 64 + z);
      STO(q + x * 128 + z, t);
      STO(q + x * 128 + 64 + z, t);
    }
  for (int x = 0; x < 5; x++)
    for (int z = 0; z < 64; z += 4)
      STO(p + x * 64 + z, X3(LD(q + x * 128 + z), LD(q + (x + a) % 5 * 128 + z), LD(q + (x + b) % 5 * 128 + z + d)));
}
static void ftheta(F *a, bool iv) {
  alignas(64) F p[320], q[320];
  for (int i = 0; i < 320; i += 4) {
    Z t = X3(X3(LD(a + i), LD(a + i + 320), LD(a + i + 640)), LD(a + i + 960), LD(a + i + 1280));
    STO(p + i, t);
    STO(q + i, t);
  } // transposed theta
  if (!iv)
    fgp(q, 1);
  else {
    for (int e = 1; e < 64; e *= 2) fgp(q, e);
    fgp(q, 128);
  }
  for (int i = 0; i < 320; i += 4) {
    Z s = LD(p + i) ^ LD(q + i);
    for (int y = 0; y < 5; y++) STO(a + y * 320 + i, LD(a + y * 320 + i) ^ s);
  }
}
static void fperm(const F *a, F *o, bool fw) {
  for (int l = 0; l < 25; l++) {
    int m = PI[l], r = ROT[l];
    if (fw) {
      memcpy(o + m * 64 + r, a + l * 64, (64 - r) * 16);
      memcpy(o + m * 64, a + l * 64 + 64 - r, r * 16);
    } else {
      memcpy(o + l * 64, a + m * 64 + r, (64 - r) * 16);
      memcpy(o + l * 64 + 64 - r, a + m * 64, r * 16);
    }
  }
}
static inline F lanesum(u64 l, const F *a) {
  F r = 0;
  while (l) {
    r ^= a[__builtin_ctzll(l)];
    l &= l - 1;
  }
  return r;
}
// batch of sponge calls, c checkpoints per call, checkpoint i spans bw[i] rounds backwards and fw[i] forwards
struct KBatch : Circ {
  int ht, sp = SP_, ow = OW;
  vector<u64> tgs;
  int cb(int i) { return ht && !i ? 24 : cr[i]; }
  u64 en(int c, int l) {
    return ht       ? l < 20             ? w[c * C * 25 + l]
                      : l > 24 && l < 29 ? w[c * C * 25 + l - 5]
                                         : 0
           : l < 25 ? ge[c * C * 25 + l]
                    : fe[(c * C + C - 2) * 25 + l];
  }
  int R, C, N = 0, K;
  vector<int> bw, fw, cr;
  vector<Job> jobs;
  Extra extra;
  F *A = 0;
  vector<vector<u64>> Xt;
  vector<u64> fe, ge;
  ~KBatch() {
    free(A);
    free(U);
    free(Rt);
  }
  KBatch(int R_, vector<int> sch, vector<Job> js, Extra ex, bool P, int ht = 0)
      : ht(ht), R(R_), jobs(move(js)), extra(move(ex)) {
    C = sch.size() / 2;
    J = 0;
    int r = 24 - R;
    for (int i = 0; i < C; i++) {
      bw.push_back(sch[2 * i]);
      fw.push_back(sch[2 * i + 1]);
      cr.push_back(r + bw[i] - ht);
      r += bw[i] + fw[i];
      J = max({J, fw[i], 2 * bw[i]});
    }
    if (r != 24) {
      puts("bad schedule");
      exit(2);
    }
    for (auto &j : jobs)
      if (j.fr && TDEL == 2) j.ob = j.zg;
    map<string, int> cn;
    for (auto &j : jobs) {
      j.c0 = N;
      N += j.nb = nblk((j.bits + 7) / 8 + j.tag.size() + j.pn / 8, j.has());
      if (ht && (SP_ || j.fz || bw[0] != 1)) exit(2);
      for (int b = 0; b < j.nb; b++) tgs.push_back(j.tg + ((u64)b << 40));
      cn[j.kind] += j.nb;
    }
    if (getenv("COUNT") && !P) {
      map<u64, int> t;
      int d = 0;
      for (auto &j : jobs)
        if (j.kind != "dummy")
          for (int b = 0; b < j.nb; b++) d += t[j.tg + ((u64)b << 40)]++ > 0;
      printf("calls %d, repeated tags %d\n", N, d);
    }
    K = N * C;
    W = (size_t)K * ST;
    desc = "calls " + to_string(N);
    for (auto &p : cn) desc += " " + p.first + "=" + to_string(p.second);
    if (P) {
      w.assign(K * 25 + 8, 0);
      vector<array<u64, 25>> fin;
      for (auto &j : jobs) {
        auto m = j.data;
        m.insert(m.end(), j.tag.begin(), j.tag.end());
        u64 a[25] = {}, x[25];
        if (j.iv) memcpy(a, j.iv, 32), a[1] ^= j.fx;
        if (j.prev >= 0) memcpy(a, &fin[j.prev], 200);
        if (j.co() && j.prev + 1 != fin.size()) exit(2);
        for (int b = 0; b < j.nb; b++) {
          kin(x, m.data(), m.size(), b, a, j.has() + 2 * j.co(), b < j.nb - 1 ? j.tg >> j.fz << j.fz : j.tg);
          if (b == j.nb - 1) x[19] ^= j.nc << 40;
          memcpy(a, x, 200);
          for (int r = 24 - R, i = 0; r <= 24; r++) {
            if (i < C && cr[i] == r) memcpy(&w[((j.c0 + b) * C + i++) * 25], a, 200);
            if (r == KER % 99 && j.kind == "dummy" && j.c0 >= N - 3 && j.c0 != N - 3 + 2 * (KER > 99)) a[7] ^= 1;
            if (r < 24) kround(a, r);
          }
          if (ht) memcpy(&w[(j.c0 + b) * C * 25 + 20], a, 40);
        }
        fin.emplace_back();
        memcpy(&fin.back(), a, 200);
      }
    }
  }
  void trace() {
    Xt.assign(J + 2, vector<u64>(K * 75));
    fe = ge = w;
    if (ht)
      for (int c = 0; c < N; c++) {
        u64 *x = &fe[c * C * 25 + 20], *y = &ge[c * C * 25];
        memset(y, 0, 200);
        memcpy(y, x, 40);
        memset(x, 0, 40);
        *x = tgs[c];
      }
    _Pragma("omp parallel for")
    for (int k = 0; k < K; k++)
      for (int d = 1; d <= J; d++) {
        u64 *x = &Xt[d][k * 75], *b = x + 25, *t = b + 25, *ff = &fe[k * 25], *g = &ge[k * 25];
        int i = k % C;
        if (d <= fw[i]) {
          ktheta(ff, 0);
          kpf(ff);
          memcpy(x, ff, 200);
          kchi(x, x, ff);
          ff[0] ^= RC[cr[i] + d - 1];
        }
        if (d <= 2 * bw[i]) {
          if (d & 1) {
            g[0] ^= RC[cb(i) - 1 - d / 2];
            memcpy(b, g, 200);
          } else {
            memcpy(b, g, 200);
            kchi(b, b, t);
            kchi(b, t, g);
            kpb(g);
            ktheta(g, 1);
          }
        }
      }
  }
  int m31 = 0; // the first m31 calls use operand ranks (3,1) for chi^-1 instead of (2,2)
  int lanes(int d, int k) {
    int i = k % C;
    return (d <= fw[i] ? 15 : 0) + (d <= 2 * bw[i] ? (k / C / nu >= m31 ? 10 : d & 1 ? 15 : 5) : 0);
  }
  size_t off(int d, int k) {
    size_t o = 0;
    int c = k / C / nu, m = min(c, m31);
    for (int i = 0; i < C; i++)
      o += m * lanes(d, i) + (c - m) * lanes(d, m31 * nu * C + i) + (i < k % C ? lanes(d, k - k % C + i) : 0);
    if (int u = k / C % nu) o += u * (ny(d) / 64 + 16);
    return o;
  }
  size_t ny(int d) { return off(d, gr ? mm * nu * C : K) * 64; }
  bool gr = 0;
  int nu = 1, mm = 1, up, pl, s8;
  vector<size_t> so;
  size_t nsy(int d) { return (ny(d) / 64 + s8 - 1) / s8 * 8; } // grouped: a symbol holds pl places of up units
  void setg(int kap, int n, int g, int s) {
    gr = 1;
    nu = n;
    up = g;
    s8 = s / 8;
    mm = (N + nu - 1) / nu;
    m31 = min(m31, mm);
    pl = kap / g;
    so = {0};
    for (int h = 0; h < n / g; h++)
      so.push_back(so[h] + (200L * C * (mm - ((mm - 1) * n + h * g >= N)) + pl - 1) / pl * 8);
    W = so.back() * kap;
    if (w.size()) {
      wc.assign(W / 64 + 8, 0);
      for (int h = 0; h < n / g; h++) _Pragma("omp parallel for")
      for (size_t q = so[h]; q < so[h + 1]; q += 8) {
        F y[8] = {};
        for (int v = 0; v < pl; v++) {
          size_t o = (q - so[h]) / 8 * pl + v, c = o / (200 * C);
          o += (c * (n - 1) + h * g) * 200 * C;
          for (int u = 0; u < g && c * n + h * g + u < N; u++)
            for (int x = ((u8 *)&w[0])[o + 200 * C * u]; x; x &= x - 1)
              ((u8 *)&y[__builtin_ctz(x)])[u * pl + v >> 3] |= 1 << (u * pl + v & 7);
        }
        Bits b;
        for (F x : y) b.put(x, kap);
        memcpy((u8 *)&wc[0] + q / 8 * kap, &b.b[0], kap);
      }
      U = amalloc<F>((size_t)mm * C * 5120);
    }
  }
  F *U = 0;
  vector<u64> wc; // grouped: coefficients = (weight of the unit) x U; wc = the committed bits
  F *ap(int k) { return gr ? U + (size_t)(k % C + k / C / nu * C) * 5120 : A + (size_t)k * 5120; }
  F *Ain(int c) { return w.size() && !gr ? ap(c * C) + ST : A + (size_t)2 * c * ST; }
  F *Aout(int c) { return w.size() && !gr ? ap(c * C + C - 1) : A + (size_t)(2 * c + 1) * ST; }
  F val(int d, int c) {
    F v = 0;
    if (ht)
      for (int l = 0; l < 29; l++) v ^= lanesum(en(c, l), Ain(c - c % nu) + 64 * l);
    auto ls = [&](const u64 *x, const F *a) {
      for (int l = 0; l < 25; l++) v ^= lanesum(x[l], a + 64 * l);
    };
    for (int k = c * C; k < c * C + C; k++) {
      int i = k % C;
      const F *a = ap(k);
      const u64 *x = &Xt[d][k * 75], *b = x + 25;
      u64 t[25];
      if (d <= fw[i])
        kchi(x, x, t), ls(t, a);
      else
        ls(&fe[k * 25], a);
      if (d > 2 * bw[i])
        ls(&ge[k * 25], a + ST);
      else if (d & 1) {
        ls(b, a + ST);
        for (int y = 0; y < 25; y += 5)
          if (c / nu >= m31)
            t[y] = b[y + 1] & b[y + 3], t[y + 1] = b[y] & b[y + 2], t[y + 2] = b[y + 1] & b[y + 2],
            t[y + 3] = b[y] & b[y + 1], t[y + 4] = 0;
          else
            t[y] = b[y] & b[y + 1], t[y + 1] = b[y] & b[y + 2], t[y + 2] = b[y] & b[y + 4],
            t[y + 3] = b[y + 1] & b[y + 2], t[y + 4] = b[y + 1] & b[y + 3],
            v ^= lanesum(b[y + 2] & b[y + 3], a + 3 * ST + 64 * (y / 5));
        ls(t, a + 2 * ST);
      } else
        kchi(b, b + 25, t), ls(t, a + 2 * ST);
    }
    return v >> f->SH;
  }
  Xof xf, xj;
  F js = 1;
  u64 g0;
  void junc(int k, F *o) {
    int sg = f->small ? 8 : 80;
    alignas(64) F t[64];
    for (int u = 0; u < ST / sg; u++) {
      if (u % 64 == 0) xf.group(g0 + 4 * k + u / 64, t, 2 - !f->small);
      tpow(*f, toF(f->mulX(toX(js), toX(t[u % 64] & f->hiM))), o + u * sg, sg);
    }
  } // junction before checkpoint k
  F fused(vector<And> &E, const Sink &sk) {
    F t = 0;
    _Pragma("omp parallel")
    {
      F *a = amalloc<F>(5 * ST), *jn = a + 5120, v = 0;
      _Pragma("omp for")
      for (int c = 0; c < N; c++)
        for (int k = c * C; k < c * C + C; k++) {
          int i = k % C;
          memcpy(a + ST, i ? jn : Ain(k / C), ST * 16);
          if (i < C - 1) junc(k + 1, jn);
          memcpy(a, i < C - 1 ? jn : Aout(k / C), ST * 16);
          for (int d = J; d >= 1; d--) v ^= pre1(d, k, a), v ^= pull1(d, k, E[d], a);
          for (int j = 0; j < ST; j += 4) STO(a + j, LD(a + j) ^ LD(a + ST + j));
          sk(a, (size_t)k * ST, ST);
        }
      free(a);
      _Pragma("omp critical")
      t ^= v;
    }
    return t >> f->SH;
  }
  void jn0(int c, F *o) {
    alignas(64) F t[ST];
    junc(c * C, t);
    memset(t + 320, 0, 16 * 1280);
    if (TDEL == 7) memset(t, 0, 5120);
    fperm(t, o, 0);
    ftheta(o, 0);
  }
  F *Rt = 0; // ht: coins on plane 0 before the last chi
  // V, grouped: the system of top() as lists of operations on each unit call, after the unit digits; same coins in the
  // same order
  vector<vector<Op>> op;
  vector<UV<u64>> kp;
  F late(vector<F> w) {
    Spm g_(sp);
    op.resize(2 * mm);
    if (TDEL == 9 && ht) return 0;
    Pk x{xf, *f};
    F v = 0;
    Add add;
    size_t z = 0;
    auto dt = [&](Job &j) { return j.kind != "leaf" && j.kind != "node" && j.kind != "dummy"; };
    for (auto &j : jobs) z += dt(j) * j.cap();
    Rt = amalloc<F>(z + 16);
    memset(Rt, 0, 16 * z);
    z = 0;
    for (auto &j : jobs) add.p.push_back(Rt + z), z += dt(j) * j.cap();
    alignas(64) F t[4200];
    auto ac = [&](int c, int p, const F *a, int n) {
      if (a >= t && a < t + 4200) a = (F *)&kp.emplace_back((u64 *)a, (u64 *)(a + n))[0];
      op[c / nu * 2 + p / ST].push_back({w[c], 0, a, n, p % ST, 1});
    };
    auto ad = [&](Job &j, int p, const F *a, int n) {
      p += 256 * (j.has() - !SP_);
      for (int m; n; n -= m, a += m, p += m) {
        int b = max(0, p) / RB, e = p - RB * b;
        m = min(n, RB - e);
        ac(j.c0 + b, 256 * !SP_ + e, a, m);
        if (SP_ && b + j.co()) ac(j.c0 + b - 1, ST + e, a, m);
      }
    };
    auto dg = [&](int c) { ac(c, ST, t, 256); };
    auto cst = [&](const void *p, int n) {
      for (int i = 0; i < n; i++)
        if (((u8 *)p)[i / 8] >> i % 8 & 1) v ^= t[i];
    };
    auto pk = [&](int n, int c0, int p0, int c1, int p1, const void *k, int nk) {
      for (int i = 0, m; i < n; i += m) {
        F b = x();
        m = min(n - i, x.c + 1);
        x.a = toF(f->mulX(toX(b >> f->SH), toX(f->beS[m - 1])));
        x.c -= m - 1;
        if (i < nk) {
          u64 y[7] = {};
          memcpy(y, k, (nk + 7) / 8);
          int e = i & 63;
          u64 *z = y + i / 64;
          F r = (z[0] | (F)z[1] << 64) >> e;
          if (e) r |= (F)z[2] << 128 - e;
          v ^= toF(f->mulX(toX(r & ~(F)0 >> 128 - m), toX(b)));
        } // n equations from the pack stream onto two places, constants k
        for (int e = 0; e < 2; e++) {
          int c = e ? c1 : c0, p = e ? p1 : p0;
          if (c >= 0) op[c / nu * 2 + p / ST].push_back({toF(f->mulX(toX(w[c]), toX(b))), 0, 0, m, p % ST + i, 0});
        }
      }
    };
    for (auto &j : jobs) {
      int n = j.cap() - j.bits - j.pn, l = j.c0 + j.nb - 1;
      if (n > 4190 || (j.bits && j.tag.size()) || j.ob > 256) exit(2);
      if (n) x.fill(t, n), ad(j, j.bits, t, n), cst(j.tag.data(), 8 * j.tag.size());
      for (int b = 0; b < j.nb; b++) {
        int c = j.c0 + b, o = c == l ? j.fz : 0;
        u64 g = (j.tg >> j.fz << j.fz) + ((u64)b << 40) >> o;
        if (SP_) {
          if (c < l) g = j.tg >> 36 & 15;
          o = c == l ? 1280 + o : RB;
          if (c == l || TDEL != 11) pk(ST - o, c, o, b + j.co() ? c - 1 : -1, ST + o, &g, 1344 - o);
          if (!b && j.iv && (TDEL != 3 || !j.fr)) pk(256, c, 0, -1, 0, j.iv, 256);
          continue;
        }
        if (!ht) pk(ST - 64 * TL - o, c, 64 * TL + o, -1, 0, &g, 64);
        if (b || j.has() && (TDEL != 3 || !j.fr || !j.iv))
          pk(256, c, 0, b ? c - 1 : j.iv ? -1 : jobs[j.prev].c0 + jobs[j.prev].nb - 1, ST, j.iv, !b && j.iv ? 256 : 0);
      }
      if (SP_ && j.par >= 0 && jobs[j.par].nb > 1)
        x.fill(t, 256), dg(l), ad(jobs[j.par], j.off * 8, t, 256);
      else if (j.ob) {
        if (!j.fr && j.ob != 256) exit(2);
        int c = -1, p = 0;
        if (j.par >= 0) {
          auto &y = jobs[j.par];
          p = j.off * 8 - (y.has() ? 0 : 256);
          c = max(0, p) / (64 * ML);
          p += 256 - 64 * ML * c;
          c += y.c0;
        }
        if (TDEL == 1 && j.fr) {
          u8 y[40] = {};
          memcpy(y, &j.dig[4], 28);
          pk(j.ob - 32, c, p, l, ST + 288, y, j.ob - 32);
        } else if (TDEL == 8 && c < 0 && !j.fr)
          pk(224, c, p, l, ST, j.dig.data(), 224), pk(32, -1, 0, -1, 0, 0, 0);
        else
          pk(j.ob, c, p, l, j.fr ? ST + 256 : ST, j.dig.data(), c < 0 ? j.ob : 0);
      }
    }
    add.col = [&](int i, F a, F b, UV<u64> &y) {
      auto &j = jobs[i];
      int s = y.size() / 6;
      u64 *q = &kp.emplace_back(move(y))[0];
      for (int p = 32 * (j.has() - !SP_), n = j.bits / 8, m; n; n -= m, q += m, p += m) {
        int h = max(0, p) / (RB / 8), e = p - RB / 8 * h;
        m = min(n, RB / 8 - e);
        for (int z = 0, c = j.c0 + h; z <= (SP_ && h); z++, c--)
          op[c / nu * 2 + z].push_back(
              {toF(f->mulX(toX(w[c]), toX(a))), toF(f->mulX(toX(w[c]), toX(b))), q, m, 4 * !SP_ + e / 8, s});
      }
    };
    v ^= extra(x, add);
    for (size_t i = 0; i < jobs.size(); i++)
      if (dt(jobs[i])) ad(jobs[i], 0, add.p[i], jobs[i].bits);
    return v >> f->SH;
  }
  F top(Xof &x_, const GF &f_) {
    Spm g_(sp);
    f = &f_;
    if (gr && w.empty()) return xf = x_, 0;
    Pk x{x_, f_};
    if (w.size()) trace();
    A = amalloc<F>((size_t)(w.size() && !gr ? K * 16 : (N + nu) * 10) * 320 + 512);
    _Pragma("omp parallel for")
    for (int c = 0; c < max(N, mm * nu); c++) memset(Ain(c), 0, ST * 16), memset(Aout(c), 0, ST * 16);
    F v = 0;
    if (TDEL == 9 && ht) return 0;
    if (!gr) {
      g0 = x_.skip(4 * K);
      cntG -= 48 * K;
      xf = x_;
      if (w.size()) {
        _Pragma("omp parallel for")
        for (int k = 0; k < K; k++)
          if (k % C) junc(k, ap(k) + ST), memcpy(ap(k - 1), ap(k) + ST, ST * 16);
      }
    }
    Rt = amalloc<F>((size_t)N * 1536 + 16);
    memset(Rt, 0, (size_t)N * 1536 * 16);
    Add add;
    for (auto &j : jobs) add.p.push_back(Rt + (size_t)j.c0 * 1536);
    alignas(64) F t[4200];
    auto xr = [&](F *o, int n) {
      for (int i = 0; i < n; i++) o[i] ^= t[i];
    };
    auto dg = [&](int c) { xr(Aout(c), 256); };
    auto cst = [&](const void *p, int n) {
      for (int i = 0; i < n; i++)
        if (((u8 *)p)[i / 8] >> i % 8 & 1) v ^= t[i];
    };
    for (auto &j : jobs) {
      int n = j.cap() - j.bits - j.pn, l = j.c0 + j.nb - 1;
      if (n > 4190 || (j.bits && j.tag.size())) exit(2);
      if (n) x.fill(t, n), xr(Rt + (size_t)j.c0 * 1536 + j.bits, n), cst(j.tag.data(), 8 * j.tag.size());
      for (int b = 0; b < j.nb; b++) {
        int c = j.c0 + b, o = c == l ? j.fz : 0;
        u64 g = (j.tg >> j.fz << j.fz) + ((u64)b << 40) >> o;
        if (SP_) {
          if (c < l) g = j.tg >> 36 & 15;
          o = c == l ? 1280 + o : TDEL == 11 ? ST : RB;
          x.fill(t, ST - o);
          xr(Ain(c) + o, ST - o);
          if (b + j.co()) xr(Aout(c - 1) + o, ST - o);
          cst(&g, 1344 - o);
          if (!b && j.iv && (TDEL != 3 || !j.fr)) x.fill(t, 256), xr(Ain(c), 256), cst(j.iv, 256);
          continue;
        }
        n = ST - 64 * TL - o;
        if (!ht) x.fill(t, n), xr(Ain(c) + 64 * TL + o, n), cst(&g, 64 - o);
        if (b || j.has() && (TDEL != 3 || !j.fr || !j.iv)) {
          x.fill(t, 256);
          xr(Ain(c), 256);
          if (b)
            dg(c - 1);
          else if (j.iv)
            cst(j.iv, 256);
          else
            dg(jobs[j.prev].c0 + jobs[j.prev].nb - 1);
        }
      }
      if (TDEL == 1 && j.fr)
        x.fill(t, j.ob - 32), xr(Aout(l) + 288, j.ob - 32), cst(&j.dig[4], j.ob - 32);
      else if (j.ob) {
        x.fill(t, j.ob);
        if (TDEL == 8 && j.par < 0 && !j.fr) memset(t + 224, 0, 512);
        if (j.fr)
          xr(Aout(l) + 256, j.ob);
        else if (j.ob != 256)
          exit(2);
        else
          dg(l);
        if (j.par >= 0)
          xr(add.p[j.par] + j.off * 8, 256);
        else
          cst(j.dig.data(), j.ob);
      }
    }
    v ^= extra(x, add);
    for (auto &j : jobs) {
      F *s = Rt + (size_t)j.c0 * 1536;
      for (int b = 0; b < j.nb; b++) {
        int o = (SP_ ? !b && j.has() : b || j.has()) ? 256 : 0;
        F *d = Ain(j.c0 + b);
        for (int i = o; i < 64 * TL + 56 * SP_; i += 4, s += 4) {
          STO(d + i, LD(d + i) ^ LD(s));
          if (SP_ && b + j.co()) STO(d + i - ST, LD(d + i - ST) ^ LD(s));
        }
      }
    }
    if (getenv("COV")) {
      map<string, array<int, 2>> c;
      for (auto &j : jobs) {
        auto &t = c[j.kind];
        t[0] += j.nb;
        for (int b = 0; b < j.nb; b++)
          for (int i = 0; i < ST; i++) t[1] += !Ain(j.c0 + b)[i];
      }
      for (auto &t : c)
        printf("  %s: calls %d, input bits of weight 0: %d\n", t.first.c_str(), t.second[0], t.second[1]);
    }
    return v >> f->SH;
  }
  F truth() {
    F t = 0;
    if (gr) {
      for (int c = 0; c < N; c++)
        for (int l = 0; l < 25; l++) t ^= lanesum(en(c, 25 + l), Aout(c) + l * 64) ^ lanesum(en(c, l), Ain(c) + l * 64);
    } else
      for (int k = 0; k < K; k++)
        for (int l = 0; l < 25; l++)
          t ^= lanesum(fe[k * 25 + l], ap(k) + l * 64) ^ lanesum(ge[k * 25 + l], ap(k) + ST + l * 64);
    return t >> f->SH;
  }
  F pre1(int d, int k, F *a) {
    int i = k % C;
    if (d <= 2 * bw[i] && !(d & 1)) {
      ftheta(a + ST, 1);
      fperm(a + ST, a + 2 * ST, 1);
    }
    return d <= fw[i] ? lanesum(RC[cr[i] + d - 1], a) : 0;
  }
  F pre(int d) {
    vector<F> v(K, 0);
    _Pragma("omp parallel for")
    for (int k = 0; k < K; k++) v[k] = pre1(d, k, ap(k));
    F t = 0;
    for (F x : v) t ^= x;
    return t >> f->SH;
  }
  F pull(int d, const And &E) {
    vector<F> v(K, 0);
    _Pragma("omp parallel for")
    for (int k = 0; k < K; k++) v[k] = pull1(d, k, E, ap(k));
    F t = 0;
    for (F x : v) t ^= x;
    return t >> f->SH;
  }
  void yu(int d, u64 *y_, F *u_) {
    size_t ns = gr ? nsy(d) : 0;
    _Pragma("omp parallel for")
    for (int k = 0; k < K; k++) {
      size_t p = gr ? 0 : off(d, k);
      u64 yl[32], *y = gr ? yl : y_;
      alignas(64) F ul[2048];
      F *u = gr ? ul : u_;
      int i = k % C;
      const u64 *x = &Xt[d][k * 75];
      const F *a = ap(k);
      auto pc = [&](const u64 *q, const F *c) {
        for (int Y = 0; Y < 5; Y++, q += 5, c += 320, p += 3) {
          y[p] = q[1];
          y[p + 1] = q[3];
          y[p + 2] = q[0];
          F *o = u + p * 64;
          for (int z = 0; z < 64; z++) {
            o[z] = SEL(q[2], z, c[z]) ^ SEL(q[0], z, c[256 + z]);
            o[64 + z] = SEL(q[2], z, c[64 + z]) ^ SEL(q[4], z, c[128 + z]);
            o[128 + z] = SEL(q[4], z, c[192 + z]);
          }
        }
      };
      if (d <= fw[i]) pc(x, a);
      if (d <= 2 * bw[i] && k / C / nu < m31)
        for (int Y = 0; Y < 5; Y++) {
          const u64 *b = x + 25 + 5 * Y;
          const F *c = a + 2 * ST + 320 * Y, *e = a + 3 * ST + 64 * Y;
          F *o = u + p * 64; // chi^-1_i = q r_i + Q_i; inner wires 01,02,04,12,13|23
          if (d & 1) {
            y[p++] = b[0];
            y[p++] = b[1];
            y[p++] = b[2];
            for (int z = 0; z < 64; z++)
              o[z] = SEL(b[1], z, c[z]) ^ SEL(b[2], z, c[64 + z]) ^ SEL(b[4], z, c[128 + z]),
              o[64 + z] = SEL(b[2], z, c[192 + z]) ^ SEL(b[3], z, c[256 + z]), o[128 + z] = SEL(b[3], z, e[z]);
          } else {
            y[p++] = (b[1] & ~b[0]) ^ (b[3] & ~b[2]) ^ b[4];
            for (int z = 0; z < 64; z++)
              o[z] = SEL(b[1] | b[3], z, c[z]) ^ SEL(b[0] & b[2], z, c[64 + z]) ^ SEL(b[3], z, c[128 + z]) ^
                     SEL(b[2] & ~b[1], z, c[192 + z]) ^ SEL(b[0], z, c[256 + z]);
          }
        }
      else if (d <= 2 * bw[i])
        for (int Y = 0; Y < 5; Y++, p += 2) {
          const u64 *b = x + 25 + 5 * Y;
          const F *c = a + 2 * ST + 320 * Y;
          F *o = u + p * 64; // chi^-1 with 2+2 left operands; inner wires b1b3,b0b2,b1b2,b0b1
          if (d & 1) {
            y[p] = b[1];
            y[p + 1] = b[0];
            for (int z = 0; z < 64; z++)
              o[z] = SEL(b[3], z, c[z]) ^ SEL(b[2], z, c[128 + z]) ^ SEL(b[0], z, c[192 + z]),
              o[64 + z] = SEL(b[2], z, c[64 + z]);
          } else {
            y[p] = b[4];
            y[p + 1] = b[3];
            u64 t0 = b[1] | b[3], t1 = b[0] & ~b[2], t3 = b[0] ^ (b[2] & ~b[1]), t2 = b[4] ^ (b[0] & b[1]),
                t4 = b[0] | b[2];
            for (int z = 0; z < 64; z++)
              o[z] = SEL(t0, z, c[z]) ^ SEL(t1, z, c[64 + z]) ^ SEL(t3, z, c[192 + z]),
              o[64 + z] = SEL(b[2], z, c[64 + z]) ^ SEL(t2, z, c[128 + z]) ^ SEL(t4, z, c[256 + z]);
          }
        }
      if (gr)
        for (size_t l = 0, h = k / C % nu, q = off(d, k - h * C); l < p; l++, q++)
          for (size_t a = 0, b = h * ns + q / s8 * 8; a < 8; a++, b++) {
            F *o = u_ + 8 * (b * s8 + q % s8);
            STO(o, LD(ul + 64 * l + 8 * a));
            STO(o + 4, LD(ul + 64 * l + 8 * a + 4));
            ((u8 *)y_)[16 * b + q % s8] = yl[l] >> 8 * a;
          }
    }
  }
  F pull1(int d, int k, const And &E, F *a) {
    const GF &g = *f;
    {
      int i = k % C, ln = lanes(d, k);
      if (!ln) return 0;
      alignas(64) F CU[1920 + 264], CY[1920 + 264], ph[384], tmp[ST];
      int o = E.cucy(off(d, k) * 64, ln * 64, CU, CY);
      const F *cu = CU + o, *cy = CY + o, *h = ph;
      auto vc = [&](const F *a, F *o, bool acc) {
        for (int Y = 0; Y < 5; Y++, cu += 192, cy += 192) {
          const F *c = a + Y * 320;
          F *q = o + Y * 320;
          E.ph((F *)c, ph, 320);
          for (int z = 0; z < 64; z += VS) {
            VX c0 = AT(c, z), c1 = AT(c, 64 + z), c2 = AT(c, 128 + z), c3 = AT(c, 192 + z), c4 = AT(c, 256 + z),
               u0 = AT(cu, z), u1 = AT(cu, 64 + z), u2 = AT(cu, 128 + z);
            VX r[5] = {c0 ^ c3 ^ AT(cy, 128 + z) ^ g.mulX(AT(h, 256 + z), u0), c1 ^ c4 ^ AT(cy, z),
                       c2 ^ c0 ^ g.mul2X(AT(h, z), u0, AT(h, 64 + z), u1), c3 ^ c1 ^ AT(cy, 64 + z),
                       c4 ^ c2 ^ g.mul2X(AT(h, 128 + z), u1, AT(h, 192 + z), u2)};
            for (int i = 0; i < 5; i++) AT(q, i * 64 + z) = r[i];
          }
        }
      };
      if (d <= fw[i]) {
        vc(a, tmp, 0);
        fperm(tmp, a, 0);
        ftheta(a, 0);
      }
      if (d <= 2 * bw[i]) {
        if (k / C / nu < m31)
          for (int Y = 0; Y < 5; Y++, cu += d & 1 ? 192 : 64, cy += d & 1 ? 192 : 64) {
            F *c = a + 2 * ST + Y * 320, *q = a + ST + Y * 320, *e = a + 3 * ST + 64 * Y;
            E.ph(c, ph, 320);
            if (d & 1) {
              E.ph(e, ph + 320, 64);
              for (int z = 0; z < 64; z += VS) {
                VX u0 = AT(cu, z), u1 = AT(cu, 64 + z);
                AT(q, z) ^= AT(cy, z);
                AT(q, 64 + z) ^= g.mulX(AT(h, z), u0) ^ AT(cy, 64 + z);
                AT(q, 128 + z) ^= g.mul2X(AT(h, 64 + z), u0, AT(h, 192 + z), u1) ^ AT(cy, 128 + z);
                AT(q, 192 + z) ^= g.mul2X(AT(h, 256 + z), u1, AT(h, 320 + z), AT(cu, 128 + z));
                AT(q, 256 + z) ^= g.mulX(AT(h, 128 + z), u0);
              }
            } else
              for (int z = 0; z < 64; z += VS) {
                VX c0 = AT(c, z), c1 = AT(c, 64 + z), c2 = AT(c, 128 + z), c3 = AT(c, 192 + z), c4 = AT(c, 256 + z),
                   u = AT(cu, z), t = c0 ^ c2 ^ c4 ^ AT(cy, z), m0 = g.mulX(AT(h, z), u),
                   m3 = g.mulX(AT(h, 192 + z), u) ^ c0 ^ c3;
                AT(q, z) = c0 ^ c1 ^ c3 ^ g.mulX(AT(h, 256 + z), u);
                AT(q, 64 + z) = t ^ c1 ^ m0;
                AT(q, 128 + z) = c2 ^ m3;
                AT(q, 192 + z) = t ^ c1 ^ c3 ^ m0 ^ g.mulX(AT(h, 128 + z), u);
                AT(q, 256 + z) = t;
                AT(c, z) = t;
                AT(c, 64 + z) = c1 ^ g.mulX(AT(h, 64 + z), u);
                AT(c, 128 + z) = c1 ^ c3 ^ c4;
                AT(c, 192 + z) = m3;
                AT(c, 256 + z) = m0;
                AT(e, z) = t ^ c1;
              }
          }
        else
          for (int Y = 0; Y < 5; Y++, cu += 128, cy += 128) {
            F *c = a + 2 * ST + Y * 320, *q = a + ST + Y * 320;
            E.ph((F *)c, ph, d & 1 ? 256 : 320);
            if (d & 1)
              for (int z = 0; z < 64; z += VS) {
                VX u = AT(cu, z);
                AT(q, 192 + z) ^= g.mulX(AT(h, z), u);
                AT(q, 128 + z) ^= g.mul2X(AT(h, 128 + z), u, AT(h, 64 + z), AT(cu, 64 + z));
                AT(q, z) ^= g.mulX(AT(h, 192 + z), u) ^ AT(cy, 64 + z);
                AT(q, 64 + z) ^= AT(cy, z);
              }
            else
              for (int z = 0; z < 64; z += VS) {
                VX c0 = AT(c, z), c1 = AT(c, 64 + z), c2 = AT(c, 128 + z), c3 = AT(c, 192 + z), c4 = AT(c, 256 + z),
                   u4 = AT(cu, z), u3 = AT(cu, 64 + z), m0 = g.mulX(AT(h, z), u4), m3 = g.mulX(AT(h, 192 + z), u4),
                   n2 = g.mulX(AT(h, 128 + z), u3), m1 = g.mul2X(AT(h, 64 + z), u4, AT(h, 256 + z), u3);
                AT(q, z) = c0 ^ c3 ^ c1 ^ m1 ^ m3;
                AT(q, 64 + z) = c1 ^ c4 ^ c2 ^ m0;
                AT(q, 128 + z) = c2 ^ c0 ^ c3 ^ m3 ^ g.mulX(AT(h, 64 + z) ^ AT(h, 256 + z), u3);
                AT(q, 192 + z) = c3 ^ c1 ^ c4 ^ m0 ^ AT(cy, 64 + z);
                AT(q, 256 + z) = c4 ^ c2 ^ c0 ^ n2 ^ AT(cy, z);
                AT(c, z) = c2 ^ m0;
                AT(c, 64 + z) = c1 ^ m1;
                AT(c, 128 + z) = c0 ^ c3 ^ m3;
                AT(c, 192 + z) = c2 ^ c4 ^ n2;
              }
          }
        if (d & 1) return lanesum(RC[cb(i) - 1 - d / 2], a + ST);
      }
    }
    return 0;
  }
  F *flat() {
    for (int k = 0; k < K; k++) {
      F *a = ap(k), *o = A + (size_t)k * ST;
      for (int i = 0; i < ST; i += 4) STO(o + i, LD(a + i) ^ LD(a + ST + i));
    }
    memset(A + W, 0, 256 * 16);
    return A;
  }
};
