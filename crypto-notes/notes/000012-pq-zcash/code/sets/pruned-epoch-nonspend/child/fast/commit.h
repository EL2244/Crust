// commit.h: prover of the child's commitment. Symbol of a word = sum bit_z BT[z] (tower basis); folds f0 + r f1, top bit first
#pragma once
#include "commit_kernels.h"
#include <math.h>
static int lgc(long x) {
  int r = 0;
  while (1L << r < x) r++;
  return r;
}
#ifndef IL
#define IL 1 // fold count without the union over row pairs; 0: with it
#endif
struct Shape {
  int nl, fb[4], t[4], d[4], g[4], wr = 0, wf = 0, LS, m[4], nr[4], w[4];
  long k[4], ag[4];
  double bits = 999; // "fb,t,d,g;..;fb,t,d,g[:wr,wf]" (wr, wf = ground bits of the ring switch and of a fold), fb of level 0
                     // is 0; m, k = bits and dimension of the code, nr rows, w words a column
  Shape(Fmt f, const char *s) {
    nl = 0;
    LS = lgc(f.NS);
    for (int n; sscanf(s, "%d,%d,%d,%d%n", fb + nl, t + nl, d + nl, g + nl, &n) == 4;) {
      nl++;
      s += n;
      if (*s++ != ';') break;
    }
    if (s[-1] == ':') sscanf(s, "%d,%d", &wr, &wf);
    for (int l = 0; l < nl; l++) {
      m[l] = l ? m[l - 1] - fb[l] : f.LR + LS;
      k[l] = l ? 1L << m[l] : (long)f.NS << f.LR;
      nr[l] = l ? (k[l - 1] + k[l] - 1) / k[l] : 16 * f.J;
      w[l] = nr[l] * (l ? 3 : 1);
      double n = (long)t[l] << d[l], a;
      {
        typedef __int128 I;
        I N = n, D = k[l] - 1, A_ = a = floor(n * exp2((g[l] - XT - 1e-6) / t[l])) + 1, b = -1, cm, cb, ch;
        if (A_ > N) a = A_ = N;
        double L = A_ * A_ > N * D ? (double)(N * (A_ - D) / (A_ * A_ - N * D)) : 1e30;
#ifdef LIBRARY
        if (0)
#endif
        for (I M = 1; M < 40 && A_ > D; M++)
          for (I B = 1; D * B <= M * A_; B++) {
            I al = 6 * (B + 1) * M * A_ - 3 * N * M * (M + 1) - 3 * D * B * (B + 1);
            if (al <= 0) continue;
            I H = std::max({B, M, (N * M + 3 * M * A_ * B * (B + 1) - D * B * (B + 1) * (2 * B + 1) - N * M * M * M) / al}),
              y = (H * ((A_ - D) * 2 * B + (N - D) * (1 + 4 * D * B)) + B * ((A_ - D) * (N - D) + N - D)) / (A_ - D);
            if (b < 0 || y < b) b = y, cm = M, cb = B, ch = H;
          }
        double fo = b < 0 ? 0
                          : 192 + wf -
                                log2((IL  ? 1
                                      : l ? 1 << fb[l] - 1
                                          : nr[0]) *
                                         (double)b +
                                     2 * L),
               li = l ? 192 - 2 * log2(L) - m[l - 1] : std::min(161 + wr - log2(L), 184 - f.LR - f.LJ - log2(3 * L));
        if (getenv("SHV"))
          printf("L %.0f B %ld cert %d %d %d folds %.2f list rounds %.2f; ", L, (long)b, (int)cm, (int)cb, (int)ch, fo, li);
        bits = std::min({bits, fo, li});
      } // round errors at the largest agreement ag that the queries allow; exact integers in round_errors.py
      ag[l] = a;
      bits = std::min(bits, g[l] - t[l] * log2((a - 1) / n));
      if (getenv("SHV"))
        printf("level %d: n %.0f k %ld w %d A %.0f queries %.2f, least so far %.2f\n", l, n, k[l], w[l], a, g[l] - t[l] * log2((a - 1) / n),
               bits);
      if (d[l] > 21 || g[l] > 24 || n >= ldexp(1, 32) || t[l] < 4 || t[l] > 256 || wr > 24 || wf > 24 || d[l] < f.LR - 4 ||
          l && k[l - 1] != nr[l] * k[l] || ncol(w[l]) < 3)
        puts("bad shape"), exit(1);
    }
    if (nl < 2 || bits < XT) printf("bad shape: %.2f bits\n", bits), exit(1);
  }
  int per(int l) { return 64 / d[l]; }
  int nw(int l) { return (t[l] + per(l) - 1) / per(l); }
};
static u64 BT[64], BTT[8][256], FX[64][64], BD[64][64],
    GI[6][64]; // FX[j][i] = (X^i)^(2^j); BD[z][j] = dual(z)^(2^-j); GI[b][j] = CB[2^b]^(2^-j)
static Lm LB_, LT_;
static u64 bar(u64 x) {
  u64 y = 0;
  for (int b = 0; b < 64; b++) y ^= FX[32][b] & -(x >> b & 1);
  return y;
}
static E bar(E x) { return E(bar(x.a[0]), bar(x.a[1]), bar(x.a[2])); } // x^(2^32) on k, fixing Y
static u64 ksq(u64 a, int n) {
  while (n--) a = km(a, a);
  return a;
}
static void pcs_init() {
  for (int i = 0; i < 1024; i++) OMT[i / 256][i % 256] = om((u64)(i % 256) << i / 256 * 8);
  BT[0] = 1;
  for (int z = 1; z < 64; z++) BT[z] = km(BT[z & z - 1], CB[z & -z]);
  for (int i = 0; i < 2048; i++) {
    int v = i % 256;
    BTT[i / 256][v] = v ? BTT[i / 256][v & v - 1] ^ BT[i / 256 * 8 + __builtin_ctz(v)] : 0;
  }
  for (int j = 0; j < 64; j++)
    for (int i = 0; i < 64; i++) {
      FX[j][i] = ksq(1ull << i, j);
      if (i < 6) GI[i][j] = ksq(CB[1 << i], 64 - j);
    }
  LB_.mk(FX[32]);
  LT_.mk(BT);
  if (bar(BT[32]) != (BT[32] ^ 1)) abort();
#ifndef PORT
  gf_init(BT);
#endif
  u64 a[64], b[64];
  for (int i = 0; i < 32; i++) {
    a[i] = 0;
    b[i] = BT[i];
    for (int z = 0; z < 32; z++) {
      u64 x = km(BT[i], BT[z]), s = 0;
      for (int j = 0; j < 32; j++) s ^= x, x = km(x, x);
      a[i] |= s << z;
    }
  }
  for (int c = 0; c < 32; c++) {
    int p = c;
    while (!(a[p] >> c & 1))
      if (++p == 32) abort();
    std::swap(a[p], a[c]);
    std::swap(b[p], b[c]);
    for (int i = 0; i < 32; i++)
      if (i != c && a[i] >> c & 1) a[i] ^= a[c], b[i] ^= b[c];
  }
  for (int z = 0; z < 32; z++)
    for (int j = 0; j < 32; j++) BD[z][j] = ksq(b[z], 64 - j);
}
struct Tn {
  E k, w[20];
};
struct U3 {
  __m128i a[3] = {};
  void mac(const E &x, u64 c) {
    for (int i = 0; i < 3; i++) a[i] ^= cl(x.a[i], c);
  }
  E r() { return E(kr(a[0]), kr(a[1]), kr(a[2])); }
};
static void ten(const E *w, int n, E *o, E s = E(1)) {
  o[0] = s;
  for (int b = 0; b < n; b++)
    for (long i = 0; i < 1L << b; i++) o[i + (1L << b)] = o[i] * w[b];
}
static int pcs_cheat; // test hook: a nonzero value plants one fault in the commitment, which the verifier must refuse
struct Pcs {
  Fmt F;
  Shape S;
  Tree T[4];
  int jd, mc, m, big_ = 0, nrow = 0;
  vector<E> f, A;
  vector<Tn> tn;
  E c;
  Pcs(Fmt f, Shape s) : F(f), S(s) {}
  static u64 maskword(const Fmt &f, const int *us) {
    int u = 16;
    for (int s = 0; s < f.J; s++)
      while (u < us[s]) u *= 2;
    return TAGS * ((1 << f.LR - 4) - (1 << f.LR) / u ^ (pcs_cheat == 8) ^ (pcs_cheat == 13) << f.LR - 4);
  } // the caller absorbs it before commit
  int wq;
  E snd(Tr &t, E *e, int n, int w) {
    return w ? grind(t, vector<u64>((u64 *)e, (u64 *)(e + n)), pcs_cheat == (n > 2 ? 11 : 12) ? 0 : w) : t.send(e, n);
  }
  void tops(Tr &t, int l) {
    T[l].lv = l;
    T[l].t = S.t[l];
    T[l].d = S.d[l];
    T[l].w = S.w[l];
    T[l].jd = jd;
    T[l].build();
    vector<u64> o;
    T[l].tops(o);
    t.send(o.data(), o.size());
  }
  const u64 *W0;
  void load() {
    const u64 *W = W0;
    int lu = T[0].lu, u = 1 << lu;
    for (auto &p : T[0].p)
      if (p.kc) p.src = (u64 *)pbig(128 * p.kc);
    vector<u32> rv(u);
    for (int i = 1; i < u; i++) rv[i] = rv[i / 2] / 2 | (i & 1) << lu - 1;
    _Pragma("omp parallel for schedule(dynamic, 32) if(big_)") for (int n = 0; n < nrow; n++) {
      int s = n >> 4 & F.J - 1, i = rv[n & 15 | n >> 4 + F.LJ << 4];
      u64 z[544] = {};
      memcpy(z, W + 16L * F.NS * n, 128 * F.NS);
      LT_.run(z, z, 16 * F.NS);
      Part &p = T[0].p[s];
      for (int g = 0; g < F.NS; g++) memcpy(p.src + ((g << lu) + i >> p.dl) * 16, z + 16 * g, 128);
    }
  } // coefficients of tree 0; dropped between commit and open
  void commit(Tr &t, const u64 *W, const int *us) {
    int u = 16;
    for (int s = 0; s < F.J; s++)
      while (u < us[s]) u *= 2;
    int lu = T[0].lu = lgc(u);
    T[0].um = *std::max_element(us, us + F.J);
    jd = F.LR - lu;
    T[0].mc = mc = S.LS + lu;
    m = S.m[0];
    int any = 0;
    big_ = u > 32; // W = rows of 16 NS words in the order of n
    for (int s = 0; s < F.J; s++) {
      Part p;
      p.w = 16;
      if (us[s]) {
        int e = std::max(4, lgc(us[s]));
        p.dl = lu - e;
        p.kc = (long)F.NS << e;
        any = 1;
        for (int i = 0; i < 64; i++) {
          int z = 0;
          for (int b = 0; b < e; b++) z += z + (i >> b & 1);
          p.lv ^= u64(z >= us[s]) << i;
        }
      }
      T[0].p.push_back(p);
    }
    W0 = W;
    load();
    if (!any) T[0].mc = 0;
    tops(t, 0);
    for (auto &p : T[0].p) unbig(p.src), p.src = 0;
  }
  ~Pcs() {
    for (auto &x : T) x.rel();
  }
  E rnd(Tr &t, vector<std::pair<E *, E *>> pr, long h) {
    E e[2];
    for (auto &p : pr)
      for (long i = 0; i < h; i++) e[0] += p.first[i] * p.second[h + i], e[1] += p.first[h + i] * p.second[i];
    E r = snd(t, e, 2, wq);
    for (auto &p : pr)
      for (long i = 0; i < h; i++) p.first[i] += r * p.first[h + i], p.second[i] = r * p.second[i] + p.second[h + i];
    return r;
  }
  E fold(Tr &t) {
    E r;
    m--;
    if (mc) r = rnd(t, {{f.data(), A.data()}}, 1L << --mc);
    else {
      E e[2];
      for (auto &x : tn) e[0] += x.k * x.w[m];
      e[0] = e[0] * f[0];
      r = snd(t, e, 2, wq);
    }
    for (auto &x : tn) x.k = x.k * (r + x.w[m]);
    return r;
  }
  // queries of level l: opens columns and paths, adds gam^(j+2) ten(x_j) to the weights
  vector<u64> xs;
  void query(Tr &t, int l, E gam) {
    Tree &R = T[l];
    int n = R.t, wp = 0;
    for (auto &p : R.p) wp += p.w;
    vector<u64> cw(S.nw(l) + 8);
    for (int j = 0; 8 * j < S.nw(l); j++) t.sqz(j, &cw[8 * j]);
    xs.assign(n, 0);
    u64 *cv = (u64 *)pbig(8L * n * wp);
    vector<E> g(n);
    for (int j = 0; j < n; j++) {
      xs[j] = (u64)j << R.d | cw[j / S.per(l)] >> j % S.per(l) * R.d & (1 << R.d) - 1;
      if (pcs_cheat == 5 || pcs_cheat == 9) xs[j] ^= 1;
      if (pcs_cheat == 13) xs[j] &= ~(1ull << F.LR - 4); // a mask that is too wide halves the points
      g[j] = j ? g[j - 1] * gam : gam * gam;
      Tn x;
      x.k = g[j];
      for (int b = 0; b < m; b++) x.w[b] = E(om(xs[j] >> b));
      tn.push_back(x);
    }
    auto tab = [&](int sh, int nb, vector<u64> &o) {
      o.resize((long)n << nb);
      for (int j = 0; j < n; j++) {
        u64 *p = &o[(long)j << nb];
        p[0] = 1;
        for (int b = 0; b < nb; b++) {
          u64 s = om(xs[j] >> sh + b);
          for (long i = 0; i < 1 << b; i++) p[i + (1 << b)] = km(p[i], s);
        }
      }
    };
    int o = 0, JS = omp_get_max_threads() > 4 ? 14 : 4;
    vector<u64> lo, hi;
    for (auto &p : R.p) {
      if (p.src) {
        int e = lgc(p.kc), a = std::min(e, 6), nv = p.w / NQ;
        tab(jd + p.dl, a, lo);
        tab(jd + p.dl + a, e - a, hi);
        _Pragma("omp parallel for schedule(dynamic) if(big_)") for (int j0 = 0; j0 < JS; j0++) for (long b = 0; b << a < p.kc; b++) {
          int ni = std::min(1L << a, p.kc - (b << a));
          for (int j = j0; j < n; j += JS)
            for (int v = 0; v < nv; v += 2) {
              UR x = {}, y = {};
              int two = v + 1 < nv;
              VQ *s0 = (VQ *)(p.src + (b << a) * p.w) + v;
#if defined PORT && !defined W16
              {
                TW z[8] = {};
                for (u64 y_ = p.lv & ~0ull >> 64 - ni; y_; y_ &= y_ - 1) {
                  int i = __builtin_ctzll(y_);
                  VQ *s = s0 + i * nv;
                  TW w = tw(lo[(j << a) + i]), *f = (TW *)s;
                  UN for (int e = 0; e < 4; e++) z[e] ^= _mm_clmulepi64_si128(w, f[e], 0), z[4 + e] ^= _mm_clmulepi64_si128(w, f[e], 16);
                }
                x = {(VQ)_mm256_set_m128i(z[1], z[0]), (VQ)_mm256_set_m128i(z[5], z[4])};
                y = {(VQ)_mm256_set_m128i(z[3], z[2]), (VQ)_mm256_set_m128i(z[7], z[6])};
              }
#else
              for (u64 y_ = p.lv & ~0ull >> 64 - ni; y_; y_ &= y_ - 1) {
                int i = __builtin_ctzll(y_);
                VQ *s = s0 + i * nv;
                TW w = tw(lo[(j << a) + i]);
                UR q = clv(s[0], w), r = clv(s[two], w);
                x.e ^= q.e;
                x.o ^= q.o;
                y.e ^= r.e;
                y.o ^= r.o;
              }
#endif
              TW w = tw(hi[((long)j << e - a) + b]);
              VQ *d = (VQ *)(cv + j * wp + o) + v;
              d[0] ^= mv(rdv(x), w);
              if (two) d[1] ^= mv(rdv(y), w);
            }
        }
      }
      o += p.w;
    }
    for (int j = 0; j < n; j++) t.raw(cv + j * wp, R.w), R.path(t, j, xs[j]);
    unbig(cv);
    R.rel();
    if (l + 1 < S.nl && mc) {
      int a = std::min(mc, 6);
      tab(jd, a, lo);
      tab(jd + a, mc - a, hi);
      _Pragma("omp parallel for schedule(dynamic, 8) if(big_)") for (long b = 0; b < 1L << mc - a; b++) {
        E q[256];
        for (int j = 0; j < n; j++) q[j] = ek(g[j], hi[((long)j << mc - a) + b]);
        if (a > 2)
          for (int i = 0; i < 1 << a; i += NQ) {
            UR y[3] = {};
            for (int j = 0; j < n; j++) {
              VQ x;
              memcpy(&x, &lo[(j << a) + i], 8 * NQ);
              UN for (int c = 0; c < 3; c++) {
                UR z = clv(x, tw(q[j].a[c]));
                y[c].e ^= z.e;
                y[c].o ^= z.o;
              }
            }
            UN for (int c = 0; c < 3; c++) {
              VQ z = rdv(y[c]);
              for (int e = 0; e < NQ; e++) A[(b << a) + i + e].a[c] ^= z[e];
            }
          }
        else
          for (int i = 0; i < 1 << a; i++) {
            U3 s;
            for (int j = 0; j < n; j++) s.mac(q[j], lo[(j << a) + i]);
            A[(b << a) + i] += s.r();
          }
      }
    }
  }
  int open(Tr &t, const E *pt) {
    load();
    int nb = 5 + F.LJ, NR = 32 * F.J;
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

    enum { nv = 16 / NQ };
    auto W_ = (VQ(*)[384][nv])pbig(128 * 384 * F.J);
    _Pragma("omp parallel for schedule(dynamic) if(big_)") for (int q_ = 0; q_ < 24 * F.J; q_++) {
      int s = q_ / 24;
      Part &p = T[0].p[s];
      if (!p.src) continue;
      VQ bk[256][nv], (*w)[nv] = W_[s];
      int nb_ = p.kc < 2048 ? 4 : 8;
      for (int y = q_ % 24 * 8; y < q_ % 24 * 8 + 8; y += nb_) {
        memset(bk, 0, 128 << nb_);
        for (long i = 0; i < p.kc; i++)
          if (p.lv >> i % 64 & 1) {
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
    }
    _Pragma("omp parallel for schedule(dynamic) if(big_)") for (int s = 0; s < F.J; s++) {
      VQ(*w)[nv] = W_[s];
      if (!T[0].p[s].src) continue;
      LB_.run((u64 *)w + 3072, (u64 *)w, 3072);
      for (int i = 0; i < 3072; i++) {
        u64 *x = (u64 *)w + i;
        x[3072] ^= *x;
        *x ^= km(x[3072], BT[32]);
      }
    }
    _Pragma("omp parallel for schedule(dynamic) if(big_)") for (int q_ = 0; q_ < 8 * F.J; q_++) {
      int s = q_ / 8, h = q_ / 4 % 2;
      VQ(*w)[nv] = W_[s];
      if (T[0].p[s].src) {
        E y1(0, 1), y2(0, 0, 1);
        for (int j = 0; j < q_ % 4 * 8; j++) y1 = y1 * y1, y2 = y2 * y2;
        for (int j = q_ % 4 * 8; j < q_ % 4 * 8 + 8; j++) {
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
    unbig(W_);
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
    wq = S.wf;
    E sg = snd(t, s, 32, S.wr);
    for (int j = 0; j < 32; j++) {
      for (int r = 0; r < 1 << nb; r++) P[r * 32 + j] = P[r * 32 + j] * sg;
      sg = sg * sg;
    }
    E rr[7], cr[64], cb[64];
    for (int b = nb; b--;) rr[b] = rnd(t, {{D.data(), P.data()}}, 32 << b);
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
    _Pragma("omp parallel for schedule(dynamic, 1024) if(big_)") for (long i = 0; i < 1L << mc; i++) {
      E a;
      u8 *b = (u8 *)&A[i];
      for (int k = 0; k < 24; k++) a += LT[k][b[k]];
      A[i] = a;
    }
    {
      vector<E> fb(f.size());
#ifdef PORT
      for (int s = 0; s < F.J; s++) {
        Part &p = T[0].p[s];
        if (p.src) _Pragma("omp parallel for schedule(dynamic, 512) if(big_)") for (long i = 0; i < p.kc; i++) if (p.lv >> i % 64 & 1) {
            U3 a, b;
            for (int l = 0; l < 16; l++) a.mac(cr[16 * s + l], p.src[16 * i + l]), b.mac(cb[16 * s + l], p.src[16 * i + l]);
            f[i << p.dl] += a.r();
            fb[i << p.dl] += b.r();
          }
      }
#else
      {
        VQ k6[8][6];
        for (int i = 0; i < 16 * F.J; i++)
          for (int c = 0; c < 6; c++) k6[i / 8][c][i % 8] = (c < 3 ? cr : cb)[i].a[c % 3];
        long kc = (long)F.NS << mc - S.LS;
        _Pragma("omp parallel for if(big_)") for (long i = 0; i < kc; i++) if (T[0].p[0].lv >> i % 64 & 1) {
          VI y[6] = {};
          for (int s = 0; s < F.J; s++) {
            Part &p = T[0].p[s];
            if (p.src && !(i & (1 << p.dl) - 1)) UN for (int v = 0; v < 2; v++) {
                VI x = ((VI *)(p.src + 16 * (i >> p.dl)))[v];
                UN for (int c = 0; c < 6; c++) y[c] =
                    _mm512_ternarylogic_epi64(y[c], _mm512_clmulepi64_epi128(x, (VI)k6[2 * s + v][c], 0),
                                              _mm512_clmulepi64_epi128(x, (VI)k6[2 * s + v][c], 17), 0x96);
              }
          }
          u64 o[6];
          UN for (int c = 0; c < 6; c++) {
            __m256i h = _mm512_castsi512_si256(y[c]) ^ _mm512_extracti64x4_epi64(y[c], 1);
            o[c] = kr(_mm256_castsi256_si128(h) ^ _mm256_extracti128_si256(h, 1));
          }
          f[i] = E(o[0], o[1], o[2]);
          fb[i] = E(o[3], o[4], o[5]);
        }
      }
#endif
      LB_.run(fb[0].a, fb[0].a, 3 * f.size());
      for (long i = 0; i < f.size(); i++) f[i] += fb[i];
    }
    if (pcs_cheat == 2) f[0] += A[1], f[1] += A[0];
    int J = S.nl - 1;
    long k = S.k[J];
    E gam;
    for (int l = 1; l <= J; l++) {
      int fb = S.fb[l], c2 = std::max(0, mc - fb);
      Part p;
      p.w = S.w[l] + PW & ~PW;
      p.kc = 1L << c2;
      p.src = (u64 *)pbig(8 * p.w * p.kc);
      for (long a = 0; a < 1L << mc; a++) {
        long r = a >> c2 << std::max(0, fb - mc);
        if (r < S.nr[l]) memcpy(p.src + (a & p.kc - 1) * p.w + 3 * r, &f[a], 24);
      }
      T[l].p = {p};
      T[l].mc = c2;
      tops(t, l);
      Tn x;
      x.w[0] = E(t.o[4], t.o[5], t.o[6]);
      for (int b = 1; b < m; b++) x.w[b] = x.w[b - 1] * x.w[b - 1] + x.w[b - 1];
      vector<E> w(1L << mc);
      ten(x.w + jd, mc, w.data());
      E yo;
      for (long i = 0; i < 1L << mc; i++) yo += f[i] * w[i];
      if (pcs_cheat == 3) yo += E(1);
      x.k = gam = grind(t, {yo.a[0], yo.a[1], yo.a[2]}, S.g[l - 1]);
      for (long i = 0; i < 1L << mc; i++) A[i] += gam * w[i];
      tn.push_back(x);
      query(t, l - 1, gam);
      for (int b = 0; b < fb; b++) fold(t);
    }
    vector<E> ff(k), w(k);
    for (long i = 0; i < 1L << mc; i++) ff[mc ? i << jd : 0] = f[i];
    A.assign(k, E());
    for (auto &x : tn) {
      ten(x.w, m, w.data(), x.k);
      for (long i = 0; i < k; i++) A[i] += w[i];
    }
    if (pcs_cheat == 4) ff[0] += A[1], ff[1] += A[0];
    vector<u64> ms((u64 *)&ff[0], (u64 *)&ff[0] + 3 * k);
    gam = grind(t, ms, pcs_cheat == 6 ? 0 : S.g[J]);
    int o = tn.size(), n = S.t[J];
    query(t, J, gam);
    for (int j = 0; j < n; j++) {
      ten(tn[o + j].w, m, w.data(), tn[o + j].k);
      for (long i = 0; i < k; i++) A[i] += w[i];
    }
    wq = 0;
    while (m--) rnd(t, {{ff.data(), A.data()}}, 1L << m);
    return 1;
  }
};
