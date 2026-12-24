// one layer of the terminal (row commitment and opening), run by both prover and verifier
#pragma once
#include "circuit.h"
#include <sstream>
#include <memory>
typedef vector<int> VI;
struct LP {
  map<string, string> m;
  int I(const string &k, int d = -1) const {
    auto i = m.find(k);
    if (i == m.end()) {
      if (d < 0) {
        printf("missing %s\n", k.c_str());
        exit(2);
      }
      return d;
    }
    return atoi(i->second.c_str());
  }
  u64 U(const string &k) const { return strtoull(m.at(k).c_str(), 0, 10); }
  string S(const string &k) const {
    auto i = m.find(k);
    return i == m.end() ? "" : i->second;
  }
  VI V(const string &k, int part = 0) const {
    string s = S(k), t;
    vector<string> p;
    stringstream a(s);
    while (getline(a, t, '/')) p.push_back(t);
    VI r;
    if (p.empty()) return r;
    stringstream b(p[part % p.size()]);
    while (getline(b, t, ',')) {
      int n = 1, c = t.find('x');
      if (c >= 0) n = atoi(t.c_str() + c + 1) & 127;
      while (n--) r.push_back(atoi(t.c_str()));
    }
    return r;
  }
};
struct Params {
  vector<double> je;
  vector<array<double, 4>> er;
  string txt;
  LP g;
  vector<LP> ly;
  Params(const string &t) : txt(t) {
    stringstream s(t);
    string l, w;
    while (getline(s, l)) {
      if (l.empty() || l[0] == '#') continue;
      stringstream a(l);
      LP *p = &g;
      while (a >> w) {
        if (w == "layer") {
          ly.emplace_back();
          p = &ly.back();
          continue;
        }
        int e = w.find('=');
        p->m[w.substr(0, e)] = w.substr(e + 1);
      }
    }
  }
};
#include "certify.h"
struct Term {
  int job;
  size_t bit;
  F co;
  int fr;
};
struct Msg {
  int job;
  vector<F> e;
};
struct Val {
  const GF *f;
  F c = 0;
  vector<Term> t;
  void scale(F a) {
    c = f->mul(c, a);
    for (auto &x : t) x.co = f->mul(x.co, a);
  }
  void add(const Msg &m, int i, F co, int fr = 0) {
    if (m.job < 0)
      c ^= f->mul(co, fr ? f->frob(m.e[i], fr) : m.e[i]);
    else
      t.push_back({m.job, (size_t)i * f->s, co, fr});
  }
};
static inline F gbits(const u64 *y, size_t p, const GF &f) {
  y += p >> 6;
  int s = p & 63;
  F r = (y[0] | (F)y[1] << 64) >> s;
  if (s) r |= (F)y[2] << (128 - s);
  return r & f.MASK;
}
struct Cheat {
  string hit;
  int mode = 0, dl = 0;
  F D = 0;
  u64 s = 1;
  u64 r64() {
    u64 z = (s += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
  }
  F rz(const GF &f) {
    for (;;) {
      F a = (((F)r64() << 64) | r64()) & f.MASK;
      if (a) return a;
    }
  }
}; // tests: a nonzero mode picks the cheat, D is the error of the running claim
// K0 = F[Y]/(Y^t + sum Y^tap), taps over GF(2), gcd(t,L)=1 (irreducibility is checked at load by Rabin's test)
static void kara(const u64 *a, const u64 *b, int n, u64 *o, u64 *w) {
#ifdef GFX
  if (n <= 48) {
    alignas(64) u64 p[72], A[50];
    for (int i = 0; i < 72; i += 8) STO(p + i, _mm512_setzero_si512());
    memcpy(p + 12, b, 8 * n);
    memcpy(A, a, 8 * n);
    A[n] = 0;
    for (int s = 0; s < 2 * n; s += 8) {
      int lo = max(0, s - n + 1), hi = min(n - 1, s + 7);
      Z e = _mm512_setzero_si512(), f = e;
      for (int i = lo; i <= hi; i += 2) {
        Z x = _mm512_broadcast_i32x4(_mm_loadu_si128((X *)(A + i))), y = LD(p + 12 + s - i), z = LD(p + 11 + s - i);
        e = X3(e, CZ(x, y, 0), CZ(x, z, 1));
        f = X3(f, CZ(x, y, 16), CZ(x, z, 17));
      }
      _mm512_mask_storeu_epi64(o + s, 2 * n - s > 7 ? 255 : (1 << (2 * n - s)) - 1, _mm512_unpacklo_epi64(e, f));
    }
    return;
  }
#endif
  if (VS == 1 && n <= 96) {
    for (int i = 0; i < n; i++) w[i] = b[n - 1 - i];
    for (int s = 0; s < 2 * n - 1; s++) {
      int lo = max(0, s - n + 1), hi = min(n - 1, s);
      o[s] = dot64(a + lo, w + n - 1 - s + lo, hi - lo + 1);
    }
    o[2 * n - 1] = 0;
    return;
  }
  int h = (n + 1) / 2, l = n - h;
  u64 *x = w, *y = w + h, *m = w + 2 * h;
  kara(a, b, h, o, w);
  kara(a + h, b + h, l, o + 2 * h, w);
  memcpy(x, a, 8 * h);
  memcpy(y, b, 8 * h);
  for (int i = 0; i < l; i++) x[i] ^= a[h + i];
  for (int i = 0; i < l; i++) y[i] ^= b[h + i];
  kara(x, y, h, m, w + 4 * h);
  for (int i = 0; i < 2 * h; i++) m[i] ^= o[i];
  for (int i = 0; i < 2 * l; i++) m[i] ^= o[2 * h + i];
  for (int i = 0, e = min(2 * h, 2 * n - h); i < e; i++) o[h + i] ^= m[i];
}
static void axpy(const GF &f, u64 c, const u64 *b, u64 *a, int n) {
  int i = 0;
#ifdef GFX
  Z C = _mm512_set1_epi64(c), Lw = _mm512_set1_epi64(f.low), M = _mm512_set1_epi64((u64)f.MASK);
  auto ml = [](Z x, Z y) { return _mm512_unpacklo_epi64(CZ(x, y, 0), CZ(x, y, 1)); };
  for (; i + 8 <= n; i += 8) {
    Z p = ml(LD(b + i), C);
    for (int r = 0; r < 3; r++) p = (p & M) ^ ml(_mm512_srli_epi64(p, f.s), Lw);
    STO(a + i, LD(a + i) ^ p);
  }
#endif
  for (; i < n; i++) a[i] ^= f.msm(c, b[i]);
}
static void vred(const GF &f, u64 *a, int n) {
  int i = 0;
#ifdef GFX
  Z Lw = _mm512_set1_epi64(f.low), M = _mm512_set1_epi64((u64)f.MASK);
  for (; i + 8 <= n; i += 8) {
    Z p = LD(a + i);
    for (int r = 0; r < 3; r++) {
      Z x = _mm512_srli_epi64(p, f.s);
      p = (p & M) ^ _mm512_unpacklo_epi64(CZ(x, Lw, 0), CZ(x, Lw, 1));
    }
    STO(a + i, p);
  }
#endif
  for (; i < n; i++) a[i] = f.rsm(a[i]);
}
static void lazy(u64 c, const u64 *b, u64 *a, int n) {
  int i = 0;
#ifdef GFX
  Z C = _mm512_set1_epi64(c);
  for (; i + 8 <= n; i += 8) {
    Z x = LD(b + i);
    STO(a + i, LD(a + i) ^ _mm512_unpacklo_epi64(CZ(x, C, 0), CZ(x, C, 1)));
  }
#endif
  for (; i < n; i++) a[i] ^= cl64(c, b[i]);
}
static u64 sinv(const GF &f, u64 a) {
  u64 b = f.low | 1ULL << f.s, u = 1, v = 0;
  while (a != 1) {
    int j = __builtin_clzll(b) - __builtin_clzll(a);
    if (j < 0) swap(a, b), swap(u, v), j = -j;
    a ^= b << j;
    u ^= v << j;
  }
  return f.rsm(u);
}
static const u64 *cmat(const GF &f) {
  lock_guard<recursive_mutex> g(cmx);
  static map<int, vector<u64>> c;
  auto &t = c[f.s];
  if (t.empty()) {
    t.assign(768 * 16, 0);
    for (int i = 0; i < 768; i++) {
      u64 x = f.rsm((u64)(i & 255) << 8 * (i >> 8));
      for (int k = 0; k < f.s; k++) {
        u64 y = f.msm(x, 1ULL << k);
        for (int o = 0; o < f.s; o++)
          if (y >> o & 1) t[i * 16 + o / 8 * 3 + k / 8] |= 1ULL << (8 * (7 - o % 8) + k % 8);
      }
    }
  }
  return t.data();
}
#ifdef GFX
static void kar2(const u64 *a, const u64 *b, int n, F *o, u64 *w) {
  if (n <= 32) {
    alignas(64) u64 p[56], A[34];
    for (int i = 0; i < 56; i += 8) STO(p + i, _mm512_setzero_si512());
    memcpy(p + 12, b, 8 * n);
    memcpy(A, a, 8 * n);
    A[n] = 0;
    alignas(64) F t[72];
    for (int s = 0; s < 2 * n; s += 8) {
      int lo = max(0, s - n + 1), hi = min(n - 1, s + 7);
      Z e = _mm512_setzero_si512(), f = e;
      for (int i = lo; i <= hi; i += 2) {
        Z x = _mm512_broadcast_i32x4(_mm_loadu_si128((X *)(A + i))), y = LD(p + 12 + s - i), z = LD(p + 11 + s - i);
        e = X3(e, CZ(x, y, 0), CZ(x, z, 1));
        f = X3(f, CZ(x, y, 16), CZ(x, z, 17));
      }
      STO(t + s, _mm512_permutex2var_epi64(e, _mm512_setr_epi64(0, 1, 8, 9, 2, 3, 10, 11), f));
      STO(t + s + 4, _mm512_permutex2var_epi64(e, _mm512_setr_epi64(4, 5, 12, 13, 6, 7, 14, 15), f));
    }
    memcpy(o, t, 32 * n);
    return;
  }
  int h = (n + 1) / 2, l = n - h;
  u64 *x = w, *y = w + h, *m = w + 2 * h, *q = (u64 *)o;
  kar2(a, b, h, o, w);
  kar2(a + h, b + h, l, o + 2 * h, w);
  memcpy(x, a, 8 * h);
  memcpy(y, b, 8 * h);
  for (int i = 0; i < l; i++) x[i] ^= a[h + i];
  for (int i = 0; i < l; i++) y[i] ^= b[h + i];
  kar2(x, y, h, (F *)m, w + 6 * h);
  for (int i = 0; i < 4 * h; i++) m[i] ^= q[i];
  for (int i = 0; i < 4 * l; i++) m[i] ^= q[4 * h + i];
  for (int i = 0, e = min(4 * h, 4 * n - 2 * h); i < e; i++) q[2 * h + i] ^= m[i];
}
#endif
struct Big {
  const GF &f;
  int t;
  VI tp;
  Poly mul(const u64 *a, const Poly &br, bool par = 0) const {
    static thread_local Poly b, w;
    Poly c(2 * t + 8);
    b.resize(t + 2);
    w.resize(10 * t + 256);
#ifdef GFX
    if (f.s <= 21) {
      int n = (t + 1) / 2;
      for (int i = 0; i < n; i++) {
        bool u = 2 * i + 1 < t;
        b[i] = a[2 * i] | (u ? a[2 * i + 1] << 42 : 0);
        b[n + i] = br[t - 1 - 2 * i] | (u ? br[t - 2 - 2 * i] << 42 : 0);
      }
      u64 *o = w.data(), M = (1ULL << 42) - 1, z = 0;
      kar2(&b[0], &b[n], n, (F *)o, o + 4 * n);
      for (int i = 0; i < 2 * n; i++) {
        c[2 * i] = (o[2 * i] & M) ^ z;
        c[2 * i + 1] = (o[2 * i] >> 42 | o[2 * i + 1] << 22) & M;
        z = o[2 * i + 1] >> 20;
      }
    } else
#endif
    {
      reverse_copy(br.begin(), br.end(), b.begin());
      kara(a, b.data(), t, c.data(), w.data());
    }
    {
      int s = 2 * t - 2;
      for (; s - t + tp[0] >= t && s >= t; s--)
        for (int x : tp) c[s - t + x] ^= c[s];
      for (int x : tp) {
        u64 *o = &c[x];
        const u64 *i = &c[t];
        _Pragma("GCC ivdep")
        for (int j = 0; j <= s - t; j++) o[j] ^= i[j];
      }
    }
    c.resize(t);
    vred(f, c.data(), t);
    return c;
  } // br reversed
  Poly mul2(const Poly &a, Poly b) const {
    reverse(b.begin(), b.end());
    return mul(a.data(), b);
  }
  Poly inv(Poly b) const {
#ifdef GFX
    if (f.s <= 24) {
      int S = t + 192;
      vector<u8> m(12 * S, 0);
      u8 *A = m.data(), *B = A + 3 * S, *U = B + 3 * S, *W = U + 3 * S;
      const u64 *T = cmat(f);
      auto gt = [&](u8 *p, int i) { return (u64)(p[i] | p[S + i] << 8 | p[2 * S + i] << 16); };
      A[t] = 1;
      for (int x : tp) A[x] = 1;
      W[0] = 1;
      for (int i = 0; i < t; i++)
        for (int h = 0; h < 3; h++) B[h * S + i] = b[i] >> 8 * h;
      for (int da = t, db = t - 1;;) {
        while (db >= 0 && !gt(B, db)) db--;
        if (db < 0) throw Reject{"xi in F"};
        u64 il = sinv(f, gt(B, db));
        if (!db) {
          for (int i = 0; i < t; i++) b[i] = f.msm(gt(W, i), il);
          return b;
        }
        int dw = t - da;
        for (; da >= db; da--)
          if (u64 c = gt(A, da)) {
            c = f.msm(c, il);
            const u64 *p = T + 16 * (c & 255), *q = T + 16 * (256 + (c >> 8 & 255)), *r = T + 16 * (512 + (c >> 16));
            Z M[9];
            for (int i = 0; i < 9; i++) M[i] = _mm512_set1_epi64(p[i] ^ q[i] ^ r[i]);
            auto ax = [&](const u8 *s, u8 *o, int n) {
              for (int i = 0; i < n; i += 64) {
                Z x = LD(s + i), y = LD(s + S + i), z = LD(s + 2 * S + i);
                for (int h = 0; h < 3; h++)
                  STO(o + h * S + i, X3(_mm512_gf2p8affine_epi64_epi8(x, M[3 * h], 0),
                                        _mm512_gf2p8affine_epi64_epi8(y, M[3 * h + 1], 0),
                                        _mm512_gf2p8affine_epi64_epi8(z, M[3 * h + 2], 0)) ^
                                         LD(o + h * S + i));
              }
            };
            ax(B, A + da - db, db + 1);
            ax(W, U + da - db, dw + 1);
          }
        swap(A, B);
        swap(U, W);
        swap(da, db);
      }
    }
#endif
    Poly a(t + 1, 0), u(t + 1, 0), w(t + 1, 0);
    a[t] = 1;
    for (int x : tp) a[x] = 1;
    w[0] = 1;
    int da = t, db = t - 1;
    for (;;) {
      while (db >= 0 && !b[db]) db--;
      if (db < 0) throw Reject{"xi in F"};
      u64 il = f.inv(b[db]);
      if (!db) {
        for (auto &x : w) x = f.msm(x, il);
        w.resize(t);
        return w;
      }
      int dw = t - da;
      for (; da >= db; da--)
        if (a[da]) {
          u64 c = f.msm(a[da], il);
          int o = da - db;
          axpy(f, c, b.data(), &a[o], db);
          a[da] = 0;
          axpy(f, c, w.data(), &u[o], dw + 1);
        }
      swap(a, b);
      swap(u, w);
      swap(da, db);
    }
  }
};
#include "pin.h"
struct Next {
  vector<Job> jobs;
  Extra extra;
};
#include "sorted_tree.h"
#include "front.h"
#include "johnson_rows.h"
#include "weights.h"
struct Layer {
  Chan &ch;
  const Params &pp;
  int ly;
  Circ &C;
  Cheat &ct;
  map<string, double> &tm;
  const LP &p;
  bool P, term;
  int lam, R, mi = 0;
  string n;
  vector<Job> jobs;
  double t0;
  Layer(Chan &c, const Params &q, int l, Circ &C_, Cheat &t, map<string, double> &tm_)
      : ch(c), pp(q), ly(l), C(C_), ct(t), tm(tm_), p(q.ly[l]), P(c.P), term(l + 1 == (int)q.ly.size()),
        lam(q.g.I("lam")), R(q.g.I("R")), n("L" + to_string(l) + ".") {
    t0 = now() - ch.tgrind;
    spm(SPD | p.I("fr", 0));
  }
  void tick(const string &s) {
    double t = now() - ch.tgrind;
    tm[n + s] += t - t0;
    t0 = t;
  }
  // Seed mode is an option for hidden layers (vg > 0), described in notes/short-proofs/terminal-proof-dials.md.
  // From the first message after tau to y' it uses chained steps; a step shows g zero bits and sg bits x, g + sg = lam
  // + ceil lg roots; coins are x, x^2, ..; the last step is named by its whole digest
  bool md = 0;
  u64 cs[25];
  int lastj = -1, sn = 0, vr = 0, vt;
  F vx;
  Xof chal(const string &k, const GF &f, int nu, int rt = 0) {
    if (!md) return ch.chal(n + "nonce", n + k, log2(nu) - f.s, f.thr(lam, nu));
    if (vr != (rt ? rt : nu)) exit(2);
    ch.log.push_back({n + k, log2(vr) - vt, 0});
    Xof x;
    x.pw.resize(min(vr, 128) + 1);
    F y = 1;
    for (int i = x.pw.size(); --i;) x.pw[i] = (y = f.mul(y, vx)) << f.SH;
    vr = 0;
    return x;
  }
  int dz = p.I("dz", 0), hn = dz && pp.ly[ly + 1].I("ht", 0) ? 3 : 0, nl = hn ? 19 : TL,
      ns_ = hn ? 40 : 0; // under constant tags (ht) the nonce is the last 3 data bytes
  u64 grind(const u8 *b, size_t by, int hs, u64 *y, u64 tg, int g) {
    double t0 = now();
    u64 x[25], best = g ? ~0ULL : 0, nx = 0;
    for (int i = 0; i < nblk(by + hn, hs & 1); i++) {
      if (i) kcall(x, y, R);
      kin(x, b, by, i, y, hs, tg);
    } // least nonce with g low bits of lane 4, or -g top bits of lane 3, zero; y = the last state
    if (g) {
      _Pragma("omp parallel if(g*g>99)")
      for (;;) {
        u64 lo = __atomic_fetch_add(&nx, 256, __ATOMIC_RELAXED);
        if (lo > __atomic_load_n(&best, __ATOMIC_RELAXED)) break;
        Z a[29];
        for (int l = 0; l < 25; l++) a[l] = _mm512_set1_epi64(x[l]);
        for (u64 u = lo; u < lo + 256; u += 8) {
          a[nl] = (Z)(I8 + u << ns_ ^ x[nl]);
          if (g > 0)
            kx_e(a, a + 28, RC + 24 - R);
          else
            kx_d(a, a + 25, RC + 24 - R);
          if (unsigned w =
                  _mm512_testn_epi64_mask(a[28], _mm512_set1_epi64(g > 0 ? (1ULL << g) - 1 : ~0ULL << 64 + g))) {
            _Pragma("omp critical")
            best = min(best, u + __builtin_ctz(w));
            break;
          }
        }
      }
    }
    if (best >> (g > 0 ? 32 : 24)) throw Reject{"nonce range"};
    cntKec += best;
    ch.tgrind += now() - t0;
    x[nl] ^= best << ns_;
    kcall(x, y, R);
    return best;
  }
  int cz = p.I("zk", 0) ? 0 : dz;
  void root(KTree &t) {
    if (dz > 18) exit(2);
    int h = hn, dz = cz;
    hn *= !!cz;
    u64 y[25];
    int m = 32 * t.F_.dep.size();
    if (P) t.cn = grind(&t.cap[0], m, 0, y, ktag(ly, 5, t.jo, 0), -dz), memcpy(&t.root, y, 32);
    ch.dig(n + "root", t.root.data(), ktag(ly, 5, t.jo + nblk(m + hn, 0) - 1, 0), dz);
    hn = h;
  }
  int seed(const string &k, const vector<u8> &b, size_t bits, bool pub, int rt, int s) {
    Job j;
    size_t by = (bits + 7) / 8;
    int hs = 1 + (SP_ && lastj >= 0), nb = nblk(by, hs & 1);
    vr = rt;
    vt = lam + (rt > 1 ? 32 - __builtin_clz(rt - 1) : 0);
    int sg = min(s, vt - p.I("vg")), g = rt ? vt - sg : 0;
    if (g > 28) exit(2);
    j.kind = k;
    j.bits = pub ? 0 : bits;
    if (pub)
      j.tag = b;
    else
      j.data = b;
    j.fr = !!rt;
    j.ob = rt ? vt : 256;
    j.prev = lastj;
    j.tg = ktag(ly, 1, sn, 0);
    sn += nb;
    ktag(ly, 1, sn, 0);
    if (lastj < 0) {
      memcpy(cs, ch.st, 32);
      memcpy(ch.civ[ly], cs, 32);
      j.iv = ch.civ[ly];
      if (ct.mode == 5 && !ct.dl--) cs[1] ^= 4, j.fx = 4, ct.hit = "start";
    }
    j.fz = rt ? 32 : dz ? 24 : 0;
    u64 tg = j.tg;
    if (P) {
      bool z = FIXC || ct.mode == 3 && !ct.dl-- && g;
      if (z) ct.hit = "no zeros";
      j.tg ^= grind(b.data(), by, hs, cs, tg, z ? 0 : rt ? g : -dz);
    }
    if (!rt) {
      md = 0;
      if (P) memcpy(&j.dig, cs, 32);
      ch.dig(n + k + ".digest", j.dig.data(), tg + ((u64)nb - 1 << 40), dz);
    } else {
      Bits o;
      o.putb((u8 *)cs, 512);
      o.rd = 256 + g;
      vx = FIXC ? (F)0x9E3779B97F4A7C15 * 0xBF58476D1CE4E5B9 * sn >> 128 - sg : o.get(sg);
      if (ct.mode == 4 && !ct.dl--) vx ^= 2, ct.hit = "seed";
      j.zg = g;
      ch.send(n + "seed", (u8 *)&vx, sg);
      o = Bits();
      o.put(0, g);
      o.put(vx, sg);
      memcpy(&j.dig, o.b.data(), o.b.size());
    }
    jobs.push_back(j);
    return lastj = jobs.size() - 1;
  }
  int hide(const string &k, vector<u8> b, size_t bits, int rt = 0, int s = 0) {
    if (ct.mode == 1 && !ct.dl--) {
      size_t i = ct.r64() % bits;
      b[i / 8] ^= 1 << i % 8;
      ct.hit = n + k;
      ch.hit = 1;
    }
    if (md) return seed(k, b, bits, 0, rt, s);
    Job j;
    j.bits = bits;
    (hn ? j.pn : j.fz) = dz ? 24 : 0;
    u64 y[25], tg = j.tg = ktag(ly, 4, 0, (u64)mi++ << 24);
    j.kind = k;
    if (ct.mode == 7 && !ct.dl--) TGX = 64 * ly + mi, ct.hit = "tag";
    if (TGX == 64 * ly + mi && (P || TDEL == 6)) j.tg ^= 1ULL << 33;
    if (ct.mode == 18 && SP_ && bits > 1280 && !ct.dl--) FRX = tg >> 24 << 1 | ct.s & 1, ct.hit = "frame";
    int z = ct.mode == 9 && dz && !ct.dl--;
    if (P)
      j.data = b, (hn ? j.nc : j.tg) ^= grind(&b[0], b.size(), 0, y, j.tg, -dz * !z),
      z && y[3] >> 64 - dz && (y[3] &= ~0ULL >> dz, ct.hit = "zeros", 0), memcpy(&j.dig, y, 32);
    ch.dig(n + k + ".digest", j.dig.data(), tg + ((u64)nblk((bits + 7) / 8 + hn, 0) - 1 << 40), dz);
    jobs.push_back(j);
    return jobs.size() - 1;
  }
  Msg post(const string &k, const GF &f, vector<F> e, int rt = 0, bool clear = 0) {
    Bits b;
    for (F x : e) b.put(x, f.s);
    if (!term && !clear && (md || e.size() > 3)) return {hide("msg", b.b, b.n, rt, f.s), e};
    ch.send(n + k, b.b.data(), b.n);
    if (md) seed(k, b.b, b.n, 1, rt, f.s);
    for (auto &x : e) x = b.get(f.s);
    return {-1, e};
  }
  // Returns images of t^c under phi.
  vector<F> frobenius(const string &k, const GF &f, VI ar, const u64 *y, const F *u, size_t ns, Val &v,
                      const F *G0 = 0) {
    int s = f.s, sp = (s + 3) & ~3;
    vector<F> Q(s, 0), co(s, 1);
    VI pos(s);
    if (P) {
      vector<F> G(s * sp, 0);
      if (G0)
        for (int i = 0; i < s * s; i++) G[i / s * sp + i % s] = G0[i];
      _Pragma("omp parallel")
      {
        vector<F> g(s * sp, 0);
        _Pragma("omp for")
        for (size_t i = 0; i < ns; i++) {
          F Y = gbits(y, i * s, f);
          const F *q = u + i * s;
          for (int h = 0; h < 2; h++)
            for (u64 l = Y >> (64 * h); l; l &= l - 1) {
              F *o = &g[(64 * h + __builtin_ctzll(l)) * sp];
              for (int b = 0; b < sp; b += 4) STO(o + b, LD(o + b) ^ LD(q + b));
            }
        }
        _Pragma("omp critical")
        for (int i = 0; i < s * sp; i++) G[i] ^= g[i];
      }
      _Pragma("omp parallel for if(s>32)")
      for (int t = 0; t < s; t++) {
        vector<F> fs(s), a(s);
        for (int b = 0; b < s; b++) fs[b] = f.frob(f.bs[b], t);
        for (int c = 0; c < s; c++) a[c] = f.dot(fs.data(), &G[c * sp], s) << f.SH;
        Q[t] = f.dot(&f.FB[t * s], a.data(), s);
      }
    }
    for (int o = 0; o < s; o++) pos[o] = o;
    for (int T = s, i = 0; T > 1; i++) {
      int a = ar.empty() ? 2 : ar[min<int>(i, ar.size() - 1)], h = (T + a - 1) / a;
      a = (T + h - 1) / h;
      vector<F> e(a - 1, 0);
      for (int t = h; t < T; t++) e[t / h - 1] ^= Q[t];
      if (mh && P)
        for (int j = 1; j < a; j++) e[j - 1] ^= f.frob(mh->yv.at(mh->yw.size() + j - 1), j * h);
      Msg m = post(k, f, e, a - 1);
      Xof x = chal(k, f, 1, a - 1);
      vector<F> rho(a, 1);
      for (int j = 1; j < a; j++) {
        rho[j] = f.rnd(x);
        v.add(m, j - 1, 1);
        v.add(m, j - 1, rho[j], -j * h);
        if (mh) mh->yw.push_back(rho[j]);
      }
      if (P)
        for (int t = h; t < T; t++) Q[t % h] ^= f.mul(rho[t / h], f.frob(Q[t], -(t / h) * h));
      for (int o = 0; o < s; o++)
        if (int j = pos[o] / h) pos[o] -= j * h, co[o] = f.mul(rho[j], f.frob(co[o], -j * h));
      T = h;
    }
    vector<F> im(s), fb(s);
    for (int c = 0; c < s; c++) {
      for (int o = 0; o < s; o++) fb[o] = f.FB[(s - o) % s * s + c] << f.SH;
      im[c] = f.dot(co.data(), fb.data(), s);
    }
    return im;
  }
  H0 *mh = 0;
  vector<And> Es;
#include "units.h"
#include "johnson_level.h"
  void andlayer(int d, const GF &f, Val &v) {
    int s = f.s;
    if (P && !kg) v.c ^= C.pre(d);
    size_t ny = C.ny(d), ns = kg ? kg->nsy(d) : (ny + s - 1) / s;
    vector<u64> y;
    F *u = 0;
    if (P && !kg) {
      y.assign(ny / 64 + 8, 0);
      u = amalloc<F>(ns * s + 8);
      memset(u + ny, 0, (ns * s + 8 - ny) * 16);
      C.yu(d, y.data(), u);
    }
    Es.resize(C.J + 1);
    And &E = Es[d];
    E.f = &f;
    vector<F> Y, U;
    if (kg)
      glayer(d, f, v, E, Y, U, ns);
    else {
      auto im = frobenius("frob", f, p.V("fa"), y.data(), u, ns, v);
      E.phi.build(im.data(), s, f.SH);
      E.phi.gfni();
    }
    if (P && !kg) {
      Y.resize(ns);
      U.resize(ns);
      _Pragma("omp parallel for")
      for (size_t i = 0; i < ns; i++) {
        F t[128];
        E.phi.many(u + i * s, t, s);
        Y[i] = gbits(y.data(), i * s, f);
        U[i] = f.dot(t, f.bsS.data(), s) << f.SH;
      }
      free(u);
    }
    VI pa = p.V("pa", d - 1);
    size_t m = ns, tail = p.I("tail", 5);
    F sc = 1;
    vector<size_t> hs;
    vector<vector<F>> rp;
    for (int i = 0; m > tail; i++) {
      size_t A = pa.empty() ? 2 : pa[min<int>(i, pa.size() - 1)], h = (m + A - 1) / A;
      A = (m + h - 1) / h;
      vector<F> c(2 * A - 1, 0);
      if (P) {
        Y.resize(A * h, 0);
        U.resize(A * h, 0);
        vector<F> g(A * A);
        _Pragma("omp parallel for if(m*A>9999)")
        for (size_t a = 0; a < A * A; a++)
          if (a / A != a % A) g[a] = f.dot(&Y[a / A * h], &U[a % A * h], h);
        for (size_t a = 0; a < A * A; a++) c[a / A + A - 1 - a % A] ^= g[a];
      }
      c.erase(c.begin() + A - 1);
      Msg g = post("prod", f, c, 2 * A - 2);
      Xof x = chal("prod", f, 2 * A - 2);
      F r = f.rnd(x);
      if (!r) throw Reject{"zero challenge"};
      vector<F> pw(2 * A - 1, 1);
      for (size_t j = 1; j < 2 * A - 1; j++) pw[j] = f.mul(pw[j - 1], r);
      ct.D = f.mul(pw[A - 1], ct.D);
      v.scale(pw[A - 1]);
      sc = f.mul(sc, pw[A - 1]);
      for (size_t j = 0; j < 2 * A - 2; j++) v.add(g, j, pw[j + (j >= A - 1)]);
      if (P) {
        _Pragma("omp parallel for if(m>9999)")
        for (size_t j = 0; j < h; j++) {
          F a = Y[j], b = 0;
          for (size_t q = 0; q < A; q++) {
            if (q) a ^= f.mul(pw[q], Y[q * h + j]);
            b ^= toF(f.mulX(toX(pw[A - 1 - q]), toX(U[q * h + j])));
          }
          Y[j] = a;
          U[j] = b;
        }
        Y.resize(h);
        U.resize(h);
      }
      pw.resize(A);
      rp.push_back(pw);
      hs.push_back(h);
      m = h;
    }
    Y.resize(m);
    Msg g = post("tail", f, Y, m, 1);
    Xof x = chal("tail", f, 1, m);
    F is = f.inv(sc);
    E.wy.resize(m);
    E.wu.resize(m);
    for (size_t i = 0; i < m; i++) {
      F r = f.rnd(x);
      v.add(g, i, r);
      E.wy[i] = f.mul(r, is);
      E.wu[i] = f.mul(g.e[i], is);
    }
    v.scale(is);
    ct.D = f.mul(is, ct.D);
    if (kg)
      for (auto w : {&E.wy, &E.wu}) {
        for (F &a : *w) a <<= f.SH;
        vector<F> t;
        for (int j = hs.size(); j--;) {
          size_t h = hs[j], A = rp[j].size();
          w->resize(h + 4);
          t.swap(*w);
          w->resize(A * h + 8);
          for (size_t q = 0; q < A; q++)
            if (int e = w == &E.wy ? q : A - 1 - q)
              f.tabm(rp[j][e], &t[0], &(*w)[q * h], h);
            else
              memcpy(&(*w)[q * h], &t[0], 16 * h);
        }
      }
    else
      for (int j = hs.size() - 1; j >= 0; j--) {
        size_t h = hs[j], A = rp[j].size();
        E.wy.resize(A * h);
        E.wu.resize(A * h);
        for (int q = A - 1; q >= 0; q--)
          for (size_t i = 0; i < h; i++)
            E.wy[q * h + i] = f.mul(rp[j][q], E.wy[i]), E.wu[q * h + i] = f.mul(rp[j][A - 1 - q], E.wu[i]);
      }
    tick("gkr.msgs");
    if (P)
      v.c ^= kg ? all([&](int c) { return half(d, c, kg->U + (size_t)c * kg->C * 5120, 1); }) : C.pull(d, E),
          tick("gkr.pull");
  } // a layer scales the claim by 1 overall, so V adds all constants later (fused pass)
  Poly conv(const GF &f, const u64 *a, int la, const UV<u64> &rev, int r, int k) {
    Poly z(la + k - 1);
    if (r > 999) {
      _Pragma("omp parallel")
      {
        Poly y(2 * k + 8, 0), o(2 * k + 16), w(10 * k + 256), b(k + 8);
        _Pragma("omp for")
        for (int i = 0; i < r; i++) {
          for (int t = 0; t < k; t++) b[t] = rev[(size_t)i * k + k - 1 - t];
          kara(a + (size_t)i * la, b.data(), k, o.data(), w.data());
          for (int t = 0; t < 2 * k; t += 8) STO(&y[t], LD(&y[t]) ^ LD(&o[t]));
        }
        _Pragma("omp critical")
        for (int t = 0; t < 2 * k - 1; t++) z[t] ^= y[t];
      }
      vred(f, z.data(), 2 * k - 1);
      if (la != k) exit(2);
      return z;
    }
    _Pragma("omp parallel for schedule(dynamic,8)")
    for (int t = 0; t < la + k - 1; t++) {
      int lo = max(0, t - k + 1), hi = min(la - 1, t);
      u64 s = 0;
      for (int i = 0; i < r; i++)
        s ^= dot64(a + (size_t)i * la + lo, &rev[(size_t)i * k + k - 1 - t + lo], hi - lo + 1);
      z[t] = f.rsm(s);
    }
    return z;
  }
  Next run() {
    if (!term) {
      memset(ch.liv[ly], 0, 200);
      memcpy(ch.liv[ly], K0, 32);
      memset(ch.civ[ly], 0, 200);
    }
    if (auto *kb = dynamic_cast<KBatch *>(&C)) {
      kb->m31 = min(kb->N, p.I("m31", 0));
      ua = p.V("ua");
      if (kb->ht && (term || ua.empty())) exit(2);
      if (ua.size()) {
        int n = 1, ok = p.I("up") == 1;
        for (int a : ua) ok |= (n *= a) == p.I("up");
        if (!ok || n > 256 || *min_element(ua.begin(), ua.end()) < 1 + (n > 1) || p.I("s") < 97 ||
            *max_element(ua.begin(), ua.end()) > 16)
          exit(2);
        kg = kb;
        kb->setg(p.I("L") * p.I("D"), n, p.I("up"), p.I("s"));
        if (n < 2) ua.clear();
      }
    }
    int L = p.I("L"), D = p.I("D"), k = p.I("k"), dp = p.I("t"), sp = p.I("sp", 0), k2 = p.I("k2", 1),
        zk = jx ? 0 : p.I("zk", 0), q = p.I("q"), k0 = k - zk * (q + 1), k1 = k0 / k2, hl = 2 * k1 - 1 + zk,
        eta = p.I("eta"), kap = L * D, nj = k0 / D, N = k - 1;
    bool gst = p.I("gst", 0);
    Ext &X = ext(L, D, k1);
    const GF &f = *X.f, &K = *X.K, &fs = field(p.I("s"));
    size_t nsym = (C.W + kap - 1) / kap;
    int r0 = (nsym + nj - 1) / nj, r = r0 + 4 * zk;
    mh = zk ? dynamic_cast<H0 *>(&C) : 0;
    if (zk && (zk > 1 || !mh || !p.I("mp", 0) || k2 < q + 3 || k1 < 2 * D || k - q - 1 < dp - 2 || r0 < 256 && !FIXC))
      exit(2);
    if (!term) r = (r + 7) & ~7;
    int colB = (r * L + 7) / 8;
    Forest fo;
    fo.init(term ? 2 : AR, p.V("dep"));
    auto lt = [&](const char *s, int m) {
      for (int i = 0; i < 8; i++)
        for (int x : p.V(s, i))
          if (x < m) return 1;
      return 0;
    };
    if (!is_sorted(fo.dep.rbegin(), fo.dep.rend()) || D > 8 || fs.s < 8 || ly > 4 || ch.V > 23 || ch.V < 4 ||
        p.I("tail", 5) < 1 || lt("fa", 2) || lt("ra", 2) || lt("pa", 2) || (!term && pp.ly[ly + 1].I("s") <= L) ||
        (p.I("mp", 0) ? dp % D || __gcd(dp / D, kap) > 1 : __gcd(dp, L) > 1) ||
        (p.I("vg", 0) && (term || jx || R != 24 || ly && !kg)) || sp && p.I("zk", 0) || q > 48 ||
        (p.I("mp", 0) && (term || eta != 2 || L < 17 || L > 24 || dp >= 2 * k || k2 * D < 24)) || k0 % k2 || k1 % D ||
        (sp ? eta != 2 || p.I("sig0") != D + 1 : p.I("sig0") >= D) || D < 2 || q >= k || fo.n > (1ULL << L) ||
        (term && leafLen(L, r) > 1024) || (!term && (gst || fs.s != kap)) ||
        (!term && (fo.dep[0] != fo.dep.back() || !p.I("nodes")))) {
      puts("bad layer parameters");
      exit(2);
    }
    if (P && getenv("VERB"))
      printf("layer %d: %s W=%zu r=%d colB=%d n=%lu (2^%.2f) J=%d\n", ly, C.desc.c_str(), C.W, r, colB, fo.n,
             log2(fo.n), C.J);
    UV<u64> rows, rev;
    vector<u64> pos(q);
    vector<vector<u8>> col(q, vector<u8>(colB));
    vector<Poly> cv(q, Poly(r));
    Enc E;
    FEnc FE;
    if (!term && P) FE.init0(L);
    BTree bt;
    KTree kt;
    Gst gt;
    int sP = 0, sC = 0, sS = 0, s1 = 0, s2 = 0, j1 = 0, j2 = 0;
    u64 gm = max<u64>(1, fo.n / (q + 1) * 69 / 100);
    auto colf = [&](u64 x, u8 *o) {
      if (term)
        column(f, rows.data(), r, k, x, o);
      else
        FE.column(rows.data(), r, k, x, o);
    };
    auto unpack = [&] {
      for (int i = 0; i < q; i++) {
        Bits b;
        b.b = col[i];
        b.n = 8 * colB;
        for (auto &x : cv[i]) x = b.get(L);
      }
    };
    tick("setup");
    if (P) {
      X.basis();
      rows.resize((size_t)r * k);
      rev.resize((size_t)r * k);
      if (!kg) C.w.resize(C.W / 64 + 8, 0);
      if (zk)
        for (int i = 0; i < r; i++)
          for (int b = 0; b <= q; b++)
            rows[(size_t)i * k + k0 + b] = MOFF == 1 && b == q ? 0 : mh->io->rng->get<u32>() & (u32)f.MASK;
      _Pragma("omp parallel for")
      for (int i = 0; i < r; i++) {
        vector<F> s(nj, 0);
        for (int j = 0; j < nj; j++)
          if ((size_t)i * nj + j < nsym) s[j] = gbits(kg ? kg->wc.data() : C.w.data(), ((size_t)i * nj + j) * kap, K);
        Poly g(k1);
        for (int c = 0; c < k2; c++) {
          X.interp(&s[c * X.nj], g.data());
          for (int t = 0; t < k1; t++) rows[(size_t)i * k + t * k2 + c] = g[t];
        }
        if (zk)
          for (int b = 0; b <= q; b++) {
            u64 a = rows[(size_t)i * k + k0 + b];
            for (int t = 0; t < k1; t++) rows[(size_t)i * k + t * k2 + b] ^= f.msm(a, X.M[t]);
          }
      }
      if (zk) {
        for (size_t i = (size_t)r0 * k; i < rows.size(); i++)
          rows[i] = FIXC && (i / k > r0 + 3 - (MOFF == 2) || i / k == r0 && (MOFF == 3 || MOFF == 6 && i % k % k2 == 2))
                        ? 0
                        : mh->io->rng->get<u32>() & (u32)f.MASK;
        u64 *a = &rows[(size_t)r0 * k];
        Poly u(2 * k1, 0), u0(D);
        for (int t = 0; t <= k1; t++) u[k1 - 1 + t] ^= a[t * k2], u[t] ^= a[t * k2 + 1], u[D + t] ^= a[t * k2 + 2];
        F de = X.sumchk(u);
        size_t y = 0;
        VI ar = p.V("ra"); // row R: del = 0
        for (int T = kap, i = 0, h; T > 1; i++, T = h) {
          int a = ar[min<int>(i, ar.size() - 1)];
          h = (T + a - 1) / a;
          for (int j = 1; j * h < T; j++) de ^= K.frob(mh->yv.at(y++), j * h);
        }
        X.coords(K.mul(de, X.iw[0]), u0.data());
        u = pmul(f, u0, X.M1);
        for (int t = 0; t < k1; t++) a[t * k2 + 1] ^= u[t];
      }
      tick("rows");
      if (!term)
        FE.init(r, k, rows.data());
      else {
        int Mx = min(p.I("Mx", 13), fo.dep.back());
        if (k > 1 << Mx) exit(2);
        FE.L = L;
        FE.dual = 0;
        FE.init(r, k, rows.data());
        E.init(L, r, fo.n, Mx, &FE, FE.ES << FE.Kb);
      }
      tick("enc");
    }
    // 1. commitment
    if (term) {
      ch.chal("", n + "salt", -999, 0);
      if (gst)
        gt.init(p, fo, L, r, K0);
      else
        bt.init(fo, L, r, K0);
      vector<Dig> rt;
      sP = ch.slot(n + "positions");
      if (P) {
        if (gst) {
          gt.build(E);
          rt = gt.roots();
        } else {
          bt.build(E);
          rt = bt.roots();
        }
        sC = ch.slot(n + "columns");
        sS = ch.slot(n + "paths");
      } else {
        u64 a = 0;
        for (int i = 0; i < q; i++) {
          pos[i] = a + ch.in.golomb(gm);
          a = pos[i] + 1;
          if (pos[i] >= fo.n) throw Reject{"position"};
        }
        vector<Dig> lf;
        for (int i = 0; i < q; i++) ch.in.getb(col[i].data(), r * L);
        unpack();
        size_t b0 = ch.in.rd;
        if (gst)
          rt = gt.walk(0, ch.in, pos, col);
        else {
          for (int i = 0; i < q; i++) lf.push_back(bt.leaf(pos[i], col[i].data()));
          rt = bt.open(pos, lf, [&](int, u64) {
            Dig d;
            ch.in.getb(d.data(), 256);
            return d;
          });
        }
        if (ch.in.rd - b0 > (size_t)p.I("maxpath", 1 << 30) && TDEL != 10) throw Reject{"paths over the cap"};
      }
      for (size_t i = 0; i < rt.size(); i++) ch.name(&rt[i], 5, fo.dep[i], gst ? 0 : fo.st[i] >> fo.dep[i]);
    } else {
      kt.F_ = fo;
      kt.iv = p.I("ns", 0) ? 0 : ch.liv[ly];
      FE.sid = 32 * !!kt.iv;
      kt.R = R;
      kt.ly = ly;
      kt.colB = colB;
      if (P) kt.build(FE);
      root(kt);
    }
    tick("tree");
    // 2. deep pin: y0 = <phi,f(xi)>; A-vectors have na = t + k2*D coordinates (K0 x R')
    int na = dp + k2 * D, jh = 0, jy = 0;
    Big B0{f, dp, p.V("m0")};
    B0.tp.push_back(0);
    sort(B0.tp.rbegin(), B0.tp.rend());
    Poly xi(dp), Y(na, 0);
    UV<u64> Qt, wG;
    bool mp = p.I("mp", 0), st_ = (!P && !sp || mp) && eta == 2 && VS > 1;
    Pin pn{f, dp, k, r};
    KP xk;
    Sq sq{};
    int cs_ = st_ ? k2 * D : na, co_ = st_ ? 0 : dp;
    Xof xs;
    UV<u64> c((size_t)r * cs_);
    auto prow = [&](Xof &x, u64 *o) {
      for (int a = 0; a < dp;) {
        if (x.pos > 992 || a + 8 > dp)
          o[a++] = x.get<u32>() & (u32)f.MASK;
        else
          STO(o + a,
              _mm512_cvtepu32_epi64(_mm256_loadu_si256((__m256i *)(x.buf + x.pos))) & _mm512_set1_epi64((u64)f.MASK)),
              x.pos += 32, a += 8;
      }
    };
    {
      Xof x = ch.chal(n + "nonce", n + "pin", pp.er[ly][0], p.U("thrpin"));
      auto g = [&] { return x.get<u32>() & (u32)f.MASK; };
      if (mp) {
        for (int i = 0; i < dp / D; i++) xk.push_back(K.rndS(x));
        for (u64 &y : sq.s) y = x.get<u64>();
      } else
        for (auto &a : xi) a = g();
      if (st_)
        xs = x;
      else {
        size_t p0 = (x.g - 1) * 256 + x.pos / 4;
        _Pragma("omp parallel for")
        for (int i = 0; i < r; i += 8) {
          Xof y = x;
          size_t p = p0 + (size_t)i * dp;
          y.g = p / 256;
          y.group(y.g++, y.buf);
          y.pos = p % 256 * 4;
          for (int j = i; j < min(r, i + 8); j++)
            prow(y, &c[(size_t)j * na]), memset(&c[(size_t)j * na + dp], 0, 8 * (na - dp));
        }
      }
    }
    vector<vector<Poly>> cx(q, vector<Poly>(eta, Poly(r))), wx(q, vector<Poly>(eta));
    vector<Poly> pw(q, Poly(2 * k, 1)), z(eta + 1);
    Poly Zq;
    auto atpos = [&] {
      for (int i = 0; i < q; i++) {
        for (int t = 1, e = mp ? max(k, dp + 1) : k; t < e; t *= 2) {
          u64 y = f.msm(pw[i][t - 1], pos[i]);
          int m = min(t, e - t);
          memset(&pw[i][t], 0, 8 * m);
          lazy(y, &pw[i][0], &pw[i][t], m);
          vred(f, &pw[i][t], m);
        }
      }
      Zq = pzero(f, pos);
    };
    auto rdp = [&](int l) {
      Poly u(l);
      for (auto &a : u) a = ch.in.get(L);
      return u;
    };
    auto rem = [&](int h) {
      Poly y(q);
      for (int i = 0; i < q; i++)
        y[i] = f.rsm(dot64(cx[i][h].data(), cv[i].data(), r) ^ dot64(wx[i][h].data(), Y.data(), na));
      return pinterp(f, pos, y);
    };
    auto fix = [&](const string &nm, int a, int b, int len, int rt = 0) {
      Bits o;
      for (int h = a; h < b; h++) {
        z[h].resize(len, 0);
        for (u64 t : z[h]) o.put(t, L);
      }
      if (!term) return hide(nm, o.b, o.n, rt, kap);
      ch.absorb(o.b.data(), o.b.size());
      return -1;
    };
    auto sym = [&](const string &nm, u64 *a, int len) {
      Bits o;
      for (int i = 0; i < len; i++) o.put(a[i], L);
      if (!term) return hide(nm, o.b, o.n);
      ch.send(n + nm, o.b.data(), o.n);
      for (int i = 0; i < len; i++) a[i] = o.get(L);
      return -1;
    };
    auto seek = [&](int i) {
      Xof y = xs;
      size_t p = (xs.g - 1) * 256 + xs.pos / 4 + (size_t)i * dp;
      y.g = p / 256;
      y.group(y.g++, y.buf);
      y.pos = p % 256 * 4;
      return y;
    };
    auto mkG = [&](int a0, int a1) {
      int na = cs_;
      Qt.resize((size_t)k * na);
      {
        bool pk = L <= 21;
        int hf = (r + 15) / 16 * 8, m = pk ? hf : 2 * hf;
        UV<u64> u((size_t)(a1 - a0 + 12) * m), &w = wG;
        _Pragma("omp parallel for")
        for (int b = a0; b < a1 + 4; b += 8) {
          memset(&u[(size_t)(b - a0) * m], 0, 64 * m);
          for (int i = 0; i < r; i++)
            for (int a = b; a < min(a1, b + 8); a++)
              u[(size_t)(a - a0) * m + i % m] |= c[(size_t)i * na + a] << (pk && i < m ? 42 : 0);
        }
        if (w.empty()) {
          w.resize((size_t)(k + 16) * m);
          _Pragma("omp parallel for")
          for (int b = 0; b < k + 2; b += 8) {
            memset(&w[(size_t)b * m], 0, 64 * m);
            for (int i = 0; i < r; i++)
              for (int j = b; j < min(k, b + 8); j++)
                w[(size_t)j * m + i % m] |= rows[(size_t)i * k + j] << (i >= m ? 42 : 0);
          }
        }
        tick("pin.pk");
        _Pragma("omp parallel for schedule(dynamic)")
        for (int j0 = 0; j0 < k; j0 += 8)
          for (int a = a0; a < a1; a += 2)
            for (int j = j0; j < min(k, j0 + 8); j += 2) {
              Z s[4] = {};
              const u64 *x = &u[(size_t)(a - a0) * m], *y = &w[(size_t)j * m];
              for (int i = 0; i < m; i += 8) {
                Z p = LD(x + i), q = LD(x + m + i), e = LD(y + i), g = LD(y + m + i);
                s[0] = X3(s[0], CZ(p, e, 0), CZ(p, e, 17));
                s[1] = X3(s[1], CZ(q, e, 0), CZ(q, e, 17));
                s[2] = X3(s[2], CZ(p, g, 0), CZ(p, g, 17));
                s[3] = X3(s[3], CZ(q, g, 0), CZ(q, g, 17));
              }
              for (int o = 0; o < 4; o++)
                if (a + o % 2 < a1 && j + o / 2 < k) {
                  F z = toF(hx(s[o]));
                  Qt[(size_t)(j + o / 2) * na + a + o % 2] = pk ? (u64)(z >> 42) & ((1ULL << 42) - 1) : (u64)z;
                }
            }
        _Pragma("omp parallel for")
        for (int j = 0; j < k; j++) vred(f, &Qt[(size_t)j * na + a0], a1 - a0);
        tick("pin.mm");
      }
    }; // then Horner: Qt[0]=value, Qt[j+1]=quotient coefficient j
    vector<Poly> ga(eta, Poly(na, 0)), io;
    int s0 = 0, jz = 0;
    auto zrow = [&](int h) {
      z[h].resize(k - 1);
      _Pragma("omp parallel for")
      for (int j = 0; j < k - 1; j++) z[h][j] = f.rsm(dot64(&ga[h][na - cs_], &Qt[(size_t)(j + 1) * cs_], cs_));
    };
    auto wk0 = [&](int h) {
      if (mp) {
        Poly N = pn.num(ga[h].data()), w(q);
        for (int i = 0; i < q; i++)
          wx[i][h].assign(na, 0), w[i] = f.msm(f.rsm(dot64(N.data(), pw[i].data(), dp)),
                                               sinv(f, f.rsm(dot64(pn.M.data(), pw[i].data(), dp + 1))));
        w.resize(q + 8);
        alignas(64) u64 y[56] = {};
        memcpy(y, &pos[0], 8 * q);
        Z M = _mm512_set1_epi64((u64)f.MASK);
        u64 *o[48];
        for (int j = 0; j < q; j++) o[j] = &wx[j][h][0];
        auto ml = [](Z a, Z b) { return _mm512_unpacklo_epi64(CZ(a, b, 0), CZ(a, b, 17)); };
        int lo = 64 - __builtin_clzll(f.low);
        for (int a = 0; a < dp; a++) {
          for (int j = 0; j < q; j++) o[j][a] = w[j];
          for (int i = 0; i < q; i += 8) {
            Z u = ml(LD(&w[i]), LD(y + i));
            for (int e = 0; e < 2; e++) {
              Z h = _mm512_srli_epi64(u, L);
              u = X3(u & M, h, _mm512_slli_epi64(h, lo - 1));
              for (u64 l = f.low & (1ULL << lo - 1) - 2; l; l &= l - 1) u ^= _mm512_slli_epi64(h, __builtin_ctzll(l));
            }
            STO(&w[i], u ^ _mm512_set1_epi64(ga[h][a]));
          }
        }
        return;
      }
      if (io.empty()) {
        vector<Poly> xp{Poly(dp, 0), xi};
        xp[0][0] = 1;
        for (int i = 2; i < 5; i++) xp.push_back(B0.mul2(xp[i - 1], xi));
        Poly a;
        for (int i = 0; i < q; i += 4) {
          Poly z = pzero(f, Poly(pos.begin() + i, pos.begin() + min(q, i + 4))), b(dp, 0);
          for (size_t j = 0; j < z.size(); j++) lazy(z[j], xp[j].data(), b.data(), dp);
          vred(f, b.data(), dp);
          a = i ? B0.mul2(a, b) : b;
        }
        io = {B0.inv(a)};
      }
      Poly g(dp), s(dp);
      for (int a = 0; a < dp; a++) {
        u64 y = ga[h][a];
        for (int x : B0.tp)
          if (a >= dp - x) y ^= ga[h][a - dp + x];
        g[dp - 1 - a] = y;
      }
      vector<Poly> zi(q);
      for (int i = 0; i < q; i++) {
        Poly t = Zq;
        zi[i] = pdiv(f, t, {pos[i], 1});
        wx[i][h].assign(na, 0);
      } // gamma(u) = top coefficient of g u
      for (int j = 0; j < q; j++) {
        g = B0.mul2(g, j ? xi : io[0]);
        for (int a = 0; a < dp; a++) {
          s[a] = g[dp - 1 - a];
          if (a >= dp - B0.tp[0])
            for (int x : B0.tp)
              if (a >= dp - x) s[a] ^= s[a - dp + x];
        }
        for (int i = 0; i < q; i++) lazy(zi[i][j], s.data(), wx[i][h].data(), dp);
      }
      for (int i = 0; i < q; i++) vred(f, wx[i][h].data(), dp);
    }; // gamma(Y^a/(x-xi))
    auto colc = [&](int h) {
      _Pragma("omp parallel for")
      for (int j = 0; j < r; j++)
        for (int i = 0; i < q; i++) cx[i][h][j] = f.rsm(dot64(&c[(size_t)j * na], wx[i][h].data(), na));
    };
    if (term && !P) atpos();
    if (mp) pn.M = minpoly(X, B0.tp, xk), tick("pin.mp");
    if (P && mp)
      pn.first(FE.co, k, sq, r0 + 1), memcpy(Y.data(), pn.y0.data(), 8 * dp);
    else if (P) {
      mkG(0, dp);
      Poly xr(xi.rbegin(), xi.rend());
      int bl = max(4, k / omp_get_max_threads() + 1), nb = (k + bl - 1) / bl;
      vector<Poly> hb(nb + 1, Poly(dp, 0)); // blocked Horner
      auto run = [&](int b, Poly x, bool wr) {
        for (int j = min(k, b * bl + bl) - 1; j >= b * bl; j--) {
          x = B0.mul(x.data(), xr);
          u64 *g = &Qt[(size_t)j * na];
          for (int a = 0; a < dp; a++) x[a] ^= g[a];
          if (wr) memcpy(g, x.data(), 8 * dp);
        }
        return x;
      };
      _Pragma("omp parallel for")
      for (int b = 0; b < nb; b++)
        if (b)
          hb[b] = run(b, hb[nb], 0);
        else {
          hb[0] = xi;
          for (int j = 1; j < bl; j++) hb[0] = B0.mul(hb[0].data(), xr);
        }
      for (int b = nb - 2; b > 0; b--) padd(hb[b], B0.mul2(hb[b + 1], hb[0]));
      _Pragma("omp parallel for")
      for (int b = 0; b < nb; b++) run(b, hb[b + 1], 1);
      memcpy(Y.data(), Qt.data(), 8 * dp);
    }
    j1 = sym("y0", Y.data(), dp);
    if (sp) {
      {
        Xof x = ch.chal(n + "nonce", n + "gamma1", pp.er[ly][3], p.U("thrpin"));
        for (int a = 0; a < dp; a++) ga[0][a] = x.get<u32>() & (u32)f.MASK;
      }
      if (term) s0 = ch.slot(n + "z"); // staggered pin: the first row precedes the PIOP
      if (P && mp)
        z[0].assign(k - 1, 0), pn.second(&ga[0][0], &ga[0][0], &z[0], 1);
      else if (P)
        zrow(0);
      else if (term) {
        wk0(0);
        colc(0);
        z[0] = pmul(f, Zq, rdp(k - 1 - q));
        padd(z[0], rem(0));
      }
      if (ct.mode == 6 && !ct.dl--) z[0][ct.r64() % (k - 1 - q) + q] ^= 1, ct.hit = "z1";
      jz = fix("z", 0, 1, k - 1);
    }
    tick("pin");
    for (int i = 0; i <= C.J; i++) ch.chal("", n + "lag", -999, 0); // lag: empty round calls
    // 3. random combination of all constraints
    Val v{&fs};
    vector<F> G0;
    H0 *h0 = dynamic_cast<H0 *>(&C);
    vector<T3> raw;
    vector<F> T0;
    if (h0) {
      h0->front(*this);
      Map t;
      t.build(h0->T.data(), 128, 0);
      v.c = t(h0->v);
      if (P)
        for (int i = 0; i < kap * kap; i++) G0.push_back(t(h0->g0[i / kap * 132 + i % kap]) << K.SH);
      raw = h0->terms;
      T0 = h0->T;
    } else {
      Xof x = chal("tau", fs, 1 + (kg && kg->nu > 1));
      md = p.I("vg", 0);
      if (kg) {
        for (int i = 0; i < kg->nu; i++) ut.push_back(kg->nu > 1 && TDEL != 4 ? fs.rnd(x) : 1);
        kg->xj = x;
        kg->g0 = x.skip(4 * kg->C * kg->mm);
      }
      v.c = C.top(x, fs);
      if (ct.mode || (P && getenv("CHK"))) {
        ct.D = v.c ^ C.truth();
        if (!ct.mode) printf("constraints hold: %d\n", !ct.D);
      }
    }
    tick("top");
    if (kg) glin(fs, v);
    for (int d = C.J; d >= 1; d--) andlayer(d, fs, v);
    UV<F> gg;
    if (kg) gg = gend(fs, v);
    // 4. field change, ring switch
    F *A = P && !kg ? C.flat() : 0;
    vector<F> T;
    Map t;
    if (fs.s != kap) {
      Xof x;
      if (fs.s > kap) x = chal("field", K, 1);
      for (int i = 0; i < fs.s; i++) T.push_back(fs.s > kap ? K.rnd(x) : (F)1 << i);
      t.build(T.data(), fs.s, fs.SH);
      v.c = t(v.c << fs.SH);
      v.f = &K;
      ct.D = t(ct.D << fs.SH);
      if (P && !kg) {
        _Pragma("omp parallel for")
        for (size_t i = 0; i < C.W; i++) A[i] = t(A[i]) << K.SH;
        T.clear();
      }
    }
    if (kg && P) {
      G0 = gG0(fs, K, gg);
      if (T.size())
        for (auto &a : G0) a = t(a) << K.SH;
    }
    auto im = frobenius("ring", K, p.V("ra"), C.w.data(), A, h0 || kg ? 0 : nsym, v, G0.size() ? G0.data() : 0);
    Map ph;
    ph.build(im.data(), kap, K.SH);
    if (T.size()) {
      for (auto &a : T) a = ph(a << K.SH);
      ph.build(T.data(), fs.s, fs.SH);
    }
    ph.gfni();
    vector<F> Us(P && !kg || h0 ? 0 : nsym);
    if (kg) {
      F c = gsym(fs, K, ph, gg, Us);
      v.c ^= T.size() ? t(c << fs.SH) : c;
    } else if (!P && !h0) {
      F c = C.fused(Es, [&](const F *a, size_t o, size_t m) {
        static thread_local vector<F> b(16008);
        ph.many(a, b.data(), m);
        for (size_t i = 0; i < m;) {
          size_t j = (o + i) % kap, l = min(m - i, kap - j);
          {
            F y = K.dot(&b[i], &K.bsS[j], l);
            u64 *d = (u64 *)&Us[(o + i) / kap];
            __atomic_xor_fetch(d, (u64)y, 0);
            __atomic_xor_fetch(d + 1, (u64)(y >> 64), 0);
          }
          i += l;
        }
      });
      C.symbols(ph, K, Us);
      v.c ^= T.size() ? t(c << fs.SH) : c;
      tick("fused");
    }
    UV<F> ps0;
    if (h0 && P) tick("ring0"), ps0 = h0->psi(K, ph, X.crd), tick("ring1");
    bool np_ = (h0 || kg && !term) && !P && VS > 1;
    UV<u64> pc(np_ ? k1 + 8 : (size_t)r * k);
    if (!np_) _Pragma("omp parallel for")
    for (int i = 0; i < r; i++) {
      F t[128];
      for (int j = 0; j < nj; j++) {
        size_t u = (size_t)i * nj + j;
        F a = 0;
        if (u < nsym && (kg || !P) && !h0)
          a ^= Us[u];
        else if (h0) {
          a = u < nsym ? ps0[u] : 0;
          for (int d = 0; d < D; d++, a >>= L) pc[(size_t)i * k0 + j * D + d] = (u64)a & (u64)f.MASK;
          continue;
        } else if (u < nsym)
          ph.many(A + u * kap, t, kap), a ^= K.dot(t, K.bsS.data(), kap);
        X.coords(a, &pc[(size_t)i * k + j * D]);
      }
    }
    tick("ring");
    // 5. evaluation row (h, zeta, y', gamma, z)
    Poly &z2 = z[eta];
    F ze = 0;
    auto wr = [&](u64 x, int h, u64 *o) {
      Poly px(k2 + 1, 1), a(2 * k2 * D), t(D);
      for (int b = 1; b <= k2; b++) px[b] = f.msm(px[b - 1], x);
      F mu = K.inv(X.emb(px[k2]) ^ ze);
      for (int w = 0; w < 2; w++)
        for (int d = 0; d < D; d++) {
          X.coords(K.mul(K.mul(mu, (F)1 << d), w ? ze : 1), t.data());
          for (int b = 0; b < k2; b++) a[d * 2 * k2 + w * k2 + b] = f.rsm(dot64(t.data(), &ga[h][dp + b * D], D));
        }
      px.pop_back();
      reverse(px.begin(), px.end());
      for (int b = 0; b < k2; b++)
        for (int d = 0; d < D; d++) o[b * D + d] = f.rsm(dot64(px.data(), &a[d * 2 * k2 + b], k2));
    }; // gamma'(zeta0^d theta^b/(x-theta))
    auto psi = [&] {
      for (int h = term ? sp : 0; h < eta; h++) {
        wk0(h);
        for (int i = 0; i < q; i++) wr(pos[i], h, &wx[i][h][dp]);
        if (!st_) colc(h);
      }
#ifdef GFX
      if (mp) {
        tick("wk");
        vector<u64 *> w, o;
        for (int i = 0; i < 2 * q; i++) w.push_back(&wx[i / 2][i & 1][0]), o.push_back(&cx[i / 2][i & 1][0]);
        pn.cols(sq, &c[0], cs_, w, o);
      } else if (st_) {
        tick("wk");
        bool pk = L <= 21;
        int hf = (na + 15) / 16 * 8, m = pk ? hf : 2 * hf;
        Poly w((size_t)2 * q * m, 0);
        for (int i = 0; i < 2 * q; i++)
          for (int a = 0; a < na; a++)
            w[(size_t)i * m + a % m] |= wx[i / 2][i & 1][a]
                                        << (pk && a < m ? 42 : 0); // two products per carry-less multiply when L<=21
        _Pragma("omp parallel for")
        for (int j0 = 0; j0 < r; j0 += 8) {
          Poly o(2 * hf + 32, 0);
          Xof y = seek(j0);
          for (int j = j0; j < min(r, j0 + 8); j++) {
            prow(y, o.data());
            memcpy(&o[dp], &c[(size_t)j * cs_], 8 * cs_);
            if (pk)
              for (int a = 0; a < hf; a += 8) STO(&o[a], LD(&o[a]) | _mm512_slli_epi64(LD(&o[hf + a]), 42));
            for (int i = 0; i < q; i++) {
              Z s = _mm512_setzero_si512(), t = s;
              const u64 *u = &w[(size_t)2 * i * m];
              for (int a = 0; a < m; a += 8) {
                Z x = LD(&o[a]), y = LD(u + a), z = LD(u + m + a);
                s = X3(s, CZ(x, y, 0), CZ(x, y, 17));
                t = X3(t, CZ(x, z, 0), CZ(x, z, 17));
              }
              F a = toF(hx(s)), b = toF(hx(t));
              if (pk) a = a >> 42 & ((1ULL << 42) - 1), b = b >> 42 & ((1ULL << 42) - 1);
              cx[i][0][j] = f.rsm(a);
              cx[i][1][j] = f.rsm(b);
            }
          }
        }
      }
#endif
    };
    auto pts = [&](int m) {
      vector<u64> S;
      while ((int)S.size() < m) {
        u64 a = ct.r64() % fo.n;
        if (!count(S.begin(), S.end(), a)) S.push_back(a);
      }
      return S;
    };
    Poly er{0};
    if (term) s2 = ch.slot(n + "h");
    if (P) {
      UV<u64> ps((size_t)r * k);
      _Pragma("omp parallel for")
      for (int i = 0; i < r * k2; i++)
        for (int t = 0; t < k1; t++)
          ps[(size_t)i * k1 + t] = f.rsm(dot64(&pc[(size_t)i * k1], &X.Bm[(size_t)t * k1], k1)),
                              rev[(size_t)i * k1 + k1 - 1 - t] = rows[(size_t)(i / k2) * k + t * k2 + i % k2];
      if (zk) {
        u64 *a = &ps[(size_t)r0 * k0];
        a[k1 - 1] = a[k1] = a[2 * k1 + D] = 1;
      }
      z2 = conv(f, ps.data(), k1, rev, r * k2, k1);
      if (zk) {
        Poly u(k1 + 8, 0);
        for (int i = 0; i <= r0; i++)
          for (int b = 0; b <= q; b++) lazy(rows[(size_t)i * k + k0 + b], &ps[((size_t)i * k2 + b) * k1], &u[0], k1);
        vred(f, &u[0], k1);
        z2.resize(hl, 0);
        for (int t = 0; t < k1; t++) z2[k1 + t] ^= u[t];
      }
      if (ct.mode && ct.D)
        for (;;) {
          Poly Zs{1};
          for (int m = 0; m < (2 * k1 - 1 - D) / D; m++) {
            vector<F> y{1};
            F a = ct.rz(K);
            for (int d = 0; d < D; d++, a = K.frob(a, L)) {
              y.push_back(0);
              for (int j = d + 1; j >= 0; j--) y[j] = K.mul(y[j], a) ^ (j ? y[j - 1] : 0);
            }
            Poly mp;
            for (F b : y) mp.push_back(X.crd(b));
            Zs = pmul(f, Zs, mp);
          }
          vector<F> B(kap), I(kap);
          for (int i = 0; i < kap; i++) {
            Poly u(D, 0);
            u[i / L] = 1ULL << (i % L);
            B[i] = X.sumchk(pmul(f, Zs, u));
            I[i] = (F)1 << i;
          }
          F t = ct.D, so = 0;
          for (int b = 0, w = 0; b < kap; b++) {
            int a = w;
            while (a < kap && !(B[a] >> b & 1)) a++;
            if (a == kap) continue;
            swap(B[a], B[w]);
            swap(I[a], I[w]);
            for (int i = w + 1; i < kap; i++)
              if (B[i] >> b & 1) B[i] ^= B[w], I[i] ^= I[w];
            if (t >> b & 1) t ^= B[w], so ^= I[w];
            w++;
          }
          if (t) continue;
          Poly u(D);
          for (int d = 0; d < D; d++) u[d] = (u64)(so >> (d * L)) & (u64)f.MASK;
          padd(z2, er = pmul(f, Zs, u));
          break;
        }
    } else if (term) {
      z2 = pmul(f, X.M, rdp(k1 - 1));
      padd(z2, rdp(k1 - D));
      Poly u0(D);
      X.coords(K.mul(v.c ^ X.sumchk(z2), X.iw[0]), u0.data());
      padd(z2, pmul(f, u0, X.M1));
    }
    tick("h");
    j2 = fix("h", eta, eta + 1, hl, hl - 1 + p.I("sig0", 0));
    vector<F> zp(2 * k1, 1);
    {
      {
        Xof x = chal("fold", K, hl - 1 + p.I("sig0"));
        for (bool b = 1; b;) {
          ze = K.rnd(x);
          b = 0;
          for (int d = 1; d < D; d++) b |= K.frob(ze, d * L) == ze;
          if (b && md) throw Reject{"zeta in a subfield"};
        }
      }
      for (int t = 1; t < 2 * k1; t++) zp[t] = K.mul(zp[t - 1], ze);
      ct.D = X.evK(er, ze);
      X.basis();
      Poly bz(D * k1), t(D);
      for (int a = 0; a < k1; a++) {
        F b = 0;
        for (int t = 0; t < k1; t++) b ^= K.mul(X.emb(X.Bm[t * k1 + a]), zp[t]);
        X.coords(b, t.data());
        for (int d = 0; d < D; d++) bz[d * k1 + a] = t[d];
      }
#ifdef GFX
      if (np_) {
        int m = k1 / D;
        UV<F> zi(128 * m);
        alignas(64) F cr[128] = {};
        alignas(64) u64 in[256];
        for (int a = 0; a < kap; a++) cr[K.SH * !kg + a] = X.crd((F)1 << a);
        gsl(cr, 1, 128, in);
        memset(&zi[0], 0, 2048 * m);
        for (int j = 0; j < m; j++) {
          alignas(64) F tt[128] = {};
          for (int a = 0; a < kap; a++)
            for (int d = 0; d < D; d++) tt[a] |= (F)f.msm(1ULL << a % L, bz[d * k1 + j * D + a / L]) << (d * L);
          gap(tt, 16, in, 128, (u64 *)&zi[128 * j]);
          gun((u64 *)&zi[128 * j], 128);
        }
        tick("rows2");
        UV<F> acc;
        if (size_t n = (size_t)r * k2; h0)
          acc = h0->fold(*this, K, ph, &zi[0], m, n);
        else {
          Us.resize(n * m, 0);
          acc.assign(n + 32, 0);
          UV<u64> y(2 * n + 64);
          for (int j = 0; j < m; j++) gsl(&Us[j], m, n, &y[0]), gap(&zi[128 * j], 16, &y[0], n, (u64 *)&acc[0]);
          gun((u64 *)&acc[0], n);
        }
        tick("fold");
        for (int i = 0; i < r; i++)
          for (int b = 0; b < k2; b++) {
            F a = ((F *)acc.data())[i * k2 + b];
            for (int d = 0; d < D; d++, a >>= L) c[(size_t)i * cs_ + co_ + (k2 - 1 - b) * D + d] = (u64)a & (u64)f.MASK;
          }
      } else
#endif
        _Pragma("omp parallel for")
      for (int i = 0; i < r; i++)
        for (int b = 0; b < k2; b++)
          for (int d = 0; d < D; d++)
            c[(size_t)i * cs_ + co_ + (k2 - 1 - b) * D + d] =
                f.rsm(dot64(&pc[((size_t)i * k2 + b) * k1], &bz[d * k1], k1));
      if (zk) {
        u64 *a = &c[(size_t)r0 * cs_ + co_ + (k2 - 3) * D];
        X.coords(zp[D], a);
        X.coords(1, a + D);
        X.coords(zp[k1 - 1], a + 2 * D);
        F g = K.inv(zp[k1 - 1]), w = K.mul(g, zp[D]), x = 1, y = 0;
        for (int i = 0; i < k2; i++) {
          F t = K.mul(y, w);
          y = x ^ K.mul(y, g);
          x = t;
        }
        x ^= ze;
        if (P && (!ze || !(K.mul(x, x ^ K.mul(y, g)) ^ K.mul(w, K.mul(y, y))))) throw Reject{"not good: psi_R"};
      } // resultant of psi_R and th^k2 + zeta
      if (P) {
        mkG(co_, cs_);
        for (int j = k - 1; j > 0; j--) {
          u64 *a = &Qt[(size_t)j * cs_ + co_], *o = a - cs_;
          X.coords(K.mul(X.evK(Poly(a + (k2 - 1) * D, a + k2 * D), 2), ze), t.data());
          for (int b = 0; b < k2 * D; b++) o[b] ^= b < D ? t[b] : a[b - D];
        }
        memcpy(&Y[dp], &Qt[co_], 8 * k2 * D);
      }
      if (P || term) X.coords(X.evK(z2, ze), &Y[na - D]);
      jy = sym("y1", &Y[dp], (k2 - term) * D);
      {
        Xof x = ch.chal(n + "nonce", n + "gamma", pp.er[ly][1], p.U("thrgam"));
        for (int h = sp; h < eta; h++)
          for (auto &a : ga[h]) a = x.get<u32>() & (u32)f.MASK;
      }
      if (term) s1 = ch.slot(n + "z");
      if (P) {
        auto S = ct.D ? pts(k - 1) : Poly();
        for (int h = sp; h < eta; h++) {
          zrow(h);
          if (ct.D && ct.mode) {
            Poly y, w(k2 * D);
            X.coords(ct.D, t.data());
            for (u64 x : S) wr(x, h, w.data()), y.push_back(f.rsm(dot64(&w[(k2 - 1) * D], t.data(), D)));
            padd(z[h], pinterp(f, S, y));
          }
        }
        if (mp) tick("rows2"), pn.second(ga[sp].data(), ga[1].data(), &z[sp], 2 - sp), tick("pin.z");
        if (zk) {
          if (!pn.good(ga[0].data(), ga[1].data())) throw Reject{"not good: minors"};
          tick("good");
        }
      } else if (term) {
        psi();
        for (int h = sp; h < eta; h++) {
          z[h] = pmul(f, Zq, rdp(k - 1 - q));
          padd(z[h], rem(h));
        }
      }
      jh = fix("z", sp, eta, N);
    }
    tick("rows2");
    // 6. queries
    auto draw = [&](Xof x) {
      vector<u64> ps;
      while ((int)ps.size() < q) {
        u64 a = x.below(fo.n);
        if (!count(ps.begin(), ps.end(), a)) ps.push_back(a);
      }
      sort(ps.begin(), ps.end());
      return ps;
    };
    auto nodes = [&] {
      int c = 0;
      u64 s = AR;
      for (int h = 1; h <= fo.dep[0]; h++, s *= AR)
        for (int i = 0; i < q; i++) c += !i || pos[i] / s != pos[i - 1] / s;
      return c;
    };
    int TN = p.I("nodes", 0); // hidden layers: at most TN path nodes, padded with dummy calls
    auto opn = [&](Xof x) {
      pos = draw(x);
      if (zk && !pos[0] || TN && nodes() > TN ||
          term && !gst && 256 * bt.sibs(pos) > p.I("maxpath", 1 << 30) && ch.skip < 0 && ct.mode != 17)
        return false;
      _Pragma("omp parallel for")
      for (int i = 0; i < q; i++) colf(pos[i], col[i].data());
      if (!term) return true;
      Bits o;
      if (gst)
        gt.prep(E, pos), gt.walk(1, o, pos, col);
      else {
        if (bt.hS) BTree::redo(E, bt.key, bt.hS, pos, bt.sub);
        vector<Dig> lf;
        for (int i = 0; i < q; i++) lf.push_back(bt.leaf(pos[i], col[i].data()));
        bt.open(pos, lf, [&](int h, u64 i) {
          Dig d = bt.get(h, i);
          o.putb(d.data(), 256);
          return d;
        });
      }
      ch.seg[sS].d = o;
      if (ct.mode == 17) return (int)o.n > p.I("maxpath", 1 << 30) && (ct.hit = "long paths", 1);
      return (int)o.n <= p.I("maxpath", 1 << 30);
    }; // the honest prover skips nonces with long openings
    {
      auto ps = draw(ch.chal(n + "nonce", n + "query", pp.er[ly][2], p.U("thrq"), opn, p.I("gx", 1)));
      if (term && !P && ps != pos) throw Reject{"positions differ"};
      pos = ps;
      if (TN && nodes() > TN) throw Reject{"too many nodes"};
    }
    if (term) {
      if (P) {
        Zq = pzero(f, pos);
        u64 a = 0;
        for (int i = 0; i < q; i++) {
          ch.seg[sP].d.golomb(pos[i] - a, gm);
          a = pos[i] + 1;
          ch.seg[sC].d.putb(col[i].data(), r * L);
        }
        for (int h = 0; h < eta; h++)
          for (u64 t : pdiv(f, z[h], Zq)) ch.seg[h < sp ? s0 : s1].d.put(t, L);
        Poly u = z2;
        for (u64 t : pdiv(f, u, X.M)) ch.seg[s2].d.put(t, L);
        pdiv(f, u, X.M1);
        for (u64 t : u) ch.seg[s2].d.put(t, L);
      }
      tick("open");
      return {};
    }
    if (FIXC) {
      Job j;
      j.kind = "shut";
      vector<u8> c(colB);
      colf(pos[0] - 1, &c[0]);
      Bits o;
      for (int b = 0; b < L * r; b++)
        if (b % r < r0) o.put(c[cof(L, r, b / r, b % r / 8, FE.sid)] >> b % 8 & 1, 1);
      j.data = o.b;
      j.bits = o.n;
      jobs.push_back(j);
      for (auto &c : col) {
        o = Bits();
        for (int b = 0; b < L * r; b++)
          if (b % r < r0 + 4) o.put(c[cof(L, r, b / r, b % r / 8, FE.sid)] >> b % 8 & 1, 1);
        j.data = o.b;
        j.bits = o.n;
        jobs.push_back(j);
      }
      return {jobs, 0};
    }
    atpos();
    psi();
    tick("psi");
    ch.begin(ly + 1);
    {
      vector<u64> e(pos);
      if (jx) e.insert(e.end(), jx->pos.begin(), jx->pos.end());
      auto ad = [&](const void *a, size_t n) { e.insert(e.end(), (u64 *)a, (u64 *)a + n); };
      auto a2 = [&](Poly &a) {
        for (size_t j = 0; j < a.size(); j += 2) e.push_back(a[j] | (j + 1 < a.size() ? a[j + 1] << 32 : 0));
      };
      for (int i = 0; i < q; i++) {
        for (auto &a : cx[i]) a2(a);
        for (auto &a : wx[i]) a2(a);
      }
      ad(zp.data(), 4 * k1);
      ad(&v.c, 2);
      ad(ch.liv[ly], 25);
      ad(ch.civ[ly], 4);
      for (auto &t : v.t) ad(&t.co, 2);
      if (h0) ad(h0->T.data(), 256), ad(&raw[0], 4 * raw.size());
      size_t nb = 64 * e.size();
      e.push_back(nb);
      u32 dg[8];
      int h = gtree(6 | (ly + 1) << 4, (u8 *)&e[0], 8 * e.size(), dg);
      ch.name(dg, 6 | (ly + 1) << 4, h, 0);
      tick("index");
    }
    // The block above absorbs a digest of the generated system (compare Fenzi, ePrint 2026/1838).
    VI jl = opens(kt, pos, col, r * L, "leaf", TN);
    tick("open");
    return {jobs, [=, ns = !kt.iv, pw = move(pw), wx = move(wx), cx = move(cx), &X, &f, &K](Pk &x, const Add &add) {
              F tc[2][48] = {};
              vector<F> im(kap);
              Map T;
              const GF &g = x.f;
              alignas(64) F ta[32], tf[32];
              Map Tf;
              int q0 = 0, qq = 0; // row equation (i,h) has coefficients ta[i]*t^b; queries are handled in batches of up to 32
              auto lin = [&](int job, size_t s0, function<const u64 *(int)> a, int m) {
                typedef __m128i X;
                const u64 *pa[32];
                for (int i = 0; i < qq; i++) pa[i] = a(q0 + i);
                Z top = B1(1u << (L - 1)), red = B1((u32)(f.low | 1ULL << L));
                const X *tt = (const X *)Tf.T.data();
                if (g.small) exit(2);
                auto go = [&](auto W) {
                  for (int t = 0; t < m; t += 2) {
                    Z h[4];
                    X z[2], *o[2], dm[32];
                    for (int e = 0; e < 2; e++) {
                      alignas(64) u32 d[32] = {};
                      for (int i = 0; i < qq; i++) d[i] = pa[i][min(t + e, m - 1)];
                      Z l = _mm512_setzero_si512(), w = l;
                      for (int i = 0; i < qq; i += 4) {
                        Z x = _mm512_maskz_expandloadu_epi32(0x1111, d + i), y = LD(ta + i);
                        l ^= CZ(x, y, 0);
                        w ^= CZ(x, y, 16);
                      }
                      X u = hx(w);
                      z[e] = hx(l) ^ _mm_bslli_si128(u, 8) ^ CL(u, g.LX, 1);
                      h[2 * e] = LD(d);
                      h[2 * e + 1] = LD(d + 16);
                      o[e] = t + e < m ? (X *)(add.p[job] + (s0 + t + e) * L) : dm;
                    }
                    for (int b = 0; b < L; b++) _Pragma("GCC unroll 2")
                    for (int e = 0; e < 2; e++) {
                      o[e][b] ^= z[e];
                      X c = _mm_shuffle_epi32(_mm_srai_epi32(z[e], 31), 255) & g.LX;
                      for (int i = 0; i < W; i++) {
                        Z &y = h[2 * e + i];
                        u32 k = _mm512_test_epi32_mask(y, top);
                        y = AD(y, y);
                        y = _mm512_mask_xor_epi32(y, k, y, red);
                        c = _mm_ternarylogic_epi64(c, tt[512 * i + (k & 255)], tt[512 * i + 256 + (k >> 8)], 0x96);
                      }
                      z[e] = _mm_shldi_epi64(z[e], _mm_bslli_si128(z[e], 8), 1) ^ c;
                    }
                  }
                };
                if (qq > 16)
                  go(integral_constant<int, 2>());
                else
                  go(integral_constant<int, 1>());
              };
              auto mo = [&](int job, size_t p, F *u, int n) {
                T.many(u, u, n);
                for (F *d = add.p[job] + p; n > 0; n -= 4, u += 4, d += 4)
                  STO(d, LD(d) ^ _mm512_maskz_loadu_epi64(n > 3 ? 255 : (1 << 2 * n) - 1, u));
              };
              auto tb = [&] {
                for (auto &a : im) a = x();
                T.build(im.data(), kap, K.SH);
                T.gfni();
              };
              auto link = [&](int job, size_t s0, const F *a, int m) {
                alignas(64) F e[36], u[40];
                for (int b = 0; b < L; b++) e[b] = X.emb((F)1 << b) << K.SH;
                for (int t = 0; t < m; t++) {
                  K.tabm(a[t], e, u, L);
                  mo(job, (s0 + t) * L, u, L);
                }
              };
              for (int h = TDEL == 5 && sp; h < eta; h++)
                for (q0 = 0; q0 < q; q0 += 32) {
                  qq = min(32, q - q0);
                  for (int i = 0; i < 32; i++)
                    ta[i] = i < qq ? x.fresh() : 0, tf[i] = g.mul(f.low | 1ULL << L, ta[i] >> g.SH) << g.SH;
                  Tf.build(tf, 32, 0);
                  auto pp = [&](int i) { return pw[i].data(); };
                  lin(h < sp ? jz : jh, h < sp ? 0 : (h - sp) * N, pp, N);
                  lin(
                      j1, 0, [&](int i) { return wx[i][h].data(); }, dp),
                      lin(jy, 0, [&](int i) { return &wx[i][h][dp]; }, k2 * D);
#ifdef GFX
                  if (add.col)
                    memcpy(tc[h] + q0, ta, 16 * qq);
                  else if (L <= 32 && !g.small) {
                    F du[32][32] = {};
                    for (int a = 0; a < L; a++) f.dual((F)1 << a, du[a]);
                    vector<u64> in, acc((r + 31) / 32 * 64);
                    vector<u32> y(r);
                    for (int i = q0; i < q0 + qq; i++) {
                      F u[36], t[32] = {};
                      tpow(g, ta[i - q0], u, 32);
                      T.build(u, L, 0);
                      for (int j = 0; j < r; j++) y[j] = cx[i][h][j];
                      gtr((u8 *)y.data(), 4, r, in);
                      for (int b = 0; b < L; b++) {
                        for (int a = 0; a < L; a++) t[a] = T(du[a][b] >> f.SH);
                        memset(acc.data(), 0, 8 * acc.size());
                        gap(t, 4, in.data(), r, acc.data());
                        gun(acc.data(), r);
                        for (int j = 0; j < r; j += 4) {
                          F *o = add.p[jl[i]] + 8 * cof(L, r, b, j / 8, 32 * !ns) + j % 8;
                          STO(o, LD(o) ^ LD(&acc[2 * j]));
                        }
                      }
                    }
                  } else
#endif
                    for (int i = q0; i < q0 + qq; i++)
                      for (int j = 0; j < r; j++) {
                        if (!j) {
                          F u[36];
                          tpow(g, ta[i - q0], u, 32);
                          T.build(u, L, 0);
                        }
                        F du[32];
                        f.dual(cx[i][h][j], du);
                        for (int b = 0; b < L; b++)
                          add(jl[i], 8 * cof(L, r, b, j / 8, 32 * !ns) + j % 8, T(du[b] >> f.SH));
                      }
                }
              if (add.col) {
                if (r % 8 || L > 24) exit(2);
                int o8 = r / 8, s = o8 * L + 32;
                VI cf(o8 * L);
                alignas(64) u64 M[24][16], y[24];
                for (int b = 0; b < L; b++) {
                  for (int o = 0; o < o8; o++) cf[b * o8 + o] = cof(L, r, b, o, 32 * !ns);
                  sf(L, 4).mat(f.bs[b], M[b]);
                } // M[b]: multiply-by-f.bs[b] matrix; cf[b*o8+o]: offset of bit b, octet o
                for (int i = 0; i < q; i++) {
                  UV<u64> p(6 * s);
                  for (int h = 0; h < 2; h++)
                    for (int j = 0; j < r; j += 64) {
                      Z a[3] = {};
                      for (int e = j; e < min(r, j + 64); e++) SF::put(a, e - j, &cx[i][h][e], 1);
                      for (int b = 0; b < L; b++) {
                        mul3(a, M[b], (Z *)y);
                        for (int o = j / 8; o < min(o8, j / 8 + 8); o++) {
                          u64 *d = &p[3 * h * s + cf[b * o8 + o]];
                          *d = y[o % 8];
                          d[s] = y[8 + o % 8];
                          d[2 * s] = y[16 + o % 8];
                        }
                      }
                    }
                  add.col(jl[i], tc[0][i], tc[1][i], p);
                }
              }
              {
                tb();
                link(j2, 0, zp.data(), hl);
                F t[8] = {1, 2, 4, 8, 16, 32, 64, 128};
                link(jy, (k2 - 1) * D, t, D);
              }
              tb();
              link(j2, 0, X.Ss.data(), hl);
              for (auto &t : v.t) {
                alignas(64) F u[136];
                if (int e = (t.fr % kap + kap) % kap)
                  K.tabm(t.co << K.SH, &K.FB[e * kap], u, kap);
                else
                  tpow(K, t.co << K.SH, u, kap + 3 & -4);
                mo(t.job, t.bit, u, kap);
              }
              if (raw.size()) {
                alignas(64) F tt[128], xs[136], o[136];
                for (int i = 0; i < 128; i++) tt[i] = T(T0[i] << K.SH);
                Map m;
                m.build(tt, 128, 0);
                m.gfni();
                for (auto &t : raw) {
                  if (int r = t.job >> 32)
                    field(128).tabm(t.co, r > 127 ? jf().TB : &field(128).FB[128 * r], xs, 128);
                  else
                    tpow(field(128), t.co, xs, 128);
                  m.many(xs, o, 128);
                  F *d = add.p[(u32)t.job] + t.bit;
                  for (int b = 0; b < 128; b += 4) STO(d + b, LD(d + b) ^ LD(o + b));
                }
              }
              return T(v.c << K.SH);
            }};
  }
};
