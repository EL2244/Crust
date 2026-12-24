// gate.cpp: interface, scalar parts, reference path (compile with -mpclmul -mavx2); GATE_VW=2, 4, 5 or 8 picks a
// variant of the portable back end
#include "gate.h"
#include "field.h"
#include "pool.h"
typedef void *PN(int, int, int, int, int, Pool *);
typedef void P1(void *, long, const u8 *, const u128 *, u128 *, void *, int, long, const void *const *, const u128 *);
typedef void P2(void *, int, const u128 *, u128 *);
typedef void PH(int, int, int, size_t, const u8 *, size_t, int, u8 *);
extern void *pt_tab2[4], *pt_tab4[4], *pt_tab5[4], *pt_tab8[4];
void *gf_new(int, int, int, int, int, Pool *);
void gf_p1(void *, long, const u8 *, const u128 *, u128 *, void *, int, long, const void *const *, const u128 *, int);
size_t gf_bsz(void *, int);
void gf_p2(void *, long, int, const u128 *, int, const u128 *const *, u128 *const *);
void gf_hashw(int, int, int, size_t, const u8 *, size_t, int, u128 *);
void a5_hash(int, int, int, size_t, const u8 *, size_t, int, u8 *);
u64 a5_grind(const u64 *, int, int, int, u64, u64);
struct gate_ctx {
  gate_par p;
  Pool *pl;
  void *gf;
  int a5;
  u128 *F;
  size_t sF;
  void *pt, **tab;
};
static u128 PK[16][256];
static void init() {
  static int d;
  if (d) return;
  d = 1;
  fld_init();
  om_init();
  eps_init();
  for (int i = 0; i < 16; i++)
    for (int a = 0; a < 256; a++) PK[i][a] = lin(EPS + 64 * (i >> 2) + 8 * (i & 3), a);
}
AI u128 U(gk a) { return (u128)a.hi << 64 | a.lo; }
AI gk G_(u128 a) { return {(u64)a, (u64)(a >> 64)}; }
static int lg(int R) {
  int k = 0;
  while ((1 << k) < R) k++;
  return k;
}
static u128 *scr(gate_ctx *c, size_t n) {
  if (n > c->sF) {
    if (c->F) munmap(c->F, 16 * c->sF);
    c->F = (u128 *)big(16 * n);
    c->sF = n;
  }
  return c->F;
}
// v holds values on w_a, D<=a<R D, and the first nk coefficients; the other residues have degree <= R-2 in s_nl
static void interp(gate_ctx *c, u128 *v, int R, int nk) {
  int nl = c->p.nl, k = lg(R);
  long D = 1L << nl;
  u128 lam[256];
  for (int r = 1; r < R; r++) {
    u128 n = 1, d = 1;
    for (int s = 1; s < R; s++)
      if (s != r) n = kmul(n, OM[s]), d = kmul(d, OM[s] ^ OM[r]);
    lam[r] = kmul(n, kinv(d));
  }
  c->pl->run(R - 1, [&](long r, int) { kfft(v + (r + 1) * D, 1, nl, (r + 1) * D, 1); });
  c->pl->run(D / 8, [&](long b, int) {
    for (long i = 8 * b; i < 8 * b + 8; i++) {
      u128 a[256] = {};
      for (int r = 1; r < R; r++) {
        a[r] = v[r * D + i];
        a[0] ^= lam[r] == 1 ? a[r] : kmul(lam[r], a[r]);
      }
      if (i < nk) a[0] = v[i];
      kitft(a, 1, k, 0, R);
      for (int r = 0; r < R; r++) v[r * D + i] = a[r];
    }
  });
}
static void refrun(gate_ctx *c, int R, const u128 *Z, u128 *F) {
  const gate_par &p = c->p;
  int m = 8 * p.mb, J = 2 * p.nq;
  long D = 1L << p.nl;
  c->pl->run(R * D, [&](long a, int) {
    if (a >= R && a < D) return;
    u128 L[256], z[1328];
    lagr(R, om(a), L);
    for (int i = 0; i < m; i++) {
      z[i] = 0;
      for (int r = 0; r < R; r++) z[i] ^= kmul(L[r], Z[r * m + i]);
    }
    refF(z, p.mb, p.dom, p.nl, p.nq, F + J * a);
  });
}
extern "C" {
gate_ctx *gate_new(const gate_par *p) {
  init();
  gate_ctx *c = new gate_ctx{*p, new Pool(p->threads < 1 ? 1 : p->threads), 0, 0, 0, 0, 0};
  __builtin_cpu_init();
  c->a5 = !p->path && __builtin_cpu_supports("avx512bw");
  if (c->a5 && __builtin_cpu_supports("gfni") && __builtin_cpu_supports("avx512vbmi"))
    c->gf = gf_new(p->nl, p->mb, p->dom, p->nq, p->n1, c->pl);
  else if (p->path < 2) {
    int v = getenv("GATE_VW")                                  ? atoi(getenv("GATE_VW"))
            : c->a5                                            ? 8
            : !p->path && __builtin_cpu_supports("vpclmulqdq") ? 5
                                                               : 4;
    c->tab = v == 8 ? pt_tab8 : v == 5 ? pt_tab5 : v == 4 ? pt_tab4 : pt_tab2;
    c->pt = ((PN *)c->tab[0])(p->nl, p->mb, p->dom, p->nq, p->n1, c->pl);
  }
  return c;
}
void gate_free(gate_ctx *c) {
  delete c->pl;
  delete c;
}
gk gate_mul(gk a, gk b) { return G_(kmul(U(a), U(b))); }
gk gate_omega(uint64_t a) {
  init();
  return G_(om(a));
}
void gate_epsc(gk *e) {
  init();
  memcpy(e, EPC, 112);
}
gk gate_eps(int k) {
  init();
  return G_(EPS[k & 255]);
}
int gate_chunk(int k) { return 2 * (k >> 8) + ((k >> 5) & 1); }
static void h1(const gate_par &p, const u8 *x, u64 *b) {
  bload(x, p.mb, p.dom, b);
  for (int r = 0; r < p.nl; r++) bstep(b, RC24[12 + r]);
}
void gate_hash(const gate_ctx *c, size_t n, const u8 *x, u8 *y) {
  const gate_par &p = c->p;
  if ((c->a5 || c->pt) && n > 2) return (c->a5 ? a5_hash : (PH *)c->tab[3])(p.nl, p.mb, p.dom, n, x, p.mb, p.nq, y);
  for (size_t i = 0; i < n; i++) {
    u64 b[25];
    h1(p, x + i * p.mb, b);
    memcpy(y + 32 * p.nq * i, b, 32 * p.nq);
  }
}
static void pk(const u8 *y, int nq, u128 *v) {
  for (int j = 0; j < 2 * nq; j++) {
    u128 s = 0;
    UN for (int i = 0; i < 16; i++)
      s ^= PK[i][y[32 * (j >> 1) + 8 * (i >> 2) + 4 * (j & 1) + (i & 3)]];
    v[j] = s;
  }
}
void gate_pack(const gate_ctx *c, const u8 *y, gk *v) { pk(y, c->p.nq, (u128 *)v); }
void gate_hashw(const gate_ctx *c, size_t n, const u8 *x, size_t xs, int nq, gk *v) {
  const gate_par &p = c->p;
  if (c->gf) return gf_hashw(p.nl, p.mb, p.dom, n, x, xs, nq, (u128 *)v);
  for (size_t i = 0; i < n; i += 8) {
    u64 y[8 * 25];
    int k = n - i < 8 ? n - i : 8;
    if (c->a5 || c->pt)
      (c->a5 ? a5_hash : (PH *)c->tab[3])(p.nl, p.mb, p.dom, k, x + i * xs, xs, nq, (u8 *)y);
    else
      for (int u = 0; u < k; u++) h1(p, x + (i + u) * xs, y + 4 * nq * u);
    for (int u = 0; u < k; u++) pk((u8 *)(y + 4 * nq * u), nq, (u128 *)v + 2 * nq * (i + u));
  }
}
uint64_t gate_grind(gate_ctx *c, const u8 *x, int off, int g) {
  const gate_par &p = c->p;
  u64 S[25] = {};
  memcpy(S, x, p.mb);
  ((u8 *)S)[p.mb] = p.dom;
  ((u8 *)S)[167] ^= 0x80;
  std::atomic<u64> best{~0ULL}, nx{0};
  c->pl->on();
  c->pl->run(c->pl->T, [&](long, int) {
    for (;;) {
      u64 n = nx.fetch_add(512), r = ~0ULL;
      if (n > best.load()) return;
      if (c->a5)
        r = a5_grind(S, off / 8, g, p.nl, n, 512);
      else
        for (u64 i = n; i < n + 512 && !~r; i += 8) {
          u64 t[8][25], b[8 * 16 + 9];
          for (int u = 0; u < 8; u++) {
            memcpy(t[u], S, 200);
            t[u][off / 8] = i + u;
            if (!c->pt) h1(p, (u8 *)t[u], b + 16 * u);
          }
          if (c->pt) ((PH *)c->tab[3])(p.nl, p.mb, p.dom, 8, (u8 *)t, 200, 4, (u8 *)b);
          for (int u = 7; u >= 0; u--)
            if (!((b[16 * u + 12] >> 32) & ((1ULL << g) - 1))) r = i + u;
        }
      u64 o = best.load();
      while (r < o && !best.compare_exchange_weak(o, r));
    }
  });
  c->pl->off();
  return best;
}
void gate_eval(gate_ctx *c, const gk *Z, gk *v) { refF((u128 *)Z, c->p.mb, c->p.dom, c->p.nl, c->p.nq, (u128 *)v); }
void gate_svals(gk r, int n, gk *s) {
  u128 t = U(r);
  for (int i = 0; i < n; i++) s[i] = G_(t), t ^= kmul(t, t);
}
gk gate_peval(const gk *p, size_t n, gk r) { return G_(peval((u128 *)p, n, U(r))); }
void gate_lagv(int k, gk r, gk *L_) {
  init();
  u128 *L = (u128 *)L_, s[32];
  gate_svals(r, k, (gk *)s);
  L[0] = 1;
  for (int i = k - 1; i >= 0; i--)
    for (long a = (1L << (k - 1 - i)) - 1; a >= 0; a--) {
      u128 t = kmul(L[a], s[i] ^ om(2 * a));
      L[2 * a + 1] = t;
      L[2 * a] = t ^ L[a];
    }
}
void gate_lag(int R, gk r, gk *L) {
  init();
  lagr(R, U(r), (u128 *)L);
}
gk gate_nod(int R, gk r) {
  init();
  u128 a = 1;
  for (int i = 0; i < R; i++) a = kmul(a, U(r) ^ OM[i]);
  return G_(a);
}
size_t gate_len1(const gate_ctx *c) { return (size_t)c->p.n1 << c->p.nl; }
size_t gate_len2(const gate_ctx *c, int R) { return (size_t)R << c->p.nl; }
void gate_p1(gate_ctx *c, size_t G, const u8 *x, const gk *w_, gk *o) {
  const gate_par &p = c->p;
  const u128 *w = (u128 *)w_;
  u128 *v = (u128 *)o;
  c->pl->on();
  if (c->gf)
    gf_p1(c->gf, G, x, w, v, 0, 0, 0, 0, 0, 0);
  else if (c->pt)
    ((P1 *)c->tab[1])(c->pt, G, x, w, v, 0, 0, 0, 0, 0);
  else {
    int R = p.n1, m = 8 * p.mb, J = 2 * p.nq;
    long D = 1L << p.nl;
    memset(v, 0, 16 * R * D);
    for (size_t g = 0; g < G; g++)
      c->pl->run(R * D, [&](long a, int) {
        if (a && a < D) return;
        u128 L[256], z[1328] = {}, f[10];
        lagr(R, om(a), L);
        for (int r = 0; r < R; r++)
          for (int i = 0; i < m; i++)
            if (x[(g * R + r) * p.mb + i / 8] >> (i & 7) & 1) z[i] ^= L[r];
        refF(z, p.mb, p.dom, p.nl, p.nq, f);
        for (int j = 0; j < J; j++) v[a] ^= kmul(f[j], w[g * J + j]);
      });
    interp(c, v, R, 1);
  }
  c->pl->off();
}
static void quot(gate_ctx *c, gk *o) {
  u128 *v = (u128 *)o;
  int R = c->p.n1;
  long n = gate_len1(c), base = 0;
  c->pl->on(); // y X_j = X_(j+1) + sum_(i<trailing ones of j) X_(j-2^i+1)
  for (int a = 8; a >= 0; a--)
    if (R >> a & 1) {
      u128 t = OM[base >> a];
      long S = 1L << a, M = (n + S - 1) >> a, ch = S < 4 ? S : 4;
      c->pl->run(S / ch, [&](long b, int) {
        u128 *u = v + b * ch;
        for (long j = M - 2; j >= 0; j--)
          for (int e = 0; e < ch; e++) {
            if (((j + 1) << a) + b * ch + e >= n) continue;
            u128 q = u[((j + 1) << a) + e];
            if (t) u[(j << a) + e] ^= kmul(t, q);
            for (int i = 0; j >> i & 1; i++) u[((j - (1L << i) + 1) << a) + e] ^= q;
          }
      });
      memmove(v, v + S, 16 * (n - S));
      memset(v + n - S, 0, 16 * S);
      base += S;
    }
  c->pl->off();
}
void gate_q1(gate_ctx *c, size_t G, const u8 *x, const gk *w, gk *o) { gate_q1_prep(c, 0, 0, 0, 0, G, x, w, o); }
size_t gate_prep_size(const gate_ctx *c, int nqg) {
  return c->gf ? gf_bsz(c->gf, nqg) : c->pt ? 256L * nqg * ((c->p.n1 + 7) / 8) << c->p.nl : 32 * nqg * gate_len1(c);
}
void gate_prep(gate_ctx *c, size_t G, const u8 *x, int nqg, void *out) {
  if (c->gf || c->pt) {
    c->pl->on();
    if (c->pt)
      ((P1 *)c->tab[1])(c->pt, G, x, 0, 0, out, nqg, 0, 0, 0);
    else
      gf_p1(c->gf, G, x, 0, 0, out, nqg, 0, 0, 0, 0);
    c->pl->off();
    return;
  }
  for (size_t g = 0; g < G; g++)
    for (int j = 0; j < 2 * nqg; j++) {
      gk w[10] = {};
      w[j].lo = 1;
      gate_p1(c, 1, x + g * c->p.n1 * c->p.mb, w, (gk *)out + (2 * nqg * g + j) * gate_len1(c));
    }
}
void gate_q1_prep(gate_ctx *c, size_t Gp, int nqg, const void *const *b, const gk *wp, size_t G, const u8 *x,
                  const gk *w, gk *o) {
  long n = gate_len1(c);
  if (c->gf) {
    c->pl->on();
    gf_p1(c->gf, G, x, (u128 *)w, (u128 *)o, 0, nqg, Gp, b, (u128 *)wp, 1);
    c->pl->off();
    return;
  } else if (c->pt) {
    c->pl->on();
    ((P1 *)c->tab[1])(c->pt, G, x, (u128 *)w, (u128 *)o, 0, nqg, Gp, b, (u128 *)wp);
  } else {
    gate_p1(c, G, x, w, o);
    c->pl->on();
    c->pl->run(n / 8, [&](long t, int) {
      for (size_t g = 0; g < Gp; g++)
        for (int j = 0; j < 2 * nqg; j++)
          for (long i = 8 * t; i < 8 * t + 8; i++)
            ((u128 *)o)[i] ^= kmul(U(wp[2 * c->p.nq * g + j]), ((u128 *)b[g])[j * n + i]);
    });
  }
  quot(c, o);
}
void gate_fold1(gate_ctx *c, size_t G, const u8 *x, gk rho, gk *Z_) {
  const gate_par &p = c->p;
  int R = p.n1, nb = (R + 7) / 8;
  u128 L[256] = {}, *Z = (u128 *)Z_, (*T)[256] = (u128(*)[256])aligned_alloc(64, 4096 * nb);
  lagr(R, U(rho), L);
  for (int b = 0; b < nb; b++) {
    T[b][0] = 0;
    for (int i = 0; i < 8; i++)
      for (int a = 0; a < 1 << i; a++) T[b][(1 << i) + a] = T[b][a] ^ L[8 * b + i];
  }
  c->pl->on();
  c->pl->run(G, [&](long g, int) {
    for (int i = 0; i < p.mb; i++) {
      u128 z[8] = {};
      for (int b = 0; b < nb; b++) {
        u64 y = 0;
        for (int r = 0; r < 8 && 8 * b + r < R; r++) y |= (u64)x[(g * R + 8 * b + r) * p.mb + i] << (8 * r);
        // an 8 x 8 bit transpose: exchange the bits under mask with those s places higher
        auto exchange = [](u64 word, u64 mask, int s) {
          u64 d = (word >> s ^ word) & mask;
          return word ^ d ^ d << s;
        };
        y = exchange(exchange(exchange(y, 0x00aa00aa00aa00aa, 7), 0x0000cccc0000cccc, 14), 0xf0f0f0f0, 28);
        UN for (int e = 0; e < 8; e++)
          z[e] ^= T[b][(u8)(y >> (8 * e))];
      }
      memcpy(Z + (g * p.mb + i) * 8, z, 128);
    }
  });
  c->pl->off();
  free(T);
}
static void p2n(gate_ctx *c, size_t G, int R, const gk *Z, int nw, const u128 *const *w_, u128 *const *v_) {
  const gate_par &p = c->p;
  int k = lg(R), J = 2 * p.nq, K = 1 << k;
  long D = 1L << p.nl;
  u128 W[10][256];
  if (K > D) {
    puts("gate_p2: R too large for nl");
    exit(1);
  }
  for (int e = 0; e < nw; e++) memset(v_[e], 0, 16 * R * D);
  c->pl->on();
  if (c->gf) {
    gf_p2(c->gf, G, R, (u128 *)Z, nw, w_, v_);
    c->pl->off();
    return;
  }
  u128 *F = scr(c, J * R * D);
  for (size_t g = 0; g < G; g++) {
    const u128 *z = (u128 *)Z + g * R * 8 * p.mb;
    if (c->pt)
      ((P2 *)c->tab[2])(c->pt, R, z, F);
    else
      refrun(c, R, z, F);
    for (int e = 0; e < nw; e++) {
      const u128 *w = w_[e];
      u128 *v = v_[e];
      for (int j = 0; j < J; j++) {
        for (int r = 0; r < K; r++) {
          W[j][r] = r < R ? w[(g * R + r) * J + j] : 0;
          if (r < R) v[r] ^= kmul(W[j][r], F[J * r + j]);
        }
        kfft(W[j], 1, k, 0, 1);
      }
      c->pl->run((R - 1) * D >> k, [&](long b, int) {
        long a = D + (b << k);
        for (int j = 0; j < J; j++) {
          u128 t[256];
          memcpy(t, W[j], 16 * K);
          kfft(t, 1, k, a, 0);
          for (int i = 0; i < K; i++) v[a + i] ^= kmul(t[i], F[J * (a + i) + j]);
        }
      });
    }
  }
  for (int e = 0; e < nw; e++) kfft(v_[e], 1, k, 0, 1), interp(c, v_[e], R, K);
  c->pl->off();
}
void gate_p2(gate_ctx *c, size_t G, int R, const gk *Z, const gk *w, gk *o) {
  p2n(c, G, R, Z, 1, (const u128 **)&w, (u128 **)&o);
}
void gate_p2x(gate_ctx *c, int R, const gk *Z, const gk *wA, const gk *wB, gk *pA, gk *pB) {
  const u128 *w[2] = {(u128 *)wA, (u128 *)wB};
  u128 *v[2] = {(u128 *)pA, (u128 *)pB};
  p2n(c, 1, R, Z, 2, w, v);
}
void gate_fold2(gate_ctx *c, size_t G, int R, const gk *Z_, gk rho, gk *o) {
  int m = 8 * c->p.mb;
  u128 L[256];
  const u128 *Z = (u128 *)Z_;
  lagr(R, U(rho), L);
  for (size_t g = 0; g < G; g++)
    for (int i = 0; i < m; i++) {
      u128 s = 0;
      for (int r = 0; r < R; r++) s ^= kmul(L[r], Z[(g * R + r) * m + i]);
      o[g * m + i] = G_(s);
    }
}
}
