// witness of program A (child proof, salt, suffix) and the table values at the public point
#include "interface.h"
#include "blake3.h"
#include "programs.h"
#include "formats.h"
#define R(i, n) for (long i = 0; i < (long)(n); i++)
void *gk_px(const Pg *), tabck(const Pg *, Pg **), tb_evalm(int, const u32 *, const F *const *, const u32 *, F *),
    tb_ndg(u8 *), *pt_load(const u8 **, const u8 *), *pt_swap(int, void *);
long pt_save(int, u8 *), gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
extern void (*tb_hook)(Tr *, F *, long, int, F *);
extern F gk_cd;
extern const u64 NDG[4];
static Fm f;
static Pg *P;
static u32 *inf, *ax;
static const int GO[8] = {2, 1, 0, 5, 4, 3, 7, 6};
static int hk;
static F E[8 * 512], D, er[128], *w;
static void eqt(const F *r, int n, F *o) {
  o[0] = F1;
  for (int t = 0; t < n; t++)
    for (long i = (1L << t) - 1; i >= 0; i--) {
      F x = fm(o[i], r[t]);
      o[2 * i] = fx(o[i], x);
      o[2 * i + 1] = x;
    }
}
static void pts(F p, int n, F *o) {
  R(i, n) o[i] = p, p = fs(p);
}
static void ini() {
  static int d;
  if (!d++) f_init(), tb_init();
}
typedef struct {
  Pg *P;
  F *w;
  u32 inf[200];
} Np;
static void use(Np *h) {
  P = h->P;
  w = h->w;
  inf = h->inf;
  ax = inf + 11;
}
// verifier: a = nt G lam wrap gb[8] tables; then the evaluation form of each program table, or nothing: the tables of
// format 0 (s)
typedef struct {
  u32 a[44];
  void *t[32];
} Nv;
void *nx_open(const u8 *p, const u8 *e, const u8 *ndg, u32 *sg, void *s) {
  ini();
  Nv *v = calloc(1, sizeof *v);
  u32 *a = v->a;
  if (e - p < 48 || memcmp(ndg, NDG, 32)) return 0;
  memcpy(a, p, 48);
  if (*a - 1 > 31 || e - p < 48 + 4 * *a || a[2] != 132 || a[1] > 30 || a[3] > 3) return 0;
  memcpy(a, p, 48 + 4 * *a);
  p += 48 + 4 * *a;
  R(i, 8)
    if (a[4 + i] > GMX[i] || (sg[i] = a[2] + a[4 + GO[i]] - a[1]) > 128) return 0;
  sg[8] = a[3];
  if (s) return p == e && !memcmp(s, a, 176) ? s : 0;
  R(k, *a) {
    u32 t = a[12 + k];
    if (t >= TMAX || k && t <= a[11 + k] || t >= TP && !(v->t[k] = pt_load(&p, e))) return 0;
  }
  return p == e ? v : 0;
}
void nx_tabs(void *v_, void *pb) {
  Nv *v = v_;
  u32 *a = v->a, n[8];
  F *pub = pb, q[9];
  static F e[8][512];
  const F *y[8];
  R(k, 8) {
    int g = GO[k];
    pts(pub[35 + k], a[4 + g], q);
    eqt(q, a[4 + g], e[g]);
    y[g] = e[g];
    n[g] = 1 << a[4 + g];
  }
  R(z, 2) {
    R(k, *a)
      if (a[12 + k] >= TP) v->t[k] = pt_swap(a[12 + k], v->t[k]);
    if (!z) tb_evalm(*a, a + 12, y, n, pub + 1);
  }
}
// prover
void *nx_load(const char *fm_, const char *pg, const char *out) {
  ini();
  if (!f.nl) {
    fm_load(&f, fm_);
    R(i, TMAX)
      if (f.low[i]) tb_prog(i, f.low[i]);
  }
  Np *h = calloc(1, sizeof *h);
  use(h);
  char s[300];
  sprintf(s, "%s.pg", pg);
  FILE *g = fopen(s, "rb");
  u8 *b = aligned_alloc(64, 1 << 26);
  long n = fread(b, 1, 1 << 26, g), o = 256;
  fclose(g);
  P = h->P = calloc(1, sizeof *P);
  memcpy(P, b, 256);
  PGSEC(X_) if (o != n) exit(6);
  tabck(P, f.low);
  if (memcmp(P->pad + 4, f.fd, 32)) exit(6);
  gk_px(P);
  fm_set(&f, -1);
  sprintf(s, "%s.inf", pg);
  g = fopen(s, "rb");
  fread(inf, 4, 200, g);
  fclose(g);
  if (P->npub != (ax[3] == 2 ? 43 : 41 + 2 * inf[60]) || memcmp(P->gb, ax + 4, 32)) exit(6);
  w = h->w = aligned_alloc(64, 16L * ((P->nword + P->nform + 64 & -4) + 8 * P->nx));
  memset(w, 0, 16L * ((P->nword + P->nform + 64 & -4) + 8 * P->nx));
  int n1 = P->nclm / inf[60];
  R(c, P->nclm) {
    Clm *x = P->clm + c, *y = P->clm + c % n1;
    if (x->tab != y->tab) exit(6);
    R(i, 8)
      if (!~x->fac[i] != !~y->fac[i] || ~x->fac[i] && P->fac[x->fac[i]].len != P->fac[y->fac[i]].len) exit(6);
  }
  if (!out) return h;
  u8 *t = calloc(P->nword, 1), *ab = calloc(P->nword, 1), d[32];
  long c = 0;
  tb_ndg(d);
  if (memcmp(d, NDG, 32))
    exit(6); // premise of the fold: factors read only absorbed words and coins, never columns, siblings or free words
#define NX(p) p += *p == 1 || *p == 7 ? 4 : *p == 5 ? 6 : *p == 6 ? 9 : 5
#define TF(f)                                                                                                          \
  ({                                                                                                                   \
    int y = 0;                                                                                                         \
    for (u32 e = P->fo[f]; e < P->fo[(f) + 1]; e++) y |= t[P->atom[3 * P->ent[2 * e] + 2]];                            \
    y;                                                                                                                 \
  })
  for (const u32 *p = P->op; *p; NX(p))
    if (*p == 1) t[p[1]] = 1;
  {
    const u32 **cl = calloc(P->ncall, 8), **df = calloc(P->nword, 8);
    u8 *wk = calloc(P->nword, 1);
    long n = 0, nw_ = 0;
    for (const u32 *p = P->op; *p; NX(p)) {
      if (*p == 6) cl[n++] = p;
      if (*p == 2 && ~p[3]) df[p[3]] = p;
    }
    if ((P->ct[(cl[inf[59]][1] & -8) + 4] & 255) != 2) exit(6);
    wk[cl[inf[59]][8]] = 1; // walk: eta's draw, then each call of kind 1, 2, 6 whose 32 B output is the cv or an
                            // aligned half of a walked call
    for (n = inf[59] + 1; n--;) {
      const u32 *p = cl[n], *k = P->ct + (p[1] & -8) + 4;
      if (!wk[p[8]] || k[1] != GHI || !(0x46 >> (*k & 255) & 1)) continue;
      nw_++;
      R(i, 4) t[p[4 + i]] = 0, ab[p[4 + i]] = 1;
      R(h, 3) {
        u32 s = 0, y = 0;
        R(j, 2) {
          const u32 *r = df[p[2 + 2 * h + j]];
          if (!r || r[2]) break;
          u32 f = P->S[2][r[1]], *e = P->ent + 2 * P->fo[f];
          if (P->fo[f + 1] - P->fo[f] != 3) break;
          if (!j) s = P->atom[3 * *e + 2];
          R(z, 2)
            y += !e[2 * z + 1] && !P->phi[2 * P->atom[3 * e[2 * z] + 1] + 1] &&
                 P->atom[3 * e[2 * z] + 2] == s + j + 2 * z;
        }
        if (y == 4) wk[s] = 1;
      }
    }
    R(i, P->nclm)
      if (!ab[P->atom[3 * P->ent[2 * P->fo[P->S[3][P->voff + i]]] + 2]]) exit(6);
    printf("walked calls %ld, ", nw_);
  }
  for (const u32 *p = P->op; *p; NX(p)) {
    if (*p == 2 && ~p[3]) {
      int z = TF(P->S[2][p[1]]);
      R(i, p[2]) z |= TF(P->S[0][p[1] + i]) | TF(P->S[1][p[1] + i]);
      t[p[3]] = z && !ab[p[3]];
    }
    if (*p == 4) t[p[1]] = TF(p[2]) | TF(p[3]);
    if (*p == 5) memset(t + p[1], 1, 4);
    if (*p == 6) {
      int z = 0;
      R(i, 6) z |= t[p[2 + i]];
      memset(t + p[8], z, 4);
    }
  }
  R(m, P->nfac)
    R(i, P->fac[m].len)
      if (TF(P->S[3][P->fac[m].off + i])) {
        puts("a factor reads an unabsorbed word");
        exit(6);
      }
  if (TF(inf[0]) | TF(inf[1])) exit(6);
  R(j, 2 * inf[60] - 2)
    if (TF(inf[62 + j])) exit(6);
  R(i, P->nword) c += t[i];
  printf("free words %ld of %d, none in a factor\n", c, P->nword);
  u64 us = 0, k = 0;
  R(c, P->nclm) us |= 1ULL << P->clm[c].tab;
  R(t, TMAX)
    if (us >> t & 1 && ax[12 + k++] != t) exit(6);
  if (k != *ax) exit(6);
  if (inf[60] > 1 && !getenv("OWN")) return h;
  g = fopen(out, "ab");
  b = malloc(1 << 27);
  R(k, *ax)
    if (ax[12 + k] >= TP) fwrite(b, 1, pt_save(ax[12 + k], b), g);
  fclose(g);
  return h;
}
static void hook(Tr *t, F *W, long np, int nr, F *pt) {
  int g = GO[hk], n = inf[3 + g], sg = ax[2] + ax[4 + g] - ax[1];
  F m[512], p, e[512];
  long z = 0;
  R(i, 1 << nr) {
    m[i] = F0;
    R(j, np / 4) m[i] ^= W[np * i + 4 * j];
    if (!fz(m[i])) z = i + 1;
  }
  if (z > n) {
    printf("table %d needs %ld\n", g, z);
    exit(1);
  }
  if (getenv("VERB")) printf("group %d support %ld of %d\n", g, z, n);
  F d = fz(D) ? F0 : fm(D, finv(E[512 * g]));
  m[0] ^= d;
  tr_send(t, m, n);
  tr_xof(t, ax[1] - f.gx, &p, 1);
  p = uf(fu(p) << 128 - sg >> 128 - sg);
  pts(p, nr, pt);
  eqt(pt, nr, e);
  D = fm(d, *e);
  hk++;
}
// cheats (tests): 1 the suffix carries an error to the last row; 2 word cw shifted where it is defined; 3 two claim
// values of one run shifted so that the run's own rows hold, error carried to the last row; 4 and a false table value
// solves it; 5 as 3, suffix honest
void *nx_wit(void *h, const u8 *in, long n, const u8 *salt, int cheat, long cw, u64 r) {
  use(h);
  static u8 *b;
  if (!b) b = aligned_alloc(64, 1 << 21);
  if (n + 32 > P->nin || P->nin >> 20) return 0;
  memset(b, 0, P->nin + 64);
  memcpy(b, in, n);
  memcpy(b + n, salt, 32);
  n += 32;
  F *fv = w + P->nword;
  int K = inf[60], nc = P->nclm, n1 = nc / K, nt = *ax, kv = 0, kg = 0;
  while (1 << kv < n1) kv++;
  while (1 << kg < K) kg++;
  gk_cd = _mm_set_epi64x(r * 3, r | 1);
  extern F tb_sh[128];
  memset(tb_sh, 0, 2048);
  gk_run(P, b, w, fv, -1, er, cw);
  if (cheat > 2) {
    F s0 = er[0], e[64][2];
    int o = r % K * n1, x = -1, y;
    R(c, n1) {
      tb_sh[o + c] = gk_cd;
      gk_run(P, b, w, fv, -1, er, -1);
      tb_sh[o + c] = F0;
      e[c][0] = fe(er[2], s0) ? er[0] : s0;
      e[c][1] = er[1];
    }
    for (int i = 0; i < 9999 && x < 0; i++) {
      r = r * 6364136223846793005ULL + 1442695040888963407ULL;
      x = (r >> 40) % n1;
      y = (r >> 20) % n1;
      if (x == y || fe(e[x][0], s0) || !fe(e[x][0], e[y][0])) x = -1;
    }
    if (x < 0) exit(7);
    tb_sh[o + x] = gk_cd;
    tb_sh[o + y] = fm(gk_cd, fm(e[x][1], finv(e[y][1])));
    gk_run(P, b, w, fv, -1, er, -1);
    if (getenv("VERB"))
      printf("claims %d, %d of run %d shifted, the run's rows hold %d\n", x, y, o / n1, fe(er[0], s0));
  }
  F *Xs = w + (P->nword + P->nform + 64 & -4), *X = Xs + P->nx;
  R(i, P->nx) Xs[i] = fv[P->S[3][i]];
  R(c, nc)
    R(g, 8)
      if (~P->clm[c].fac[g]) {
        Fac *q = P->fac + P->clm[c].fac[g];
        memcpy(X + c / n1 * P->nx + P->fac[P->clm[c % n1].fac[g]].off, Xs + q->off, 16 * q->len);
      }
  Tr t;
  tr_init(&t, b + n, 1 << 19, 0);
  memcpy(t.st, fv + inf[0], 16);
  memcpy(t.st + 16, fv + inf[1], 16);
  t.rd = inf[2];
  u128 c[2] = {0x72617473 | (u128)ax[1] << 32 | (u128)ax[2] << 48 | (u128)nc << 64 | (u128)(K - 1) << 80, 0};
  R(i, 8) c[1] |= (u128)inf[3 + i] << 12 * i;
  tr_pub(&t, c, 32);
  tr_pub(&t, salt, 32);
  if (!inf[61])
    R(i, 2 * K - 2) tr_pub(&t, fv + inf[62 + i], 16);
  tr_pub(&t, Xs + P->voff, 16 * nc);
  F eta[8], wc[64], wk[8], pt[8][9], T[TMAX], one = F1, wt[64], fq[512];
  if (P->nfac > 512) exit(6);
  tr_xof(&t, 3, eta, kg + kv);
  eqt(eta, kg, wk);
  eqt(eta + kg, kv, wc);
  Pg Q = *P;
  Q.nclm = n1;
  ac_rounds(&t, &Q, K, X, wk, wc, pt, T);
  R(i, 8) eqt(pt[i], P->gb[i], E + 512 * i);
  R(m, P->nfac) {
    F y = F0;
    R(i, P->fac[m].len) y ^= fm(Xs[P->fac[m].off + i], E[512 * P->fac[m].grp + i]);
    fq[m] = y;
  }
  Clm cl[64];
  Fac fa[8];
  R(i, 8) fa[i] = (Fac){i, 512 * i, 1 << P->gb[i]};
  R(k, nt) {
    cl[k] = (Clm){ax[12 + k], 0, {0, 1, 2, 3, 4, 5, 6, 7}};
    wt[k] = F0;
    R(c, nc)
      if (P->clm[c].tab == cl[k].tab) {
        F y = fm(wk[c / n1], wc[c % n1]);
        R(i, 8) y = fm(y, ~P->clm[c].fac[i] ? fq[P->clm[c].fac[i]] : E[512 * i]);
        wt[k] ^= y;
      }
  }
  Q.clm = cl;
  Q.fac = fa;
  Q.nclm = nt;
  Q.nx = 4096;
  hk = 0;
  D = cheat == 1 ? gk_cd : F0;
  if (cheat == 3 || cheat == 4) {
    R(c, nc) D ^= fm(tb_sh[c], fm(wk[c / n1], wc[c % n1]));
    R(i, 8)
      R(j, P->gb[i]) D = fm(D, pt[i][j]);
  }
  tb_hook = hook;
  ac_rounds(&t, &Q, 1, E, &one, wt, pt, T);
  tb_hook = 0;
  n += t.n;
  tr_free(&t);
  if (n + 16 * nt != P->nin) return 0;
  if (cheat == 4) T[cl->tab] ^= fm(D, finv(*wt));
  R(k, nt) memcpy(b + n + 16 * k, T + cl[k].tab, 16);
  long bad = gk_run(P, b, w, fv, -1, er, cw);
  memset(tb_sh, 0, 2048);
  if (getenv("VERB")) printf("false rows in the node's interpreter %ld\n", bad);
  return w;
}
// each run's rows and calls are those of the client program pg (the text that the wrap proves) with words moved by a
// constant; its two export rows are replaced by (statement word = public word)
long nx_eq(const char *pg, void **a) {
  ini();
  Pg *C = pg_load(pg);
  u32 *H = a[0], *eo = a[1], *en = a[2], *ro = a[5], *A = a[6], *B = a[7], *rc = a[8], *cl = a[9], *ct = a[10], g = 0,
      n = 0, o = H[2] - 1, nw = C->nword - 2;
  F *vw = a[3], *co = a[4];
  long mg = (long)a[11], sk = 0, t1 = nw, c1 = -1, c2 = C->ncall - 1;
  if (mg) {
    c1 = c2 - 2 * (C->ty->par - (1 << H[12]));
    nw = 0;
    while (C->loc[nw] % 4096 != 53) nw++;
    if (c1 > c2 || C->ty->k != 77) return 1;
  }
  if (C->npub != 3 || !mg && H[1] < o + H[15] * nw)
    return 1; // mg: text M, steps past the room skipped (sk words), pads left out
#define MW(w) ((w) + o - ((w) >= t1) * sk)
#define EQ(f, h)                                                                                                       \
  ({                                                                                                                   \
    u32 x = C->fo[f], z = C->fo[(f) + 1] - x, *y = en + 3 * eo[(h) + 1];                                               \
    int d = z != eo[(h) + 1] - eo[h];                                                                                  \
    for (; !d && z--; x++) {                                                                                           \
      u32 *t = C->atom + 3 * C->ent[2 * x];                                                                            \
      y -= 3;                                                                                                          \
      d = t[2] >= nw || *y != (t[2] ? MW(t[2]) : 0) || !fe(co[y[2]], C->coef[C->ent[2 * x + 1]]) ||                    \
          memcmp(vw + 128 * y[1], C->view + 128 * C->phi[2 * t[1] + 1], 2048);                                         \
    }                                                                                                                  \
    !d;                                                                                                                \
  })
  Pg *Q = pg_load(a[12]), *C0 = C;
  {
    u32 o = 0, nw = -1, t1 = -1;
    C = Q;
    for (const u32 *p = C->op; *p; NX(p)) {
      if (*p == 2) {
        if (g >= H[6] || ro[g + 1] - ro[g] != p[2] || !EQ(C->S[2][p[1]], rc[g])) return 8;
        R(i, p[2])
          if (C->S[0][p[1] + i] != A[ro[g] + i] || C->S[1][p[1] + i] != B[ro[g] + i]) return 8;
        g++;
      }
      if (*p == 6) {
        if (n >= H[3] || memcmp(ct + 8 * n, C->ct + (p[1] & -8), 32)) return 8;
        R(i, 10)
          if (cl[10 * n + i] != (i < 6 ? p[2 + i] : p[8] + i - 6)) return 8;
        n++;
      }
    }
    if (g != H[6] || n != H[3] || C->nword != H[1] || C->nform != H[4] || C->npub != H[2] || C->pad[0] != 32 ||
        C->nclm != H[15] * C0->nclm)
      return 8;
    R(f, H[4])
      if (!EQ(f, f)) return 8;
    R(i, H[2])
      if (C->loc[i] % 4096 != 52 + i) return 8;
    C = C0;
    g = n = 0;
  } // the censused list is the image's program
  R(k, H[15]) {
    int x = 0;
    R(c, C->nclm) {
      Clm *u = C->clm + c, *v = Q->clm + k * C->nclm + c;
      if (u->tab != v->tab || !EQ(C->S[3][u->val], Q->S[3][v->val])) return 9;
      R(i, 8) {
        if (!~u->fac[i] != !~v->fac[i]) return 9;
        if (~u->fac[i]) {
          Fac *s = C->fac + u->fac[i], *t_ = Q->fac + v->fac[i];
          if (s->len != t_->len) return 9;
          R(j, s->len)
            if (!EQ(C->S[3][s->off + j], Q->S[3][t_->off + j])) return 9;
        }
      }
    }
    for (const u32 *p = C->op; *p; NX(p)) {
      if (*p == 2 && p[3] - nw < 2) {
        u32 *y = en + 3 * eo[rc[g]], j = p[3] - nw;
        if (g >= H[6] || ro[g] != ro[g + 1] || eo[rc[g] + 1] - eo[rc[g]] != 2 + mg ||
            mg && (y[0] != cl[10 * n - 2 + j] || y[1] | y[2] || !(y += 3)) ||
            y[0] != (mg ? cl[10 * n - 4 + j] : o + 1 + j) || y[3] != (k ? 41 + 2 * k : 33) + j ||
            y[1] | y[2] | y[4] | y[5])
          return 2;
        g++;
        if (++x == 2) break;
      } else if (*p == 2) {
        if (g >= H[6] || ro[g + 1] - ro[g] != p[2] || !EQ(C->S[2][p[1]], rc[g])) return 3;
        R(i, p[2])
          if (!EQ(C->S[0][p[1] + i], A[ro[g] + i]) || !EQ(C->S[1][p[1] + i], B[ro[g] + i])) return 4;
        g++;
      }
      if (*p == 6) {
        if (n >= H[3] || memcmp(ct + 8 * n, C->ct + (p[1] & -8), 32)) return 5;
        R(i, 10)
          if (cl[10 * n + i] != MW(i < 6 ? p[2 + i] : p[8] + i - 6)) return 6;
        if (++n == c1 && c1 < c2) {
          long m = n;
          t1 = p[8] + 4;
          const u32 *q = p;
          for (NX(p); *p != 6 || ++m < c2; NX(p));
          sk = p[8] - q[8];
          t1 -= 8;
        }
      }
    }
    if (x != 2 || C->op[0] != 1 || C->op[1] != 1 || C->op[4] != 1 || C->op[5] != 2) return 7;
    o += nw - 1;
  }
  printf("runs %d: %d rows, %d calls, all claims equal; census passed\n", H[15], g, n);
  return 0;
}
