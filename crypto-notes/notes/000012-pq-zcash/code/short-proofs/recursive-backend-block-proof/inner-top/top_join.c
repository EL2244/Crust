// the inner-top route. V: table values at the exported points. P: the top on slice 2 (top_prover.c), its suffix and the
// words of the node layer's program
#include "top_prover.c"
void *gk_px(const Pg *), tb_evalm(int, const u32 *, const F *const *, const u32 *, F *), tb_ndg(u8 *),
    *pt_load(const u8 **, const u8 *), *pt_swap(int, void *);
long pt_save(int, u8 *), gk_run(const Pg *, const u8 *, F *, F *, long, F *, long);
extern void (*tb_hook)(Tr *, F *, long, int, F *);
extern F gk_cd, (*gk_pi)(const F *);
extern int tr_ov, gk_ly, gk_lc, gk_ch, gk_dl;
static u8 *sw_;
static const u64 NDG[4] = {0x4e9a99508b5ae9bc, 0xce99f76e99d14ec9, 0xd7badb76ca82da5, 0x17e44517881f827c};
static Pg *P;
static u32 inf[200], *ax = inf + 25;
static const int GO[8] = {2, 1, 0, 5, 4, 3, 7, 6};
static const u32 TB_[12] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, TP};
static int hk, hc;
static F E[8 * 512], Dd, er[128], *w_, AT[8192], ro[14];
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
// public words: 1 | 12 table values | statement (2) | list product | anchor value | p_1..p_8 | gam_0, del, gam_1. a =
// G, gb[8]; t..e = the evaluation form of the top's program
int nt_open(const u32 *a, const u8 *t, const u8 *e, const u8 *ndg, u32 *sg) {
  static const u8 *t0;
  ini();
  if (memcmp(ndg, NDG, 32) || *a > 30 || a[1] != 6 || a[2] != 6 || a[6] != 2) return 0;
  R(i, 8)
    if (a[1 + i] > GMX[i] || (sg[i] = 132 + a[1 + GO[i]] - *a) > 128) return 0;
  sg[8] = sg[9] = sg[10] = 128;
  if (t0 == t) return 1;
  const u8 *p = t;
  void *v = pt_load(&p, e);
  if (t0 || !v || p != e) return 0;
  t0 = t;
  pt_swap(TP + 1, v);
  return 1;
}
static void anc(const u8 *t, long nt, F de) {
  R(j, 8192) {
    F m[2];
    memcpy(m, t + 32 * (j < nt ? j : 0), 32);
    AT[j] = j <= nt ? fx(m[0], fm(de, m[1])) : *AT;
  }
}
static void afo(long n, const F *e, int k) {
  R(j, n) {
    F y = F0;
    R(i, k) y ^= fm(e[i], AT[n * i + j]);
    AT[j] = y;
  }
}
static F lpr(const F *ga, const u8 *l, long n, long N) {
  F x = F1, z = fm(*ga, ga[2]), s[4];
  for (long u = N - n; u; u /= 2, z = fs(z))
    if (u & 1) x = fm(x, z);
  z = F1;
  R(i, n) memcpy(s, l + 64 * i, 64), x = fm(x, *ga ^ s[0] ^ fm(ga[1], s[1])), z = fm(z, ga[2] ^ s[2] ^ fm(ga[1], s[3]));
  return fm(x, z);
}
void nt_tabs(const u32 *a, void *pb, const u8 *l, long n, long N, const u8 *t, long nt) {
  u32 m[8], tb[12];
  F *pub = pb, q[9];
  static F e[8][512];
  const F *y[8];
  R(k, 8) {
    int g = GO[k];
    pts(pub[17 + k], a[1 + g], q);
    eqt(q, a[1 + g], e[g]);
    y[g] = e[g];
    m[g] = 1 << a[1 + g];
  }
  memcpy(tb, TB_, 48);
  tb[11]++;
  tb_evalm(12, tb, y, m, pub + 1);
  pub[15] = lpr(pub + 25, l, n, N);
  anc(t, nt, pub[26]);
  afo(128, e[1], 64);
  afo(2, e[0], 64);
  pub[16] = *AT ^ fm(pub[20], *AT ^ AT[1]);
}
static Pg *pgl(const char *s) {
  FILE *g = fopen(s, "rb");
  if (!g) exit(6);
  u8 *b = aligned_alloc(64, 1 << 26);
  long n = fread(b, 1, 1 << 26, g), o = 256;
  fclose(g);
  Pg *P = calloc(1, sizeof *P);
  memcpy(P, b, 256);
  PGSEC(X_) if (o != n) exit(6);
  b3(P->dg, 32, b, n);
  return P;
}
// terminal h top.pg g shape out: header of a format; terminal t top.pg prog n: tests, appends the table if n > 1
static Top T_;
static Tf f_;
void nt_fmt(const char *top, int g, const char *sh, const char *out) {
  f_init();
  f_ = (Tf){g};
  strncpy(f_.sh, sh, 111);
  fset(pgl(top), &f_, 0, f_.h);
  FILE *o = fopen(out, "wb");
  fwrite(&f_, 1, sizeof f_, o);
  fclose(o);
  printf("bits %.2f h", pc_bits);
  R(i, 8 + 8 * f_.h[4]) printf(" %d", f_.h[i]);
  puts("");
}
void nt_load(const char *top, const char *pg, const u8 *pre, int out) {
  ini();
  T_.P = pgl(top);
  tb_prog(TP, T_.P);
  char s[300];
  sprintf(s, "%s.pg", pg);
  P = pgl(s);
  gk_px(P);
  sprintf(s, "%s.inf", pg);
  FILE *g = fopen(s, "rb");
  fread(inf, 4, 34, g);
  fread(&f_, 1, sizeof f_, g);
  fclose(g);
  if (P->npub != 28 || P->nclm != 12 || memcmp(P->gb, ax + 1, 32)) exit(6);
  w_ = aligned_alloc(64, 16L * (P->nword + P->nform + 64 & -4));
  if (!out) {
    memcpy(T_.fd, P->pad + 4, 32);
    T_.f = &f_;
    T_.lb = __builtin_ctz(T_.P->cls[13] / 4);
    if (memcmp(pre, T_.fd, 32) || !tp_init(&T_)) exit(6);
    return;
  }
  u8 *b;
  u8 *t = calloc(P->nword, 1), d[32];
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
    if (*p == 1) t[p[1]] = p[1] > 27;
  const u32 **df = calloc(P->nword, 8);
  for (const u32 *p = P->op; *p; NX(p)) {
    if (*p == 6) df[p[8]] = p;
    if (*p == 2 && ~p[3]) df[p[3]] = p;
  }
  long nw_ = 0;
  for (u32 f[2] = {inf[0], inf[1]}, x = 0;; x = 1) {
    const u32 *e = P->ent + 2 * P->fo[*f];
    u32 s = P->atom[3 * *e + 2];
    if (!s) break;
    R(j, 2) {
      e = P->ent + 2 * P->fo[f[j]];
      if (P->fo[f[j] + 1] - P->fo[f[j]] != 2 + x) exit(6);
      R(y, 2)
        if (e[2 * y + 1] || P->phi[2 * P->atom[3 * e[2 * y] + 1] + 1] || P->atom[3 * e[2 * y] + 2] != s + j + 2 * y)
          exit(6);
    }
    const u32 *p = df[s];
    if (!p || *p != 6 || (P->ct[(p[1] & -8) + 4] & 255) > 2) exit(6);
    R(i, 4) t[p[4 + i]] = 0;
    nw_++;
    R(j, 2) {
      const u32 *r = df[p[2 + j]];
      if (!r || *r != 2 || r[2]) exit(6);
      f[j] = P->S[2][r[1]];
    }
  } // only blocks on the walk back from the state where the suffix starts
  for (const u32 *p = P->op; *p; NX(p)) {
    if (*p == 2 && ~p[3]) {
      int z = TF(P->S[2][p[1]]);
      R(i, p[2]) z |= TF(P->S[0][p[1] + i]) | TF(P->S[1][p[1] + i]);
      t[p[3]] = z;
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
  R(i, 14)
    if (TF(inf[11 + i])) exit(6);
  R(i, 12)
    if (P->clm[i].tab > 10 && P->clm[i].tab != TP) exit(6);
  R(i, P->nword) c += t[i];
  printf("chain %ld calls, free words %ld of %d, none in a factor\n", nw_, c, P->nword);
  g = fopen(pg, "ab");
  b = malloc(1 << 27);
  u64 n = out > 1 ? pt_save(TP, b) : 0;
  fwrite(b, 1, n, g);
  fwrite(&n, 8, 1, g);
  fclose(g);
}
static void hook(Tr *t, F *W, long np, int nr, F *pt) {
  int g = GO[hk], n = inf[3 + g], sg = 132 + ax[1 + g] - *ax;
  F m[512], p, e[512];
  R(i, 1 << nr) {
    m[i] = F0;
    R(j, np / 4) m[i] ^= W[np * i + 4 * j];
    if (i >= n && !fz(m[i])) exit(6);
  }
  F d = fz(Dd) ? F0 : fm(Dd, finv(E[512 * g]));
  m[0] ^= d;
  tr_send(t, m, n);
  int k = hk == 1 ? 7 : hk == 2;
  if (hk - 1u < 3) {
    eqt(ro + 13 - k, k, e);
    R(i, n = k ? 64 : 2) {
      m[i] = F0;
      R(j, 1 << k) m[i] ^= fm(e[j], AT[i << k | j]);
    }
    if (hc == 5 + hk) *m ^= gk_cd;
    tr_send(t, m, n);
  }
  tr_xof(t, *ax - 4, &p, 1);
  p = uf(fu(p) << 128 - sg >> 128 - sg);
  pts(p, nr, pt);
  eqt(pt, nr, e);
  if (k && sw_) *sw_ ^= 1, sw_ = 0, anc(gk_tab, NT, ro[13]);
  if (k) afo(1 << k, e, 64);
  Dd = fm(d, *e);
  hk++;
}
long nt_len() { return T->P->nin - xi - xb; }
static F vpi(const F *c) { return lpr(c, LI, NL / 2, 1 << Gg + T->lb - 1); }
// lt = list | table, hd = statement | salt | salt. 0: refused (why: -1-k batch k, item index, -99 nonce). cheats
// (tests): as ranked_join.c 1-5; 6-8 anchor word; 16 | y | lc << 5 | ly << 7 | ch << 9 | deleted check << 10: inputs
// are taken as they are, with the top's own adjustments; y 1 bit, 2 index, 3-5 the caller changed table entry r mod nt:
// the old table serves the slots, the whole proof, or all to the first anchor words
void *nt_wit(const u8 *lt, long n, long nt_, const u8 *bt, int m, const u8 *hd, long *why, int cheat, long cw, u64 r) {
  static u8 *b;
  if (!b) b = aligned_alloc(64, 1 << 21);
  const u8 *q[64];
  long z = T->P->nin - xi - xb - xl;
  R(i, m) q[i] = bt + (z + xl) * i;
  NT = nt_;
  tp_miss = -1;
  stmt(hd, lt, 2 * n);
  tr_ov = 0;
  u8 *tf = (u8 *)gk_tab + 32 * (r % NT);
  int y = cheat > 15 ? cheat & 7 : 0;
  if (y > 2) *tf ^= 1;
  int ld = load(q, m);
  if (y == 3) *tf ^= 1;
  *why = tp_miss;
  if (cheat > 15) {
    long c = r % (1 << Gg), B = 1 << T->lb, j = r / 64 % B;
    if (y == 1) in[c][z + j / 8] ^= 1 << j % 8;
    if (y == 2) {
      while (!(in[c][z + j / 8] >> (j & 6) & 1)) j = (j + 2) % B, c = j < 2 ? (c + 1) % (1 << Gg) : c;
      in[c][z + xb + 32 * B + (j & -2)] ^= 1;
    }
    gk_pi = vpi;
    gk_lc = (int[]){-1, 0, 99, 5}[cheat >> 5 & 3];
    gk_ly = cheat >> 7 & 3;
    gk_ch = cheat >> 9 & 1;
    gk_dl = cheat >> 10 & 1023;
    if (y == 5) sw_ = tf;
  } else if (!ld)
    return 0;
  if (wit() && cheat < 16)
    R(k, m)
      if (!ok[k]) return *why = -1 - k, (void *)0;
  prove1();
  gk_pi = 0;
  gk_lc = -1;
  gk_ly = gk_ch = gk_dl = 0;
  if (getenv("VERB"))
    printf("top %ld B: wit %.0f trace %.0f commit %.0f layers %.0f glue %.0f open %.0f\n", pl, tm[0], tm[5], tm[1],
           tm[3], tm[2], tm[4]);
  double t0 = now();
  memset(b, 0, P->nin + 64);
  memcpy(b, hd, 64);
  memcpy(b + 64, pf, pl);
  n = 64 + pl;
  memcpy(b + n, hd + 64, 32);
  n += 32;
  F *w = w_, *fv = w + P->nword;
  int nc = 12, kv = 4;
  gk_cd = _mm_set_epi64x(r * 3, r | 1);
  int cc = r % nc, re = cheat >> 20;
  if (re)
    for (cheat = re, cc = 0; P->clm[cc].tab != TP;) cc++;
  hc = cheat;
  if (cheat > 2 && cheat < 6)
    for (const u32 *p = P->op; *p; NX(p))
      if (*p == 7 && p[1] == cc) cw = p[2];
  if (re) {
    gk_run(P, b, w, fv, -1, er, -1);
    F e = er[1];
    gk_run(P, b, w, fv, -1, er, cw);
    gk_cd = fm(gk_cd, fm(e, finv(e ^ er[1])));
  }
  gk_run(P, b, w, fv, -1, er, cw);
  static F Xs[16384];
  if (P->nx > 16384) exit(6);
  R(i, P->nx) Xs[i] = fv[P->S[3][i]];
  R(i, 14) ro[i] = fv[inf[11 + i]];
  anc(gk_tab, NT, ro[13]);
  Tr t;
  tr_init(&t, b + n, 1 << 19, 0);
  memcpy(t.st, fv + inf[0], 16);
  memcpy(t.st + 16, fv + inf[1], 16);
  t.rd = inf[2];
  u128 c[2] = {0x72617473 | (u128)*ax << 32 | (u128)132 << 48 | (u128)nc << 64, 0};
  R(i, 8) c[1] |= (u128)inf[3 + i] << 12 * i;
  tr_pub(&t, c, 32);
  tr_pub(&t, hd + 64, 32);
  tr_pub(&t, Xs + P->voff, 16 * nc);
  F eta[8], wc[64], pt[8][9], T[TMAX], one = F1, wt[64], fq[256];
  if (P->nfac > 256) exit(6);
  tr_xof(&t, 3, eta, kv);
  eqt(eta, kv, wc);
  ac_rounds(&t, P, 1, Xs, &one, wc, pt, T);
  int nt = 12;
  R(i, 8) eqt(pt[i], P->gb[i], E + 512 * i);
  R(m, P->nfac) {
    F y = F0;
    R(i, P->fac[m].len) y ^= fm(Xs[P->fac[m].off + i], E[512 * P->fac[m].grp + i]);
    fq[m] = y;
  }
  Pg Q = *P;
  Clm cl[64];
  Fac fa[8];
  R(i, 8) fa[i] = (Fac){i, 512 * i, 1 << P->gb[i]};
  R(k, nt) {
    cl[k] = (Clm){TB_[k], 0, {0, 1, 2, 3, 4, 5, 6, 7}};
    wt[k] = F0;
    R(c, nc)
      if (P->clm[c].tab == cl[k].tab) {
        F y = wc[c];
        R(i, 8) y = fm(y, ~P->clm[c].fac[i] ? fq[P->clm[c].fac[i]] : E[512 * i]);
        wt[k] ^= y;
      }
  }
  Q.clm = cl;
  Q.fac = fa;
  Q.nclm = nt;
  Q.nx = 4096;
  hk = 0;
  Dd = cheat == 1 ? gk_cd : F0;
  if (cheat == 3 || cheat == 4) {
    Dd = fm(gk_cd, wc[cc]);
    R(i, 8)
      R(j, P->gb[i]) Dd = fm(Dd, pt[i][j]);
  }
  tb_hook = hook;
  ac_rounds(&t, &Q, 1, E, &one, wt, pt, T);
  tb_hook = 0;
  n += t.n;
  tr_free(&t);
  if (n + 16 * nt != P->nin) exit(6);
  if (cheat == 4) T[cl->tab] ^= fm(Dd, finv(*wt));
  R(k, nt) memcpy(b + n + 16 * k, T + cl[k].tab, 16);
  long bad = gk_run(P, b, w, fv, -1, er, cw);
  if (getenv("VERB")) printf("suffix %.0f ms, false rows %ld\n", now() - t0, bad);
  *why = -99;
  return tr_ov ? 0 : w;
}
