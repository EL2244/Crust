// KeyGen, Rand, Tag, Relation, Sign, Shift, Verify. The switches turn off one rule each, for the tests.
#include "scheme.h"
static int NO_KEY_IN_NONCE, NO_TAG_IN_C, NO_REENCODE;
typedef struct { i32 s[MX], t[NX]; u8 ak[48]; int tries; } key;
typedef struct { i32 r[MX], rk[NX]; u8 kb[1400], rho[48], theta[82], tau[48]; int tries; } action;
static xof TRUE_COINS;  // plays the random source, from a fixed seed
static void fresh(u8 *o, int l) { xout(&TRUE_COINS, o, l); }
static void hkey(u8 *ak, const i32 *t) {
  u8 b[2440]; u64 a = 0; int nb = 0, l = 0;
  for (int i = 0; i < n; i++) { a |= (u64)t[i] << nb; for (nb += 19; nb >= 8; nb -= 8, a >>= 8) b[l++] = a; }
  xof x; xstart(&x, 'K'); xin(&x, pid, S.lam); xin(&x, b, l); xend(&x); xout(&x, ak, S.lam);
}
static void hrho(u8 *o, const u8 *kb) { xof x; xstart(&x, 'R'); xin(&x, kb, kbytes); xend(&x); xout(&x, o, S.lam); }
static void comm(u8 *o, const u8 *ak, const u8 *om) { xof x; xstart(&x, 'C'); xin(&x, ak, S.lam); xin(&x, om, 64); xend(&x); xout(&x, o, S.lam); }
static void tag(u8 *o, const u8 *th, u8 type, const u8 *cm) {
  xof x; xstart(&x, 'G'); xin(&x, &type, 1); xin(&x, cm, S.lam); xin(&x, th, S.lam + 34); xend(&x); xout(&x, o, S.lam);
}
static void hchal(chal *c, const i32 *w, const u8 *rho, const u8 *tau, const u8 *msg) {
  u8 b[NX]; for (int i = 0; i < n; i++) b[i] = w[i];
  xof x; xstart(&x, 'H'); xin(&x, pid, S.lam); xin(&x, b, n); xin(&x, rho, S.lam);
  if (!NO_TAG_IN_C) xin(&x, tau, S.lam);
  xin(&x, msg, S.lam); xend(&x);
  u64 sg = x64(&x), v = 0; int left = 0; memset(c->c, 0, sizeof c->c);
  for (int i = d - S.k; i < d; i++) {
    int j; do { if (!left) { v = x64(&x); left = 8; } j = v & (d - 1); v >>= 8; left--; } while (j > i);
    c->c[i] = c->c[j]; c->c[j] = sg & 1 ? -1 : 1; sg >>= 1;
  }
  for (int i = 0, a = 0; i < d; i++) if (c->c[i]) c->pos[a++] = i;
}
static void sdraw(i32 *s, xof *x) { for (int i = 0; i < m; i += 16) { u64 v = x64(x); for (int j = 0; j < 16; j++, v >>= 4) s[i + j] = __builtin_popcount(v & 15) - 2; } }
static void keygen(key *K, const u8 *seed, u32 id) {
  xof x; xstart(&x, 'k'); xin(&x, seed, 32); xin(&x, pid, S.lam); xin(&x, &id, 4); xend(&x); K->tries = 0;
  do { sdraw(K->s, &x); K->tries++; } while (!keyfilter(K->s, NULL));
  fmap(K->t, K->s); hkey(K->ak, K->t);
}
static void salted(xof *x, u8 role) { u8 salt[64]; fresh(salt, 64); xstart(x, role); xin(x, salt, 64); xend(x); }
static void randomise(action *a, const i32 *t) {
  xof x; salted(&x, 'r'); i32 u[NX], ix[NX];
  for (a->tries = 1;; a->tries++) {
    for (int i = 0; i < m1; i++) a->r[i] = gdraw(&G1, &x);
    amul(u, a->r); double l = 0;
    for (int i = 0; i < n; i++) { u[i] = mq(u[i] + t[i] - bb[i]); l += LN[u[i]]; }
    if (xunit(&x) >= exp(l)) continue;
    for (int i = 0; i < n; i++) {
      i32 v[64], j[64]; int c = near(u[i], v, j), e = 0; double s = 0;
      for (int f = 0; f < c; f++) s += W2[abs(v[f])];
      for (s *= xunit(&x); e < c - 1 && (s -= W2[abs(v[e])]) >= 0;) e++;
      a->r[m1 + i] = v[e]; ix[i] = j[e];
    }
    if (okr(a->r)) break;
  }
  kenc(a->kb, ix); kdec(ix, a->rk, a->kb); hrho(a->rho, a->kb);
}
static int relation(const action *a, const u8 *tau, const i32 *t, const u8 *theta, const u8 *om) {  // spend, on the witness in the clear
  i32 u[NX]; u8 ak[48], cm[48], g[48]; if (!okr(a->r)) return 0;
  for (int i = 0; i < n && !NO_RANGE; i++) if (t[i] < 0 || t[i] >= q) return 0;  // hkey packs 19 bits a coordinate
  fmap(u, a->r); for (int i = 0; i < n; i++) if (mq(u[i] + t[i]) != a->rk[i]) return 0;
  hkey(ak, t); comm(cm, ak, om); tag(g, theta, 1, cm); return !memcmp(g, tau, S.lam);
}
static int reply(u8 *o, const chal *c, const i32 *z, const i32 *w, const i32 *t) {
  i32 u[NX], h[NX]; resid(u, z, c, t); for (int i = 0; i < n; i++) h[i] = (w[i] - hi(u[i]) + S.J) % S.J;
  return enc(o, &CR, c, z, h, u, L0);
}
static void commit(i32 *y, i32 *w, xof *x, int tab) {
  for (int i = 0; i < m1; i++) y[i] = gdraw(&Y1[tab], x);
  for (int i = m1; i < m; i++) y[i] = gdraw(&Y2[tab], x);
  fmap(w, y); for (int i = 0; i < n; i++) w[i] = hi(w[i]);
}
// Returns the reply length, 0 for failure. tab selects the sampler table.
static int sign(u8 *o, int *trials, const u8 *seed, u32 id, u8 ver, int tab, const u8 *rnd, const u8 *rho, const u8 *salt,
                const u8 *theta, const u8 *om, const u8 *msg) {
  static key K; keygen(&K, seed, id); u8 cm[48], tau[48]; comm(cm, K.ak, om); tag(tau, theta, 1, cm);
  xof x; xstart(&x, 'n'); xin(&x, seed, 32); xin(&x, pid, S.lam); xin(&x, &ver, 1);
  if (!NO_KEY_IN_NONCE) { xin(&x, &id, 4); xin(&x, K.ak, S.lam); xin(&x, tau, S.lam); }
  xin(&x, salt, 64); xin(&x, rnd, 32); xin(&x, rho, S.lam); xin(&x, msg, S.lam); xend(&x);
  i32 y[MX], v[MX], w[NX]; chal c;
  for (*trials = 1; *trials <= 128 * S.M; ++*trials) {
    commit(y, w, &x, tab); hchal(&c, w, rho, tau, msg); cmul(v, &c, K.s, S.l1 + S.l2);
    i64 a = 0, b = 0;
    for (int i = 0; i < m1; i++) a += (i64)v[i] * (2 * y[i] + v[i]);
    for (int i = m1; i < m; i++) b += (i64)v[i] * (2 * y[i] + v[i]);
    if (xunit(&x) * S.M < exp(-a / (2.0 * S.s1 * S.s1) - b / (2.0 * S.s2 * S.s2))) {
      for (int i = 0; i < m1; i++) y[i] += v[i];
      return reply(o, &c, y, w, K.t);
    }
  }
  return 0;
}
static const i32 ZERO[NX];
static int sign_output(u8 *o, const action *a, const u8 *msg) {
  xof x; salted(&x, 'o'); i32 y[MX], w[NX]; chal c; commit(y, w, &x, 0); hchal(&c, w, a->rho, a->tau, msg);
  return reply(o, &c, y, w, ZERO);
}
static double last_norm;
static int verify(const u8 *kb, const u8 *tau, const u8 *msg, const u8 *sig) {  // sig has S.pad bytes
  i32 ix[NX], rk[NX], z[MX], h[NX], u[NX], w[NX]; u8 b[BUF], rho[48]; chal c, e;
  kdec(ix, rk, kb); kenc(b, ix); if (!NO_REENCODE && memcmp(b, kb, kbytes)) return 0;
  hrho(rho, b); dec(&c, z, h, u, &CS, sig, S.pad, rk);
  if (!NO_REENCODE) { int l = enc(b, &CS, &c, z, h, u, L0); if (!l || l > S.pad || memcmp(b, sig, S.pad)) return 0; }
  i64 s = 0; for (int i = 0; i < m1; i++) s += (i64)z[i] * z[i];
  for (int i = 0; i < n; i++) { w[i] = (hi(u[i]) + h[i]) % S.J; i32 v = rep(w[i]) - u[i]; v = cen(v < 0 ? v + q : v, q); s += (i64)v * v; }
  last_norm = sqrt(s); hchal(&e, w, rho, tau, msg);
  return !memcmp(c.c, e.c, 4 * d) && s <= (i64)S.B * S.B;
}
static int shift(u8 *sig, const action *a, const i32 *t, const u8 *rep_, int len, const u8 *msg, u64 state) {
  i32 z[MX], v[MX], h[NX], u[NX], w[NX]; chal c; dec(&c, z, h, u, &CR, rep_, len, t);
  for (int i = 0; i < n; i++) w[i] = (hi(u[i]) + h[i]) % S.J;
  cmul(v, &c, a->r, S.l1); for (int i = 0; i < m1; i++) z[i] += v[i];
  resid(u, z, &c, a->rk); for (int i = 0; i < n; i++) h[i] = (w[i] - hi(u[i]) + S.J) % S.J;
  int l = enc(sig, &CS, &c, z, h, u, state);
  return l && l <= S.pad && (state != L0 || verify(a->kb, a->tau, msg, sig)) ? l : 0;
}
