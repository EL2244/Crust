// Usage: test SET [time]   (SET = 1, 2, 3)
// The last three loops attack our own signer, with and without the hash inputs that protect it (Section B).
// The one on sampler tables uses the nonce reuse of Groot Bruinderink and Pessl, ePrint 2018/355.
#include "signer.h"
#include <time.h>
static u8 seed[32], om[64], salt[64], rnd[32], msg[48], rp[BUF], sig[BUF];
static int rl, sl, trials;
static void sighash(u8 *o, const u8 *rho, const u8 *t1, const u8 *t2) {
  u8 body[32]; fresh(body, 32); xof x; xstart(&x, 'm'); xin(&x, body, 32); xin(&x, rho, S.lam); xin(&x, t1, S.lam);
  if (t2) { xin(&x, rho, S.lam); xin(&x, t2, S.lam); } xend(&x); xout(&x, o, S.lam);
}
static int act(action *a, const key *K, u32 id) {  // K = NULL: an output
  u8 cm[48]; fresh(om, 64); fresh(a->theta, S.lam + 34); fresh(salt, 64); fresh(rnd, 32);
  if (K) comm(cm, K->ak, om); else fresh(cm, S.lam);
  tag(a->tau, a->theta, K ? 1 : 2, cm); randomise(a, K ? K->t : ZERO); sighash(msg, a->rho, a->tau, NULL);
  if (K && !relation(a, a->tau, K->t, a->theta, om)) return 0;
  rl = K ? sign(rp, &trials, seed, id, 1, 0, rnd, a->rho, salt, a->theta, om, msg) : sign_output(rp, a, msg);
  return sl = rl ? shift(sig, a, K ? K->t : ZERO, rp, rl, msg, L0) : 0;
}
// x = (v - e) / c componentwise with |x| <= bound, e zero or (if one) a single coefficient +-1. Returns 0 if there is none.
static int divide(i32 *x, const i32 *v, const i32 *c, int bound, int one) {
  u64 ci[256], a[256]; i64 o[256], inv[256]; ntt(ci, c);
  for (int u = 0; u < d; u++) { if (!ci[u]) return 0; a[u] = pw(ci[u], P - 2); ci[u] = mul(a[u], R2); }
  intt(inv, a);
  for (int i = 0; i < S.l1; i++) {
    ntt(a, v + i * d); for (int u = 0; u < d; u++) a[u] = mul(a[u], ci[u]);
    intt(o, a); int g, u;
    for (g = -1; g < (one ? 2 * d : 0); g++) {
      for (u = 0; u < d; u++) {
        i64 t = o[u]; if (g >= 0) { int k = (u - g + 2 * d) % (2 * d); t -= k < d ? inv[k] : -inv[k - d]; t = t > (i64)P / 2 ? t - P : t < -(i64)P / 2 ? t + P : t; }
        if (llabs(t) > bound) break;
        x[i * d + u] = t;
      }
      if (u == d) break;
    }
    if (u < d) return 0;
  }
  return 1;
}
typedef struct { chal c; i32 z[1280]; int tr, id; } seen;
static void see(seen *s, const key *K, int id) { i32 h[NX], u[NX]; dec(&s->c, s->z, h, u, &CR, rp, rl, K->t); s->tr = trials; s->id = id; }
static int pair(const seen *a, const seen *b, const key *K, int one) {
  i32 v[1280], c[256], x[1280];
  for (int i = 0; i < m1; i++) v[i] = a->z[i] - b->z[i];
  for (int i = 0; i < d; i++) c[i] = a->c.c[i] - b->c.c[i];
  return divide(x, v, c, 2, one) && !memcmp(x, K->s, 4 * m1);
}
static double lgtail(double x, double s1, double s2, int N) { double a = s1 / N; return log2(Phi(-(x - a) / sqrt(s2 / N - a * a))); }
static int cmpi(const void *a, const void *b) { return *(int *)a - *(int *)b; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec / 1e3; }
static key K, F[4]; static action a; static seen V[64];

int main(int ac, char **av) {
  setup(atoi(av[1]) - 1); xstart(&TRUE_COINS, 1); xend(&TRUE_COINS); fresh(seed, 32);
  if (ac > 2) {
    int T[100], U[100], W[100]; double t; keygen(&K, seed, 0);
    for (int i = 0; i < 100; i++) {
      t = now(); randomise(&a, K.t); W[i] = (now() - t) / a.tries; act(&a, &K, 0);
      t = now(); for (int j = 0; j < 10; j++) verify(a.kb, a.tau, msg, sig); T[i] = (now() - t) / 10;
      t = now(); for (int j = 0; j < 10; j++) shift(sig, &a, K.t, rp, rl, msg, L0); U[i] = (now() - t) / 10;
    }
    qsort(T, 100, 4, cmpi); qsort(U, 100, 4, cmpi); qsort(W, 100, 4, cmpi);
    printf("set %s: Verify %d us, Shift %d us, a pass of Rand %d us\n", S.name, T[50], U[50], W[50]); return 0;
  }
  printf("set %s: key %d B, rank %d B, table entries %d and %d\n", S.name, kbytes, cbytes, ents, entr);
  int N = 200000, pk = 0, po = 0; xof x; salted(&x, 't');
  for (int i = 0; i < N; i++) {
    sdraw(K.s, &x); pk += keyfilter(K.s, NULL);
    for (int j = 0; j < m; j++) a.r[j] = gdraw(j < m1 ? &G1 : &G2, &x);
    po += okr(a.r);
  }
  printf("pass rates of %d: keys %.4f, randomisers %.4f; grid step %.4f\n", N, (double)pk / N, (double)po / N, pN);
  double lo = 99, up = 0, lam = S.gam * (S.gam + 1) / 2, Sh = pow((double)S.s1 * S.s2, 2);
  for (int i = 0; i < 8; i++) {  // average of the per-challenge bound against the filter's bound
    double lb, s = 0; i64 g[256]; chal c; keygen(&K, seed, 100000 + i); keyfilter(K.s, &lb); ghat(g, K.s);
    for (int j = 0; j < 1 << 17; j++) {
      u8 b[40]; do { xout(&x, b, cbytes); mpz_t r; mpz_init(r); mpz_import(r, cbytes, -1, 1, 0, 0, b); mpz_fdiv_r_2exp(r, r, mpz_sizeinbase(CSIZE, 2));
        int in = mpz_cmp(r, CSIZE) < 0; memset(b, 0, 40); mpz_export(b, NULL, -1, 1, 0, 0, r); mpz_clear(r); if (in) break; } while (1);
      cunrank(&c, b); i64 v = 0;
      for (int e = 0; e < S.k; e++) for (int f = 0; f < e; f++) v += g[c.pos[e] - c.pos[f]] * c.c[c.pos[e]] * c.c[c.pos[f]];
      s += exp(lam * (2 * v + S.k * g[0]) / Sh);
    }
    lb -= log2(s) - 17 + S.gam * log2((double)S.gam / S.M) - (1 + S.gam) * log2(1 + S.gam);
    lo = fmin(lo, lb); up = fmax(up, lb);
  }
  printf("direct average over 2^17 challenges, 8 keys: %.1f to %.1f bits below the filter bound\n", lo, up);
  N = 2000; int ok = 0, ns = 0, mx = 0, rej[7] = {0}, acc[7] = {0}, cnt[7] = {0}, nl = 0;
  double h = 0, tr = 0, kt = 0, s1 = 0, s2 = 0, r1 = 0, n1 = 0, n2 = 0, same = 0, other = 0; i32 prev[NX], cur[NX];
  for (int i = 0; i < N; i++) {
    int out = i % 5 == 4; u32 id = i / 5 * 2 + i % 5 / 2; if (!out) keygen(&K, seed, id);
    if (!act(&a, out ? NULL : &K, id) || !verify(a.kb, a.tau, msg, sig)) continue;
    ok++; h += a.tries; s1 += sl; s2 += (double)sl * sl; n1 += last_norm; n2 += last_norm * last_norm; if (sl > mx) mx = sl;
    if (!out) {
      ns++; tr += trials; kt += K.tries; r1 += rl;
      i32 z[MX], hh[NX], u[NX], r[MX]; chal c; see(V, &K, id); dec(&c, z, hh, u, &CS, sig, S.pad, a.rk);  // the reply gives rk - A r1
      for (int j = 0; j < m1; j++) z[j] -= V->z[j];
      if (divide(r, z, c.c, 13 * S.r1, 0)) {
        amul(cur, r); double s = 0;
        for (int j = 0; j < n; j++) { cur[j] = mq(a.rk[j] - cur[j]); s += pow(cen(mq(cur[j] - prev[j]), q), 2) / n; prev[j] = cur[j]; }
        if (i % 5 == 1) same += s, nl++;
        if (i % 5 == 2) other += s;
      }
    }
    for (int t = 0; t < 7; t++) {
      if (cnt[t] == 50) continue;
      u8 kb[1400], g[BUF], ta[48], ms[48]; memcpy(kb, a.kb, kbytes); memcpy(g, sig, BUF); memcpy(ta, a.tau, 48); memcpy(ms, msg, 48);
      if (t == 0) ms[i % S.lam] ^= 1;
      if (t == 1) ta[i % S.lam] ^= 1;
      if (t == 2 && !shift(g, &a, out ? ZERO : K.t, rp, rl, msg, L0 + 1 + i)) continue;
      if (t == 3) { if (sl == S.pad) continue; g[S.pad - 1] = 1; }
      if (t == 4) { mpz_t r; mpz_init(r); mpz_import(r, cbytes, -1, 1, 0, 0, g); mpz_add(r, r, CSIZE); mpz_export(g, NULL, -1, 1, 0, 0, r); mpz_clear(r); }
      if (t == 5) kb[kbytes - 1] |= 128;
      if (t == 6) {  // the last group plus a multiple of the radix
        int off = n / S.grp * S.gbits - 8 * (kbytes - 8); u64 v, e = 1; memcpy(&v, kb + kbytes - 8, 8);
        for (int j = 0; j < n % S.grp; j++) e *= S.JT;
        if (((v >> off) + e) >> S.lastbits) continue;
        v += e << off; memcpy(kb + kbytes - 8, &v, 8);
      }
      cnt[t]++; rej[t] += !verify(kb, ta, ms, g); NO_REENCODE = 1; acc[t] += verify(kb, ta, ms, g); NO_REENCODE = 0;
    }
  }
  printf("verified %d of %d (%d spends); signature mean %.1f, deviation %.2f, most %d, padded %d; reply mean %.1f\n", ok, N, ns, s1 / ok, sqrt(s2 / ok - s1 * s1 / ok / ok), mx, S.pad, r1 / ns);
  printf("host tries %.1f, device trials %.1f, key tries %.2f\n", h / ok, tr / ns, kt / ns);
  printf("normal fits, log2: norm failure %.1f, overflow %.1f\n", lgtail(S.B, n1, n2, ok), lgtail(S.pad + 0.5, s1, s2, ok));
  printf("rk - A r1 from two replies, root mean square difference: one key %.0f, two keys %.0f\n", sqrt(same / nl), sqrt(other / nl));
  printf("altered inputs (message, tag, state, padding, rank, key bits, key digits): rejected of tried; accepted without re-encoding\n ");
  for (int t = 0; t < 7; t++) printf(" %d/%d;%d", rej[t], cnt[t], acc[t]);
  printf("\n");
  for (int off = 1; off >= 0; off--) {  // four keys, one request repeated with new tags, at most 64 calls
    NO_KEY_IN_NONCE = off; int C[50], w = 0;
    for (int run = 0; run < 50; run++) {
      for (int i = 0; i < 4; i++) keygen(F + i, seed, 4 * run + i);
      fresh(salt, 64); int done = 0, c;
      for (c = 0; c < 64 && done != 15; c++) {
        int id = c % 4; if (c >= 4) for (id = 0; done >> id & 1;) id++;
        fresh(a.theta, S.lam + 34); rl = sign(rp, &trials, seed, 4 * run + id, 1, 0, rnd, a.rho, salt, a.theta, om, msg); see(V + c, F + id, id);
        for (int j = 0; j < c; j++) if (V[j].id == id && V[j].tr == V[c].tr && pair(V + j, V + c, F + id, 0)) done |= 1 << id;
        for (int again = 0; again < 3; again++) for (int i = 0; i <= c; i++) for (int j = 0; j <= c; j++)
          if (done >> V[i].id & 1 && !(done >> V[j].id & 1) && V[i].tr == V[j].tr) {  // a known key gives the nonce of that trial
            i32 v[MX], s[MX]; cmul(v, &V[i].c, F[V[i].id].s, S.l1);
            for (int e = 0; e < m1; e++) v[e] += V[j].z[e] - V[i].z[e];
            if (divide(s, v, V[j].c.c, 2, 0) && !memcmp(s, F[V[j].id].s, 4 * m1)) done |= 1 << V[j].id;
          }
      }
      if (done == 15) C[w++] = c;
    }
    qsort(C, w, 4, cmpi); printf("nonce stream %s key, hash and tag: four keys found in %d of 50 runs", off ? "without" : "with", w);
    if (w) printf(", calls least %d, median %d, most %d", C[0], C[w / 2], C[w - 1]);
    printf("\n");
  }
  keygen(&K, seed, 0);
  for (int mode = 0; mode < 3; mode++) {  // 53-bit table against 24-bit table
    int w = 0;
    for (int i = 0; i < 300; i++) {
      fresh(salt, 64); rl = sign(rp, &trials, seed, 0, 1, 0, rnd, a.rho, salt, a.theta, om, msg); see(V, &K, 0);
      if (mode == 2) fresh(rnd, 32);
      rl = sign(rp, &trials, seed, 0, mode == 1 ? 2 : 1, 1, rnd, a.rho, salt, a.theta, om, msg); see(V + 1, &K, 0);
      w += pair(V, V + 1, &K, 1);
    }
    printf("two sampler tables, %s: key from %d of 300 pairs\n", (const char *[]){"one ver, fixed rnd", "distinct ver", "fresh rnd"}[mode], w);
  }
  for (int off = 1; off >= 0; off--) {  // one key and signature shown for a second note
    NO_TAG_IN_C = off; int w = 0, hon = 0;
    for (int i = 0; i < 20; i++) {
      u8 o2[64], th[82], t2[48], cm[48]; fresh(om, 64); fresh(o2, 64); fresh(th, 82); fresh(a.theta, 82); fresh(salt, 64); fresh(rnd, 32);
      comm(cm, K.ak, om); tag(a.tau, a.theta, 1, cm); comm(cm, K.ak, o2); tag(t2, th, 1, cm); randomise(&a, K.t); sighash(msg, a.rho, a.tau, t2);
      rl = sign(rp, &trials, seed, 0, 1, 0, rnd, a.rho, salt, a.theta, om, msg); hon += shift(sig, &a, K.t, rp, rl, msg, L0) > 0;
      w += relation(&a, t2, K.t, th, o2) && verify(a.kb, t2, msg, sig);
    }
    printf("challenge %s the tag: shown note %d of 20, second note %d of 20\n", off ? "without" : "with", hon, w);
  }
  int no[6] = {0}, yes[6] = {0};  // one check broken at a time; the control relaxes that check
  for (int i = 0; i < 20; i++) {
    i32 y[MX], w[NX], t[NX]; chal c; u8 ak[48], cm[48], ta[48]; act(&a, NULL, 0); salted(&x, 'o');
    do {  // an output whose response has a few large coefficients
      commit(y, w, &x, 0); for (int j = 0; j < 6; j++) y[j * d] = 11 * S.s1;
      fmap(w, y); for (int j = 0; j < n; j++) w[j] = hi(w[j]);
      hchal(&c, w, a.rho, a.tau, msg); rl = reply(rp, &c, y, w, ZERO); S.B *= 2; sl = shift(sig, &a, ZERO, rp, rl, msg, L0); S.B /= 2;
    } while (!sl || last_norm <= S.B);
    no[0] += !verify(a.kb, a.tau, msg, sig); yes[0]++;
    act(&a, &K, 0); a.r[0] += S.Bs; fmap(t, a.r); for (int j = 0; j < n; j++) t[j] = mq(a.rk[j] - t[j]);
    hkey(ak, t); comm(cm, ak, om); tag(ta, a.theta, 1, cm);
    NO_RANGE = 1; no[1] += !relation(&a, ta, t, a.theta, om); NO_RANGE = 0; S.Bs *= 4; yes[1] += relation(&a, ta, t, a.theta, om); S.Bs /= 4;
    a.r[0] -= S.Bs; yes[2] += relation(&a, a.tau, K.t, a.theta, om); a.r[m1 + i]++; no[2] += okr(a.r) && !relation(&a, a.tau, K.t, a.theta, om); a.r[m1 + i]--;
    yes[3] += relation(&a, a.tau, K.t, a.theta, om); a.tau[i] ^= 1; no[3] += !relation(&a, a.tau, K.t, a.theta, om);
    // A long r whose g vanishes modulo the prime of the transform, P = 29490265^2 + 16007004^2
    memset(a.r, 0, sizeof a.r); a.r[i] = 29490265; a.r[d + i] = 16007004; fmap(t, a.r); for (int j = 0; j < n; j++) t[j] = mq(a.rk[j] - t[j]);
    hkey(ak, t); comm(cm, ak, om); tag(ta, a.theta, 1, cm);
    no[4] += !relation(&a, ta, t, a.theta, om); NO_RANGE = 1; yes[4] += relation(&a, ta, t, a.theta, om); NO_RANGE = 0;
    // Another key with the packed bytes of K.t: a 20th bit of one coordinate falls on a set bit of the next
    int j = 8 * i; while (!(K.t[j + 1] & 1)) j++;
    memcpy(t, K.t, sizeof t); t[j] |= 1 << 19; randomise(&a, t); comm(cm, K.ak, om); tag(ta, a.theta, 1, cm);
    no[5] += !relation(&a, ta, t, a.theta, om); NO_RANGE = 1; yes[5] += relation(&a, ta, t, a.theta, om); NO_RANGE = 0;
  }
  printf("one check broken (norm of the signature; test on r, equation, tag, range of r, range of t in the relation): rejected of 20; control accepted\n ");
  for (int t = 0; t < 6; t++) printf(" %d;%d", no[t], yes[t]);
  printf("\n");
}
