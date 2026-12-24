/* Many attempts of Rime's signers, for _rime_model.py. A share is the integer vector of section 4 of specs/rime.md, and
   the exponent is that of Accept in section 9. Rounded normal values stand for Sample, uniform challenges of weight 49
   for the picks, one uniform coin for the 64 coins, and a uniform error for the rounding to cells. Messages, pads, masks,
   Filter, Steer with its offset and Combine are left out. */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t i64; typedef uint32_t u32; typedef int32_t i32; typedef int16_t i16;
/* sd1 and sd2 are the deviations that the sampler draws. The test takes the variances 32 V and wide V, and wide is 1 in the specification. */
typedef struct { double L, sd1, sd2, Z, lnMZ, cell, ceiling, phi, wide; } Row;
typedef struct { u32 a[16], b[16], c[16], d[16]; u64 s; } Rng;
typedef struct { int pos[49], neg[49]; } Ball;
typedef struct { i16 e[11][1024]; i64 gram[512]; } Share;
typedef i32 Vec[11][256];
typedef i16 Shift[11][256];
typedef i16 Lanes16 __attribute__((vector_size(64), aligned(2), may_alias));
typedef i32 Lanes32 __attribute__((vector_size(64), aligned(4), may_alias));
enum { TWO_COPIES = -2, OPEN, TRUE_TEST, NO_TEST, FACTOR_4, COIN_TWICE };
enum { RESPOND = 1, EXCUSE, ABSTAIN };

static u64 word(Rng *r) { u64 z = r->s += 0x9E3779B97F4A7C15; z = (z ^ z >> 30) * 0xBF58476D1CE4E5B9; z = (z ^ z >> 27) * 0x94D049BB133111EB; return z ^ z >> 31; }
static double unit(Rng *r) { return ((word(r) >> 11) + 0.5) / 9007199254740992.0; }
static void start(Rng *r, u64 seed) { r->s = seed << 32; for (int i = 0; i < 16; i++) { r->a[i] = word(r); r->b[i] = word(r); r->c[i] = word(r); r->d[i] = word(r) | 1; } }
static void words(Rng *r, u32 *out) {   /* 256 words from 16 lanes of xoshiro128++ */
  for (int k = 0; k < 16; k++) for (int i = 0; i < 16; i++) {
    u32 x = r->a[i] + r->d[i], t = r->b[i] << 9;
    out[16 * k + i] = (x << 7 | x >> 25) + r->a[i];
    r->c[i] ^= r->a[i]; r->d[i] ^= r->b[i]; r->b[i] ^= r->c[i]; r->a[i] ^= r->d[i]; r->c[i] ^= t; r->d[i] = r->d[i] << 11 | r->d[i] >> 21;
  }
}

/* Normal values by the ziggurat method of Marsaglia and Tsang: STRIPS pieces of equal area cover the bell exp(-x^2/2) for x > 0.
   Strip k > 0 is the box of width edge[k] between the heights high[k] and high[k+1], where high[k] = bell(edge[k]) and the edges fall to 0.
   Strip 0 is all of the area under the height high[1]: a box out to edge[1], then the tail. edge[0] is the width of a box with its area. */
enum { STRIPS = 1024 }; static double edge[STRIPS + 1], high[STRIPS + 1];
static u64 cell[STRIPS];   /* the double edge[k] / 2^31, whose last 16 bits give way to the share edge[k+1] / edge[k] in units of 2^-15, rounded down */
static double bell(double x) { return exp(-x * x / 2); }
void tables(void) {   /* Bisect on edge[1] until the last strip closes at the peak. Strips that are too large pass the peak early. */
  for (double lo = 1, hi = 9, t; t = (lo + hi) / 2, lo < t && t < hi;) {
    double area = t * bell(t) + sqrt(2 * atan(1)) * erfc(t / sqrt(2));
    edge[0] = area / bell(t); edge[1] = t; high[1] = bell(t);
    for (int k = 1; k < STRIPS; k++) { high[k + 1] = high[k] + area / edge[k]; edge[k + 1] = sqrt(fmax(-2 * log(high[k + 1]), 0)); }
    if (high[STRIPS] > 1) lo = t; else hi = t;
  }
  edge[STRIPS] = 0; high[STRIPS] = 1;
  for (int k = 0; k < STRIPS; k++) { double step = edge[k] * 0x1p-31; memcpy(cell + k, &step, 8); cell[k] = cell[k] >> 16 << 16 | (u64)(32768 * edge[k + 1] / edge[k]); }
}
static double settle(Rng *r, int k, u32 u) {   /* starts from the point u of strip k, and draws afresh after a rejection */
  for (;; u = word(r), k = word(r) % STRIPS) {
    double x = (i32)(u | 1) * 0x1p-31 * edge[k], y;   /* uniform across strip k and its mirror image */
    if (fabs(x) < edge[k + 1] || (k && high[k] + unit(r) * (high[k + 1] - high[k]) < bell(x))) return x;   /* inside edge[k+1] the whole column is under the bell */
    if (k) continue;
    do y = sqrt(edge[1] * edge[1] - 2 * log(unit(r))); while (unit(r) * y > edge[1]);   /* tail: propose from y bell(y), keep edge[1] / y */
    return copysign(y, x);
  } }
static double normal(Rng *r, u32 u) { return settle(r, word(r) % STRIPS, u); }
static i32 nearest(double x) { return x + 0x1.8p52 - 0x1.8p52; }   /* the sum has no fraction bits */
static void nonce(Rng *r, const Row *w, Vec y) {   /* takes every point as it falls, then settles the 0.4 % that lie beyond the share in their cell */
  u32 u[256], k[256]; u64 c[256]; char open[256];
  for (int l = 0; l < 11; l++) {
    double sd = l < 5 ? w->sd1 : w->sd2; int shift = l % 3 * 10; words(r, u); if (!shift) words(r, k);   /* a word of k names three strips */
    for (int i = 0; i < 256; i++) c[i] = cell[k[i] >> shift & (STRIPS - 1)];
    for (int i = 0; i < 256; i++) { i32 p = u[i] | 1; double step; memcpy(&step, c + i, 8); y[l][i] = nearest(sd * step * p); open[i] = abs(p) >= (i32)(c[i] << 16); }
    for (char *p = open; (p = memchr(p, 1, open + 256 - p)); p++) y[l][p - open] = nearest(sd * settle(r, k[p - open] >> shift & (STRIPS - 1), u[p - open]));
  }
}
static void cells(Rng *r, const Row *w, Vec e) {   /* the error of an opened commitment, on the second part */
  u32 u[256];
  for (int l = 5; l < 11; l++) { words(r, u); for (int i = 0; i < 256; i++) e[l][i] = (i32)((u64)u[i] * (u32)(2 * w->cell + 1) >> 32) - (i32)w->cell; }
}
static void ball(Rng *r, Ball *c) {
  u64 used[4] = {0}, signs = word(r);
  for (int n = 0; n < 49;) { u64 x = word(r);
    for (int k = 0; k < 8 && n < 49; k++, x >>= 8) { int j = x & 255; if (!(used[j >> 6] >> (j & 63) & 1)) { used[j >> 6] |= 1ULL << (j & 63); c->pos[n] = j; c->neg[n] = signs >> n & 1; n++; } } }
}

static void load(Share *s, const i16 *x) {   /* gram is the autocorrelation, with the weights 1 and 2 of the two parts */
  memset(s->gram, 0, sizeof s->gram);
  for (int l = 0; l < 11; l++) {
    for (int i = 0; i < 256; i++) { s->e[l][i] = s->e[l][768 + i] = -x[256 * l + i]; s->e[l][256 + i] = s->e[l][512 + i] = x[256 * l + i]; }
    for (int d = -255; d < 256; d++) for (int i = 0; i < 256; i++) s->gram[256 + d] += (l < 5 ? 1 : 2) * s->e[l][256 + i] * (d >= 0 ? s->e[l][256 + i - d] : s->e[l][512 + i - d]);
  }
}
static void product(const Share *s, const Ball *c, Shift W) {
  for (int l = 0; l < 11; l++) { Lanes16 t[8] = {0};
    for (int a = 0; a < 49; a++) { const Lanes16 *e = (void *)(s->e[l] + 256 - c->pos[a] + 512 * c->neg[a]); for (int i = 0; i < 8; i++) t[i] += e[i]; }
    memcpy(W[l], t, sizeof t); }
}
static void back(const Ball *c, const Vec o, int from, int to, i64 *acc) {   /* adds the conjugate of c times these polynomials of o */
  for (int l = from; l < to; l++) { i32 f[768]; Lanes32 t[16] = {0};
    for (int i = 0; i < 256; i++) { f[i] = f[512 + i] = o[l][i]; f[256 + i] = -o[l][i]; }
    for (int a = 0; a < 49; a++) { const Lanes32 *e = (void *)(f + c->pos[a] + 256 * c->neg[a]); for (int i = 0; i < 16; i++) t[i] += e[i]; }
    memcpy(f, t, sizeof t); for (int i = 0; i < 256; i++) acc[256 * l + i] += f[i]; }
}
static i64 dot(const Vec y, const Shift W, int a, int b) { i64 t = 0; for (int l = a; l < b; l++) for (int i = 0; i < 256; i++) t += (i64)y[l][i] * W[l][i]; return t; }
static i64 both(const Shift U, const Shift W, int a, int b) { i64 t = 0; for (int l = a; l < b; l++) { i32 x = 0; for (int i = 0; i < 256; i++) { x = U[l][i] * W[l][i]; t += x; } } return t; }
static double length(const Row *w, const Shift W) { return both(W, W, 0, 5) + 2 * both(W, W, 5, 11) / w->wide; }
static double exponent(const Row *w, double one, double two, double Q, int factor) { return 2 * w->L * (one + factor * two / w->wide) + Q + w->lnMZ; }
static double chance(const Row *w, double one, double two, double Q, int factor) { return fmin(1, exp(-exponent(w, one, two, Q, factor) / w->Z)); }
static int passes(Rng *r, const Row *w, int rule, double one, double two, double Q) {
  double a = chance(w, one, two, Q, rule == FACTOR_4 ? 4 : 8);
  return rule == NO_TEST || unit(r) < a || (rule == COIN_TWICE && unit(r) < a);
}
static void seen(const Row *w, const Vec y, const Shift W, const Vec e, Vec o, int add) {   /* L times the response, in both parts */
  for (int l = 0; l < 11; l++) for (int i = 0; i < 256; i++) o[l][i] = add * o[l][i] + (i32)w->L * (y[l][i] + (l < 5 ? 0 : e[l][i])) + (l < 5 ? W[l][i] : W[l][i] / 4);
}

/* On a nonce that stays, the exponent follows from u = conj(shat) ybar and from gram. This way takes wide = 1. */
static void reading(const Share *s, const Vec y, i64 *u) {
  memset(u, 0, 256 * sizeof *u);
  for (int l = 0; l < 11; l++) for (int j = 0; j < 256; j++) { i64 t = 0; for (int i = 0; i < 256; i++) t += (i64)y[l][i] * s->e[l][256 + i - j]; u[j] += (l < 5 ? 1 : 8) * t; }
}
static i64 short_exponent(const Share *s, const Row *w, const i64 *u, const Ball *c) {
  i64 t = 0, Q = 0;
  for (int a = 0; a < 49; a++) { i64 x = 0; t += c->neg[a] ? -u[c->pos[a]] : u[c->pos[a]];
    for (int b = 0; b < a; b++) { i64 g = s->gram[256 + c->pos[a] - c->pos[b]]; x += c->neg[b] ? -g : g; }
    Q += c->neg[a] ? -x : x; }
  return 2 * (i64)w->L * t + 2 * Q + 49 * s->gram[256];
}
static int flag(Rng *r, const Share *s, const Row *w, const i64 *u, const Ball *c) { return unit(r) < exp(-(short_exponent(s, w, u, c) + w->lnMZ) / w->Z); }
static void tally(const Ball *c, i64 *sum) { for (int a = 0; a < 49; a++) sum[c->pos[a]] += 1 - 2 * c->neg[a]; }

/* Both ways to the exponent, and the chance that the test reads, for a comparison with the reference. */
void exponents(const i16 *x, const Row *w, const i32 *y, const i32 *c, double *out) {
  { int m = 0; for (int j = 0; j < 256; j++) m += !!c[j]; if (m != 49) abort(); }
  Share *s = malloc(sizeof *s); Ball b; Shift W; i64 u[256]; int n = 0;
  for (int j = 0; j < 256; j++) if (c[j]) { b.pos[n] = j; b.neg[n++] = c[j] < 0; }
  load(s, x); product(s, &b, W); reading(s, (void *)y, u);
  double one = dot((void *)y, W, 0, 5), two = dot((void *)y, W, 5, 11), Q = length(w, W);
  out[0] = exponent(w, one, two, Q, 8); out[1] = short_exponent(s, w, u, &b) + w->lnMZ; out[2] = chance(w, one, two, Q, 8);
  free(s);
}

/* The three-way rule of the open form, on values in [0, 1) for its two coins and a normal value for its blur. */
int outcome(const Row *w, double E, double Q, double blur, double U, double R) {
  double room = w->ceiling - Q, a = fmin(1, exp(-E / w->Z)), blurred = fmin(1, exp(-(E + room + sqrt(2 * fmax(room, 0) * w->Z) * blur) / w->Z));
  if (U < w->phi) return w->phi * R <= blurred ? RESPOND : ABSTAIN;
  return (1 - w->phi) * R <= (a >= w->phi ? a - fmin(w->phi, blurred) : fmax(blurred - w->phi, 0)) ? RESPOND : EXCUSE;
}

/* For a judge who knows the share. Each case gives a count, the sum of <what shows, shift> and that of <shift, shift>, on
   the second part. A narrower nonce is the same draw times a factor. Cases 14 and 15 sum an opened coin. */
void slopes(u64 seed, long n, const i16 *x, const Row *w, double (*out)[3]) {
  Rng r; Share *s = malloc(sizeof *s); Ball c, d; Vec y, e; Shift W, X;
  start(&r, seed); load(s, x);
#define ADD(k, num, den) (out[k][0]++, out[k][1] += (num), out[k][2] += (den))
  for (long t = 0; t < n; t++) {
    ball(&r, &c); ball(&r, &d); nonce(&r, w, y); cells(&r, w, e); product(s, &c, W); product(s, &d, X);
    double one = dot(y, W, 0, 5), two = dot(y, W, 5, 11), Q = length(w, W), vv = both(W, W, 5, 11) / 16.0, ew = dot(e, W, 5, 11), L = w->L / 4;
    double other = dot(y, X, 5, 11), xx = both(X, X, 5, 11) / 16.0, on_other = L * (other + dot(e, X, 5, 11)) + both(W, X, 5, 11) / 16.0;
    for (int rule = TRUE_TEST; rule <= COIN_TWICE; rule++) if (passes(&r, w, rule, one, two, Q)) ADD(rule, L * (two + ew) + vv, vv);
    for (int k = 0; k < 2; k++) { double f = sqrt(k ? 0.75 : 0.9); if (passes(&r, w, TRUE_TEST, f * one, f * two, Q)) ADD(4 + k, L * (f * two + ew) + vv, vv); }
    double coin = unit(&r); int first = coin < chance(w, one, two, Q, 8), second = passes(&r, w, TRUE_TEST, dot(y, X, 0, 5), other, length(w, X));
    if (first) ADD(second ? 6 : 7, on_other, xx);
    if (first && second) ADD(8, L * (two + ew) + vv, vv);
    ADD(first ? 9 : 10, L * two, vv);
    if (!first) ADD(14, coin, coin * coin);
    int again = passes(&r, w, TRUE_TEST, one, two, Q);   /* a copy with a coin of its own */
    if (first || again) ADD(first && again ? 16 : 17, L * (two + ew) + vv, vv);
    if (w->phi > 0) { double U = unit(&r), R = unit(&r), g = normal(&r, word(&r)); int k = outcome(w, exponent(w, one, two, Q, 8), Q, g, U, R);
      if (k == RESPOND) { ADD(11, L * (two + ew) + vv, vv); ADD(U < w->phi ? 12 : 13, L * (two + ew) + vv, vv); }
      if (k == EXCUSE) ADD(15, U, U * U); }
  }
  free(s);
}

/* The same for the sum over T signers. Each signer draws on one challenge until its test passes. x holds the T shares and
   their sum. The cases are the true test, no test, the factor 4 and a variance that is a quarter low, on both parts. */
void sums(u64 seed, long n, int T, const i16 *x, const Row *w, double (*out)[5]) {
  Rng r; Share *s = malloc((T + 1) * sizeof *s); Ball c; Vec y, e; Shift W, X;
  start(&r, seed); for (int i = 0; i <= T; i++) load(s + i, x + 2816 * i);
  for (long t = 0; t < n; t++) {
    ball(&r, &c); product(s + T, &c, X);
    double v1 = both(X, X, 0, 5), v2 = both(X, X, 5, 11) / 16.0;
    for (int k = 0; k < 4; k++) out[k][0]++, out[k][1] += v1, out[k][2] += v1, out[k][3] += v2, out[k][4] += v2;
    for (int i = 0; i < T; i++) {
      product(s + i, &c, W); cells(&r, w, e);
      double Q = length(w, W), ex = dot(e, X, 5, 11);
      for (int left = 15; left;) {
        nonce(&r, w, y);
        double one = dot(y, W, 0, 5), two = dot(y, W, 5, 11), a = dot(y, X, 0, 5), b = dot(y, X, 5, 11);
        for (int k = 0; k < 4; k++) { double f = k == 3 ? sqrt(0.75) : 1;
          if (left >> k & 1 && passes(&r, w, k % 3, f * one, f * two, Q)) left ^= 1 << k, out[k][1] += w->L * f * a, out[k][3] += w->L / 4 * (f * b + ex); }
      }
    }
  }
  free(s);
}

/* What T - 1 corrupt signers sum beside one honest signer: conj(c) times L o over its responses, under each listed rule.
   In the open form responses go to sum 0 or 1 by the side of the committed coin. With two copies that draw a coin each, they go
   to sum 0 if both pass and to sum 1 if one passes, and sum 2 is the control with one coin. */
void lone(u64 seed, long n, const i16 *x, const Row *w, int rules, const i32 *rule, i64 (*acc)[2816], i64 *count) {
  Rng r; Share *s = malloc(sizeof *s); Ball c; Vec y, e, o; Shift W;
  start(&r, seed); load(s, x);
  for (long t = 0; t < n; t++) {
    ball(&r, &c); nonce(&r, w, y); product(s, &c, W);
    double one = dot(y, W, 0, 5), two = dot(y, W, 5, 11), Q = length(w, W); int to = 0;
    if (rule[0] == OPEN) { double U = unit(&r), R = unit(&r), g = normal(&r, word(&r)); if (outcome(w, exponent(w, one, two, Q, 8), Q, g, U, R) == RESPOND) to = U < w->phi ? 1 : 2; }
    else if (rule[0] == TWO_COPIES) { int a = passes(&r, w, TRUE_TEST, one, two, Q), b = passes(&r, w, TRUE_TEST, one, two, Q); to = (a && b) | (a != b) << 1 | a << 2; }
    else for (int k = 0; k < rules; k++) to |= passes(&r, w, rule[k], one, two, Q) << k;
    if (!to) continue;
    i64 one_sum[2816] = {0};
    cells(&r, w, e); seen(w, y, W, e, o, 0); back(&c, o, 5, 11, one_sum);
    for (int k = 0; k < rules; k++) if (to >> k & 1) { count[k]++; for (int i = 1280; i < 2816; i++) acc[k][i] += one_sum[i]; }
  }
  free(s);
}

/* With no corrupt signer: conj(c) times L times the sum over T signers, on n challenges. Each signer draws on one challenge until its
   test passes. The first part is what a signature shows, and the second what the coordinator forms. */
void joint(u64 seed, long n, int T, const i16 *x, const Row *w, int rule, int part, i64 *acc) {
  Rng r; Share *s = malloc(T * sizeof *s); Ball c; Vec y, e, o; Shift W;
  start(&r, seed); for (int i = 0; i < T; i++) load(s + i, x + 2816 * i);
  for (long t = 0; t < n; t++) {
    ball(&r, &c);
    for (int i = 0; i < T; i++) {
      product(s + i, &c, W); double Q = length(w, W);
      do nonce(&r, w, y); while (!passes(&r, w, rule, dot(y, W, 0, 5), dot(y, W, 5, 11), Q));
      cells(&r, w, e); seen(w, y, W, e, o, i > 0);
    }
    back(&c, o, part == 1 ? 0 : 5, part == 1 ? 5 : 11, acc);
  }
  free(s);
}

/* Signer 0 tests K nonces in each session. They stay (Y, with the errors E of their cells), or are fresh if Y is null. If
   good is set, signer 1 takes part on fresh nonces, and the sum of both responses shows where both pass. The sums are those
   of the coordinator: for each attempt the challenges, those with a flag and those with a release, and what showed. */
void reused(u64 seed, long sessions, int K, const i16 *x, const Row *w, const i32 *Y, const i32 *E, int good,
            i64 (*all)[256], i64 (*flagged)[256], i64 *flags, i64 (*released)[256], i64 (*shown)[2816], i64 *releases, i64 *acc) {
  Rng r; Share *s = malloc(2 * sizeof *s); Ball c; Vec y, z, e, f, o; Shift W; i64 (*u)[256] = malloc(K * sizeof *u);
  start(&r, seed); load(s, x); load(s + 1, x + 2816);
  for (int k = 0; Y && k < K; k++) reading(s, (void *)(Y + 2816 * k), u[k]);
  for (long t = 0; t < sessions; t++) for (int k = 0; k < K; k++) {
    ball(&r, &c); tally(&c, all[k]);
    if (!Y) { nonce(&r, w, y); product(s, &c, W); }
    if (!(Y ? flag(&r, s, w, u[k], &c) : passes(&r, w, TRUE_TEST, dot(y, W, 0, 5), dot(y, W, 5, 11), length(w, W)))) continue;
    flags[k]++; tally(&c, flagged[k]);
    if (!good) continue;
    Shift X; nonce(&r, w, z); product(s + 1, &c, X);
    if (!passes(&r, w, TRUE_TEST, dot(z, X, 0, 5), dot(z, X, 5, 11), length(w, X))) continue;
    if (Y) product(s, &c, W); else cells(&r, w, e);
    cells(&r, w, f); seen(w, z, X, f, o, 0); seen(w, Y ? (void *)(Y + 2816 * k) : y, W, Y ? (void *)(E + 2816 * k) : e, o, 1);
    releases[k]++; tally(&c, released[k]); back(&c, o, 0, 11, acc);
    for (int i = 0; i < 2816; i++) shown[k][i] += o[i >> 8][i & 255];
  }
  free(s); free(u);
}

/* Each of n nonces of signer 0 is released once, in a sum with signer 1, and then tested on m further challenges. If same is 0,
   each of these tests runs on a fresh nonce. */
void once(u64 seed, long n, long m, int same, const i16 *x, const Row *w, i32 (*shown)[2816], i64 (*all)[256], i64 (*flagged)[256], i64 *flags) {
  Rng r; Share *s = malloc(2 * sizeof *s); Ball c; Vec y, z, e, o; Shift W, X; i64 u[256];
  start(&r, seed); load(s, x); load(s + 1, x + 2816);
  for (long k = 0; k < n; k++) {
    do { ball(&r, &c); nonce(&r, w, y); nonce(&r, w, z); product(s, &c, W); product(s + 1, &c, X); }
    while (!passes(&r, w, TRUE_TEST, dot(y, W, 0, 5), dot(y, W, 5, 11), length(w, W)) || !passes(&r, w, TRUE_TEST, dot(z, X, 0, 5), dot(z, X, 5, 11), length(w, X)));
    cells(&r, w, e); seen(w, y, W, e, o, 0); cells(&r, w, e); seen(w, z, X, e, o, 1); memcpy(shown[k], o, sizeof o);
    reading(s, y, u);
    for (long t = 0; t < m; t++) {
      ball(&r, &c); tally(&c, all[k]);
      if (!same) { nonce(&r, w, y); product(s, &c, W); }
      if (same ? flag(&r, s, w, u, &c) : passes(&r, w, TRUE_TEST, dot(y, W, 0, 5), dot(y, W, 5, 11), length(w, W))) flags[k]++, tally(&c, flagged[k]);
    }
  }
  free(s);
}

void draw(u64 seed, int K, const Row *w, i32 *Y, i32 *E) { Rng r; start(&r, seed); for (int k = 0; k < K; k++) { nonce(&r, w, (void *)(Y + 2816 * k)); cells(&r, w, (void *)(E + 2816 * k)); } }

/* Solves n equations modulo q in place. The last column holds the right side and then the solution. Gives 0 if singular. */
int solve(int n, double *a) {
  const double q = 8380417; int m = n + 1;
  for (int k = 0; k < n; k++) {
    int p = k; while (p < n && a[p * m + k] == 0) p++;
    if (p == n) return 0;
    for (int j = k; j < m; j++) { double t = a[k * m + j]; a[k * m + j] = a[p * m + j]; a[p * m + j] = t; }
    i64 inv = 1, b = ((i64)a[k * m + k] + 8380417) % 8380417;
    for (int e = 8380415; e; e >>= 1, b = b * b % 8380417) if (e & 1) inv = inv * b % 8380417;
    for (int j = k; j < m; j++) { double t = a[k * m + j] * inv; a[k * m + j] = t - q * rint(t / q); }
    for (int i = k + 1; i < n; i++) { double f = a[i * m + k], *row = a + i * m; const double *top = a + k * m;
      for (int j = k; j < m; j++) { double t = row[j] - f * top[j]; row[j] = t - q * rint(t * (1 / q)); } }
  }
  for (int k = n - 1; k >= 0; k--) for (int i = 0; i < k; i++) { double t = a[i * m + n] - a[i * m + k] * a[k * m + n]; a[i * m + n] = t - q * rint(t / q); }
  return 1;
}
