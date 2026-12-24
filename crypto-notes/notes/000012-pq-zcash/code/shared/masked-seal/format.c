// The numbers of a format, the cap on grinding, and the parameter test of Lemma 3 in integers.
#include "seal.h"
void format_fill(Format *f, int id, int n, int X, int hb, int positions, int nlv, const u32 lv[][7]) {
  memset(f, 0, sizeof *f);
  f->id = id; f->n = n; f->X = X; f->hb = hb; f->nlv = nlv; f->LN = lg(n); f->jj = f->LN < 7 ? 7 - f->LN : 0;
  f->NU = (positions + (32 << hb) - 1) >> (5 + hb); f->PB = lg((u64)f->NU << (5 + hb));
  int g = hb - 2 - f->jj; f->MU = (11 >> g) + 2; f->blk = n < 128 ? 1 : n / 128; f->ub = 13 + hb - f->jj;
  u64 kb = (u64)(f->blk * f->NU + f->MU) << g; int lk = (lg(kb) - 1 > 8 ? lg(kb) - 1 : 8) + 5, sh = 0;
  for (int l = 1; l < nlv; l++) sh += lv[l][0];
  u64 k = ((kb * 256 + (1ull << sh) - 1) >> sh) << sh;
  for (int l = 0; l < nlv; l++) {
    if (l) lk -= lv[l][0], k >>= lv[l][0];
    f->lv[l] = (Level){lv[l][0] + (l ? 0 : 7), lk + 4, lv[l][5], lv[l][2], lv[l][3], lv[l][4], lv[l][6] ? lv[l][6] - 1 : 0, (u64)lv[l][1] << lk, k};
  }
}
static int col_words(const Format *f, int l) { return l ? 1 << f->lv[l].R : 33; }
static int col_calls(const Format *f, int l) { return (2 * col_words(f, l) - 1) / 11 + 1; }
u64 grind_budget(const Format *f) {
  u64 s = 0;
  for (int l = 0; l < f->nlv; l++) { const Level *q = f->lv + l; s += (col_calls(f, l) + 1) * q->N + (1ull << q->gq) + ((u64)(q->R + 1) << (q->gf + f->X)); }
  return 3 * s;
}

typedef struct { int n; u64 w[400]; } Big;
static void b_set(Big *a, u64 x) { a->n = 1; a->w[0] = x; }
static void b_mul(Big *a, u64 x) { u128 c = 0; for (int i = 0; i < a->n; i++) { c += (u128)a->w[i] * x; a->w[i] = c; c >>= 64; } if (c) { if (a->n == 400) abort(); a->w[a->n++] = c; } }
static void b_pow(Big *a, u64 x, int e) { while (e-- > 0) b_mul(a, x); }
static void b_shl(Big *a, int s) { for (; s >= 32; s -= 32) b_mul(a, 1ull << 32); b_mul(a, 1ull << s); }
static void b_add(Big *a, const Big *b) { u128 c = 0; for (int i = 0; i < a->n || i < b->n || c; i++) { if (i == 400) abort(); c += (u128)(i < a->n ? a->w[i] : 0) + (i < b->n ? b->w[i] : 0); a->w[i] = c; c >>= 64; if (i >= a->n) a->n = i + 1; } }
static int b_le(const Big *a, const Big *b) { for (int i = (a->n > b->n ? a->n : b->n) - 1; i >= 0; i--) { u64 x = i < a->n ? a->w[i] : 0, y = i < b->n ? b->w[i] : 0; if (x != y) return x < y; } return 1; }
// ((A - 1)(1/N + 2^-64))^t, plus 1/q if extra, is at most 2^(gq - 128 - X)
static int points_ok(u64 A, const Level *q, int X, int extra) {
  Big a, b, c; b_set(&a, 1); b_set(&b, 1);
  for (int i = 0; i < q->t; i++) { b_mul(&a, A - 1); c = a; b_mul(&c, q->N); b_shl(&a, 64); b_add(&a, &c); b_mul(&b, q->N); b_shl(&b, 64); }
  b_shl(&a, 128); if (extra) b_add(&a, &b);
  b_shl(&a, 128 + X); b_shl(&b, 128 + q->gq); return b_le(&a, &b);
}
// advice: a, j, D, L, u at a sampled level, and A at the last
int level_test(const Format *f, int l, const u64 ad[5]) {
  const Level *q = f->lv + l; u64 N = q->N, k = q->k, a = ad[0]; int R = q->R; Big x, y;
  if (N >> 32 || k < 2 || k >= N || k > 1ull << q->nv || q->t < 1 || q->t > 96 || q->gq > 24 || q->gf + f->X > 24 || q->nv > 24 || N % 64 || a >> 32) return 0;
  if (l ? R != 4 && R != 5 : R != 8) return 0;
  if (l == f->nlv - 1) {
    u64 r = q->r0; int folds = 7; for (int i = 1; i <= l; i++) folds += f->lv[i].R;
    if (q->np || r >= 64 || k + r >= 512 || k + 3 * r >= a || a > N || folds < f->ub || folds > f->ub + 6 || !points_ok(a, q, f->X, 0)) return 0;
    b_set(&x, 1); b_set(&y, 1); b_shl(&x, R * (r + 1) + 128); b_shl(&y, q->gf + 128 * (r + 1));   // both sides times (k + 2r + 1)! (k + r)!
    for (u64 i = 0; i < k + 2 * r + 1; i++) b_mul(&x, N - i);
    for (u64 i = 0; i < k + r; i++) b_mul(&y, a - r - 1 - i);
    for (u64 i = k + r + 1; i <= k + 2 * r + 1; i++) b_mul(&y, i);
    return b_le(&x, &y);
  }
  u64 j = ad[1], D = ad[2], L = ad[3], u = ad[4]; int tau = R + 3;
  if ((j | D | L | u) >> 32 || q->np != tau + (l ? 0 : 3) || !D || !u || k + (R + 1) * j > a || a > N) return 0;
  if ((u128)N * a + (u128)L * N * (k - 1) >= (u128)(L + 1) * a * a) return 0;
  b_set(&x, 1); b_pow(&x, L, 3); b_pow(&x, R + q->nv - 1, tau); b_set(&y, 1); b_pow(&y, u, R); b_pow(&y, D, 3);
  if (!b_le(&x, &y) || x.n > 2) return 0;
  if (N + (u128)(D + 1 + u + R + (l ? 0 : 2)) * (j + 1) > (u128)(j + 1) << q->gf) return 0;
  return points_ok(a + (R - 1) * j, q, f->X, 1);
}
