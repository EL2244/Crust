// Steps 1 to 9.
static NOINLINE void step1(void) { F *R = BIG, *w = R + 3 * KP, g[3]; u8 *ix = (u8 *)(w + 64); u64 *v = (u64 *)A->t; u32 d[8];
  copy(g, V.st, 24); for (u32 e = 1; e < 3; e++) { sibling(d, e); copy(g + e, d, 24); }
  for (u32 e = 0; e < 3; e++) { F p = g[e]; for (u32 j = 11; j--;) { mul(&p, &p, g + e); for (u32 i = 0; i < 3; i++) { w[3 * j + i] = p; times_nu(w + 3 * j + i, 2 * i); } }
    weights(U, w, 32); copy(ix + 1152 * e, U->ix, 1152); }
  for (u32 c = 0; c < KP; c++) { const u32 *row = (const u32 *)rows(v, (u32 *)(v + 32), c); const F *x = (F *)extras(v + 32, c, 2);
    for (u32 e = 0; e < 3; e++) fm(R + KP * e + c, x, g + e, x + 1 + e);
    for (u32 h = 0; h < 2; h++) { for (u32 l = 0; l < 32; l++) U->words[l] = row[2 * l + h];
      sums(U->tab, U->words, 6); for (u32 e = 0; e < 3; e++) { clear(U->out); pick(U->out, ix + 1152 * e, U->tab, 6); join(R + KP * e + c, U->out, h); } } }
  ask(V.tau, R, 3 * KP); for (u32 b = 1; b < 8; b++) fsq(V.tau + b, V.tau + b - 1, 1); }
// ---- Step 2. A and B are multilinear, so over four variables their product is fixed by its values on {0, 1, infinity}^4, where it is an AND of words.
// The first four rounds read the 81 values over h, summed over the rest. The last four read those over (call, j), evaluated at the first four challenges,
// except that the leading coefficient of the last round comes from the vectors a and b themselves.
struct two { F G[81], w[128]; u32 grid[2][81]; };
#define AB ((u32 (*)[6][256])A->big)
#define VEC (BIG + 512)
static void last(F *g2);
static void sides(u32 (*ab)[6][256]) { slot *x = A->x; clear64(ab, 192);
  for (u32 y = 0; y < 256; y++) { u32 h = y & 15, j = y >> 6; if (h - 1 > 13) continue;
    u32 *o = x[y & 63], *p = o - 32, *s = x[y & 48], a = p[prev(h, j, 0)], c = p[prev(h, j, 1)], b = p[prev(h, j, 2)], d = p[prev(h, j, 3)], t1 = o[j], a1 = o[4 + j], c1 = o[8 + j], t2 = o[12 + j], m = 0x7fffffff;
    u32 w[6][3] = {{t1, a, b}, {t2, a1, ROR(b ^ c1, 12)}, {a1, t1, s[sched(h, j, 0)]}, {o[16 + j], t2, s[sched(h, j, 1)]}, {c1, c, ROR(d ^ a1, 16)}, {o[20 + j], c1, o[28 + j]}};
    for (u32 i = 0; i < 6; i++) { ab[0][i][y] = (w[i][0] ^ w[i][2]) & m; ab[1][i][y] = (w[i][0] ^ w[i][1]) & m; } } }
static u32 corners(u8 *l, u32 m) { u32 n = 1; l[0] = 0; for (u32 b = 1; b < 16; b *= 2, m /= 3) { if (m % 3 == 1) for (u32 i = 0; i < n; i++) l[i] |= b; if (m % 3 == 2) { for (u32 i = 0; i < n; i++) l[n + i] = l[i] | b; n *= 2; } } return n; }
static NOINLINE void four(F *t, u32 b0) { F m[2], e[8], s, z2;
  for (u32 b = b0, n = 27; b < b0 + 4; b++, n /= 3) { u32 k = b0 + 3 - b; if (b == 7) last(t + 2); eq_table(e, V.tau + b + 1, k, &ONE); pads(m, 2 * b);
    for (u32 y = 0; y < 1u << k; y++) { F *p = t + 3 * ((y & 1) + 3 * (y >> 1 & 1) + 9 * (y >> 2)); add(&s, p, p + 1); add(&s, &s, p + 2); fm(m, &s, e + y, m); fm(m + 1, p + 2, e + y, m + 1); }
    ask(V.z + b, m, 2); fsq(&z2, V.z + b, 1);
    for (u32 i = 0; i < (b0 ? 2 * n / 3 : n); i++) { F *p = t + 3 * i; add(&s, p, p + 1); add(&s, &s, p + 2); fm(&s, &s, V.z + b, p); fm(t + i, p + 2, &z2, &s); } } }
static NOINLINE void spread(u32 *g) { UNROLL for (u32 n = 1, k = 8; k; n *= 3, k /= 2) for (u32 i = k; i--;) for (u32 j = n; j--;) { u32 p = g[2 * n * i + j], q = g[2 * n * i + n + j], *o = g + 3 * n * i + j; o[2 * n] = p ^ q; o[n] = q; o[0] = p; } }
static NOINLINE void step2(void) { struct two *s = (struct two *)A->t; u8 l[16]; F t; sides(AB);
  eq_table(s->G, V.tau + 4, 4, &ONE); for (u32 i = 0; i < 96; i++) { s->w[i] = s->G[i & 15]; times_nu(s->w + i, i / 16); } weights(U, s->w, 96);
  for (u32 m = 0; m < 81; m++) { u32 n = corners(l, m); s->G[m] = ZERO; if (n == 1) continue;   // Q vanishes on Boolean points
    for (u32 i = 0; i < 96; i++) { u32 a = 0, b = 0, *p = AB[0][0] + 16 * i; for (u32 k = 0; k < n; k++) { a ^= p[l[k]]; b ^= p[1536 + l[k]]; } U->words[i] = a & b; }
    clear(U->out); apply(U, U->out); join(s->G + m, U->out, 0); }
  four(s->G, 0); s->w[0] = ONE;
  for (u32 b = 0, n = 1; b < 4; b++, n *= 3) { fm(&t, V.z + b, V.z + b, V.z + b); for (u32 i = 0; i < n; i++) { mul(s->w + 2 * n + i, s->w + i, &t); mul(s->w + n + i, s->w + i, V.z + b); add(s->w + i, s->w + i, s->w + n + i); } }
  weights(U, s->w, 81);
  for (u32 m = 0; m < 54; m++) { u32 n = corners(l, m); s->G[m] = ZERO;
    for (u32 a = 0; a < 6; a++) { for (u32 q = 0; q < 2; q++) { u32 *g = s->grid[q];
        for (u32 h = 0; h < 16; h += 4) { u32 x = 0, y = 0, z = 0, w = 0; for (u32 k = 0; k < n; k++) { u32 *p = AB[q][a] + 16 * l[k] + h; x ^= p[0]; y ^= p[1]; z ^= p[2]; w ^= p[3]; } g[h] = x; g[h + 1] = y; g[h + 2] = z; g[h + 3] = w; }
        spread(g); }
      for (u32 i = 0; i < 81; i++) U->words[i] = s->grid[0][i] & s->grid[1][i];
      if (n == 1) for (u32 h = 0; h < 16; h++) U->words[(h & 1) + 3 * (h >> 1 & 1) + 9 * (h >> 2 & 1) + 27 * (h >> 3)] = 0;
      clear(U->out); apply(U, U->out); join(s->G + m, U->out, a); } }
  four(s->G, 4); }
// The vectors a and b at the two values of the last variable: a0, b0, then a0 + a1, b0 + b1.
static NOINLINE void last(F *g2) { struct two *s = (struct two *)A->t; F *a = VEC, eh[16], ec[8]; clear64(a, 288); eq_table(eh, V.z, 4, &ONE); eq_table(ec, V.z + 4, 3, &ONE);
  for (u32 c = 0; c < 8; c += 4) { for (u32 i = 0; i < 56; i++) mul(s->w + i, eh + 1 + i % 14, ec + c + i / 14);
    weights(U, s->w, 56);
    for (u32 k = 0; k < 24; k++) { for (u32 i = 0; i < 4; i++) { const u32 *p = AB[0][k % 12] + 16 * (c + i) + 1; for (u32 h = 0; h < 14; h++) U->words[14 * i + h] = p[h] ^ (k < 12 ? 0 : p[128 + h]); } apply(U, (u32 *)(a + 32 * k)); } }
  for (u32 k = 0; k < 24; k++) lanes(U, a + 32 * k, (u32 *)(a + 32 * k));
  for (u32 i = 0; i < 384; i++) { u32 l = i & 31; F *e = a + i + (i < 192 ? 0 : 192); times_nu(e, i % 192 / 32); if (l) for (u32 q = 0; q < 6; q += 2) { u32 *p = e->w + q; reduce(p, p[0] << l, p[1] << l | p[0] >> (32 - l), p[1] >> (32 - l)); } }
  *g2 = ZERO; for (u32 i = 384; i < 576; i++) fm(g2, a + i, a + 192 + i, g2); }
// ---- Steps 3 and 4
static NOINLINE void step3(void) { F *a = VEC, *b = a + 192, m[2]; for (u32 i = 0; i < 384; i++) fm(a + i, a + 384 + i, V.z + 7, a + i);
  for (u32 i = 0, n = 192; i < 8; i++, n /= 2) { if (i == 6) { pad(a + 3, 32); pad(b + 3, 33); n = 4; }
    pads(m, 16 + 2 * i); inner(m, a, b, n); ask(V.r + i, m, 2); halve(a, n, V.r + i); halve(b, n, V.r + i); }
  m[0] = a[0]; m[1] = b[0]; ask(V.th + 1, m, 2); for (u32 i = 2; i < 5; i++) mul(V.th + i, V.th + i - 1, V.th + 1); }
// ---- Step 5. The weight of bit l of a word has the form (a xi^l + b) eq(r, l), plus a like term for a rotated reading, plus terms that are linear in powers of xi.
enum { A0, B0, AR, K0, KR, L0, LR };
static const u8 READ[6][3][2] = {{{0, 99}, {8, 99}, {10, 99}}, {{3, 99}, {1, 99}, {10, 2}}, {{1, 99}, {0, 99}, {12, 99}}, {{4, 99}, {3, 99}, {13, 99}}, {{2, 99}, {9, 99}, {11, 1}}, {{5, 99}, {2, 99}, {7, 99}}};
static const u8 ROT_A[8] = {0, 16, 12, 0, 0, 0, 12, 16}, ROT_L[8] = {0, 24, 19, 0, 8, 7, 19, 24}, LIN[2][4] = {{7, 11, 1, 4}, {6, 10, 2, 5}};
struct five { F src[14][7] /* by source: own 0-7, inputs 8-11, message 12-13 */, am[2][16]; };
#define W5 (*(struct five *)U)
static F ej[4], bound[10];   // eq(z, j), and the ten weights per slot after the rounds over the slots
static void powers(F *o, const F *s, u32 rot, u32 carry) { F a = *s, last; if (zero(s)) return;   // o[l + rot] += s xi^l, or the carry form
  if (carry) { last = a; for (u32 l = 0; l < 31; l++) step(&last); }
  for (u32 l = 0; l < 32; l++) { F *p = o + ((l + rot) & 31); if (carry) { add(p, p, &last); last = a; } if (!carry || l < 31) add(p, p, &a); step(&a); } }
// The weights o[l] of one word with the scalars s: linear_part writes the linear terms and keeps three scalars in k, and product_part adds the rest for n words.
static NOINLINE void linear_part(F *o, F *k, const F *s, u32 role) { clear64(o, 12); powers(o, s + K0, 0, 1); powers(o, s + KR, ROT_A[role], 1); powers(o, s + L0, 0, 0); powers(o, s + LR, ROT_L[role], 0); copy(k, s, 72); }
static NOINLINE void product_part(F (*o)[32], F (*k)[3], const u8 *role, u32 n) { F er[32], t; eq_table(er, V.r, 5, &ONE);
  for (u32 l = 0; l < 31; l++) { table(A->t, er + l);
    for (u32 i = 0; i < n; i++) { F *s = k[i], *p; add(&t, s + A0, s + B0); if (!zero(&t)) tmul(o[i] + l, &t, A->t, o[i] + l); step(s + A0);
      if (!zero(s + AR)) { p = o[i] + ((l + ROT_A[role[i]]) & 31); tmul(p, s + AR, A->t, p); step(s + AR); } } } }
static void scaled(F *o, const F *s, u32 src) { for (u32 i = 0; i < 7; i++) if (!zero(W5.src[src] + i)) fm(o + i, s, W5.src[src] + i, o + i); }
static u32 unit_word(u32 u, u32 j) {   // units: key, par, lo, hi, out
  return u == 2 || u == 3 ? 8 * (u - 2) + j : POS[(u == 1 ? 8 : 0) + j]; }
static const u8 WHO[20][3] = {{0, 0, 1}, {1, 1, 1}, {2, 2, 1}, {3, 3, 1}, {4, 0, 2}, {4, 1, 0}, {5, 0, 3}, {5, 2, 0}, {6, 2, 0}, {6, 3, 0}, {7, 0, 4}, {8, 1, 2}, {9, 1, 3}, {10, 1, 4}, {11, 2, 2}, {12, 2, 3}, {13, 2, 4}, {14, 3, 2}, {15, 3, 3}, {16, 3, 4}};   // constraint, call, unit
static const u8 PUB[10] = {0, 8, 16, 24, 32, 40, 48, 56, 64, 72};
// o[i] = the sum over n weights of slot i's bits; word(k) names the word that the k-th run of 32 weights reads.
static NOINLINE void over_bits(F *o, const F *w, u32 runs, const u8 *word, u32 sets, u32 *acc) { clear64(acc, 24 * sets);
  for (u32 k = 0; k < runs; k += 3) { u32 n = runs - k < 3 ? runs - k : 3; weights(U, w + 32 * k, 32 * n);
    for (u32 s = 0; s < 2 * sets; s++) { for (u32 i = 0; i < n; i++) { const u32 *p = A->x[32 * (s & 1)] + word[runs * (s / 2) + k + i]; for (u32 l = 0; l < 32; l++) U->words[32 * i + l] = p[32 * l]; } apply(U, acc + 192 * s); } }
  for (u32 s = 0; s < 2 * sets; s++) lanes(U, o + 32 * s, acc + 192 * s); }
static NOINLINE void scalars(F *eh) { F rh[8], pr = V.r[0], t; eq_table(rh, V.r + 5, 3, &ONE); for (u32 i = 1; i < 8; i++) mul(&pr, &pr, V.r + i);
  wipe(&W5, sizeof W5);
  for (u32 a = 0; a < 6; a++) { F c[3]; mul(c, V.th + 1, rh + a); times_nu(c, a); mul(c + 1, V.th + 2, rh + a); c[2] = pr; times_nu(c + 2, a);
    for (u32 k = 0; k < 3; k++) for (u32 i = 0; i < 2; i++) { u32 r = READ[a][k][i], rot = READ[a][k][1] != 99; if (r == 99) continue; F *d = W5.src[r];
      if (k != 1) add(d + (rot ? AR : A0), d + (rot ? AR : A0), c); if (k != 2) add(d + B0, d + B0, c + 1); add(d + (rot ? KR : K0), d + (rot ? KR : K0), c + 2); } }
  for (u32 q = 0; q < 2; q++) { t = V.th[3]; times_nu(&t, q); for (u32 i = 0; i < 4; i++) W5.src[LIN[q][i]][i ? LR : L0] = t; }
  eq_table(eh, V.z, 4, &ONE); eq_table(ej, V.z + 6, 2, &ONE);
  for (u32 h = 1; h < 15; h++) for (u32 j = 0; j < 4; j++) { mul(&t, eh + h, ej + j); for (u32 k = 0; k < 2; k++) { F *d = W5.am[k] + sched(h, j, k); add(d, d, &t); } } }
static NOINLINE void step5a(void) { F t, s[7], eh[16], m[2]; F (*w)[32] = (F (*)[32])A->big, (*S)[64] = (F (*)[64])(w + 28), *beta = V.tau; u8 role[28], word[32];
  transpose(); scalars(eh);
  // the weights of the eight own words, the four inputs and the sixteen message words
  F (*k3)[3] = (F (*)[3])S;
  for (u32 i = 0; i < 28; i++) { role[i] = i < 8 ? i : i < 12 ? i - 4 : 0; if (i < 12) copy(s, W5.src[i], sizeof s); else { wipe(s, sizeof s); scaled(s, W5.am[0] + i - 12, 12); scaled(s, W5.am[1] + i - 12, 13); } linear_part(w[i], k3[i], s, role[i]); }
  product_part(w, k3, role, 28);
  for (u32 i = 0; i < 16; i++) word[i] = i;
  over_bits(S[3], w[12], 16, word, 1, (u32 *)A->t);
  for (u32 k = 0; k < 3; k++) { u32 n = k ? 4 : 8; for (u32 j = 0; j < 4; j++) for (u32 i = 0; i < n; i++) word[n * j + i] = k ? prev(k, j, i) : 4 * i + j;
    F *o = w[12]; over_bits(o, w[k ? 8 : 0], n, word, 4, (u32 *)A->t);
    for (u32 i = 0; i < 64; i++) { mul(S[k] + i, o + i, ej); for (u32 j = 1; j < 4; j++) fm(S[k] + i, o + 64 * j + i, ej + j, S[k] + i); } }
  // S: own, odd, even, message; N: the five units and the branch bit; P: the weights per slot of the first three
  F (*N)[64] = (F (*)[64])w, (*P)[64] = N + 6, (*Q)[4] = (F (*)[4])(P + 3), *ec = Q[0]; transpose(); wipe(Q, 672); eq_table(ec, V.z + 4, 2, &ONE);
  for (u32 i = 0; i < 64; i++) { u32 h = i & 15, u[8]; for (u32 k = 0; k < 5; k++) { if (k == 4) out(u, A->x[i]); else for (u32 j = 0; j < 8; j++) u[j] = A->x[i][unit_word(k, j)]; fk(N[k] + i, beta, u + 6, (F *)u); }
    N[5][i] = (F){{A->x[i][0] & 1}}; P[0][i] = ZERO; if (h - 1 < 14) mul(P[0] + i, eh + h, ec + i / 16); }
  for (u32 i = 0; i < 64; i++) { P[1][i] = (i & 1) ? ZERO : P[0][i + 1]; P[2][i] = (i & 1) && (i & 15) < 15 ? P[0][i + 1] : ZERO; }
  mul(&t, V.th + 4, beta);
  for (u32 n = 0, i = 0; n < 17; n++) { for (; i < 20 && WHO[i][0] == n; i++) { F *d = Q[1 + WHO[i][2]] + WHO[i][1]; add(d, d, &t); }
    u32 d[8]; if (n && n < 4) { copy(d, B3_IV, 16); d[4] = 0; d[5] = HI(0, n < 2 ? 1 : 2, 0); d[6] = 64; d[7] = 27; } else if (n > 6) { copy(d, V.stmt + PUB[n - 7], 32); if (n == 7) for (u32 j = 0; j < 8; j++) d[j] ^= TARGET[j]; }
    if ((n && n < 4) || n > 6) { fk(m, beta, d + 6, (F *)d); fm(Q[6], &t, m, Q[6]); } mul(&t, &t, V.tau + 1); }
  for (u32 b = 0, n = 64; b < 6; b++, n /= 2) { F *v = V.v + b; pads(m, 36 + 2 * b);
    for (u32 k = 0; k < 3; k++) for (u32 i = 0; i < n; i += 2) { F *p = P[k] + i, *q = S[k] + i; if (!zero(p)) fm(m, p, q, m); add(&t, p, p + 1); add(s, q, q + 1); if (!zero(&t)) fm(m + 1, &t, s, m + 1); }
    for (u32 k = 0; k < 7; k++) { F *q = k ? N[k - 1] : S[3], *p = Q[k]; u32 at = (k < 5 ? 0 : k + 9) >> b;
      if (b >= 4) inner(m, p, q, n);
      else for (u32 c = 0; c < 4; c++) if (!zero(p + c)) { F *x = q + (n / 4 * c + (at & ~1)); if (!(at & 1)) fm(m, p + c, x, m); add(s, x, x + 1); fm(m + 1, p + c, s, m + 1); } }
    ask(v, m, 2); add(&t, v, &ONE);
    for (u32 k = 0; k < 3; k++) halve(P[k], n, v);
    for (u32 k = 0; k < 7; k++) { F *p = Q[k]; if (b >= 4) halve(p, n, v); else for (u32 c = 0; c < 4; c++) if (!zero(p + c)) mul(p + c, p + c, (k < 5 ? 0 : k + 9) >> b & 1 ? v : &t); }
    if (b < 5) for (u32 k = 0; k < 10; k++) halve(k < 4 ? S[k] : N[k - 4], n, v); }
  for (u32 k = 0; k < 10; k++) bound[k] = k < 3 ? P[k][0] : Q[k - 3][0]; }
static NOINLINE void step5b(void) { F (*w)[32] = (F (*)[32])A->big, (*k3)[3] = (F (*)[3])(w + 32), s[7], t, m[2], *a = BIG, *x = BIG + 512, *ei = BIG + 1024; u8 role[32]; scalars(ei + 96);
  for (u32 i = 0; i < 32; i++) { u32 j = i & 3, q = i / 4; role[i] = q; wipe(s, sizeof s); mul(&t, bound, ej + j); scaled(s, &t, q);
    if (q < 4) for (u32 k = 0; k < 2; k++) { mul(&t, bound + 3, W5.am[k] + i); scaled(s, &t, 12 + k); }
    else { mul(&t, bound + 1, ej + ((j + SHIFT[q - 4]) & 3)); fm(&t, bound + 2, ej + ((j - SHIFT[q - 4]) & 3), &t); scaled(s, &t, 4 + q); }
    for (u32 u = 0; u < 5; u++) for (u32 n = 0; n < (u < 4 ? 8 : 16); n++) if ((u < 4 ? unit_word(u, n) : POS[n]) == i) { t = bound[4 + u]; if ((n & 7) >= 6) { mul(&t, &t, V.tau); times_nu(&t, n & 1); } else times_nu(&t, n & 7); add(s + L0, s + L0, &t); }
    linear_part(w[i], k3[i], s, q); }
  product_part(w, k3, role, 32); add(a, a, bound + 9); transpose();
  // The first round over l takes the bits as they are: sums over (l, w) for each slot, then over the slots.
  u32 *acc = (u32 *)A->t; F *c = A->t + 128; clear64(acc, 48);
  for (u32 k = 0; k < 32; k += 6) { u32 n = k < 30 ? 96 : 32;
    for (u32 e = 0; e < 2; e++) { for (u32 i = 0; i < n; i++) { F *p = w[k] + 2 * i; if (e) add(c + i, p, p + 1); else c[i] = *p; } weights(U, c, n);
      for (u32 h = 0; h < 2; h++) { for (u32 i = 0; i < n; i++) { const u32 *p = A->x[32 * h + 2 * (i & 15)] + k + i / 16; U->words[i] = p[0] ^ (e ? p[32] : 0); } apply(U, acc + 192 * (2 * e + h)); } } }
  eq_table(ei, V.v, 6, &ONE); pads(m, 48);
  for (u32 e = 0; e < 4; e++) { lanes(U, c, acc + 192 * e); for (u32 i = 0; i < 32; i++) fm(m + e / 2, c + i, ei + 32 * (e & 1) + i, m + e / 2); }
  ask(V.v + 6, m, 2); halve_public(a, 1024, V.v + 6, A->t);
  // The folded bits: two words share the 32 lanes.
  for (u32 i = 0; i < 64; i++) { mul(ei + 64 + i, ei + i, V.v + 6); add(ei + i, ei + i, ei + 64 + i); }
  clear64(x, 192); transpose();
  for (u32 e = 0; e < 2; e++) { weights(U, ei + 64 * e, 64);
    for (u32 k = 0; k < 16; k++) { for (u32 i = 0; i < 64; i++) { u32 *p = A->x[i] + 2 * k; U->words[i] = (p[0] >> e & 0x55555555) | (p[1] << (1 - e) & 0xaaaaaaaa); } apply(U, (u32 *)(x + 32 * k)); } }
  for (u32 k = 0; k < 16; k++) { lanes(U, c, (u32 *)(x + 32 * k)); for (u32 i = 0; i < 32; i++) x[32 * k + 16 * (i & 1) + i / 2] = c[i]; }
  for (u32 b = 7, n = 512; b < 16; b++, n /= 2) { pads(m, 36 + 2 * b); inner(m, a, x, n); ask(V.v + b, m, 2); halve_public(a, n, V.v + b, A->t); if (b < 15) halve(x, n, V.v + b); }
  V.th[0] = a[0]; }
// ---- Step 6. Squaring acts on the index of a power of xi as a sparse map.
static NOINLINE void conjugates(F *o, F *p, F *q) { for (u32 s = 0; s < 64; s++) { F *x = p; horner(o + (-s & 63), p); gather(q, p, SQUARE); p = q; q = x; } }   // o[k] = the sum of p[i] (xi^i)^(2^-k)
static NOINLINE void step6(void) { F *eq = BIG, *c = BIG + 1024, *y = c + 64, *p = A->t, *q = p + 64, *x, m, t; u32 *acc = (u32 *)(A->t + 128); transpose();
  eq_table(p, V.v, 6, V.th); conjugates(c, p, q); for (u32 k = 0; k < 64; k++) fk(c + k, c + k, KAPPA_ROOT + k, &ZERO);
  eq[0] = ONE; for (u32 b = 0; b < 10; b++) { u32 h = 1 << b; if (h >= 16) table(A->t, V.v + 6 + b);
    for (u32 i = 0; i < h; i++) { if (h >= 16) tmul(eq + h + i, eq + i, A->t, &ZERO); else mul(eq + h + i, eq + i, V.v + 6 + b); add(eq + i, eq + i, eq + h + i); } }
  static const u8 ALL[32] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31};
  over_bits(q, eq, 32, ALL, 1, acc); gather(p, q, DUAL);
  conjugates(y, p, q); for (u32 k = 0; k < 64; k++) mul(y + k, y + k, c + k);
  for (u32 b = 0, n = 64; b < 6; b++, n /= 2) { pad(&m, 68 + 2 * b); for (u32 i = 1; i < n; i += 2) add(&m, &m, y + i);
    ask(V.sg + b, &m, 1); for (u32 i = 0; i < n; i += 2) { fsq(&t, y + i + 1, 1 << b); fm(y + i / 2, V.sg + b, &t, y + i); } }
  for (u32 k = 1; k < 64; k++) for (u32 b = 0; b < 6; b++) if (k >> b & 1) { fsq(c + k, c + k, 1 << b); mul(c + k, c + k, V.sg + b); }
  // a -> the sum of c_k a^(2^k) is additive: find the images of a basis, tabulate them, and apply the table to eq.
  // Since zeta^8 = zeta, the terms fall into three classes by k mod 3.
  F *tab = (F *)A->x, *u = A->t + 64; p = y; q = y + 64;
  for (u32 j = 0; j < 3; j++) { clear64(p, 24); for (u32 s = 64; s--;) { gather(q, p, SQUARE_T); if (s % 3 == j) add_powers(q, c + s); x = p; p = q; q = x; } copy64(u + 64 * j, p, 24); }
  for (u32 h = 0; h < 3; h++) { for (u32 i = 0; i < 64; i++) { add(p + i, u + i, u + 64 + i); add(p + i, p + i, u + 128 + i);
      times_nu(u + i, 2); times_nu(u + 64 + i, 4); t = u[128 + i]; times_nu(&t, 2); times_nu(u + 128 + i, 4); add(u + 128 + i, u + 128 + i, &t); }
    for (u32 n = 0; n < 16; n++) nibble(tab + 256 * h + 16 * n, p + 4 * n); }
  for (u32 i = 0; i < 1024; i++) tmap(eq + i, eq + i, tab, &ZERO); }
// ---- Steps 7 to 9
static void coefficients(F *e, const F *r, u32 n, F *s) { while (n--) { e[2 * n] = *s; mul(s, s, r + n); fm(e + 2 * n + 1, s, r + n, s); } }   // of the pads of plain rounds; s: the product of all later challenges
struct seven { F om[44], g[44], xi[12], Y[KP]; u64 v[48]; };
#define S7 ((struct seven *)A->t)
static NOINLINE void step7(void) { struct seven *s = S7; F *a = BIG, *w = BIG + 512, *e = BIG + 1024, *g = e + 128, (*ze)[32] = (F (*)[32])U, (*zp)[32] = ze + 4, m[2], t = ONE, d;
  clear64(e, 48); coefficients(e + 36, V.v, 16, &t); coefficients(e + 16, V.r, 8, &t); e[34] = e[26]; mul(e + 32, e + 34, V.th + 1); mul(e + 33, e + 34, V.th + 2);
  for (u32 b = 0; b < 8; b++) { add(&d, V.tau + b, V.z + b); mul(e + 2 * b, &d, &t); fm(&d, V.z + b, V.z + b, V.tau + b); mul(e + 2 * b + 1, &d, &t); if (b < 6) { e[68 + 2 * b] = ONE; e[69 + 2 * b] = V.sg[b]; } }
  for (u32 n = 0; n < 128; n++) { ze[n & 3][n / 4] = e[n]; pad(zp[n & 3] + n / 4, n); }
  for (u32 c = 0; c < 44; c++) g[c] = *(F *)extras((u64 *)A->t, D0 + c, 1);
  // The transposed trace becomes the data of the rows: the packing is a bit reversal and four corrections.
  u32 *lo = A->x[0], *hi = A->x[32]; trace(); transpose();
  for (u32 i = 0; i < 1024; i++) { u32 p = lo[i]; lo[i] = __builtin_bitreverse32(hi[i]) ^ (-(p & 1) & 13) ^ (-(p >> 1 & 1) & 6) ^ (-(p >> 2 & 1) & 3) ^ (p >> 3 & 1); hi[i] = __builtin_bitreverse32(p); }
  for (u32 b = 0, n = 32; b < 5; b++, n /= 2) { m[0] = g[32 + 2 * b]; m[1] = g[33 + 2 * b];
    if (b) inner(m, a, w, 32 * n); else for (u32 i = 0; i < 1024; i += 2) { u32 k = 32 * (i & 31) + i / 32, x[2] = {lo[k], hi[k]}; fk(m, a + i, x, m); add(&d, a + i, a + i + 1); x[0] ^= lo[k + 32]; x[1] ^= hi[k + 32]; fk(m + 1, &d, x, m + 1); }
    for (u32 q = 0; q < 4; q++) inner(m, ze[q], zp[q], b == 0 ? 20 : b == 1 ? 10 : b == 2 ? 6 : n);   // e_n = 0 from n = 80 on
    ask(V.u + b, m, 2); halve_public(a, 32 * n, V.u + b, A->t);
    if (b) halve(w, 32 * n, V.u + b); else for (u32 i = 0; i < 1024; i += 2) { u32 k = 32 * (i & 31) + i / 32, x[2] = {lo[k] ^ lo[k + 32], hi[k] ^ hi[k + 32]}; d = (F){{lo[k], hi[k]}}; fk(w + i / 2, V.u, x, &d); }
    for (u32 q = 0; q < 4; q++) { halve(ze[q], n, V.u + b); if (b < 4) halve(zp[q], n, V.u + b); } }
  copy(s->om, a, 768); copy(s->Y + D0, w, 768); copy(s->g, g, 1056); for (u32 i = 0; i < 12; i++) { s->om[32 + i] = ze[i / 3][0]; times_nu(s->om + 32 + i, 2 * (i % 3)); }
  t = ONE; coefficients(s->xi, V.u, 5, &t); eq_table(a, V.u, 5, &ONE); weights(U, a, 32); }
static NOINLINE void folded(F *o, const u64 *v) { *o = ZERO; for (u32 h = 0; h < 2; h++) { for (u32 l = 0; l < 32; l++) U->words[l] = ((const u32 *)v)[2 * l + h]; clear(U->out); apply(U, U->out); join(o, U->out, h); } }
static NOINLINE void step9(void) { struct seven *s = S7; F m[2] = {ZERO, ZERO}, r; u64 *v = s->v; trace();
  for (u32 i = 0; i < 12; i++) folded(s->Y + Z0 + i, V.zone[i]);
  for (u32 i = 0; i < 44; i++) { if (i < 10) fm(m, s->xi + i, s->Y + Z0 + i, m); fm(m + 1, s->om + i, s->g + i, m + 1); }
  ask(&V.la, m, 2);
  for (u32 c = 0; c < KP; c++) { const u64 *row = c - D0 < 32 ? 0 : rows(v, 0, c), *e = extras(v + 32, c, 2);   // the rows are stored again, for the openings
    if (c < D0) folded(m, row); else m[0] = s->Y[c];
    fm(s->Y + c, &V.la, (F *)e, m); store(c, row, e); }
  ask(&r, s->Y, KP); for (u32 i = 0; i < 32; i++) mul(s->om + i, s->om + i, &V.la);
  for (u32 n = 32; n > 1; n /= 2) { m[0] = m[1] = ZERO; inner(m, s->om, s->Y + D0, n); ask(&r, m, 2); halve(s->om, n, &r); halve(s->Y + D0, n, &r); } }
