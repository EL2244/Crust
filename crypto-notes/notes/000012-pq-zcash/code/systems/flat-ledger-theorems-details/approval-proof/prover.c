// The prover of the two-round approval proof. It keeps no table: every pass computes the rows again from the two hash calls and the tape, one coset of 256 points at a time.
// Polynomials are held on the basis of Lin, Chung and Han over the Cantor basis, where s(X) = X^256 + X vanishes on the subfield GF(256) and is point c on coset c.
#include "common.h"
enum { W = 32, tSALT = 64, tROW = tSALT + 32 * ELL };   // rows in a batch; places on the tape
int fault, fault_round2; K force;   // for tests: break one of five families of equations, change the second challenge, add to the sum of p
static u64 S[2][12][25];  // the states before chi
static Xof tape; static Challenge ch; static u16 fix[8];
static u16 buf[256 * W] __attribute__((aligned(4)));   // entry o of row j of a batch of w rows is buf[w o + j]
static union {
  struct { u32 st[256][50]; u8 col[16][COL]; } c;
  struct { K q[7][256], n[256], t[256], par[3][5][64]; } p;
  struct { K g[KG], f[KG]; } g;
} U;

static void copy4(void *d, const void *s, int n) { FOR(i, n / 4) ((u32 *)d)[i] = ((const u32 *)s)[i]; }
// ---- a += t b on vectors of elements of B, by tables of the constant t
static u16 T4[4][16], T8[2][256];
static void table(u16 t, int wide) {
  FOR(j, 4) { u16 *p = T4[j]; p[0] = 0; FOR(b, 4) { FOR(i, 1 << b) p[(1 << b) + i] = p[i] ^ t; t = t << 1 ^ (t >> 15) * 0x2d; } }
  if (wide) FOR(j, 2) FOR(h, 16) { u32 x = T4[2 * j + 1][h] * 0x10001u; FOR(l, 8) ((u32 *)T8[j])[8 * h + l] = x ^ ((u32 *)T4[2 * j])[l]; }
}
static inline u32 by4(u32 x) { return T4[0][x & 15] ^ T4[1][x >> 4 & 15] ^ T4[2][x >> 8 & 15] ^ T4[3][x >> 12 & 15]; }
static inline u32 by8(u32 x) { return T8[0][x & 255] ^ T8[1][x >> 8 & 255]; }
// n words of two elements: forward a += t b, b += a; inverse b += a, a += t b
#define FLY(name, by) static void name(u32 *a, u32 *b, int n, int inv) { \
  if (inv) FOR(i, n) { u32 x = a[i], y = b[i] ^ x; b[i] = y; a[i] = x ^ by(y) ^ by(y >> 16) << 16; } \
  else FOR(i, n) { u32 y = b[i], x = a[i] ^ by(y) ^ by(y >> 16) << 16; a[i] = x; b[i] = x ^ y; } }
FLY(fly4, by4) FLY(fly8, by8)
// the transform on coset c of 256 entries, each of w elements
static void fft(u16 *x, int w, int c, int inv) {
  FOR(l, 8) { int j = inv ? l : 7 - l, n = w << j >> 1;
    for (int s = 0; s < 256; s += 2 << j) { u32 *a = (u32 *)(x + w * s), *b = a + n; int t = (256 * c + s) >> j;
      if (!t) FOR(i, n) b[i] ^= a[i];
      else if (n >= 128) table(point(t), 1), fly8(a, b, n, inv);
      else table(point(t), 0), fly4(a, b, n, inv); } }
}
// to monomials, in place: s_j(X) is the sum of X^(2^i) over the i whose bits lie in j
static void monomials(K *a) {
  FOR(j, 8) for (int s = 0; s < 256; s += 2 << j) FOR(k, 1 << j) FOR(i, j) if ((i & j) == i) kadd(a + s + k + (1 << i), a + s + (1 << j) + k);
}
static void times_s(K *a, int n) { FOR(k, n) kadd(a + k + 1, a + 256 + k); }   // a[0..255] + s a[256..], with both parts on monomials
// ---- a += e v, for a constant e of K and elements v of B
static K TK[4][16];
static void ktable(K e) {
  FOR(j, 4) { K *p = TK[j]; zero(p, 16); FOR(b, 4) { FOR(i, 1 << b) p[(1 << b) + i] = p[i], kadd(p + (1 << b) + i, &e); FOR(i, 8) e.c[i] = e.c[i] << 1 ^ (e.c[i] >> 15) * 0x2d; } }
}
static inline void kacc(K *a, u32 v) { const u32 *p = (u32 *)&TK[0][v & 15], *q = (u32 *)&TK[1][v >> 4 & 15], *r = (u32 *)&TK[2][v >> 8 & 15], *s = (u32 *)&TK[3][v >> 12]; FOR(i, 4) ((u32 *)a)[i] ^= p[i] ^ q[i] ^ r[i] ^ s[i]; }

// ---- rows. Row 25 r + lane holds the states of rounds r and r + 6, at the point (half, call, bit). Rows from 150 on are the masks, eight rows each.
static u32 place(int i) { return tROW + (i < ROWS ? 2 * T * i : 2 * T * ROWS + 2 * KG * (i - ROWS)); }
static void high(u16 *h, int i) { gread(&tape, place(i), h, 2 * T); }   // the coefficients beside s
static void low(int j, int w, int i) {   // column j of buf: the values on the subfield, or a mask's first 256 coefficients
  if (i < ROWS) FOR(o, 256) buf[w * o + j] = S[o >> 6 & 1][i / 25 + 6 * (o >> 7)][i % 25] >> (o & 63) & 1;
  else { u16 x[256]; gread(&tape, place(i) + 2 * T, x, 512); if ((i - ROWS) / 8 == 1) x[255] ^= fix[(i - ROWS) % 8]; FOR(o, 256) buf[w * o + j] = x[o]; }
}
// the values on coset c of the rows row[0..w-1], where -1 stands for 0
static void batch(const short *row, int w, int c) {
  zero(buf, 512 * w); int any = 0;
  FOR(j, w) if (row[j] >= 0 && row[j] < ROWS) low(j, w, row[j]), any = 1;
  if (!c) return;
  if (any) fft(buf, w, 0, 1);
  table(point(c), 1);
  FOR(j, w) if (row[j] >= 0) { u16 h[T]; if (row[j] >= ROWS) low(j, w, row[j]); high(h, row[j]); FOR(o, T) buf[w * o + j] ^= by8(h[o]); }
  fft(buf, w, c, 0);
}
static void mask(K *f, int m) {   // mask m on monomials
  FOR(t, 8) { u16 x[KG]; int i = ROWS + 8 * m + t; gread(&tape, place(i), x, 2 * KG); if (m == 1) x[T + 255] ^= fix[t]; FOR(e, KG) f[e].c[t] = e < 256 ? x[T + e] : x[e - 256]; }
}
static void to_monomials(K *f) {   // 400 coefficients
  K h[256]; zero(h, sizeof h); FOR(e, T) h[e] = f[256 + e]; monomials(h); FOR(e, T) f[256 + e] = h[e]; monomials(f); times_s(f, T);
}
// One pass over all columns. With pos = 0 it hashes the top nodes into d; otherwise it writes the opened columns and their paths.
static void columns(Sponge *d, const Xof *pos, u8 *out) {
  for (int c = 1; c <= 9; c++) {
    int n = 4, at[16]; FOR(s, 16) at[s] = pos ? 16 * s + (position(pos, 16 * (c - 1) + s) ^ (fault_round2 & 15)) : 0;
    zero(U.c.st, sizeof U.c.st);
    for (int o = 0; o < 256; o += 2) { u32 x[16]; gread(&tape, tSALT + 32 * (256 * (c - 1) + o), x, 64); FOR(k, 2) { il(U.c.st[o + k], x + 8 * k, 4); if (pos && at[o / 16] == o + k) copy(U.c.col[o / 16], x + 8 * k, 32); } }
    for (int i = 0; i < NROW; i += W) {
      short row[W]; FOR(j, W) row[j] = i + j < NROW ? i + j : -1;
      batch(row, W, c); int k = 17 - n < 8 ? 17 - n : 8;
      FOR(o, 256) { u32 *s = U.c.st[o]; il(s + 2 * n, (u32 *)(buf + W * o), k); if (n + k == 17) { kfo(s, s, 25); if (k < 8) il(s, (u32 *)(buf + W * o) + 2 * k, 8 - k); } }
      n = (n + 8) % 17;
      if (pos) FOR(s, 16) copy(U.c.col[s] + 32 + 2 * i, buf + W * at[s], 2 * (NROW - i < W ? NROW - i : W));
    }
    FOR(o, 256) finish(U.c.st[o], tCOL, 0, U.c.st[o]);
    FOR(s, 16) { u32 (*x)[50] = U.c.st + 16 * s; int j = at[s] & 15;
      if (pos) copy(out, U.c.col[s], COL), out += COL;
      FOR(h, 4) { if (pos) { copy(out, x[j >> h ^ 1], 64), out += 64; if (h == 3) break; } FOR(i, 8 >> h) node(x[i], x[2 * i], x[2 * i + 1], h + 1); }
      if (!pos) absorb(d, x[0], 8); }
  }
}
// ---- the weights of the linear terms. L is theta, then rho and pi; the inverse of theta is 1 + P' M P for the parity map P, so its transpose needs only M' P w.
static K weight(int kind, int lane, int z) {   // 0: all lanes, 1: the constant lanes of an input, 2: the eight output lanes of call 1, as input lanes 8 to 15
  K o; if (kind == 1 && lane < 16 || kind == 2 && lane >> 3 != 1) { zero(&o, 16); return o; }
  return kmul(ch.dx + lane - 8 * (kind == 2), ch.ga + z);
}
static void parities(int kind) {
  K (*p)[64] = U.p.par[kind], (*c)[64] = (K (*)[64])U.p.q[0], (*d)[64] = c + 5; zero(p, 5 * 64 * 16);
  FOR(i, 25) FOR(z, 64) { K w = weight(kind, i, z); kadd(&p[i % 5][z], &w); }
  copy(c, p, 5120);   // M + 1 is six steps and a mix of columns, here transposed
  FOR(t, 6) { int e = 1 << t; FOR(x, 5) FOR(z, 64) d[x][z] = c[x][z], kadd(&d[x][z], &c[(x + e) % 5][z]), kadd(&d[x][z], &c[(x + 80 - e) % 5][(z + e) & 63]); copy(c, d, 5120); }
  FOR(x, 5) FOR(z, 64) kadd(&p[x][z], &c[x][z]), kadd(&p[x][z], &c[(x + 3) % 5][z]), kadd(&p[x][z], &c[(x + 2) % 5][z]);
}
static void pulled(K *o, int kind, int lane) {   // the weights on lane of s, for weights of this kind on the inverse of L at s
  int i = 0; while (PI(i) != lane) i++;
  FOR(z, 64) { int y = (z + 64 - RHO[i]) & 63; o[z] = weight(kind, i, y); kadd(o + z, &U.p.par[kind][i % 5][y]); }
}
// Newton's form over the points 0..n-1: from q_c = sum_j point(c)^j p_j to the p_j
static void unmix(K (*q)[256], int n) {
  for (int j = 1; j < n; j++) for (int c = n - 1; c >= j; c--) { u16 d = point(c) ^ point(c - j), v = 1; FOR(i, 15) d = bmul(d, d), v = bmul(v, d); FOR(e, 256) kadd(&q[c][e], &q[c - 1][e]), q[c][e] = kscale(&q[c][e], v); }
  for (int j = n - 2; j > 0; j--) for (int c = j; c < n - 1; c++) FOR(e, 256) { K t = kscale(&q[c + 1][e], point(j)); kadd(&q[c][e], &t); }
}
static void message_p(Sponge *h, u8 *out) {
  K (*q)[256] = U.p.q, *n = U.p.n, *t = U.p.t, w[64]; short row[W]; FOR(k, 3) parities(k);
  // The linear terms have degree below 655, so three cosets fix them. Two lanes at a time, their weights wait in q[3..6]: for rows 1 to 5 of a lane, and for row 0.
  zero(q, 3 * 4096);
  for (int l = 0; l < 25; l += 2) { int two = l < 24 ? 2 : 1;
    FOR(x, two) { K *a = q[3 + 2 * x], *b = q[4 + 2 * x]; pulled(w, 0, l + x);
      FOR(o, 256) a[o] = kmul(ch.et + (o >> 6), w + (o & 63));
      FOR(o, 128) b[128 + o] = kmul(ch.dr + 5, a + o);
      pulled(w, 1, l + x); FOR(k, 2) { K e = kmul(&ch.di, ch.et + k); FOR(z, 64) b[64 * k + z] = kmul(&e, w + z); }
      pulled(w, 2, l + x); K e = kmul(ch.dr + 5, ch.et + 2); FOR(z, 64) { K v = kmul(&e, w + z); kadd(b + 64 + z, &v); } }
    FOR(j, 12) row[j] = j < 6 * two ? 25 * (j % 6) + l + j / 6 : -1;
    FOR(c, 3) { batch(row, 12, c);
      FOR(x, two) { u16 *f = buf + 6 * x; zero(t, 4096); for (int r = 1; r < 6; r++) { ktable(ch.dr[r - 1]); FOR(o, 256) kacc(t + o, f[12 * o + r]); }
        FOR(k, 2) { K *a = q[3 + 2 * x + k]; copy4(n, a, 4096); if (c) fft(n->c, 8, c, 0); else fft(a->c, 8, 0, 1);
          FOR(o, 256) { K v = k ? kscale(n + o, f[12 * o]) : kmul(n + o, t + o); kadd(q[c] + o, &v); } } } }
  }
  FOR(c, 3) fft(q[c]->c, 8, c, 1);
  unmix(q, 3);   // and back to the mixtures, now for five cosets
  for (int c = 4; c > 0; c--) FOR(e, 256) { K v = kscale(&q[2][e], point(c)); kadd(&v, &q[1][e]); v = kscale(&v, point(c)); kadd(&v, &q[0][e]); q[c > 2 ? c : c + 4][e] = v; }
  copy4(q[1], q[5], 8192);
  // The terms in chi and in squares. q[5] takes those with a weight on both halves, and q[6] those on the first half alone.
  FOR(c, 5) { zero(q[5], 8192);
    FOR(y, 5) { FOR(j, 30) row[j] = 25 * (j / 5) + 5 * y + j % 5;
      batch(row, 30, c);
      FOR(j, 30) { int r = j / 5, x = j % 5, lane = 5 * y + x; K *a = q[5 + (r == 5 && lane >= 8)]; ktable(kmul(ch.dr + r, ch.dx + lane));
        FOR(o, 256) { u16 *f = buf + 30 * o + 5 * r; kacc(a + o, f[x] ^ bmul(f[(x + 1) % 5] ^ 1, f[(x + 2) % 5])); }
        if (!r) { ktable(kmul(&ch.db, ch.dx + lane)); FOR(o, 256) { u16 f = buf[30 * o + x]; kacc(q[6] + o, f ^ bmul(f, f)); } } } }
    FOR(k, 2) { FOR(o, 256) if (k && o >= 128) zero(n + o, 16); else n[o] = kmul(ch.et + (o >> 6), ch.ga + (o & 63));
      if (c) fft(n->c, 8, 0, 1), fft(n->c, 8, c, 0);
      FOR(o, 256) { K v = kmul(n + o, q[5 + k] + o); if (k) kadd(t + o, &v); else t[o] = v; } }
    fft(t->c, 8, c, 1); FOR(o, 256) kadd(q[c] + o, t + o); }
  unmix(q, 5); FOR(c, 5) monomials(q[c]);
  for (int c = 3; c >= 0; c--) times_s(q[c], 256 * (4 - c));
  K *p = q[0], *f = q[5]; for (int j = 0; j < 4; j++) { mask(f, j + 1); to_monomials(f); FOR(e, KG) kadd(p + 256 * j + e, f + e); }
  kadd(p + 255, &force); absorb(h, p, 2 * KP); copy(out, p, 16 * KP);
}
static void message_g(Sponge *h, u8 *out) {
  K *g = U.g.g, *f = U.g.f; mask(g, 0);
  for (int i = 0; i < ROWS; i += W) { short row[W]; FOR(j, W) row[j] = i + j < ROWS ? i + j : -1;
    batch(row, W, 0); fft(buf, W, 0, 1);
    FOR(j, W) if (row[j] >= 0) { u16 x[T]; high(x, i + j); ktable(ch.alpha[i + j]); FOR(e, 256) kacc(g + e, buf[W * e + j]); FOR(e, T) kacc(g + 256 + e, x[e]); } }
  FOR(j, 4) { mask(f, j + 1); FOR(e, KG) { K v = kmul(ch.alpha + ROWS + j, f + e); kadd(g + e, &v); } }
  to_monomials(g); absorb(h, g, 2 * KG); copy(out, g, 16 * KG);
}
static void call(int c, u64 *a) { FOR(r, 12) { lin(S[c][r], a); chi(a, S[c][r], r); if (fault == 1 && c && r == 4) a[7] ^= 8; } }

// request: seed 32, pid 31 and a zero, account 8, build 32, fr 32, m 32, k 32. Returns 0 if a round runs out of nonces.
int prove(const u8 *req, u8 *stub, u8 *body) {
  const u8 *pid = req + 32, *m = req + 136, *k = req + 168; u8 ty[32], link[32] = {0}; u64 a[25]; u32 w[2], d[16]; Xof x; Sponge h;
  type(ty, pid); gstart(&x, "sk"); gfield(&x, req, 32); gfield(&x, pid, 31); gfield(&x, req + 64, 8);
  zero(a, 200); gread(&x, 0, a, 128); last(w, tAW, 0); copy(a + 16, w, 8); a[20] ^= fault == 2; call(0, a);
  FOR(i, 8) a[8 + i] = a[i]; zero(a, 64); zero(a + 16, 72); copy(a, k, 32); last(w, tAP, 0); copy(a + 16, w, 8); a[17] ^= fault == 3; a[9] ^= fault == 4; call(1, a); a[3] ^= fault == 5;
  gstart(&tape, "approval tape"); gfield(&tape, req, 32); gfield(&tape, pid, 31); gfield(&tape, req + 64, 8); gfield(&tape, ty, 32); gfield(&tape, req + 72, 32); gfield(&tape, req + 104, 32); gfield(&tape, m, 32); gfield(&tape, k, 32);
  // the masks sum to 0 on the subfield, where X^e sums to 1 exactly for e = 255, 510, ...
  K s; zero(&s, 16); zero(fix, 16); FOR(j, 4) { mask(U.g.f, j + 1); to_monomials(U.g.f); for (int e = 255; e < KP; e += 255) if (e >= 256 * j && e < 256 * j + KG) kadd(&s, U.g.f + e - 256 * j); } copy(fix, &s, 16);
  u32 key[8]; gread(&tape, 0, key, 32); copy(body + oKEY, key, 32); copy(body + oRK, a, 64);
  zero(&h, sizeof h); absorb(&h, key, 4); absorb(&h, a, 8); columns(&h, 0, 0);
  for (u32 i = 1; i <= 2; i++) {
    u32 n = 0; for (;; n++) { if (n >> ((i == 1 ? B1 : B2) + 11)) return 0; finish(h.s, tDIG, n << 2 | i, d); copy(stub + DIG * (i - 1), d, DIG); if (query(&x, ty, i, m, stub, link)) break; }
    copy(body + oNONCE + 4 * (i - 1), &n, 4);
    if (i == 1) { gread(&x, 64, &ch, sizeof ch); zero(&h, sizeof h); absorb(&h, d, 8); message_g(&h, body + oMSG); message_p(&h, body + oMSG + 16 * KG); }
  }
  columns(0, &x, body + oOPEN); return 1;
}
#ifdef __arm__
void *memset(void *d, int c, unsigned n) { FOR(i, (int)n) ((u8 *)d)[i] = c; return d; }
void *memcpy(void *d, const void *s, unsigned n) { copy(d, s, n); return d; }
void __aeabi_memclr4(void *d, int n) { zero(d, n); } void __aeabi_memclr8(void *d, int n) { zero(d, n); } void __aeabi_memclr(void *d, int n) { memset(d, 0, n); }
void __aeabi_memcpy4(void *d, const void *s, int n) { FOR(i, n / 4) ((u32 *)d)[i] = ((const u32 *)s)[i]; } void __aeabi_memcpy8(void *d, const void *s, int n) { __aeabi_memcpy4(d, s, n); } void __aeabi_memcpy(void *d, const void *s, int n) { copy(d, s, n); }
void _start(void) { volatile u32 *mark = (u32 *)0x40000000; u8 *io = (u8 *)0x50000000; *mark = 1; prove(io + 0x30000, io + BODY, io); *mark = 99; }
#endif
