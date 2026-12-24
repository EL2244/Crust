// Derive and Check for the two-round approval proof. The weights a, b, c are built from the list of equations, one at a time, and evaluated by Lagrange's formula.
#include <string.h>
static u16 EXP[131072], LOG[65536]; static u64 INV[1600][25];   // INV[j]: the inverse of L on unit vector j
static u16 fm(u16 a, u16 b) { return a && b ? EXP[LOG[a] + LOG[b]] : 0; }
static void ks(K *a, const K *k, u16 b) { FOR(i, 8) a->c[i] ^= fm(k->c[i], b); }
static void setup(void) {
  u32 x = 1; FOR(i, 65535) { EXP[i] = EXP[i + 65535] = x; LOG[x] = i; x <<= 1; if (x >> 16) x ^= 0x1002d; }
  static u64 M[1600][25]; FOR(j, 1600) { u64 e[25] = {0}; e[j / 64] = 1ull << j % 64; lin(M[j], e); memcpy(INV[j], e, 200); }
  FOR(c, 1600) { int p = c; while (!(M[p][c / 64] >> c % 64 & 1)) p++;
    FOR(i, 25) { u64 t = M[p][i]; M[p][i] = M[c][i]; M[c][i] = t; t = INV[p][i]; INV[p][i] = INV[c][i]; INV[c][i] = t; }
    FOR(r, 1600) if (r != c && M[r][c / 64] >> c % 64 & 1) FOR(i, 25) M[r][i] ^= M[c][i], INV[r][i] ^= INV[c][i]; }
}
static K A[ROWS][256], Bq[ROWS][256], Cq[ROWS][256], gap;   // gap: the two sides of the last test, added
static K *at(K (*t)[256], int r, int call, int lane, int z) { return &t[25 * (r % 6) + lane][128 * (r / 6) + 64 * call + z]; }
static void input(K (*w)[64], int r, int call) { FOR(j, 1600) FOR(i, 1600) if (INV[j][i / 64] >> i % 64 & 1) kadd(at(A, r, call, j / 64, j % 64), &w[i / 64][i % 64]); }
static K weights(const Challenge *c, const u8 *rk) {
  static K w[25][64]; K y = {0}; u32 pad[2]; memset(A, 0, sizeof A); memset(Bq, 0, sizeof Bq); memset(Cq, 0, sizeof Cq);
  FOR(call, 2) {
    FOR(r, 12) { memset(w, 0, sizeof w); K e = kmul(c->dr + r % 6, c->et + 2 * (r / 6) + call);
      FOR(l, r < 11 ? 25 : 8) { K f = kmul(&e, c->dx + l); FOR(z, 64) { K v = kmul(&f, c->ga + z);   // chi of s_r at (l, z)
        kadd(at(A, r, call, l, z), &v); kadd(at(A, r, call, next(l, 2), z), &v); kadd(at(Cq, r, call, l, z), &v);
        if (!l && RC[r] >> z & 1) kadd(&y, &v);
        if (r == 11 && call) { if (rk[8 * l + z / 8] >> z % 8 & 1) kadd(&y, &v); } else w[l + 8 * (r == 11)][z] = v; } }
      if (r < 11) input(w, r + 1, call); else if (!call) input(w, 0, 1); }
    memset(w, 0, sizeof w); last(pad, call ? tAP : tAW, 0); K e = kmul(&c->di, c->et + call), b = kmul(&c->db, c->et + call);
    FOR(l, 25) FOR(z, 64) { K v = kmul(c->dx + l, c->ga + z), u = kmul(&v, &b); kadd(at(A, 0, call, l, z), &u); kadd(at(Bq, 0, call, l, z), &u);
      if (l >= 16) { w[l][z] = kmul(&v, &e); if (l == 16 && pad[z / 32] >> z % 32 & 1) kadd(&y, &w[l][z]); } }
    input(w, 0, call);
  }
  return y;
}
static K horner(const K *p, int n, u16 z) { K v = {0}; while (n--) { K t = p[n]; ks(&t, &v, z); v = t; } return v; }
// 0: accepted; 1: Derive refuses; 2: a digest differs; 3: the sum; 4, 5: a column misses g or p
int verify(const u8 *pid, const u8 *m, const u8 *stub, const u8 *body) {
  u8 ty[32], link[32] = {0}; Xof x[2]; static Challenge c; Sponge h; u32 d[16], n[2]; type(ty, pid);
  FOR(i, 2) if (!query(x + i, ty, i + 1, m, stub, link)) return 1;
  gread(x, 64, &c, sizeof c); memcpy(n, body + oNONCE, 8); if (n[0] >> (B1 + 11) || n[1] >> (B2 + 11)) return 2;
  memset(&h, 0, sizeof h); absorb(&h, body, 12);
  FOR(s, T) { const u8 *o = body + oOPEN + OPEN * s; u32 col[104] = {0}, sib[16]; Sponge l; int j = position(x + 1, s);
    memcpy(col, o, COL); memset(&l, 0, sizeof l); absorb(&l, col, 52); finish(l.s, tCOL, 0, d);
    FOR(t, 4) { memcpy(sib, o + COL + 64 * t, 64); if (j >> t & 1) node(d, sib, d, t + 1); else node(d, d, sib, t + 1); }
    absorb(&h, d, 8); }
  finish(h.s, tDIG, n[0] << 2 | 1, d); if (memcmp(d, stub, DIG)) return 2;
  memset(&h, 0, sizeof h); absorb(&h, d, 8); absorb(&h, body + oMSG, MSG / 8); finish(h.s, tDIG, n[1] << 2 | 2, d); if (memcmp(d, stub + DIG, DIG)) return 2;
  const K *g = (const K *)(body + oMSG), *p = g + KG; gap = weights(&c, body + oRK);
  FOR(e, KP) { u16 s = 0; FOR(o, 256) { u16 a = point(o); s ^= a ? EXP[LOG[a] * e % 65535] : !e; } ks(&gap, p + e, s); }
  FOR(i, 8) if (gap.c[i]) return 3;
  FOR(s, T) { u16 f[NROW], z = point(256 + 16 * s + position(x + 1, s)), L[256], van = 1; memcpy(f, body + oOPEN + OPEN * s + 32, 2 * NROW); const K *mk = (const K *)(f + ROWS); K M[5]; memcpy(M, mk, 80);
    K v = horner(g, KG, z); kadd(&v, M); FOR(i, ROWS) ks(&v, c.alpha + i, f[i]); FOR(j, 4) { K t = kmul(c.alpha + ROWS + j, M + 1 + j); kadd(&v, &t); }
    FOR(i, 8) if (v.c[i]) return 4;
    FOR(o, 256) van = fm(van, z ^ point(o)); FOR(o, 256) L[o] = EXP[LOG[van] + 65535 - LOG[z ^ point(o)]];   // the derivative of X^256 + X is 1
    v = horner(p, KP, z); K u = horner(M + 1, 4, EXP[LOG[z] * 256 % 65535]); kadd(&v, &u);
    FOR(i, ROWS) { K a = {0}, b = {0}, q = {0}; int r = i / 25 * 25, l = i % 25; FOR(o, 256) ks(&a, &A[i][o], L[o]), ks(&b, &Bq[i][o], L[o]), ks(&q, &Cq[i][o], L[o]);
      ks(&v, &a, f[i]); ks(&v, &b, fm(f[i], f[i])); ks(&v, &q, fm(f[r + next(l, 1)], f[r + next(l, 2)])); }
    FOR(i, 8) if (v.c[i]) return 5; }
  return 0;
}
