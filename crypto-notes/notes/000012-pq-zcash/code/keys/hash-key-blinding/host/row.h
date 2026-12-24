// The key proof ("row") on the host: prover and verifier for the SHAKE128 format, with AVX-512.
// The bytes are those of ../row/prove.py and ../row/verify_keccak.py. The format is read from a row file (../row/rowfile.py).
#pragma once
#include "field.h"
#include "field8.h"
typedef uint32_t u32;

enum { MAXW = 512, MAXK = 32, MAXT = 2048, MAXP = 8, NV = 9, PADS = 61, MAXN = 2048, ROW_MAX = 20000 };
typedef struct { int f, r; u64 m0, m1, m2; } Piece;
typedef struct {
  int d, t, w, m, rho, gq, x, in;             // shape; first input word
  int nw, np, nc, nk, nr, nt;                 // words, public words, constants, kinds, rows, terms
  int n, LR, H, K0, K1, NS, L, N, cf, ntop, bytes;
  u64 cst[32]; int npc[MAXK]; Piece pc[MAXK][MAXP];
  int start[MAXW + 1]; struct { short i, k; } term[MAXT];
  int npair; struct { short i, k; } pair[MAXT]; short pairOf[MAXT];   // distinct (word, kind)
  u8 cid[32];
} Row;

// ---- field tables
static F TF[7][128], XHI;          // TF[i][k] = t_i^(2^k); X^64 / (1 + X^64)
static LM VAL; static V UNVAL[32], FROB[7][32], COLPERM[2];
static int bidx(int I) { return (I >> 3) + 16 * (I & 7); }   // bit I of a symbol's bytes has the basis element beta[bidx(I)]
static void row_init(void) {
  static int done; if (done++) return;
  f_init(); u8 p[64]; for (int i = 0; i < 64; i++) p[i] = (i & 7) * 8 + (i >> 3); PM = VL(p);
  F beta[128], col[128], inv[128], c64 = CB[31];
  // CB holds 32 elements; extend the Cantor basis to b_64
  F sc[128], si[128]; for (int k = 1; k < 128; k++) { F e = uf((u128)1 << k); sc[k] = fx(fs(e), e); }
  for (int k = 0; k < 128; k++) { sc[0] = uf((u128)1 << k); if (lm_inv(sc, si)) break; }
  static LM q; lm_make(&q, si); F t[7];
  for (int i = 0; i < 5; i++) t[i] = CB[1 << i];
  for (int i = 32; i <= 64; i++) { c64 = lm_ap(&q, c64); if (i == 32) t[5] = c64; } t[6] = c64;
  beta[0] = F1; for (int i = 0; i < 7; i++) for (int j = 0; j < 1 << i; j++) beta[(1 << i) + j] = fm(beta[j], t[i]);
  for (int I = 0; I < 128; I++) col[I] = beta[bidx(I)];
  lm_make(&VAL, col); if (!lm_inv(col, inv)) abort(); mk_ap(UNVAL, inv);
  for (int i = 0; i < 7; i++) { TF[i][0] = t[i]; for (int k = 1; k < 128; k++) TF[i][k] = fs(TF[i][k - 1]); }
  for (int b = 0; b < 7; b++) { for (int I = 0; I < 128; I++) col[I] = fsn(uf((u128)1 << I), 1 << b); mk_ap(FROB[b], col); }
  F x = uf((u128)1 << 64); XHI = fm(x, finv(fx(x, F1)));
  for (int G = 0; G < 2; G++) { for (int i = 0; i < 64; i++) { int by = i >> 2, s = 4 * G + (i & 3); p[i] = (by & 8) * 8 + s * 8 + (by & 7); } COLPERM[G] = VL(p); }
}
static F ldf(const void *p) { return _mm_loadu_si128(p); }
static F dotn(const F *a, const F *b, int n) { F s = F0; for (int i = 0; i < n; i++) s = fx(s, fm(a[i], b[i])); return s; }
static void eqv(const F *r, int n, F *o) { o[0] = F1; for (int t = 0; t < n; t++) for (int i = 0; i < 1 << t; i++) { F x = fm(o[i], r[t]); o[i + (1 << t)] = x; o[i] = fx(o[i], x); } }
static E ldE(const F *a) { V x = VL(a), y = VL(a + 4); return (E){UL(x, y), UH(x, y)}; }
static void stE(F *a, E e) { VS(a, UL(e.l, e.h)); VS(a + 4, UH(e.l, e.h)); }
static void mapn(F *a, int n, const V *M) { for (int i = 0; i < n; i += 8) stE(a + i, ap(ldE(a + i), M)); }   // n a multiple of 8
static F map1(F a, const V *M) { F t[8] = {a}; mapn(t, 8, M); return t[0]; }

// ---- SHAKE128 on 167 bytes: 20 lanes and a tag
static long row_calls;
AI u64 tagw(int kind, int n, u32 i) { return i | (u64)kind << 32 | (u64)n << 40 | 0x9fULL << 56; }
static void call(const void *cv, int ncv, const void *m, int nm, u64 tag, u64 *out) {
  u64 s[25] = {0}; memcpy(s, cv, ncv); if (nm) memcpy((u8 *)s + ncv, m, nm); s[20] = tag; kp(s, 24); memcpy(out, s, 168); row_calls++;
}
// eight calls: lanes a..a+15 from 128-byte blocks at p + j st, lanes 0..a-1 from hd
static void call8(const u64 *hd, int a, const u8 *p, size_t st, V tag, V *S) {
  for (int i = 0; i < 25; i++) S[i] = i < a ? _mm512_set1_epi64(hd[i]) : ZE;
  for (int h = 0; h < 2; h++) { V *x = S + a + 8 * h; for (int j = 0; j < 8; j++) x[j] = VL(p + j * st + 64 * h); t8(x); }
  S[20] = tag; kp8(S, 24); row_calls += 8;
}
static void digests8(V *S, u8 *out) { V x[8] = {S[0], S[1], S[2], S[3]}; t8(x); for (int j = 0; j < 8; j++) _mm256_storeu_si256((void *)(out + 32 * j), _mm512_castsi512_si256(x[j])); }
#define IOTA8 _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)

static void row_load(Row *R, const u8 *b, size_t len) {
  row_init(); memset(R, 0, sizeof *R); const u64 *h = (const u64 *)b, *a = h + 8; int n = len / 8 - 13;
  R->d = h[0]; R->t = h[1]; R->w = h[2]; R->m = h[3]; R->rho = h[4]; R->gq = (u32)h[5]; R->x = 4 + (h[5] >> 32); R->in = h[7];
  R->nw = a[0]; R->np = a[1]; R->nc = a[2]; memcpy(R->cst, a + 3, 8 * R->nc); int p = 3 + R->nc; R->nk = a[p++];
  for (int k = 0; k < R->nk; k++) { R->npc[k] = a[p++]; for (int j = 0; j < R->npc[k]; j++, p += 5) R->pc[k][j] = (Piece){a[p], a[p + 1], a[p + 2], a[p + 3], a[p + 4]}; }
  R->nr = a[p++];
  for (int c = 0; c < R->nr; c++) { R->start[c] = R->nt; int e = a[p++]; for (int j = 0; j < e; j++, p += 2) R->term[R->nt].i = a[p], R->term[R->nt++].k = a[p + 1]; }
  R->start[R->nr] = R->nt;
  for (int j = 0; j < R->nt; j++) { int q = 0; while (q < R->npair && (R->pair[q].i != R->term[j].i || R->pair[q].k != R->term[j].k)) q++;
    if (q == R->npair) R->pair[q].i = R->term[j].i, R->pair[q].k = R->term[j].k, R->npair++; R->pairOf[j] = q; }
  R->n = R->nw / 2; while (1 << R->LR < R->w) R->LR++;
  R->H = R->t + 1; R->K0 = R->H + R->m; R->K1 = R->K0 + R->rho - 1; R->NS = (R->w + 1) * R->m; R->L = 1 + 2 * R->LR;
  R->N = R->t << R->d; R->cf = R->d & 1; R->ntop = R->t << R->cf;
  int rounds = NV + 6 + 7 + R->LR;
  R->bytes = 32 + 16 * (R->K1 + 2 * rounds + 2 + 7 + 3 + R->K0) + 4 * (rounds + 1 + 1 + 7 + 1 + 1) + R->t * (128 + 96 * (R->d / 2) + 32 * R->cf);
  // the side conditions of verify_keccak.py, and the sizes of this file's tables. The row file is trusted.
  if (R->w != 5 || R->np != 8 || R->nr > 512 || R->nr <= 256 || R->N > MAXN || R->K1 > 128 || R->N % 32 || R->rho > 5 || R->t > 56 || R->nw % 2 || R->NS > 256 || R->L > R->m ||
      R->n >= R->w * R->m || R->n >= R->NS - R->L - PADS || R->bytes > ROW_MAX - 128) abort();
  // the format constant
  u64 s[21] = {0}, w[16];
  for (int j = 0; j < n; j += 16) { memset(w, 0, 128); memcpy(w, a + j, 8 * (n - j < 16 ? n - j : 16)); call(s, 32, w, 128, tagw(8, 0, j / 16), s); }
  u64 z[16] = {0x67725057 + (h[0] << 32), h[1] + (h[2] << 32), h[3] + (h[4] << 32), 1 + (h[5] << 32), 4 + (h[5] >> 32) + (3ULL << 32), 2 + (1ULL << 32), 1ULL << 32, h[6] + (h[12 + n] << 32), a[n], a[n + 1], a[n + 2], a[n + 3]};
  call(s, 32, z, 128, tagw(7, 0, 0), s); memcpy(R->cid, s, 32);
}

// ---- the word program
AI u64 add32(u64 a, u64 b) { return (u32)(a + b) | ((a >> 32) + (b >> 32)) << 32; }
static void trace(const Row *R, const u64 *in, const u64 *pub, u64 *y, u64 (*O)[512]) {
  int nd = R->in; memset(y, 0, 8 * nd); memcpy(y + nd, in, 8 * (R->nw - nd)); memcpy(y + R->nw, pub, 8 * R->np); memcpy(y + R->nw + R->np, R->cst, 8 * R->nc);
  memset(O, 0, 3 * 512 * 8);
  for (int c = 0; c < R->nr; c++) {
    if (c < nd) { u64 v[16] = {0};
      for (int j = R->start[c] + 1; j < R->start[c + 1]; j++) { int k = R->term[j].k; for (int q = 0; q < R->npc[k]; q++) v[R->pc[k][q].f] ^= rol(y[R->term[j].i], R->pc[k][q].r) & R->pc[k][q].m0; }
      y[c] = add32(v[13], v[14]) ^ v[15]; }
    for (int j = R->start[c]; j < R->start[c + 1]; j++) { int k = R->term[j].k;
      for (int q = 0; q < R->npc[k]; q++) { const Piece *p = &R->pc[k][q]; u64 z = rol(y[R->term[j].i], p->r) & p->m0;
        for (int a = 0; a < 3; a++) if (p->f >> a & 1) O[a][c] ^= z & p->m1;
        if (p->f & 8) O[2][c] ^= rol(z, 63) & p->m2; } }
  }
}
// the weight of bit l of a word under each kind
static void kinds(const Row *R, const F *s, F th, F (*GX)[64]) {
  F es[64], g[3][64], t2 = fs(th); eqv(s, 6, es);
  for (int l = 0; l < 64; l++) { F x = uf((u128)1 << l); g[0][l] = fm(fm(th, es[l]), x); g[1][l] = fm(t2, es[l]); g[2][l] = fm(es[63], x); }
  for (int k = 0; k < R->nk; k++) for (int l = 0; l < 64; l++) { F v = F0;
    for (int q = 0; q < R->npc[k]; q++) { const Piece *p = &R->pc[k][q]; int x = (l + p->r) & 63, u = (x + 63) & 63; if (!(p->m0 >> x & 1)) continue;
      if (p->m1 >> x & 1) for (int a = 0; a < 3; a++) if (p->f >> a & 1) v = fx(v, g[a][x]);
      if ((p->f & 8) && (p->m2 >> u & 1)) v = fx(v, g[2][u]); }
    GX[k][l] = v; }
}
static void pairs(const Row *R, const F *rh, F *acc) {
  F e[512]; eqv(rh, NV, e); memset(acc, 0, 16 * R->npair);
  for (int c = 0; c < R->nr; c++) for (int j = R->start[c]; j < R->start[c + 1]; j++) acc[R->pairOf[j]] = fx(acc[R->pairOf[j]], e[c]);
}
// acc[l] += v for the bits l of x
AI void spread(F *acc, u64 x, F v) { V b = _mm512_broadcast_i32x4(v);
  for (int q = 0; q < 16; q++) { u32 k = _pdep_u32(x >> 4 * q & 15, 0x55) * 3; VS(acc + 4 * q, _mm512_mask_xor_epi64(VL(acc + 4 * q), k, VL(acc + 4 * q), b)); } }
static void switch_start(const F *rr, F *ck) { for (int k = 0; k < 128; k++) { F c = F1; for (int i = 0; i < 7; i++) c = fm(c, fx(F1, fm(TF[i][-k & 127], fx(F1, rr[(i + 3) % 7])))); ck[k] = c; } }
static void switch_step(F *a, int b, F c) { F t[128]; memcpy(t, a, sizeof t); mapn(t, 128, FROB[b]); for (int k = 0; k < 128; k++) if (k >> b & 1) a[k] = fm(c, t[k]); }
// A[j] = sum_k ck[k] mu_j^(2^k). The images of the basis come level by level, since t_i^(2^k) has period 2^(i+1) in k.
static void symbol_weights(const Row *R, const F *ck, const F *mu, F *A) {
  F f[128], g[128], im[128], u[256]; memcpy(f, ck, sizeof f);
  for (int i = 6; i >= 0; i--) { int h = 1 << i;   // blocks of 2h values of k become two blocks of h
    for (int o = 0; o < 128; o += 2 * h) for (int k = 0; k < h; k++) { g[o + k] = fx(f[o + k], f[o + h + k]); g[o + h + k] = fx(fm(f[o + k], TF[i][k]), fm(f[o + h + k], TF[i][h + k])); }
    memcpy(f, g, sizeof f); }
  for (int I = 0; I < 128; I++) im[I] = f[bidx(I)];
  static __thread LM T; lm_make(&T, im); int n8 = (R->n + 7) & ~7; memset(u, 0, 16 * n8); memcpy(u, mu, 16 * R->n); mapn(u, n8, UNVAL);
  for (int j = 0; j < R->n; j++) A[j] = lm_ap(&T, u[j]);
}
// weights of the pads, by number
static void weigh(F *W, int n, const F *rs, int rounds, int k) { for (int j = 0; j < rounds; j++) { for (int i = 0; i < n; i++) W[i] = fm(W[i], rs[j]); W[k + 2 * j] = F1; W[k + 2 * j + 1] = fx(rs[j], fs(rs[j])); } }
static void pad_weights(const Row *R, const F *ta, const F *rh, const F *s, F ab, F bb, F th, const F *rr, const F *sg, F *pw) {
  int L = R->L, n = L + PADS; memset(pw, 0, 16 * n);
  for (int j = 0; j < NV; j++) pw[L + 2 * j] = fx(ta[j], rh[j]), pw[L + 2 * j + 1] = fx(ta[j], fs(rh[j]));
  weigh(pw, n, s, 6, L + 18); pw[L + 44] = fx(bb, th); pw[L + 45] = fx(ab, fs(th)); pw[L + 46] = F1; weigh(pw, n, rr, 7, L + 30);
  for (int b = 0; b < 7; b++) pw[L + 47 + b] = F1, pw[L + 54 + b] = sg[b];
}

// ---- transcript
typedef struct { u64 st[4], O[21]; int n; u8 *p; const u8 *q; int bad, least; } Tr;
static int row_first;   // tests only: the prover's first nonce
static void absorb(Tr *T, const u8 *m, int len) { for (; len > 128; len -= 128, m += 128) { call(T->st, 32, m, 128, tagw(1, T->n++, 0), T->O); memcpy(T->st, T->O, 32); } }
// the least nonce from first on and below lim, or -1
static long grind(Tr *T, const u8 *last, int len, int g, u64 first, u64 lim) {
  u64 w[20] = {0}; memcpy(w, T->st, 32); memcpy(w + 4, last, len); V S[25], mask = _mm512_set1_epi64((1ULL << g) - 1);
  for (u64 c = first; c < lim; c += 8) {
    for (int i = 0; i < 25; i++) S[i] = i < 20 ? _mm512_set1_epi64(w[i]) : ZE;
    S[20] = _mm512_add_epi64(_mm512_set1_epi64(tagw(1, T->n, c)), IOTA8); kp8(S, 24); row_calls += 8;
    int k = _mm512_testn_epi64_mask(S[20], mask);
    if (k) { int j = __builtin_ctz(k); if (c + j >= lim) return -1; for (int i = 0; i < 21; i++) T->O[i] = ((u64 *)&S[i])[j]; return c + j; }
  }
  return -1;
}
static F send(Tr *T, const F *l, int n, int g) {
  int len = 16 * n, o = (len - 1) / 128 * 128; memcpy(T->p, l, len); absorb(T, T->p, len);
  long c = grind(T, T->p + o, len - o, g, row_first, 1ULL << (g + 7)); if (c < 0) T->bad = 1;
  T->p += len; memcpy(T->p, &c, 4); T->p += 4; memcpy(T->st, T->O, 32); T->n++; return ldf(T->O + 4);
}
static F recv(Tr *T, F *l, int n, int g) {
  int len = 16 * n, o = (len - 1) / 128 * 128; u32 c; memcpy(l, T->q, len); memcpy(&c, T->q + len, 4); absorb(T, T->q, len);
  if (T->least && (c >> (g + 7) || grind(T, T->q + o, len - o, g, 0, c) >= 0)) T->bad = 1;
  call(T->st, 32, T->q + o, len - o, tagw(1, T->n++, c), T->O); if (T->O[20] & ((1ULL << g) - 1)) T->bad = 1;
  T->q += len + 4; memcpy(T->st, T->O, 32); return ldf(T->O + 4);
}
static void taus(const Tr *T, F *ta) { static const int ix[9] = {0, 1, 2, 3, 4, 5, 6, 7, 6}; for (int j = 0; j < NV; j++) ta[j] = ldf(T->O + 4 + 2 * ix[j]); ta[6] = XHI; }
static void seeds(const Row *R, const u64 *cap, F (*z)[8]) { u64 o[21]; call(cap, 32, 0, 0, tagw(4, 0, 0), o);
  for (int q = 0; q < R->rho; q++) { z[q][0] = ldf(o + 4 * q); for (int i = 1; i < R->w + 2; i++) z[q][i] = fm(z[q][i - 1], ldf(o + 4 * q + 2)); } }
static void basis(int x, int K, F *v) { v[0] = F1; for (int j = 0, n = 1; n < K; j++, n *= 2) { F o = WF[x >> j]; for (int i = 0; i < n && n + i < K; i++) v[n + i] = fm(v[i], o); } }
static int place(const Row *R, const Tr *T, int j) { return (j << R->d) + (((const uint16_t *)(T->O + 6))[j] & ((1 << R->d) - 1)); }

// rounds on sum_j <A_j, B_j>, with J tables of 2^rounds entries at stride st
static void plain(Tr *T, F *A, F *B, int J, int st, int rounds, const F *pad, int g, F *rs) {
  for (int r = 0; r < rounds; r++) { int len = 1 << (rounds - r); F h[2] = {pad[-2 * r], pad[-2 * r - 1]};
    for (int j = 0; j < J; j++) { F *a = A + j * st, *b = B + j * st; for (int i = 0; i < len; i += 2) h[0] = fx(h[0], fm(a[i], b[i])), h[1] = fx(h[1], fm(fx(a[i], a[i + 1]), fx(b[i], b[i + 1]))); }
    F c = rs[r] = send(T, h, 2, g);
    for (int j = 0; j < J; j++) { F *a = A + j * st, *b = B + j * st; for (int i = 0; i < len; i += 2) a[i / 2] = fx(a[i], fm(c, fx(a[i], a[i + 1]))), b[i / 2] = fx(b[i], fm(c, fx(b[i], b[i + 1]))); } }
}
typedef struct { F l, h; } W2;   // unreduced sums of (64-bit word) x (element)
AI void wmac(W2 *s, u64 w, F e) { F x = _mm_cvtsi64_si128(w); s->l = fx(s->l, _mm_clmulepi64_si128(x, e, 0)); s->h = fx(s->h, _mm_clmulepi64_si128(x, e, 0x10)); }
AI F wred(W2 s) { return fred(fx(s.l, _mm_slli_si128(s.h, 8)), _mm_srli_si128(s.h, 8)); }

// head = s, v, v', psi (128 bytes); in = the 16 input words; key = the 160 bytes of each mask call. Returns 0 for a refusal.
static int row_prove(const Row *R, const u8 *head, const u64 *in, const u8 *key, u8 *out) {
  int w = R->w, m = R->m, n = R->n, H = R->H, K0 = R->K0, K1 = R->K1, NS = R->NS, L = R->L, N = R->N, gx = R->x - 2;
  static __thread u64 y[MAXW], O[3][512]; static __thread F sym[1024], D[256], tb[128][8], val[MAXN + 128][8]; static __thread u8 col[MAXN][128], lv[4][MAXN * 32 + 256];
  trace(R, in, (const u64 *)(head + 32), y, O);
  // masks, symbols and pads
  int Z = 4 * ((NS + 3) / 4 + 1), nm = (Z + 8 * K1 + 63) / 64; V S[25];
  for (int b = 0; b < nm; b++) { for (int i = 0; i < 25; i++) S[i] = i < 20 ? _mm512_set1_epi64(((const u64 *)key)[i]) : ZE;
    S[20] = _mm512_add_epi64(_mm512_set1_epi64(tagw(5, 0, 8 * b)), IOTA8); kp8(S, 24); row_calls += 8; t8(S + 4); t8(S + 12);
    for (int j = 0; j < 8; j++) VS(sym + 64 * b + 8 * j, S[4 + j]), VS(sym + 64 * b + 8 * j + 4, S[12 + j]); }
  for (int j = 0; j < NS; j++) D[j] = lm_ap(&VAL, j < n ? ldf(y + 2 * j) : sym[j + 4]);
  F *pad = D + NS - 1;   // pad k is pad[-k]
  pad[-(L + 46)] = fm(pad[-(L + 44)], pad[-(L + 45)]);
  for (int b = 0; b < 7; b++) pad[-(L + 54 + b)] = map1(pad[-(L + 47 + b)], FROB[b]);
  memset(tb, 0, sizeof tb);
  for (int c = 0; c < K1; c++) for (int i = 0; i < 8; i++)
    if (i <= w && c >= H) { if (c < K0) tb[c][i] = D[i * m + c - H]; } else if (c < K0 || i == w + 2) tb[c][i] = lm_ap(&VAL, sym[Z + 8 * c + i]);
  // columns: the eight polynomials side by side
  for (int o = 0; o < N; o += 128) { E a[128]; for (int c = 0; c < 128; c++) a[c] = ldE(tb[c]);
    for (int k = 6; k >= 0; k--) for (int s = 0; s < 128 && o + s < N; s += 2 << k) { E t = eb(WF[(o + s) >> k]);
      for (int i = s; i < s + (1 << k); i++) { a[i] = ex(a[i], em(t, a[i + (1 << k)])); a[i + (1 << k)] = ex(a[i + (1 << k)], a[i]); } }
    for (int p = 0; p < 128 && o + p < N; p++) { if (!o) stE(val[p], a[p]);
      // ldE puts symbols 0 4 1 5 2 6 3 7 in the eight lanes
      E u = ap(a[p], UNVAL); V ix = _mm512_setr_epi64(0, 2, 4, 6, 1, 3, 5, 7), l = _mm512_permutexvar_epi64(ix, u.l), h = _mm512_permutexvar_epi64(ix, u.h);
      for (int G = 0; G < 2; G++) VS(col[o + p] + 64 * G, _mm512_permutex2var_epi8(l, COLPERM[G], h)); } }
  for (int p = 0; p < N; p += 8) { call8((const u64 *)head, 4, col[p], 128, _mm512_add_epi64(_mm512_set1_epi64(tagw(2, 0, p)), IOTA8), S); digests8(S, lv[0] + 32 * p); }
  int nl = R->d / 2;
  for (int l = 0, c = N / 4; l < nl; l++, c /= 4) for (int p = 0; p < c; p += 8) { call8(0, 0, lv[l] + 128 * p, 128, _mm512_add_epi64(_mm512_set1_epi64(tagw(3, l + 1, p)), IOTA8), S); digests8(S, lv[l + 1] + 32 * p); }
  Tr T = {.p = out}; call(R->cid, 32, head, 128, tagw(1, T.n++, 0), T.O); memcpy(T.st, T.O, 32);
  for (int i = 0; i < R->ntop; i += 4) { call(T.st, 32, lv[nl] + 32 * i, 32 * (R->ntop - i < 4 ? R->ntop - i : 4), tagw(1, T.n++, 0), T.O); memcpy(T.st, T.O, 32); }
  memcpy(T.p, T.st, 32); T.p += 32; F z[5][8] = {0}; seeds(R, T.st, z);
  // the masked combination, from its values on the first 128 points
  F g[128];
  for (int p = 0; p < 128; p++) { F b[8]; basis(p, R->rho, b); V c0 = ZE, c1 = ZE;
    for (int q = 0; q < R->rho; q++) { V x = _mm512_broadcast_i32x4(b[q]); c0 = vx(c0, vm(x, VL(z[q]))); c1 = vx(c1, vm(x, VL(z[q] + 4))); }
    g[p] = fx(val[p][w + 2], vh(vx(vm(c0, VL(val[p])), vm(c1, VL(val[p] + 4))))); }
  ifft(g, 7, 0); send(&T, g, K1, 3 + gx + 2); F ta[NV], rh[NV], e[256]; taus(&T, ta);
  // phase 1. The first four rounds work on words, each read as the element sum of bit l times X^l.
  for (int j = 0; j < 4; j++) { int q = 1 << j; F eq[16], h[2] = {pad[-(L + 2 * j)], pad[-(L + 2 * j + 1)]}; eqv(ta + j + 1, NV - 1 - j, e); eqv(rh, j, eq);
    for (int c = 0; c < q; c++) { W2 s = {0}; for (int i = 0; 2 * q * i < R->nr; i++) wmac(&s, O[2][2 * q * i + c] ^ O[2][2 * q * i + q + c], e[i]); h[0] = fx(h[0], fm(eq[c], wred(s)));
      for (int d = c; d < q; d++) { W2 s0 = {0}, s1 = {0};
        for (int i = 0; 2 * q * i < R->nr; i++) { const u64 *a = O[0] + 2 * q * i, *b = O[1] + 2 * q * i; u64 u = a[c] ^ a[q + c], v = b[d] ^ b[q + d], x = (a[c] & v) ^ (u & b[d]), t = u & v;
          if (d != c) { u = a[d] ^ a[q + d]; v = b[c] ^ b[q + c]; x ^= (a[d] & v) ^ (u & b[c]); t ^= u & v; }
          wmac(&s0, x, e[i]); wmac(&s1, t, e[i]); }
        F k = fm(eq[c], eq[d]); h[0] = fx(h[0], fm(k, wred(s0))); h[1] = fx(h[1], fm(k, wred(s1))); } }
    rh[j] = send(&T, h, 2, 1 + gx + 2); }
  static __thread F A[32][64], B[32][64], tab[2][256]; F C[32], eq[16]; eqv(rh, 4, eq); int ng = (R->nr + 15) / 16;
  for (int h = 0; h < 2; h++) { tab[h][0] = F0; for (int k = 0; k < 8; k++) for (int i = 0; i < 1 << k; i++) tab[h][(1 << k) + i] = fx(tab[h][i], eq[8 * h + k]); }
  memset(A, 0, sizeof A); memset(B, 0, sizeof B); memset(C, 0, sizeof C);
  for (int i = 0; i < ng; i++) { V a0 = VL(O[0] + 16 * i), a1 = VL(O[0] + 16 * i + 8), b0 = VL(O[1] + 16 * i), b1 = VL(O[1] + 16 * i + 8); W2 s = {0};
    for (int l = 0; l < 64; l++) { V k = _mm512_set1_epi64(1ULL << l); W2 t = {0}; wmac(&t, 1ULL << l, fx(tab[0][_mm512_test_epi64_mask(a0, k)], tab[1][_mm512_test_epi64_mask(a1, k)])); A[i][l] = wred(t);
      B[i][l] = fx(tab[0][_mm512_test_epi64_mask(b0, k)], tab[1][_mm512_test_epi64_mask(b1, k)]); }
    for (int c = 0; c < 16; c++) wmac(&s, O[2][16 * i + c], eq[c]); C[i] = wred(s); }
  for (int j = 4; j < NV; j++, ng = (ng + 1) / 2) { F h[2] = {pad[-(L + 2 * j)], pad[-(L + 2 * j + 1)]}; eqv(ta + j + 1, NV - 1 - j, e);
    for (int i = 0; i < ng; i += 2) { V s0 = ZE, s1 = ZE;
      for (int l = 0; l < 64; l += 4) { V a = VL(A[i] + l), b = VL(B[i] + l), u = vx(a, VL(A[i + 1] + l)), v = vx(b, VL(B[i + 1] + l)); s0 = vx3(s0, vm(a, v), vm(u, b)); s1 = vx(s1, vm(u, v)); }
      h[0] = fx(h[0], fm(e[i / 2], fx(vh(s0), fx(C[i], C[i + 1])))); h[1] = fx(h[1], fm(e[i / 2], vh(s1))); }
    F r = rh[j] = send(&T, h, 2, 1 + gx + 2); V rv = _mm512_broadcast_i32x4(r);
    for (int i = 0; i < ng; i += 2) { for (int l = 0; l < 64; l += 4) { V a = VL(A[i] + l), b = VL(B[i] + l); VS(A[i / 2] + l, vx(a, vm(rv, vx(a, VL(A[i + 1] + l))))); VS(B[i / 2] + l, vx(b, vm(rv, vx(b, VL(B[i + 1] + l))))); }
      C[i / 2] = fx(C[i], fm(r, fx(C[i], C[i + 1]))); }
    int k = (ng + 1) / 2; if (k < 32) memset(A[k], 0, 1024), memset(B[k], 0, 1024), C[k] = F0; }
  // phases 2 and 3
  F s[6], ab[2], rr[7], sg[7], u[3]; plain(&T, A[0], B[0], 1, 0, 6, pad - (L + 18), 1 + gx + 2, s);
  ab[0] = fx(A[0][0], pad[-(L + 44)]); ab[1] = fx(B[0][0], pad[-(L + 45)]); F th = send(&T, ab, 2, 1 + gx + 2);
  // phase 4: six rounds by kind, then the two words of a symbol
  static __thread F GX[MAXK][64], W[MAXK][64], acc[MAXT], la[MAXW], lb[MAXW]; kinds(R, s, th, GX); pairs(R, rh, acc); memset(W, 0, sizeof W); memset(la, 0, sizeof la);
  for (int q = 0; q < R->npair; q++) if (R->pair[q].i < R->nw) spread(W[R->pair[q].k], y[R->pair[q].i], acc[q]);
  plain(&T, GX[0], W[0], R->nk, 64, 6, pad - (L + 30), 1 + gx + 2, rr);
  for (int q = 0; q < R->npair; q++) if (R->pair[q].i < R->nw) la[R->pair[q].i] = fx(la[R->pair[q].i], fm(acc[q], GX[R->pair[q].k][0]));
  { static __thread LM t; F er[128] = {0}; eqv(rr, 6, er); for (int b = 0; b < 8; b++) { t.t[b][0] = F0; for (int k = 0; k < 8; k++) for (int i = 0; i < 1 << k; i++) t.t[b][(1 << k) + i] = fx(t.t[b][i], er[8 * b + k]); }
    for (int i = 0; i < R->nw; i++) { F v = F0; for (int b = 0; b < 8; b++) v = fx(v, t.t[b][y[i] >> 8 * b & 255]); lb[i] = v; } }
  plain(&T, la, lb, n, 2, 1, pad - (L + 42), 1 + gx + 2, rr + 6); F mu[256]; for (int j = 0; j < n; j++) mu[j] = la[2 * j];
  // phase 5: a_k = ck_k sum_j mu_j W_j^(2^-k), level by level in the tower basis
  F M[128] = {0}, a[128], f[128], ck[128]; for (int j = 0; j < n; j++) spread(M, y[2 * j], mu[j]), spread(M + 64, y[2 * j + 1], mu[j]);
  for (int I = 0; I < 128; I++) f[bidx(I)] = M[I];
  for (int i = 0; i < 7; i++) { int h = 1 << i;
    for (int o = 0; o < 128; o += 2 * h) for (int k = 0; k < 2 * h; k++) a[o + k] = fx(f[o + (k & (h - 1))], fm(f[o + h + (k & (h - 1))], TF[i][k]));
    memcpy(f, a, sizeof f); }
  switch_start(rr, ck); for (int k = 0; k < 128; k++) a[k] = fm(ck[k], f[-k & 127]);
  for (int b = 0; b < 7; b++) { F h = pad[-(L + 47 + b)]; for (int k = 0; k < 128; k++) if (k >> b & 1) h = fx(h, a[k]);
    sg[b] = send(&T, &h, 1, gx + 2); switch_step(a, b, sg[b]); switch_step(ck, b, sg[b]); }
  // phase 6: the rows of the table
  F pw[128], Aw[256] = {0}, ca[64][8] = {0}, cd[64][8] = {0}, eu[8], ee[64], av[64], ws[64], G[64], P[64];
  pad_weights(R, ta, rh, s, ab[0], ab[1], th, rr, sg, pw); symbol_weights(R, ck, mu, Aw);
  for (int k = L; k < L + PADS; k++) Aw[NS - 1 - k] = pw[k];
  for (int c = 0; c < m; c++) for (int i = 0; i < w; i++) ca[c][i] = Aw[i * m + c], cd[c][i] = D[i * m + c];
  plain(&T, ca[0], cd[0], m, 8, R->LR, pad - 1, 1 + gx + 2, u); eqv(u, R->LR, eu); weigh(pw, m, u, R->LR, 1);
  for (int c = 0; c < m; c++) av[c] = ca[c][0], ws[c] = cd[c][0], ee[c] = pw[m - 1 - c], G[c] = tb[H + c][w + 1], P[c] = tb[H + c][w];
  if (fz(av[m - 1]) || fz(eu[n / m])) return 0;
  F nn[3] = {dotn(ee, G, m), fx(dotn(av, G, m), dotn(ee, ws, m)), dotn(av, P, m)}, be = send(&T, nn, 3, 2 + gx + 2), co[8], Y[128];
  if (fz(be) || fz(fx(fm(be, av[n % m]), ee[n % m]))) return 0;
  for (int i = 0; i < w; i++) co[i] = fm(be, eu[i]);
  co[w] = fs(be); co[w + 1] = F1; co[w + 2] = F0;
  for (int c = 0; c < K0; c++) Y[c] = vh(vx(vm(VL(co), VL(tb[c])), vm(VL(co + 4), VL(tb[c] + 4))));
  send(&T, Y, K0, R->gq);
  for (int j = 0; j < R->t; j++) { int x = place(R, &T, j); memcpy(T.p, col[x], 128); T.p += 128;
    for (int l = 0; l < nl; l++) for (int i = 1; i < 4; i++) memcpy(T.p, lv[l] + 32 * (x >> 2 * l ^ i), 32), T.p += 32;
    if (R->cf) memcpy(T.p, lv[nl] + 32 * (x >> 2 * nl ^ 1), 32), T.p += 32; }
  return !T.bad;
}

// least: also require the least nonces
static int row_verify(const Row *R, const u8 *head, const u8 *pf, int len, int least) {
  if (len != R->bytes) return 0;
  int w = R->w, m = R->m, n = R->n, H = R->H, K0 = R->K0, K1 = R->K1, NS = R->NS, L = R->L, x = R->x;
  Tr T = {.q = pf + 32, .least = least}; u64 D[21]; call(R->cid, 32, head, 128, tagw(1, 0, 0), D);
  memcpy(T.st, pf, 32); T.n = 1 + (R->ntop + 3) / 4; F z[5][8] = {0}, g[128] = {0}, Y[128] = {0}, ta[NV], rh[NV], s[6], rr[7], sg[7], u[3], h[3], ab[2], S = F0; seeds(R, T.st, z);
  recv(&T, g, K1, 3 + x); taus(&T, ta);
  for (int j = 0; j < NV; j++) { F r = rh[j] = recv(&T, h, 2, 1 + x); S = fx(S, fx(fm(fx(ta[j], r), h[0]), fm(fx(ta[j], fs(r)), h[1]))); }
#define PLAIN(rs, k) for (int j = 0; j < k; j++) { F r = rs[j] = recv(&T, h, 2, 1 + x); S = fx(fx(h[0], fm(r, fx(S, h[1]))), fm(fs(r), h[1])); }
  PLAIN(s, 6)
  F th = recv(&T, ab, 2, 1 + x); S = fx(S, fx(fm(ab[0], fx(ab[1], th)), fm(fs(th), ab[1])));
  static __thread F GX[MAXK][64], acc[MAXT]; kinds(R, s, th, GX); pairs(R, rh, acc);
  for (int q = 0; q < R->npair; q++) { int i = R->pair[q].i - R->nw; if (i < 0) continue;
    u64 v = i < R->np ? ((const u64 *)(head + 32))[i] : R->cst[i - R->np]; F t = F0; for (; v; v &= v - 1) t = fx(t, GX[R->pair[q].k][__builtin_ctzll(v)]); S = fx(S, fm(t, acc[q])); }
  PLAIN(rr, 7)
  F er[128], kap[MAXK][2], mu[256] = {0}, ck[128], pw[128], Aw[256] = {0}, eu[8]; eqv(rr, 7, er);
  for (int k = 0; k < R->nk; k++) kap[k][0] = fdot(er, GX[k], 64), kap[k][1] = fdot(er + 64, GX[k], 64);
  for (int q = 0; q < R->npair; q++) { int i = R->pair[q].i; if (i < R->nw) mu[i / 2] = fx(mu[i / 2], fm(acc[q], kap[R->pair[q].k][i & 1])); }
  switch_start(rr, ck);
  for (int b = 0; b < 7; b++) { F c = sg[b] = recv(&T, h, 1, x); S = fx(S, fx(h[0], fm(c, map1(h[0], FROB[b])))); switch_step(ck, b, c); }
  pad_weights(R, ta, rh, s, ab[0], ab[1], th, rr, sg, pw); symbol_weights(R, ck, mu, Aw);
  for (int k = L; k < L + PADS; k++) Aw[NS - 1 - k] = pw[k];
  PLAIN(u, R->LR)
  eqv(u, R->LR, eu); weigh(pw, m, u, R->LR, 1);
  F be = recv(&T, h, 3, 2 + x), b2 = fs(be), v = fx(fx(h[0], fm(be, h[1])), fm(b2, fx(S, fm(be, h[2])))); recv(&T, Y, K0, R->gq);
  for (int c = 0; c < m; c++) { F a = F0; for (int i = 0; i < w; i++) a = fx(a, fm(eu[i], Aw[i * m + c])); v = fx(v, fm(fx(fm(be, a), pw[m - 1 - c]), Y[H + c])); }
  if (T.bad || !fz(v)) return 0;
  u8 tops[128 * 32]; int nl = R->d / 2;
  for (int j = 0; j < R->t; j++) { int p = place(R, &T, j); const u8 *c = T.q; T.q += 128; F U[8], N[128] = {0}; basis(p, K1, N);
    for (int i = 0; i < 8; i++) { u8 b[16]; for (int k = 0; k < 16; k++) b[k] = c[i / 4 * 64 + 4 * k + i % 4]; U[i] = lm_ap(&VAL, ldf(b)); }
    F t = fx(fx(fdot(Y, N, 128), fm(be, dotn(eu, U, w))), fx(fm(b2, U[w]), U[w + 1])), q = fx(fdot(g, N, 128), U[w + 2]);
    for (int k = 0; k < R->rho; k++) q = fx(q, fm(N[k], dotn(z[k], U, w + 2)));
    if (!fz(t) || !fz(q)) return 0;
    u64 d[21]; call(head, 32, c, 128, tagw(2, 0, p), d);
    for (int l = 0; l < nl; l++) { u8 b[128]; int o = p >> 2 * l & 3; memcpy(b + 32 * o, d, 32); for (int i = 1; i < 4; i++) memcpy(b + 32 * (o ^ i), T.q, 32), T.q += 32; call(b, 128, 0, 0, tagw(3, l + 1, p >> (2 * l + 2)), d); }
    int o = p >> 2 * nl; memcpy(tops + 32 * o, d, 32); if (R->cf) memcpy(tops + 32 * (o ^ 1), T.q, 32), T.q += 32; }
  for (int i = 0; i < R->ntop; i += 4) call(D, 32, tops + 32 * i, 32 * (R->ntop - i < 4 ? R->ntop - i : 4), tagw(1, 1 + i / 4, 0), D);
  return !memcmp(D, pf, 32);
}
