// The circuit files: programs, schedule, positions and formats, with the tests made on loading.
#include "seal.h"
#define NOL 0xffffffffu
static u64 rd(const u8 *b, size_t o, int n) { u64 x = 0; memcpy(&x, b + o, n); return x; }
typedef struct { u8 kind, z0, hint, z1; u32 map, c, src, ln[4], x0, xn, l0, ln_, t0, tn; } Wire;   // kind 0 view, 1 sum, 2 public word, 3 hint
typedef struct __attribute__((packed, aligned(4))) { u32 op, d, a, b; u64 c; } Op;
typedef struct __attribute__((packed, aligned(4))) { u32 ln[6], z[2]; u64 c[2]; } Fix;   // halves: lanes 0, 1, 4 and 2, 3, 5
typedef struct {
  u32 nc, nh, npub, rl, emap, nop, nw, nx, naz, nl, nt, nk, nm, nfx;
  const Op *op; const Wire *w; const u32 *X, *az, (*L)[2], (*T)[2]; const Fix *fx;
  F *k, (*mp)[128], *half;             // constants and maps, copied (the table of anchors is written into the last constants); half = the maps, 64 entries at a time
} Prog;
typedef struct { u32 n; const u32 *a; } Arr;
typedef struct {
  Dg digest; int la, nf; Prog P, V, S;
  int DM, LC, NRB; Arr ord, pull[8], cov[8], t0[8], tv[8], tw[8];
  u32 nword; const u32 *word;              // the words that a lane reads
  u32 nlane, Z, neu; u32 *pos; u64 *kap;   // In lanes (25 a site): position or NOL, constant
  Format f[32];
} Image;
#define NEED(c) do { if (!(c)) { fprintf(stderr, "circuit files: test fails at %s:%d\n", __FILE__, __LINE__); return 0; } } while (0)

static int load_prog(Prog *P, const u8 *b, size_t len) {
  static const int sz[9] = {24, 56, 4, 4, 8, 8, 16, 16, 48}; size_t o = 24; const u8 *p[9]; u64 n[9];
  NEED(len >= 24);
  for (int s = 0; s < 9; s++) { NEED(o + 8 <= len); n[s] = rd(b, o, 8); NEED(n[s] <= len); p[s] = b + o + 8; o += 8 + sz[s] * n[s]; }
  NEED(o == len && n[7] % 128 == 0);
  *P = (Prog){rd(b, 0, 4), rd(b, 4, 4), rd(b, 8, 4), rd(b, 12, 4), rd(b, 20, 4), n[0], n[1], n[2], n[3], n[4], n[5], n[6], n[7] / 128, n[8],
    (void *)p[0], (void *)p[1], (void *)p[2], (void *)p[3], (void *)p[4], (void *)p[5], (void *)p[8], mem(16 * n[6] + 64), mem(16 * n[7] + 2112)};
  P->half = (F *)P->mp; memcpy(P->k, p[6], 16 * n[6]); memcpy(P->mp, p[7], 16 * n[7]);
  NEED(P->nc <= 4096 && P->nh <= 49152 && P->emap < P->nm);
  for (int i = 0; i < 128; i++) NEED(fu(P->mp[0][i]) == (u128)1 << i);
  // every lane read is a lane of a call or of a hint, and Out is read only at calls; wires name earlier wires
#define OKLANE(l) ((l) == NOL || (l) < 50 * P->nc || ((l) % 2 == 0 && (l) % 50 < 48 && ((l) / 50 - P->nc) * 12 + (l) % 50 / 4 < P->nh))
  for (u32 i = 0; i < P->nw; i++) { const Wire *w = P->w + i;
    if (w->kind == 1) { NEED(w->c < P->nk && (u64)w->x0 + w->xn <= P->nx && (u64)w->l0 + w->ln_ <= P->nl && (u64)w->t0 + w->tn <= P->nt);
      for (u32 j = 0; j < w->xn; j++) NEED(P->X[w->x0 + j] < i);
      for (u32 j = 0; j < w->ln_; j++) NEED(P->L[w->l0 + j][0] < i && P->L[w->l0 + j][1] < P->nk);
      for (u32 j = 0; j < w->tn; j++) NEED(P->T[w->t0 + j][0] < i && P->T[w->t0 + j][1] < i);
    } else if (w->kind == 2) NEED(w->c < P->npub + 4);
    else { NEED((w->kind == 0 || w->kind == 3) && w->map < P->nm); for (int j = 0; j < 4; j++) NEED(OKLANE(w->ln[j]));
      if (w->kind == 3) { NEED(w->c < P->nm && w->src < i && w->ln[0] != NOL && w->ln[2] != NOL && w->ln[1] == NOL && w->ln[3] == NOL);
        if (w->hint == 2) { NEED((u64)w->x0 + 8 <= P->nx); for (int j = 0; j < 8; j++) NEED(P->X[w->x0 + j] < i); } } } }
  for (u32 i = 0; i < P->naz; i++) NEED(P->az[i] < P->nw);
  for (u32 i = 0; i < P->nfx; i++) for (int j = 0; j < 6; j++) NEED(OKLANE(P->fx[i].ln[j]));
  return 1;
}

// Section S1, positions
static void positions(Image *I) {
  const Prog *P = &I->P; u32 nl = (P->nc + (P->nh + 11) / 12 + 63) / 64 * 1600, FREE = NOL - 1;
  u32 *src = malloc(4 * nl), *mem = malloc(4 * nl); u64 *memc = malloc(8 * nl), *ka = calloc(nl, 8);
  for (u32 i = 0; i < nl; i++) src[i] = i / 25 < P->nc || (i % 25 < 24 && 12 * (i / 25 - P->nc) + i % 25 / 2 < P->nh) ? FREE : NOL, mem[i] = NOL;
  for (u32 r = 0; r < P->nfx; r++) for (int h = 0; h < 2; h++) {
    const u32 *p = P->fx[r].ln, l[3] = {p[2 * h], p[2 * h + 1], p[4 + h]}; u32 a[3], o[3]; int na = 0, no = 0; u64 c = P->fx[r].c[h];
    for (int j = 0; j < 3; j++) if (l[j] != NOL) { if (l[j] & 1) o[no++] = l[j] / 2; else a[na++] = l[j] / 2; }
    if (na == 1 && no == 1) { if (mem[o[0]] == NOL) mem[o[0]] = a[0], memc[o[0]] = c; else a[na++] = mem[o[0]], c ^= memc[o[0]], no = 0; }
    if (!no && na && na <= 2) { u32 hi = na == 2 && a[1] > a[0] ? a[1] : a[0], lo = na == 2 ? a[0] + a[1] - hi : NOL; if (src[hi] == FREE && lo != hi) src[hi] = lo, ka[hi] = c; }
  }
  u32 n = 0; I->pos = malloc(4 * nl);
  for (u32 i = 0; i < nl; i++) if (src[i] == FREE) I->pos[i] = n++; else if (src[i] == NOL) I->pos[i] = NOL; else I->pos[i] = I->pos[src[i]], ka[i] ^= ka[src[i]];
  I->nlane = nl; I->Z = n; I->kap = ka; free(src); free(mem); free(memc);
}

// Section 2, the two tests on the schedule
static int cmp3(const void *a, const void *b) { return memcmp(a, b, 12); }
static int schedule_test(const Image *I) {
  const Prog *P = &I->P; u8 *in = calloc(P->nw, 1), *done = calloc(P->nw, 1); u32 (*x)[3] = malloc(12 * (size_t)P->nt + 12), (*y)[3] = malloc(12 * (size_t)P->nt + 12), nx = 0, ny = 0;
  for (u32 i = 0; i < I->ord.n; i++) { NEED(I->ord.a[i] < P->nw && (!i || I->ord.a[i - 1] < I->ord.a[i])); in[I->ord.a[i]] = 1; }
  for (u32 i = 0; i < P->naz; i++) NEED(in[P->az[i]]);
#define TRIPLE(v, n, s, a, b) (v[n][0] = s, v[n][1] = a < b ? a : b, v[n++][2] = a < b ? b : a)
  for (int l = I->DM; l >= 0; l--) {
    for (u32 j = 0; j < I->pull[l].n; j++) { u32 s = I->pull[l].a[j]; NEED(s < P->nw && in[s] && !done[s] && P->w[s].kind == 1); done[s] = 1; const Wire *w = P->w + s;
      for (u32 t = 0; t < w->xn; t++) NEED(in[P->X[w->x0 + t]] && !done[P->X[w->x0 + t]]);
      for (u32 t = 0; t < w->ln_; t++) NEED(in[P->L[w->l0 + t][0]] && !done[P->L[w->l0 + t][0]]);
      for (u32 t = 0; t < w->tn; t++) { NEED(nx < P->nt); TRIPLE(x, nx, s, P->T[w->t0 + t][0], P->T[w->t0 + t][1]); } }
    u32 E = I->cov[l].n; if (!l) break;
    NEED(E > 0 && E < 32000 && I->t0[l].n == E + 1 && I->tv[l].n == I->tw[l].n && I->t0[l].a[0] == 0 && I->t0[l].a[E] == I->tv[l].n);
    for (u32 e = 0; e < E; e++) { u32 u = I->cov[l].a[e]; NEED(u < P->nw && in[u] && !done[u] && I->t0[l].a[e] <= I->t0[l].a[e + 1] && I->t0[l].a[e + 1] <= I->tv[l].n);
      for (u32 j = I->t0[l].a[e]; j < I->t0[l].a[e + 1]; j++) { u32 w = I->tv[l].a[j], s = I->tw[l].a[j]; NEED(w < P->nw && s < P->nw && in[w] && !done[w] && done[s] && ny < P->nt); TRIPLE(y, ny, s, u, w); } }
  }
  for (u32 i = 0; i < I->ord.n; i++) NEED(P->w[I->ord.a[i]].kind != 1 || done[I->ord.a[i]]);
  qsort(x, nx, 12, cmp3); qsort(y, ny, 12, cmp3); NEED(nx == ny && !memcmp(x, y, 12 * (size_t)nx));
  free(in); free(done); free(x); free(y); return 1;
}

static int pads_used(const Image *I, const Format *f) {
  int n = 1 + 2 * (I->LC + 6) + 24 * (2 * (f->LN + I->LC + 6) + 21) + 2 * (f->PB + 6) + 1 + 14;
  for (int l = 1; l <= I->DM; l++) n += 2 * (f->LN + lg(I->cov[l].n + 1)) + 1;
  return n;
}

static int load_image(Image *I, const u8 *m, size_t len) {
  NEED(len >= 1024 && rd(m, 0, 8) == 0x6567616d692d7170 && rd(m, 24, 8) == 19);
  const u8 *s[19]; u64 n[19]; size_t o = 1024;
  for (int i = 0; i < 19; i++) { n[i] = rd(m, 8 * (24 + i), 8); NEED(n[i] <= len); s[i] = m + o; o += (n[i] + 63) / 64 * 64; }
  NEED(o == len);
  I->la = rd(m, 8 * 14, 8); I->nf = rd(m, 8 * 12, 8); NEED((ITEMS == 1 || (I->la >= 2 && I->la <= 15)) && I->nf > 0 && I->nf <= 32 && n[0] == 240 * (u64)I->nf && n[9] >= 240 * (u64)I->nf);
#ifdef WITH_LANE
  NEED(load_prog(&I->P, s[4], n[4]) && I->P.npub == 4 && (I->nword = lane_load(s[14], n[14], &I->word)));
  const Prog *P = &I->P; I->S = *P; memset(P->mp[I->P.nm++], 0, 2048);   // the last map holds the weights of a word's bits
  for (u32 i = 0; i < 2 * I->nword; i++) NEED(OKLANE(I->word[i]) && (I->word[i] == NOL || I->word[i] % 2 == i / I->nword));
#else
  NEED(load_prog(&I->P, s[4], n[4]) && load_prog(&I->V, s[16], n[16]) && load_prog(&I->S, s[15], n[15]));
  const Prog *P = &I->P; NEED(P->npub == 8 && I->V.npub == 8 && I->S.npub == 4 && I->V.rl >= 64 && I->S.rl >= 32 && P->nc == I->V.nc + I->S.nc && P->nh == I->V.nh + I->S.nh + 1 && P->nk >= 2u << I->la);
#endif
  const u32 *v = (const u32 *)s[5]; NEED(n[5] >= 12); I->DM = v[0]; I->LC = v[1]; I->NRB = v[2]; NEED(v[0] <= 7 && v[1] <= 8 && v[2] <= 16);
  o = 3;
  for (int i = 0; i < 6 + 5 * I->DM; i++) { NEED(4 * o + 4 <= n[5] && 4 * (o + 1 + v[o]) <= n[5]); Arr a = {v[o], v + o + 1}; o += 1 + a.n; int l = (i - 1) / 5;
    if (!i) I->ord = a; else (Arr *[]){I->pull, I->cov, I->t0, I->tv, I->tw}[(i - 1) % 5][l] = a; }
  positions(I); I->neu = (P->nc + 63) / 64;
  NEED(I->nlane / 1600 <= 1u << I->LC && P->naz > 0 && P->naz + P->nfx <= 1u << I->NRB && schedule_test(I));
  for (int i = 0; i < I->nf; i++) { const u32 *u = (const u32 *)(s[0] + 240 * i); Format *f = I->f + i;
    NEED(u[2] >= 4 && u[2] <= 8 && u[6] == 130 && u[7] == I->Z && u[3] >= 16 && u[3] <= 8192 && (u[3] % 128 == 0 || u[3] == 16 || u[3] == 32 || u[3] == 64) && (!i || u[3] > (u32)f[-1].n) && u[5] >= 3 && u[5] <= 4);
    for (int j = 12; j < 44; j++) NEED(u[j] < 65536);
    f->id = i; f->X = u[2]; f->n = u[3]; f->LN = lg(u[3]); f->hb = u[4]; f->jj = f->LN < 7 ? 7 - f->LN : 0; NEED(f->hb >= 2 + f->jj && f->hb <= 3 + f->jj && f->jj <= I->LC && f->LN + I->NRB <= 32);
    f->NU = (I->Z + (32 << f->hb) - 1) >> (5 + f->hb); f->PB = lg((u64)f->NU << (5 + f->hb)); int g = f->hb - 2 - f->jj;
    f->MU = (11 >> g) + 2; f->blk = (f->n + 127) / 128; f->ub = 13 + f->hb - f->jj; f->nlv = u[5];
    u64 kb = (u64)(f->blk * f->NU + f->MU) << g; int lk = (lg(kb) - 1 < 8 ? 8 : lg(kb) - 1) + 5, sh = 0;
    for (int l = 1; l < f->nlv; l++) sh += u[12 + 8 * l];
    NEED(sh < lk); u64 mf = (kb * 256 + (1ull << sh) - 1) >> sh;
    for (int l = 0; l < f->nlv; l++) { const u32 *q = u + 12 + 8 * l; if (l) lk -= q[0], sh -= q[0];
      f->lv[l] = (Level){l ? q[0] : 8, lk + 4, q[5], q[2], q[3], q[4], q[6] ? q[6] - 1 : 0, (u64)q[1] << lk, mf << sh};
      NEED((l || q[0] == 1) && (l == 0 || q[0] == 4 || q[0] == 5) && (q[6] > 0) == (l == f->nlv - 1) && level_test(f, l, (const u64 *)s[9] + 30 * i + 5 * l)); }
    NEED((ITEMS == 2 || (f->n >= 128 && f->n == 1 << f->LN)) && f->PB >= 6 + f->hb && f->PB <= 17 && f->NU <= 256 && f->MU + f->blk * f->NU <= 8192 && u[19] / 4 % 2 == 1 && pads_used(I, f) <= PADS);
  }
  Dg r = tree96(7, m, len); u64 in[16] = {8, r.w[0], r.w[1], r.w[2], r.w[3], len}, out[8]; G(in, out); memcpy(&I->digest, out, 32);
  return 1;
}

// ---- the list ----
typedef struct { u32 nc, nt, na; int marked; const Dg *e; const Format *f; } List;
static u32 bound(const List *L, u32 i) { return L->marked ? ((const uint16_t *)(L->e + 2 * L->nc + L->na))[i] : L->na - 1; }
static const Dg *anchor(const List *L, u32 j) { return L->e + 2 * L->nc + (j < L->na ? j : L->na - 1); }
static int read_list(Image *I, List *L, const u8 *b, size_t len) {
  if (len < 8) return 0;
  L->nc = rd(b, 0, 4); L->nt = rd(b, 4, 4); L->e = (const Dg *)(b + 8); L->f = 0;
#ifdef WITH_LANE
  if (!L->nc || L->nt || len != 8 + 32 * (u64)L->nc) return 0;
  for (int i = I->nf - 1; i >= 0 && (u32)I->f[i].n >= L->nc; i--) L->f = I->f + i;
  return !!L->f;
#endif
  if (!L->nc || !L->nt || L->nt >> 24 || len != 8 + 32 * (2 * (u64)L->nc + L->nt)) return 0;
  const Dg *z = L->e + 2 * L->nc + L->nt - 1; L->marked = !~(z->w[0] & z->w[1] & z->w[2] & z->w[3]);
  u32 extra = L->marked ? (L->nc + 15) / 16 + 1 : 0; if (L->nt <= extra) return 0;
  L->na = L->nt - extra; if (L->marked ? L->na != 1u << I->la : L->na > 1u << I->la) return 0;
  for (u32 i = 0; i < 2 * L->nc; i++) if (!(L->e[i].w[0] | L->e[i].w[1] | L->e[i].w[2] | L->e[i].w[3])) return 0;
  for (int i = I->nf - 1; i >= 0 && (u32)I->f[i].n >= L->nc; i--) L->f = I->f + i;
  if (!L->f) return 0;
  for (u32 j = 0; j < 1u << I->la; j++) memcpy(I->P.k + I->P.nk - (2 << I->la) + 2 * j, anchor(L, j), 32);
  return 1;
}
// public word t of slot i
static u64 pubword(const List *L, u32 i, u32 t) { if (i >= L->nc) i = L->nc - 1; return t < 4 * ITEMS ? L->e[ITEMS * i + t / 4].w[t % 4] : t == 8 && ITEMS == 2 ? bound(L, i) : 0; }
static Dg session(const Image *I, const List *L, const u8 salt[32]) {
  Dg r = tree96(6, (const u8 *)L->e, 32 * (ITEMS * (size_t)L->nc + L->nt)), d; u64 in[16] = {0}, out[8];
  memcpy(in + 1, &I->digest, 32); memcpy(in + 5, &r, 32); in[9] = L->nc | (u64)L->f->id << 32 | (u64)L->nt << 40; memcpy(in + 10, salt, 32);
  G(in, out); memcpy(&d, out, 32); return d;
}
