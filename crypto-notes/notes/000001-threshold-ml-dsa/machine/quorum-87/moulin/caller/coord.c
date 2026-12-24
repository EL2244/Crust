/* The coordinator. It includes the printed code of parties for ExpandA, the product with A, and public tests; phases and disputes run on core.c, the record and names of a batch on batchcoord.c. */
#define _GNU_SOURCE
#include <prog.c>
#include "hash.h"
#include "coord.h"
#include "coord_math.h"
#include "gauss_tail.h"
#include "core.h"
#include "batchcoord.h"
#include <pthread.h>
#include <sys/mman.h>
#define CD(a, b) (((a) + (b) - 1) / (b))
struct coord { int T, X, nv, kind, f, f2, K, kap, nS, nN, m, nD, k, round, batch, Ka, Kc, M1, M2, wd, nsm, lens[14], nl;
  u8 *ledger, *own[128], pl[256], task[7200], pk[2592], salt[128], rid[64], th[64], nonce[256][64], aud[64], live[32], valid[160], (*sh)[64][192];
  size_t tn; u64 *yr, *yp, *wp, *off, rowpos, cw; u32 A[14336];
  u64 c, G, fb, b, R, nmx, nun, nzr, n0, n1, n2, zr[13], st[14], sg[12];
  int keep, code, blame, nc, col[16], upto; u64 load[3840 + 2048 * 32]; u8 off_[128]; u8 (*said)[256][192]; buf com[20], (*prv)[256], binds[256]; struct ju *ju; };
static u64 pt(u8 p) { return p % 128 + 1; }
static void bestM(u64 M, int *m1, int *m2) { *m1 = 972; *m2 = (int)CD(M, 972); }
size_t task_bytes(u8 *o, int kind, int K, int kap, int w, u64 d, u64 d2, int m, const u8 *S, const u8 *name, const u8 *pk, const u8 *t) {
  u8 *x = o; *x++ = kind; *x++ = K; *x++ = kap; *x++ = w; x = le(le(x, 8, d), 8, d2); *x++ = m; memcpy(x, S, m); x += m;
  if (name) { *x++ = 1; memcpy(x, name, 64); x += 64; *x++ = 1; memcpy(x, pk, 32); memcpy(x + 32, t, 6144); x += 6176; } else { *x++ = 0; *x++ = 0; }
  return x - o; }
size_t task_bind(u8 *o, size_t n, const u8 *committee, size_t rn) { u8 h = 255; shake(o + n, 64, &h, 1, committee, rn); return n + 64; }
coord *coord_new(int kind, int f, int f2, int K, int kap, int nS, int nN, const u8 *places, const u8 *task, size_t tn, const u8 *pk, const u8 *salts) {
  coord *r = calloc(1, sizeof *r); sp z; roots_init(); cstart(&z, -1, 0);
  r->kind = kind; r->f = f; r->f2 = f2; r->K = K; r->kap = kap; r->nS = nS; r->nN = nN; r->m = nS + nN; r->round = 1; r->batch = kind % 2 == 0;
  memcpy(r->pl, places, r->m); memcpy(r->task, task, r->tn = tn); memcpy(r->salt, salts, 128); r->nD = kind == 3 ? nS : 2 * f + 1; r->wd = r->nD - f;
  r->T = 80; r->X = 240;
  if (r->batch) { memcpy(r->pk, pk, 2592); p_expandA(r->A, r->pk); r->sh = calloc(256, sizeof *r->sh); }
  if (kind == 1) { int l[] = {22628, 8064, 5962, 801, 368, 184, 92, 92, 73, 2336, 1168, 584, 292, 2}; memcpy(r->lens, l, sizeof l); r->k = 15; r->nsm = 31814; bestM(972 * 338, &r->M1, &r->M2); }
  if (kind == 4) { u64 G = r->G = CD(r->T, kap), c = r->c = CD(256, kap), b = r->b = 15 * c * K, wd = r->wd = r->m - f, z[] = {159, 187, 830, 66, 30, 14, 2};
    r->k = 10; r->fb = f + kap - 1; r->R = 5600 * c + 356 * G; r->Ka = 8; r->Kc = K + r->Ka;
    r->nmx = c * CD(15 * K, wd); r->nun = CD(15 * c * r->Kc + 246 * G, wd); r->zr[3] = r->R; r->zr[4] = 3 * b + 356 * G;
    for (int i = 0; i < 7; i++) r->zr[5 + i] = z[i] * G;
    for (int n = 3; n < 12; n++) r->st[n + 1] = r->st[n] + r->zr[n];
    r->nzr = CD(r->st[12], wd); u64 M = 23200 * c + 5058 * G + 99043; bestM(M > 320760 ? M : 320760, &r->M1, &r->M2);
    r->n0 = wd * r->nmx + r->R + 3 * b + 1642 * G + 36; r->n1 = wd * kap * r->nun + 3840 + 648 * K + r->X + 12 * (2 * r->M1 + 2 * r->M2 + 5); r->n2 = 3840 * r->Kc + 64; }
  if (r->batch) { r->yr = calloc(3840 * r->Kc, 8); r->yp = calloc(3840 * K, 8); r->wp = calloc(2048 * K, 8); }
  return r; }
static void unjudge(coord *r);
static void forget(coord *r) { if (r->keep) { for (int n = 0; n < 20; n++) { free(r->com[n].p); for (int j = 0; j < 256; j++) free(r->prv[n][j].p); }
    for (int j = 0; j < 256; j++) free(r->binds[j].p);
    free(r->said); free(r->prv); } r->keep = 0; }
void coord_free(coord *r) { forget(r); unjudge(r); if (r->ledger) munmap(r->ledger, 130 << 18); free(r->yr); free(r->yp); free(r->wp); free(r->off); free(r->sh); free(r); }
int coord_stack(void) { int ok = 1; _Pragma("omp parallel reduction(&: ok)") { pthread_attr_t a; void *lo; size_t n;
    ok = !pthread_getattr_np(pthread_self(), &a) && !pthread_attr_getstack(&a, &lo, &n) && (n = (u8 *)&a - (u8 *)lo - (1 << 19)) >> 62 == 0 && n > core_stack() && n > batchcoord_stack(); } return ok; }
#ifndef PROG_PRINT
#define PROG_PRINT 0
#endif
void coord_prints(u64 a[3]) { a[0] = PROG_PRINT;
  for (int i = 1; i < 3; i++) { const u8 *p; u8 h[64]; a[i] = (i < 2 ? core_print : batchcoord_print)(&p); if (p) sha3_512(h, p, a[i]), memcpy(a + i, h, 8); } }
int coord_rounds(const coord *r) { return (int[]){0, 28, 0, 7, 20}[r->kind]; }
int coord_phases(const coord *r) { int v = 0; for (int t = 0; t < r->T; t++) v += r->valid[t]; return v / 3 < 24 ? v / 3 : 24; }
static int sendsIn(const coord *r, int n, int j) { return r->kind == 4 && n > 18 ? j < r->nS : r->kind == 3 && n == 7 ? j >= r->nS : 1; }
int coord_sends(const coord *r, int j) { return r->kind == 3 && r->round == 2 ? 1 : sendsIn(r, r->round, j); }
static int keyTo(const coord *r, int i, int j) { return i != j && (r->kind == 1 || (r->kind == 3 && (i >= r->nS || j >= r->nS))); }
static u64 cntOf(const coord *r, int kept, int q) { if (r->kind == 3) return kept ? (q ? 1824 : 3984) : (q ? 64 : 32);
  if (!kept) return q ? 32 : r->nsm + 12 * (4 + 2 * r->M1 + 2 * r->M2);
  return q ? 3958 : 4277; }
static int piece(const coord *r, int kept, int i, int j) {          /* dealer i sends a piece to j */
  int nw = r->kind == 3 && kept, lo = nw ? r->nS : 0, n = nw ? r->nN : kept && r->kind != 3 ? r->nS : r->nD, L = nw ? r->nN : r->nD, d = nw ? r->f2 : r->f;
  if (i >= r->nD || j == i || j < lo || j >= lo + n) return 0;
  for (int t = 0; t <= d; t++) if ((i + 1 + t) % L == j - lo) return 0;
  return 1; }
static u64 cntP(const coord *r, int n) { return n == 3 ? r->R : n == 5 || n == 6 ? r->b + r->zr[n] : n == 11 ? 248 * r->G : r->zr[n]; }
static u64 rank(int m, int j, u64 u) { return (j + m - u % m) % m; }
static int corrects(int mm, int op, int i, int j, u64 u) { return j != i && rank(mm, j, u) < (u64)op && !(i < mm && rank(mm, i, u) >= (u64)op && rank(mm, j, u) == 0); }
static u64 ncorr(int mm, int op, int i, u64 nd) { return nd * (i < mm ? op - 1 : op); }
/* The form of the text of position i in round n: sum, entry, tell, give; tags to [a, b); spread; opened seeds */
typedef struct { u64 s[2], e[2], t[2], g[2]; int ta, tb, spread, keys; } form;
static form formOf(const coord *r, int n, int i) { form x = {{0}, {0}, {0}, {0}, 0, 0, 0, 0}; int t = n - 2, k = r->k, D = i < r->nD, W = i < r->nS, f = r->f;
  if (r->kind == 3) { if (n == 3) x.tb = r->m; if (n == 4 && W) x.s[0] = 3984, x.s[1] = 1824; if (n == 5 && W) x.e[0] = 16, x.e[1] = 32, x.tb = r->m;
    if (n == 6) x.e[0] = 16, x.e[1] = 32; if (n >= 6) x.ta = r->nS, x.tb = r->m; return x; }
  if (r->batch && n == 3 && D) x.t[1] = 3840 * r->Kc;
  if (r->batch && n == 4) { if (W) x.t[0] = x.t[1] = 40; if (D) x.keys = r->Ka; }
  if (t == k + 7 + (r->kind == 1 ? 2 : 0)) { x.e[0] = r->batch ? 3840 : 0; x.e[1] = r->batch ? 2048 * r->K : 2048; x.spread = 1; x.tb = r->nS; return x; }
  if (t >= k + 5) { x.tb = r->nS;
    if (t == k + 5) { x.e[0] = r->kind == 4 ? (W ? 84 : 36) : D ? 60 : 12; x.e[1] = W ? 32 : 0; }
    if (r->batch && t == k + 8) x.e[0] = CD(3840, f + 1), x.e[1] = CD(2048 * r->K, f + 1);
    if (r->kind == 1) { if (n == 24) x.s[0] = x.s[1] = 3926, x.tb = 0; if (n == 25) x.e[0] = 12; if (n == 27) x.e[0] = 88, x.e[1] = CD(2048, f + 1) + 86; }
    return x; }
  if (n == 3 || (r->kind == 4 && n == 11)) x.tb = r->nS;
  if (r->kind == 4) { if (n == 2) { int o0 = r->m - r->fb - 1, o1 = r->nS - f - 1;
      x.g[0] = ncorr(r->m, o0, i, CD(r->n0, r->wd)) + ncorr(r->nS, o1, i, CD(r->n1, r->wd)) + (r->kap - 1) * (r->nmx + r->nun + r->nzr);
      x.g[1] = ncorr(r->nS, o1, i, CD(r->n2, r->wd)); } else if (n <= 11) x.g[0] = cntP(r, n);
    if (n == 7 && D) x.s[0] = 648 * r->K; } else if (t >= 1 && t < k && D) x.s[0] = r->lens[t - 1];
  int S = r->kind == 4 || D;
  if (t == k && D) x.e[0] = r->kind == 4 ? 24 : 12, x.e[1] = 32;
  if (t == k + 1 && S) x.s[0] = 12 * (2 * r->M1 - 2);
  if (t == k + 3 && S) x.s[0] = 24 * r->M2;
  if ((t == k + 2 || t == k + 4) && D) x.e[0] = 12;
  return x; }
static void abar(const coord *r, u64 *w, const u64 *y) { u32 a[3840], o[2048]; for (int n = 0; n < 3840; n++) a[n] = (u32)y[n];
  p_abar(o, r->A, a); for (int n = 0; n < 2048; n++) w[n] = o[n]; }
static int drawAudit(coord *r, u8 *bytes) { u8 in[128], l[64]; memcpy(in, r->rid, 64); memcpy(in + 64, r->salt + 64, 64);
  stream(bytes, 33000 + 19200 * r->Ka, 69, in, 128); int n = r->Kc; u64 p = 0; for (int i = 0; i < n; i++) l[i] = i;
  for (int s = 0; s < r->Ka; s++, n--) { int bl = 0, v, c = 0; while (n >> bl) bl++;
    do { if (c++ == 1026) return 0; v = bytes[p++] & ((1 << bl) - 1); } while (v >= n);
    memmove(l + v, l + v + 1, n - v - 1); }
  memcpy(r->live, l, r->K); for (int c = 0, a = 0, x = 0; c < r->Kc; c++) if (x < n && l[x] == c) x++; else r->aud[a++] = c;
  r->rowpos = p; return 1; }
/* sq = ceil(al L P^2 / (174.24 G (f + 1))), with 100 al / (17424 G) = num / den */
static void ditherRule(u64 num, u64 den, int f, int *n0, u64 *a, const u64 *ch) { u128 s = 0, d = (u128)den * (f + 1), sq = ((u128)PP * PP * 4822802432ULL * num + d - 1) / d;
  *n0 = 0; for (int k = 0; k < 20; k++) { if (s + (u128)ch[k] * ch[k] > sq) break; s += (u128)ch[k] * ch[k]; *n0 = k + 1; }
  u128 rest = sq - s; int bl = 0; while (bl < 128 && rest >> bl) bl++; int sh = (bl + 1) / 2 - 10; if (sh < 0) sh = 0;
  u64 x = 1; while (((u128)x << sh) * ((u128)x << sh) < rest) x++; *a = x << sh; }
static int audit(coord *r, u8 **seeds, u64 **tp, u64 **tq, int *blame) {
  u64 n = 3840 * r->Ka, ch[21] = {1, 6}, a[2], x[128], w[128], c[128 * 128]; int n0[2]; i128 *e = calloc(n, 16); u8 *by = malloc(33000 + 19200 * r->Ka), in[256], h[192];
  for (int k = 2; k < 21; k++) ch[k] = 7 * ch[k - 1] - ch[k - 2];
  ditherRule(25, 4356, r->f, n0, a, ch); ditherRule(25, 418176, r->f, n0 + 1, a + 1, ch); drawAudit(r, by); int ok = 1;
  for (int i = 0; i < r->nD; i++) for (int s = 0; s < r->Ka; s++) { int cc = r->aud[s]; memcpy(in, seeds[i] + 64 * s, 64); memcpy(in + 64, r->nonce[i], 64);
    in[128] = r->pl[i]; in[129] = cc; stream(h, 192, 78, in, 130); if (memcmp(h, r->sh[i][cc], 192)) { *blame = r->pl[i]; ok = 0; } }
  EACH for (int w = 0; w < 15 * r->Ka; w++) { int s = w / 15, p = w % 15, z = p >= 7; u8 x[194], g4[4][4096], *o4[4] = {g4[0], g4[1], g4[2], g4[3]};
    for (int i = 0; i < r->nD; i++) { memcpy(x, seeds[i] + 64 * s, 64); memcpy(x + 64, r->rid, 64); memcpy(x + 128, r->salt, 64); x[192] = r->pl[i]; x[193] = r->aud[s];
      for (int k = 0; k <= n0[z]; k++) { const u8 *g = g4[k % 4];
        if (k % 4 == 0) { sp t[4]; for (int u = 0; u < 4; u++) cstart(t + u, 79, 15 * (k + u) + p), soak(t + u, x, 194); squeeze4(t, o4, 4096); }
        for (int j = 0; j < 256; j++) { u128 v; memcpy(&v, g + 16 * j, 16); int lo = 0, hi = 155; while (lo < hi) { int md = (lo + hi) / 2; if (TAIL(md) > v / 2) lo = md + 1; else hi = md; }
          e[3840 * s + 256 * p + j] += (i128)(v & 1 ? -lo : lo) * (k < n0[z] ? ch[k] : a[z]); } } } }
  for (int z = 0; z < 2; z++) { u64 m = z ? QQ : PP, **t = z ? tq : tp; for (int i = 0; i < r->nS; i++) x[i] = pt(r->pl[i]);
    coefs(c, x, r->nS, m); for (int j = 0; j < 40; j++) for (int d = r->f + 1; d < r->nS; d++) { u128 s = 0; for (int i = 0; i < r->nS; i++) s += (u128)c[d * r->nS + i] * t[i][j]; if (red(s, m)) ok = 0; }
    lagr(w, x, r->nS, 0, m); for (int j = 0; j < 40; j++) { u128 s = 0; for (int i = 0; i < r->nS; i++) s += (u128)w[i] * t[i][j]; t[r->m][j] = red(s, m); } }
  EACH for (int j = 0; j < 40; j++) { i128 s = 0, y = tq[r->m][j], md = (i128)PP * QQ; const u8 *row = by + r->rowpos + 480 * r->Ka * j;
    for (u64 u = 0; u < n; u++) if (row[u / 8] >> u % 8 & 1) s += e[u], y += r->yr[3840 * r->aud[u / 3840] + u % 3840];
    s = ((i128)PP * y - (i128)QQ * tp[r->m][j] - s) % md; if (s < 0) s += md; if (2 * s > md) s -= md;
    double d = (double)s / (double)PP; if (500 * d * d > 8027.0 * 3840 * r->Ka * r->nD) ok = 0; }
  free(e); free(by); return ok; }
#include "coord_packed.h"
#include "coord_tests.h"
#include "coord_hear.h"
#include "coord_rounds.h"
#include "coord_phase.h"
#include "coord_judge.h"
