/* run TRACE PER SEED [WHO]: replays a trace. Before each call of the processes WHO (mask; default all), PER changed calls go to clones. A changed reply keeps or breaks the
   form; tags, sum and own hash are often made anew with the keys of the store, and the later replies of the trace then follow in the same way until the clone ends.
   One line for each changed call with a digest of replies, reveals and stores, so that builds are compared by their output. All buffers have their exact size.
   -DLIBRARY: entries from the library in $LIB (lib.rs, or lib.c on a binary). $DUMP: the calls for pycheck.py. */
#define _GNU_SOURCE
#include "prog.c"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <dlfcn.h>
typedef uint8_t u8; typedef uint64_t u64; typedef struct { u8 *p; u64 n; } B;
typedef void entry(const prog_io *, prog_work *, u8 *, u64, u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64);
static entry *const T[] = {prog_j_makee, prog_j_keygene, prog_j_batche, prog_j_leavee, prog_j_joine, prog_j_firste, prog_j_stepe, prog_j_begin, prog_j_phase, prog_j_closee, prog_j_handede, prog_j_free, prog_j_asm};
static const char *const NM[] = {"make", "keygen", "batch", "leave", "join", "first", "step", "begin", "phase", "close", "handed", "free", "asm"};
enum { FIRST = 5, STEP, BEGIN, PHASE, CLOSE, HANDED, FREE, ASM };
static const u64 PP = 16291530649, QQ = 8380417;
static B dup_(const u8 *p, u64 n) { B b = {malloc(n ? n : 1), n}; if (n) memcpy(b.p, p, n); return b; }
static u64 mix(u64 h, const u8 *p, u64 n) { u64 i = 0, x; for (; i + 8 <= n; i += 8) { memcpy(&x, p + i, 8); h = (h ^ x) * 0x9e3779b97f4a7c15ull; h ^= h >> 29; } for (; i < n; i++) h = (h ^ p[i]) * 0x100000001b3ull; return (h ^ n) * 31; } /* the step of FNV-1a */
typedef struct { int commits, replies; u64 rev, first; B out, os; } Res;
static Res R;
static int cm(void *c, u8 *p, u64 n, const u8 *s, u64 m) { (void)c; (void)p; (void)n; (void)s; (void)m; R.commits++; return 1; }
static void rv(void *c, u8 *p, u64 n) { (void)c; R.rev = mix(R.rev, p, n); }
static void rp(void *c, const u8 *p, u64 n, const u8 *s, u64 m) { (void)c; R.replies++; R.out = dup_(p, n); R.os = dup_(s, m); }
static const prog_io io = {0, cm, rv, rp, 0};
typedef struct { B pub, sec; } P;
static u64 (*rcall)(int, const u64 *, u8 *const *, const u64 *, u8 *, u8 *); static void (*rgot)(u64 *);
static int base;
static void library(void) { void *h = dlopen(getenv("LIB"), RTLD_NOW); if (!h) { puts(dlerror()); exit(2); } rcall = dlsym(h, "lib_call"); rgot = dlsym(h, "lib_got");
  base = ((int (*)(const char *))dlsym(h, "lib_find"))("j_makee"); }
static Res call(int e, P *p, B *a, int rs) {
  B b[4]; for (int i = 0; i < 4; i++) b[i] = dup_(a[i].p, a[i].n); memset(&R, 0, sizeof R);
  if (rs) { u8 *x[6] = {p->pub.p, p->sec.p, b[0].p, b[1].p, b[2].p, b[3].p}; u64 n[6] = {p->pub.n, p->sec.n, b[0].n, b[1].n, b[2].n, b[3].n}, g[8];
    rcall(base + e, 0, x, n, 0, 0); rgot(g); R.commits = (int)g[0]; R.replies = (int)g[1]; R.out = dup_((u8 *)g[2], g[3]); R.os = dup_((u8 *)g[4], g[5]);
    for (u64 k = 0; k < g[7]; ) { u64 l; memcpy(&l, (u8 *)g[6] + k, 8); R.rev = mix(R.rev, (u8 *)g[6] + k + 8, l); k += 8 + l; } }
  else { prog_work *w = malloc(sizeof *w); T[e](&io, w, p->pub.p, p->pub.n, p->sec.p, p->sec.n, b[0].p, b[0].n, b[1].p, b[1].n, b[2].p, b[2].n, b[3].p, b[3].n); free(w); }
  for (int i = 0; i < 4; i++) { if (b[i].n && memcmp(b[i].p, a[i].p, b[i].n)) { puts("FAULT input written"); exit(1); } free(b[i].p); }
  if (R.replies != 1 || R.commits > 1) { printf("FAULT %s: %d replies, %d commits\n", NM[e], R.replies, R.commits); R.out = dup_(0, 0); R.os = dup_(0, 0); }
  return R; }
static u64 digest(Res r, P *p) { return mix(mix(mix(mix(r.rev + (u64)r.commits, r.out.p, r.out.n), r.os.p, r.os.n), p->pub.p, p->pub.n), p->sec.p, p->sec.n); }
static void drop(Res r) { free(r.out.p); free(r.os.p); }
static P copy(P *p) { return (P){dup_(p->pub.p, p->pub.n), dup_(p->sec.p, p->sec.n)}; }
static void end(P *p) { free(p->pub.p); free(p->sec.p); }
#define G(b, i) ((u64)(i) < (b).n ? (b).p[i] : 0)
static P fresh(int e, B in, B msg) {
  u8 h[608] = {0}; u64 r[4], a = 700000, b = 700000;
  if (e == 1) { h[1] = 1; h[3] = G(msg, 1194); h[7] = G(msg, 1195); }
  if (e == 2) { u8 k = G(in, 65), w = G(in, 66), m = G(in, 67); h[1] = k ? 4 : 2; h[3] = G(msg, 7817); h[5] = G(in, 64); h[6] = k; h[7] = k ? w : m; h[8] = k && m > w ? m - w : 0; }
  if (e == 3) { h[1] = 3; h[3] = G(msg, 7817); h[4] = G(msg, 7829); h[7] = G(in, 67); h[8] = G(msg, 7830); }
  if (e == 4) { u64 n = G(msg, 1195); h[1] = 3; h[3] = G(msg, 1196 + 1184 * n + 9); h[4] = G(msg, 1194); h[7] = G(in, 67); h[8] = (u8)n; }
  if (e == 0) a = b = 0;
  else if (!(h[3] == 0 || h[5] > 32 || h[5] % 4 || h[7] < 2 * h[3] + 1 || h[1] == 2 || (h[1] == 4 && h[5] != 32) || (h[1] == 3 && (!h[4] || h[8] < 2 * h[4] + 1)) || (h[1] == 4 && (h[6] < 2 || !h[5] || h[7] + h[8] < 2 * (h[3] + h[6]) - 1)))) {
    p_j_size(r, h); a = 643872 + r[0] + r[2]; b = 395040 + (h[1] == 1 ? 55996 : h[1] == 3 ? 36864 : 272000 + 38976 * h[5] + 11520 * h[7]) + r[1] + r[2]; }
  return (P){{calloc(a ? a : 1, 1), a}, {calloc(b ? b : 1, 1), b}}; }
static u64 S;
static u64 rnd(u64 n) { S += 0x9e3779b97f4a7c15ull; u64 z = S; z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9ull; z = (z ^ z >> 27) * 0x94d049bb133111ebull; return (z ^ z >> 31) % n; } /* SplitMix64 */
/* the awaited form */
static u64 pl[2320], ix[1288], sym, nml; static u8 nm[8194]; static const u8 *th;
static int form(int e, P *p, B in) { if (e != STEP && e != PHASE) return 0; u8 *s = p->pub.p, *h = s + 6560; memset(pl, 0, sizeof pl); memset(ix, 0, sizeof ix); memset(nm, 0, sizeof nm);
  if (e == STEP) { if (s[0] != 2 && s[0] != 3) return 0; u64 fl[2]; p_j_await(s[0], pl, nm, fl, h); sym = fl[0]; nml = 1; th = h + 544; p_j_offsets(ix, pl); return ix[7] == in.n; }
  if (e != PHASE || s[0] != 4 || !in.n || in.p[0] >= s[6571]) return 0;
  u64 o = 14592 + 256 * in.p[0], r = s[o]; if (s[o + 1] || r == 3) return 0;
  p_j_form(0, h[7], r == 1 ? 10 : 2 * s[o + 2], 0, 16, r == 1 ? 48 : 0, 0, pl, h); nml = p_j_name(r, 2 * s[o + 2], 22784 + 2048 * in.p[0], nm, s, p->pub.n);
  sym = 0; th = s + o + 136; p_j_offsets(ix, pl); return ix[7] + 1 == in.n; }
static void put(u8 *x, u64 k, u64 n, u64 v, int q) {
  if (q) { for (int i = 0; i < 3; i++) x[3 * k + i] = (u8)(v >> 8 * i); return; }
  u8 *y = x + 9 * (k / 2); unsigned __int128 w = 0; int l = k + 1 == n && !(k & 1) ? 5 : 9; memcpy(&w, y, l);
  if (l == 5) w = v; else w = (w & ~((unsigned __int128)0x3ffffffffull << 34 * (k & 1))) | (unsigned __int128)(v & 0x3ffffffffull) << 34 * (k & 1); memcpy(y, &w, l); }
static u64 val(int q, int bad) { u64 p = q ? QQ : PP, k = rnd(bad ? 12 : 9), v[] = {0, 1, p - 1, p / 2, p / 2 + 1, 2, p - 2, 0, 0, p, p + 1, q ? 0xffffff : 0x3ffffffffull}; return k == 7 || k == 8 ? rnd(p) : v[k]; }
/* new tags, sum and own hash; own entry as in the store */
static void mend(int e, P *p, u8 *x) { u8 *h = p->pub.p + 6560, *k = p->sec.p, me = h[2];
  if (e == STEP) { u64 l = p_j_lenp(pl[16 + 2 * me]) + 3 * pl[17 + 2 * me]; memcpy(x + ix[8 + me], k + 75040 + (p->pub.p[0] == 3 ? p_j_hold(h) : 0), l); }
  else { u8 *s = p->pub.p + 14592 + 256 * x[-1];
    if (s[0] == 1) { p_j_seed(s[3], x + ix[8 + me], k + 75040, p->sec.n - 75040, h); memcpy(x + ix[5], k + 75040 + p_j_hold(h) + 64 * x[-1], 48); }
    else memcpy(x + ix[8 + me], p->pub.p + 22784 + 2048 * x[-1] + 1536, p_j_lenp(pl[16 + 2 * me])); }
  for (u64 j = 0; j < 256; j++) if (pl[2064 + j]) { u64 a = pl[16 + 1536 * sym + 2 * j], b = pl[17 + 1536 * sym + 2 * j];
    p_j_tag(j, me, a, b, x + ix[1032 + j], k + 1312 + 64 * j, th, nm, nml, x + ix[8 + 768 * sym + j], p_j_lenp(a) + 3 * b); }
  if (e == STEP) { u64 n = ix[6] - ix[5]; u8 t[4] = {85, 0, 0, (u8)n}; memcpy(x + ix[5], k + 1256, n); p_cshake256_3(t, 4, x + ix[5], n, x + ix[4], ix[5] - ix[4], x + ix[6] + 64 * h[10], 64); } }
/* the true key of place x[1] of phase x[0] */
static void key(P *p, u8 *x) { u8 *s = p->pub.p; u64 xi[60]; if (p->pub.n && s[0] == 4 && x[0] < s[6571] && x[1] < 6) { p_j_keys(s[14595 + 256 * x[0]], xi, s + 6560, p->sec.p); for (u64 k = 0; k < 10; k++) put(x + 2, k, 10, xi[10 * x[1] + k], 0); } }
static int change(int e, P *p, B *in) {      /* gives the kind; 1xx: mended */
  if (e == FREE && in->n == 47 && rnd(3)) { if (rnd(2)) in->p[1] = (u8)rnd(8); if (!rnd(4)) in->p[0] = (u8)rnd(4); int m = (int)rnd(3); if (m) key(p, in->p); if (m < 2) { u64 i = rnd(10); put(in->p + 2, i, 10, val(0, 1), 0); } return 102 + m; }
  if (e == BEGIN && in->n > 3 && rnd(3)) { u64 i = rnd(in->n / 2), c = in->p[2 * i] + 256 * in->p[2 * i + 1], a = rnd(64), b = rnd(25), v[] = {c + 32, c - 32, c + 1, c - 1, 1023, 1024, 1055, 1056, 65535, a, 1024 + b}; c = v[rnd(11)];
    in->p[2 * i] = (u8)c; in->p[2 * i + 1] = (u8)(c >> 8); if (!rnd(4)) memmove(in->p, in->p + 2, in->n -= 2); return 105; }
  int k = (int)rnd(12), ok = form(e, p, *in); u8 *x = in->p + (e == PHASE);
  if (!ok || k >= 9) { k = 9 + (int)rnd(5);
    if (k == 9 && in->n) { u64 i = rnd(in->n); in->p[i] ^= (u8)(1 << rnd(8)); } else if (k == 10 && in->n) in->n -= 1 + rnd(in->n < 70 ? in->n : 70);
    else if (k == 11) { u64 m = 1 + rnd(70); in->p = realloc(in->p, in->n + m); memset(in->p + in->n, 0, m); in->n += m; }
    else if (k == 12 && in->n) { u64 i = rnd(in->n < 80 ? in->n : 80); in->p[i] = (u8[]){0, 1, 2, 3, 4, 31, 32, 33, 127, 128, 129, 255}[rnd(12)]; } else if (in->n) { u64 i = rnd(in->n); in->p[i] = (u8)rnd(256); }
    return k; }
  struct { u64 o, n; int q; } s[2100]; int c = 0; u64 heads[1400]; int hc = 0;
#define SEC(O, A, B_) do { if (A) s[c].o = O, s[c].n = A, s[c++].q = 0; if (B_) s[c].o = (O) + p_j_lenp(A), s[c].n = B_, s[c++].q = 1; } while (0)
  SEC(8, pl[0], pl[1]); if (pl[3] == 2) SEC(ix[1], 0, pl[4]); if (pl[3] == 3) SEC(ix[1], pl[4], 0); SEC(ix[2], pl[5], 0); SEC(ix[3], pl[6], pl[7]);
  heads[hc++] = 0; heads[hc++] = 4; heads[hc++] = ix[1] - (pl[3] < 2 ? 1 : 5); heads[hc++] = ix[4]; heads[hc++] = ix[2] - 8; heads[hc++] = ix[2] - 4; heads[hc++] = ix[3] - 8; heads[hc++] = ix[3] - 4;
  heads[hc++] = 8 + p_j_lenp(pl[0]) + 3 * pl[1]; heads[hc++] = ix[3] + p_j_lenp(pl[6]) + 3 * pl[7];
  for (int l = 0; l < 4; l++) for (int j = 0; j < 256; j++) { u64 a = pl[16 + 512 * l + 2 * j], b = pl[17 + 512 * l + 2 * j]; if (a + b) { SEC(ix[8 + 256 * l + j], a, b); heads[hc++] = ix[8 + 256 * l + j] - 9 + (u64[]){0, 1, 5}[rnd(3)]; } }
  for (int j = 0; j < 256; j++) if (pl[2064 + j]) heads[hc++] = ix[1032 + j] - 1;
  if (k == 0) { u64 i = heads[rnd((u64)hc)]; x[i] += (u8)(rnd(2) ? 1 : 255); }
  else if (k == 8 && pl[3] == 1) memset(x + ix[1], (int)(u8[]){0, 255, 7}[rnd(3)], 64);
  else if (c) { int i = (int)rnd((u64)c), bad = k == 1;
    if (k == 2 && rnd(2)) { if (rnd(2)) i = 0; u64 m = 1 + rnd(s[i].n < 24 ? s[i].n : 24), v = rnd(4); for (u64 t = 0; t < m; t++) put(x + s[i].o, t, s[i].n, v < 3 ? v : rnd(2), s[i].q); }
    else if (k <= 2) { u64 t = rnd(2) ? rnd(s[i].n) : rnd(2) ? 0 : s[i].n - 1; put(x + s[i].o, t, s[i].n, val(s[i].q, bad), s[i].q); }
    else if (k == 3) { u64 v = val(s[i].q, 0); for (u64 t = 0; t < s[i].n; t++) put(x + s[i].o, t, s[i].n, v, s[i].q); }
    else if (k == 4) for (u64 t = 0; t < s[i].n; t++) put(x + s[i].o, t, s[i].n, val(s[i].q, 0), s[i].q);
    else if (k == 5 || k == 6) { u64 v = val(0, 0), w = val(1, 0), lo = pl[2]; for (int j = 0; j < c; j++) for (u64 t = 0; t < s[j].n; t++)      /* all lists constant: Fit passes */
      if (k == 5 || s[j].o != 8) put(x + s[j].o, t, s[j].n, s[j].q ? w : s[j].o == 8 && lo ? 1 + v % (PP / 2) : v, s[j].q); }
    else { u64 t = rnd(s[i].n), v = val(s[i].q, 0); for (int j = 0; j < c; j++) if (s[j].n == s[i].n && s[j].q == s[i].q) put(x + s[j].o, t, s[j].n, v, s[j].q); } }
  if (rnd(4)) { mend(e, p, x); k += 100; }
  return k; }
/* an input for another entry */
static void other(int f, P *p, B *x) { u8 *s = p->pub.p, *h = s + 6560; static u8 m[2] = {255, 0}; x[0].p = realloc(x[0].p, x[0].n + 12288);
  if (f == CLOSE) x[0].n = rnd(4) == 0;
  if (f == FREE) { x[0].n = 47; memset(x[0].p, 0, 47); x[0].p[0] = (u8)rnd(4); x[0].p[1] = (u8)rnd(8); if (rnd(2)) key(p, x[0].p); }
  if (f == BEGIN) { x[0].n = 2 * rnd(7); u64 a = rnd(3); for (u64 i = 0; i < x[0].n; i += 2) { if (i + 2 == x[0].n) a = 1024 + rnd(6); x[0].p[i] = (u8)a; x[0].p[i + 1] = (u8)(a >> 8); a += rnd(3); a += 32 * !rnd(4); } u64 o = rnd(2); x[1] = (B){m + o, rnd(2)}; }
  if (f == PHASE && x[0].n) x[0].p[0] = (u8)rnd(4);
  if (f == ASM) { u64 k = rnd(3); x[0].n = 8866; memcpy(x[0].p, s + 1, 1952); for (u64 i = 1952; i < 8866; i++) x[0].p[i] = k == 0 ? 0 : k == 1 ? 255 : (u8)rnd(256); }
  if (f == HANDED) { u64 to[4] = {0}, c = 0; x[0].n = 48 * rnd(8); memset(x[0].p, 1, x[0].n);
    if ((s[0] == 2 || s[0] == 3) && rnd(4)) { p_j_peers(h[9], to, h); for (u64 k = 0; k < to[1]; k++) if (h[16 + k] != h[2]) p_j_vtag(h[16 + k], h[2], 0, x[0].p + 48 * c++, p->sec.p + 1312 + 64 * h[16 + k], h + 544);
      memset(x[0].p + 48 * c, 0, 48); x[0].n = 48 * to[2]; if (x[0].n && rnd(2)) x[0].p[rnd(x[0].n)] ^= 1; } }
  x[0].p = realloc(x[0].p, x[0].n ? x[0].n : 1); }
typedef struct { int e; uint32_t h; B a[6]; } C;
static C *load(const char *f, int *n) { FILE *g = fopen(f, "rb"); C *c = 0; u8 e; *n = 0;
  while (fread(&e, 1, 1, g) == 1) { c = realloc(c, sizeof *c * (size_t)(*n + 1)); C *x = c + (*n)++; x->e = e; fread(&x->h, 4, 1, g);
    for (int i = 0; i < 6; i++) { uint32_t l; fread(&l, 4, 1, g); x->a[i] = (B){malloc(l ? l : 1), l}; fread(x->a[i].p, 1, l, g); } }
  fclose(g); return c; }
static FILE *D;
static void dump(int e, uint32_t h, B *a, Res *r) { if (!D) return; B z = {0, 0}; fputc(e, D); fwrite(&h, 4, 1, D);
  for (int i = 0; i < 6; i++) { B b = !a ? z : i < 4 ? a[i] : i == 4 ? r->out : r->os; uint32_t l = (uint32_t)b.n; fwrite(&l, 4, 1, D); fwrite(b.p, 1, l, D); } }
/* SYN = "m f K position void fill": one party of a ready batch with random shares runs all its phases on constant lists; the last nonce of each list returns. */
static void w_(u8 *x, u64 n, int s, u64 m, int k) { for (u64 i = 0; i < n; i++) { u64 v = k == 1 ? m - 1 : k == 2 ? 0 : rnd(m); memcpy(x + s * i, &v, (size_t)s); } }
static int line(const char *w, int e, P *p, B *a, int rs) { Res r = call(e, p, a, rs); printf("%s state %d reply %lu %016lx\n", w, p->pub.p[0], r.out.n, digest(r, p)); int n = (int)r.out.n; drop(r); return n; }
static int syn(int per, int rs) { unsigned m, f, K, me, vd, fill = 0; sscanf(getenv("SYN"), "%u %u %u %u %u %u", &m, &f, &K, &me, &vd, &fill); u8 h[608] = {0}; u64 r[4], T = 80, n = 0, hp = m < 2 * f + 3 ? 2 * f + 3 - m : 0;
  p_j_params(4, me, f, f, K, 2, m, hp, me, h); for (unsigned j = 0; j < m + hp; j++) h[16 + j] = (u8)j; p_j_size(r, h);
  u64 a = 643872 + r[0] + r[2], b = 395040 + 272000 + 38976 * K + 11520 * m + r[1] + r[2]; if (!p_j_room(a, b, h)) return puts("FAULT room");
  P p = {{calloc(a, 1), a}, {calloc(b, 1), b}}; u8 *s = p.pub.p, *k = p.sec.p, *x = k + 75040; h[9] = 20; w_(h + 480, 128, 1, 256, 0); memcpy(s + 6560, h, 608); s[0] = 4; w_(s + 1, 1952, 1, 256, 0);
  k[1184] = 1; w_(k + 1312, 64 * m, 1, 256, 0); w_(k + 46368, 2944, 8, PP, fill); w_(k + 69920, 1280, 4, QQ, fill); w_(s + 127264, 1536 * K, 4, QQ, fill);
  for (u64 i = 0; i < K; i++) w_(x + 53248 + 27712 * i, 256, 8, PP, fill), w_(x + 30720 + 27712 * K + 11264 * i, 1280, 4, QQ, fill);
  w_(x + p_j_kitat(h), 246 * T, 8, PP, fill); w_(x + p_j_extat(0, h), 24 * (10 + 60 * m), 8, PP, fill);
  for (u64 t = 0; t < T; t++) s[104704 + t] = !(vd && !rnd(vd)); p_j_ready(K, s, a);
  for (int ph = 23; ph >= 0; ph--) { u8 I[10], M[3] = {0, 0, (u8)ph}; int c = 0; if (s[14336 + ph] != 1) continue;
    for (int v = 1023; v >= 0 && c < 1; v--) if (s[13312 + v] == 1) I[6] = (u8)v, I[7] = (u8)(v >> 8), c++;      /* the highest item, after up to two of the lowest */
    int lo = 0, want = getenv("ONE") ? 1 : (int)rnd(3), top = I[6] + 256 * I[7]; if (!c) break; u8 J[10];
    for (int v = 0; v < top && lo < want; v++) if (s[13312 + v] == 1) J[2 * lo] = (u8)v, J[2 * lo + 1] = (u8)(v >> 8), lo++;
    J[2 * lo] = I[6]; J[2 * lo + 1] = I[7]; J[2 * lo + 2] = (u8)ph; J[2 * lo + 3] = 4; u8 t = s[6571]; B in[4] = {{J, 2 * lo + 4}, {M, 3}, {M, 0}, {M, 0}};
    printf("phase %d items %d top %d: ", ph, lo + 1, top); for (int u = 0; u < per; u++) { P y = copy(&p); B z[4]; memcpy(z, in, sizeof z); z[0] = dup_(in[0].p, in[0].n); change(BEGIN, &y, z); line(" c", BEGIN, &y, z, rs); free(z[0].p); end(&y); n++; }
    line("begin", BEGIN, &p, in, rs); in[1].n = 0;
    for (int q = 1; q <= 3 && s[0] == 4 && !s[14593 + 256 * t]; q++) { int e = q < 3 ? PHASE : FREE; u8 *y;
      if (q == 3) { y = calloc(47, 1); y[0] = t; y[1] = lo && (getenv("ONE") || rnd(8)) ? (u8)rnd(2 * lo) : (u8)(rnd(2) ? 2 * lo + rnd(2) : 6); key(&p, y); in[0] = (B){y, 47}; }
      else { form(e, &p, (B){&t, 1}); y = calloc(ix[7] + 1, 1); y[0] = t; u8 *z = y + 1; u64 l = pl[16 + 2 * me]; z[8] = (u8)m; z[ix[3]] = (u8)(m - 1); mend(e, &p, z);
        for (unsigned j = 0; j < m; j++) { z[ix[8 + j] - 9] = (u8)j; z[ix[8 + j] - 8] = (u8)l; memmove(z + ix[8 + j], z + ix[8 + me], p_j_lenp(l)); if (j != me) z[ix[1032 + j] - 1] = (u8)j; }
        mend(e, &p, z); in[0] = (B){y, ix[7] + 1}; }
      for (int u = 0; u < per; u++) { P w = copy(&p); B z[4]; memcpy(z, in, sizeof z); z[0] = dup_(in[0].p, in[0].n); change(e, &w, z); line(" c", e, &w, z, rs); free(z[0].p); end(&w); n++; }
      line(NM[e], e, &p, in, rs); free(y); } }
  printf("end: %d phases, %lu changed calls\n", s[6571], n); return 0; }
int main(int ac, char **av) { int n, per = atoi(av[2]), rs = 0; S = (u64)atoi(av[3]); u64 who = ac > 4 ? strtoull(av[4], 0, 0) : ~0ull, deep = getenv("DEEP") ? (u64)atoi(getenv("DEEP")) : 4;
#ifdef LIBRARY
  library(); rs = 1;
#endif
  if (getenv("SYN")) return syn(per, rs);
  if (getenv("DUMP")) D = fopen(getenv("DUMP"), "wb");
  C *c = load(av[1], &n); static P q[4096]; static int num[4096]; int np = 0, bad = 0, m = 0;
  for (int i = 0; i < n; i++) { int e = c[i].e; uint32_t h = c[i].h % 4096; if (e && e < FIRST) num[h] = np++;
    for (int t = 0; t < per && (e ? who >> num[h] % 64 & 1 : !t); t++) { B x[4]; memcpy(x, c[i].a, sizeof x); int f = e, j = 0, k; P y;
      if (e < FIRST) { j = e ? (int[]){0, 0, 1, 1, 2, 3}[rnd(6)] : 3; x[j] = dup_(x[j].p, x[j].n); P z = {{0, 0}, {0, 0}}; if (j == 1 && rnd(2)) { u64 o = (u64[]){1184, 1185, 1192, 1193, 1194, 1195, 7808, 7816, 7817, 7818, 7819, 7820, 7828, 7829, 7830}[rnd(15)];
          if (o < x[1].n && rnd(3)) x[1].p[o] = (u8[]){0, 1, 2, 3, 4, 5, 63, 64, 127, 128, 129, 255}[rnd(12)]; k = 20; if (!rnd(3) && x[1].n > 3000) memset(x[1].p + x[1].n - 1184 * (1 + rnd(2)), 255, 3); } else k = change(e, &z, x + j);
        y = fresh(e, x[0], x[1]); if (!rnd(8) && y.pub.n) { if (rnd(2)) y.pub.n = rnd(2) ? y.pub.n - 1 : 0; else y.sec.n = rnd(2) ? y.sec.n - 1 : 0; P w = copy(&y); end(&y); y = w; k += 200; } }
      else { y = copy(q + h); x[0] = dup_(x[0].p, x[0].n); if (!rnd(6)) { f = FIRST + (int)rnd(8); other(f, &y, x); k = 30; if (!rnd(8)) { end(&y); y = (P){dup_(0, 0), dup_(0, 0)}; k = 230; } } else if (getenv("POKE") && (y.pub.p[0] == 4 || (y.pub.p[6561] == 4 && y.pub.p[6569] >= 12 && y.pub.p[0] == 2))) { u64 a = rnd(14); k = 240;      /* states that honest runs seldom reach: an empty attempt, a batch that failed in silence */
          if (y.pub.p[0] == 4) y.sec.p[1184] = 0; else { y.pub.p[104704 + 128 + a] = 255; y.pub.p[104704 + a] = 0; } }
        else k = change(e, &y, x); dump(100, c[i].h, 0, 0); }
      Res r = call(f, &y, x, rs); if (k < 200 && f != ASM) dump(f, ~0u, x, &r); m++;
      printf("%d %s %d: %s state %d reply %lu %016lx", i, NM[e], k, NM[f], y.pub.n ? y.pub.p[0] : -1, r.out.n, digest(r, &y)); drop(r); free(x[j].p);
      if (e >= FIRST && ((k >= 102 && k < 200 && !rnd(deep)) || k == 240)) for (int u = i + 1; u < n && y.pub.p[0] < 5; u++) if (c[u].h == c[i].h) { B z[4]; memcpy(z, c[u].a, sizeof z); z[0] = dup_(z[0].p, z[0].n);
        if (form(c[u].e, &y, z[0])) mend(c[u].e, &y, z[0].p + (c[u].e == PHASE));
        if (c[u].e == FREE && z[0].n == 47 && rnd(4)) key(&y, z[0].p);
        r = call(c[u].e, &y, z, rs); if (k < 200) dump(c[u].e, ~0u, z, &r); m++; printf(" >%d %016lx", y.pub.p[0], digest(r, &y)); drop(r); free(z[0].p); }
      puts(""); end(&y); }
    if (e < FIRST) q[h] = fresh(e, c[i].a[0], c[i].a[1]);
    if (getenv("ORACLE")) { if (!(who >> num[h] % 64 & 1) && e) continue; if (form(e, q + h, c[i].a[0])) mend(e, q + h, c[i].a[0].p + (e == PHASE));      /* hostile.sh */
      if (e == FREE && c[i].a[0].n == 47) key(q + h, c[i].a[0].p);
      Res r = call(e, q + h, c[i].a, rs); m++; printf("%d %s state %d %016lx\n", i, NM[e], q[h].pub.n ? q[h].pub.p[0] : -1, digest(r, q + h)); drop(r); continue; }
    Res r = call(e, q + h, c[i].a, rs); dump(e, c[i].h, c[i].a, &r);
    if (r.out.n != c[i].a[4].n || r.os.n != c[i].a[5].n || memcmp(r.out.p, c[i].a[4].p, r.out.n) || memcmp(r.os.p, c[i].a[5].p, r.os.n)) { printf("DIFFERS call %d %s\n", i, NM[e]); bad++; }
    drop(r); }
  printf("end: %d true calls, %d differ, %d changed calls\n", n, bad, m); if (D) fclose(D); return bad != 0; }
