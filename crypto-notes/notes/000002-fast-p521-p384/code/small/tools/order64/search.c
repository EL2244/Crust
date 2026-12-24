/* order PLAN SECONDS SEED [start] : timed search for the order of a plan of gen/ (DUMP), on the core that runs it. */
#define _GNU_SOURCE
#include "../../c/curve.c"
static int ECDH_AT(const curve *c) { return c->start[ECDH]; }
#define N N_
#define start start_
#define stamp stamp_
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <time.h>
enum { M = 8000 };
typedef struct { int n, inplace, cell, loads, store, nout, nin, npred, nsucc, nh, out[2], in[4], h[6], *pred, *succ; uint32_t base, d[6], dc; } ins;
static ins I[M]; static int N, H, C, room0, top, vecp[M], adr[M];
static int *uses[M], nuses[M], ubuf[M * 6], first[M];
static uint32_t bufs[2][10240] __attribute__((aligned(65536), section(".jit,\"awx\",@nobits//")));
static uint32_t *start, *end, *buf = bufs[0];
static int alone; extern uint32_t *entry;
static void use(int b) { entry = buf = bufs[b]; if (alone) return; *start = 0x14000000 | ((buf - start) & 0x3ffffff); __builtin___clear_cache((char *)start, (char *)(start + 1)); }
static int build(const int *o, uint32_t *w) {
  static int at[M], spilled[M], up[M], cat[M], cl[M], fr[2][64], slots[4096];
  int fh[2] = {0, 0}, ft[2] = {0, 0}, sh = 0, st = 0, room = room0, k = 0, in[2][32];
  static const int g[] = {2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 30};
  for (int i = 0; i < 24; i++) fr[0][ft[0]++ & 63] = g[i];
  for (int i = 0; i < 32; i++) fr[1][ft[1]++ & 63] = i, in[0][i] = in[1][i] = -1;
  for (int h = 0; h < H; h++) nuses[h] = 0, up[h] = 0, at[h] = -1, spilled[h] = -1;
  for (int i = 0; i < N; i++) { ins *s = I + o[i]; for (int j = 0; j < s->nh; j++) uses[s->h[j]][nuses[s->h[j]]++] = i; if (s->cell >= 0) cl[s->cell] = s->loads; }
#define SLOT_() (sh == st ? (room += 16, room - 16) : slots[sh++ & 4095])
#define MOVE(ld, x) (w[k++] = (vecp[x] ? (ld ? 0x3dc00000u : 0x3d800000u) | spilled[x] / 16 << 10 : (ld ? 0xf9400000u : 0xf9000000u) | spilled[x] / 8 << 10) | 28 << 5 | at[x])
#define TAKE(x, now) do { int v = vecp[x]; if (fh[v] == ft[v]) { int l = -1; \
    for (int r = 0; r < 32; r++) { int y = in[v][r]; if (y < 0 || adr[y] || uses[y][up[y]] <= now) continue; if (l < 0 || uses[y][up[y]] > uses[l][up[l]]) l = y; } \
    if (l < 0) return -1; spilled[l] = SLOT_(); MOVE(0, l); fr[v][ft[v]++ & 63] = at[l]; in[v][at[l]] = -1; at[l] = -1; } \
    at[x] = fr[v][fh[v]++ & 63]; in[v][at[x]] = x; } while (0)
#define RELEASE(x) do { if (++up[x] == nuses[x]) { fr[vecp[x]][ft[vecp[x]]++ & 63] = at[x]; in[vecp[x]][at[x]] = -1; } } while (0)
  for (int i = 0; i < N; i++) {
    ins *s = I + o[i]; int num[6], fresh = s->inplace ? 0 : s->nout;
    for (int j = 0; j < s->nin; j++) { int x = s->in[j];
      if (spilled[x] >= 0) { int sl = spilled[x]; TAKE(x, i); MOVE(1, x); slots[st++ & 4095] = sl; spilled[x] = -1; }
      num[fresh + j] = at[x]; }
    for (int j = fresh; j < s->nh; j++) RELEASE(s->h[j]);
    for (int j = 0; j < fresh; j++) { TAKE(s->out[j], i); num[j] = at[s->out[j]]; }
    for (int j = 0; j < fresh; j++) RELEASE(s->out[j]);
    uint32_t x = s->base; for (int j = 0; j < s->n; j++) x += s->d[j] * num[j];
    if (s->cell >= 0) { if (s->store) cat[s->cell] = SLOT_(); else if (--cl[s->cell] == 0) slots[st++ & 4095] = cat[s->cell]; x += s->dc * (cat[s->cell] / 16); }
    w[k++] = x;
  }
  return room > top || k > 10000 ? -1 : k;
}
static int install(const int *o) {
  int k = build(o, buf); if (k < 0) return k;
  buf[k] = alone ? 0xd65f03a0 : 0x14000000 | ((end - (buf + k)) & 0x3ffffff);
  __builtin___clear_cache((char *)buf, (char *)(buf + k + 1)); return k;
}
static uint64_t prog[4096], mem[MEMORY] __attribute__((aligned(64))), mem0[MEMORY], tabs[4096]; static machine *runit;
/* Kind 4: plans of gen/svetimes.go, in a loop of their own on the memory; they return through x29. */
uint32_t *entry; machine turns;
__asm__(".arch armv8.2-a+sve\nturns: stp x29, x30, [sp, #-160]!\n stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n stp x23, x24, [sp, #48]\n stp x25, x26, [sp, #64]\n"
  "stp x27, x28, [sp, #80]\n stp d8, d9, [sp, #96]\n stp d10, d11, [sp, #112]\n stp d12, d13, [sp, #128]\n stp d14, d15, [sp, #144]\n ptrue p0.d, vl2\n ldr x3, [x0]\n"
  "mov x28, x1\n add x0, x28, #4096\n add x0, x0, #512\n add x1, x28, #8192\n mov x27, x1\n adr x29, 2f\n1: adrp x9, entry\n ldr x9, [x9, :lo12:entry]\n br x9\n2: sub x3, x3, #1\n cbnz x3, 1b\n"
  "ldp x19, x20, [sp, #16]\n ldp x21, x22, [sp, #32]\n ldp x23, x24, [sp, #48]\n ldp x25, x26, [sp, #64]\n ldp x27, x28, [sp, #80]\n"
  "ldp d8, d9, [sp, #96]\n ldp d10, d11, [sp, #112]\n ldp d12, d13, [sp, #128]\n ldp d14, d15, [sp, #144]\n ldp x29, x30, [sp], #160\n ret");
static inline uint64_t tick(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t)); return t; }
static int timed(int reps) { int b = 1 << 30; uint8_t o[200]; runit(prog, mem, tabs, o, o, o);
  for (int r = 0; r < reps; r++) { uint64_t t = tick(); runit(prog, mem, tabs, o, o, o); t = tick() - t; if ((int)t < b) b = t; } return b; }
static uint64_t check(int words) { uint8_t o[200]; memcpy(mem, mem0, sizeof mem); runit(prog, mem, tabs, o, o, o); uint64_t h = 0;
  for (int i = FIELD_AT; i < MEMORY; i++) h = (h ^ mem[i]) * 0x9e3779b97f4a7c15 + (h >> 29); return h; }
static uint64_t rs; static inline uint64_t rnd(void) { rs ^= rs << 13, rs ^= rs >> 7, rs ^= rs << 17; return rs; }
static int pos[M], mark[M], stamp;
/* moves o[i] to place j, with what has to stay on its side; fails if that is more than most */
static int shift(int *o, int i, int j, int most) {
  static int t[M]; int n = 1, dir = j < i ? -1 : 1; stamp++; mark[o[i]] = stamp;
  static int need[M]; ins *s = I + o[i];
#define NEED(s) do { if (dir < 0) for (int q = 0; q < s->npred; q++) need[s->pred[q]] = stamp; else for (int q = 0; q < s->nsucc; q++) need[s->succ[q]] = stamp; } while (0)
  NEED(s);
  for (int p = i + dir; p != j + dir; p += dir) if (need[o[p]] == stamp) { if (++n > most) return 0; mark[o[p]] = stamp; s = I + o[p]; NEED(s); }
  int lo = dir < 0 ? j : i, hi = dir < 0 ? i : j, k = 0;
  for (int pass = 0; pass < 2; pass++) for (int p = lo; p <= hi; p++) if ((mark[o[p]] == stamp) == (dir < 0 ? !pass : pass)) t[k++] = o[p];
  memcpy(o + lo, t, k * sizeof(int)); return 1;
}
#include "plans.h"
static fastp_work work; static fastp_curve cv;
#define INS(c, n, d, a, b) ((uint64_t)(c) | (uint64_t)(n) << 8 | (uint64_t)(d) << 16 | (uint64_t)(a) << 32 | (uint64_t)(b) << 48)
int main(int argc, char **argv) {
  int pl = atoi(argv[1]), secs = atoi(argv[2]); rs = atoi(argv[3]) * 0x9e3779b97f4a7c15 + 1; char name[99];
  const uint32_t *w = 0; int bits = 0, kind = 0;
  for (int i = 0; plans[i].w; i++) if (plans[i].n == pl) w = plans[i].w, start = plans[i].s, end = plans[i].e, bits = plans[i].bits, kind = plans[i].kind;
  sprintf(name, "plan%d.txt", pl); FILE *f = fopen(name, "r"); int ok = fscanf(f, "%d %d %d %d %d", &N, &H, &C, &room0, &top);
  for (int h = 0; h < H; h++) ok = fscanf(f, "%d %d", vecp + h, adr + h);
  static int cnt[M];
  for (int i = 0; i < N; i++) { ins *s = I + i;
    ok = fscanf(f, "%d %d %d %d %d %d %d %d", &s->n, &s->inplace, &s->cell, &s->loads, &s->store, &s->nout, &s->nin, &s->npred);
    for (int j = 0; j < s->nout; j++) ok = fscanf(f, "%d", s->out + j);
    for (int j = 0; j < s->nin; j++) ok = fscanf(f, "%d", s->in + j);
    s->pred = malloc(4 * s->npred + 4); for (int j = 0; j < s->npred; j++) ok = fscanf(f, "%d", s->pred + j), I[s->pred[j]].nsucc++;
    for (int j = 0; j < s->nout + s->nin; j++) { int x = j < s->nout ? s->out[j] : s->in[j - s->nout], seen = 0; for (int q = 0; q < s->nh; q++) seen |= s->h[q] == x; if (!seen) s->h[s->nh++] = x, cnt[x]++; }
    s->base = *w++; for (int j = 0; j < s->n; j++) s->d[j] = *w++ - s->base; s->dc = *w++ - s->base; }
  for (int i = 0; i < N; i++) I[i].succ = malloc(4 * I[i].nsucc + 4), I[i].nsucc = 0;
  for (int i = 0; i < N; i++) for (int j = 0; j < I[i].npred; j++) { ins *p = I + I[i].pred[j]; p->succ[p->nsucc++] = i; }
  for (int h = 0, a = 0; h < H; h++) uses[h] = ubuf + a, a += cnt[h];
  static int cur[M], try[M], best[M]; for (int i = 0; i < N; i++) ok = fscanf(f, "%d", cur + i);
  fastp_init(&cv, &work, bits, fastp_cpu()); const curve *c = (curve *)&cv; const field *F = fastp_fields[c->field]; runit = F->run;
  memcpy(mem0, c->constants, sizeof c->constants); int u = F->unit, n = 0; uint64_t r0 = rs; rs = 12345;
  for (int i = FIELD_AT; i < MEMORY; i++) mem0[i] = rnd() >> (bits == 384 ? 17 : 8); rs = r0;
  int E = FIELD_AT;
  if (kind == 0) prog[n++] = INS(TWICE, 10, E + 20 * u, 0, 0);
  if (kind == 1) { const uint64_t *p = c->store + ECDH_AT(c); int a = -1, i; for (i = 0; (p[i] & 255) != END; i++) { if ((p[i] & 255) == SCAN) i++; else if ((p[i] & 255) == REPEAT) a = i; }
    if (a >= 0) { prog[n++] = (p[a] & ~0xff00ul) | 2 << 8; for (i = a + 1; (p[i - 1] & 255) != NEXT; i++) prog[n++] = p[i]; }
    prog[n++] = INS(MUL, 24, E + 500 * u, E + 530 * u, E + 560 * u); }
  if (kind == 2) prog[n++] = INS(SQR, 30, E + 500 * u, E + 530 * u, E + 530 * u);
  if (kind == 3) prog[n++] = INS(STEP, 5, E + 20 * u, E + 100 * u, E + 200 * u);
  if (kind == 4) { alone = 1, runit = turns, prog[n++] = (getenv("WORDS") ? atoi(getenv("WORDS")) : 16000) / N, install(cur), use(0); for (int i = 0; i < 12; i++) mem0[320 + i] = (uint64_t)(mem + 512 + 8 * i); }
  prog[n++] = END;
  uint64_t want = check(u); memcpy(mem, mem0, sizeof mem); int t0 = timed(2000);
  int k = build(cur, buf); if (k != end - start || memcmp(buf, start, 4 * k)) return printf("the build differs from the text: %d %d\n", k, (int)(end - start));
  if (!alone) mprotect((void *)((uintptr_t)start & ~65535ul), 131072, 7);
  use(0);
  if (argc > 4 && (f = fopen(argv[4], "r"))) for (int i = 0; i < N; i++) ok = fscanf(f, "%d", cur + i);
  k = install(cur); if (check(u) != want) return puts("wrong at the start");
  if (!secs) return printf("plan %d: text %d ticks, start %d, %d words\n", pl, t0, timed(2000), k), 0; int tc = timed(200), tb = tc; memcpy(best, cur, sizeof cur); printf("plan %d: text %d ticks, start %d, %d words\n", pl, t0, tc, k); fflush(stdout);
  time_t z = time(0), last = z; long tries = 0, taken = 0; int late = 0, back = 0; double T = argc > 5 ? atof(argv[5]) : 1.0, heat = T;
  for (;; tries++) {
    if (!(tries & 255)) { time_t y = time(0); heat = T * (1 - (double)(y - z) / secs); use(0); install(cur); tc = timed(20); if (tc > tb * 1.01 && (tc = timed(100)) > tb * 1.01 && ++late > 4) late = 0, back++, memcpy(cur, best, sizeof cur), install(cur);
      if (tc < tb) { int t = timed(100); if (t < tb && check(u) == want) tb = t, memcpy(best, cur, sizeof cur); }
      if (y - last >= 60 || y - z >= secs) { last = y; k = install(best); int t = timed(300); printf("%ld s: %ld tries, %ld taken, %d back, now %d, best %d (again %d), %d words\n", y - z, tries, taken, back, tc, tb, t, k); fflush(stdout); if (t > tb) tb = t; install(cur);
        sprintf(name, "best%d-%s.t", pl, argv[3]); f = fopen(name, "w"); for (int i = 0; i < N; i++) fprintf(f, "%d%c", best[i], i % 24 == 23 ? '\n' : ' '); fprintf(f, "\n"); fclose(f);
        char to[99]; sprintf(to, "best%d-%s.txt", pl, argv[3]); rename(name, to); if (y - z >= secs) break; } }
    memcpy(try, cur, 4 * N); int moves = 1 + (rnd() % 4 == 0) + (rnd() % 8 == 0);
    for (int m = 0; m < moves;) { int i = rnd() % N, d = 1 + rnd() % (1 << (1 + rnd() % 6)), j = rnd() & 1 ? i + d : i - d; if (j < 0 || j >= N) continue; m += shift(try, i, j, 6); }
    buf = bufs[1]; if (install(try) < 0) { buf = bufs[0]; continue; }
    int a = 1 << 30, b = a, x; double slack = -T; /* T: the margin by which four paired timings have to win */
    for (int r = 0; r < 2; r++) { use(1); x = timed(2); if (x < b) b = x; use(0); x = timed(2); if (x < a) a = x; }
    if (b > a) continue;
    int A = 0, B = 0;
    for (int q = 0; q < 4 && (q < 2 || B <= A + slack / 2); q++) { int t = q & 1; buf = bufs[t]; install(try); buf = bufs[!t]; install(cur); a = b = 1 << 30;
      for (int r = 0; r < 3; r++) { use(!t); x = timed(3); if (x < a) a = x; use(t); x = timed(3); if (x < b) b = x; }
      A += a, B += b; }
    if (B < A + slack) memcpy(cur, try, 4 * N), taken++;
    buf = bufs[0]; install(cur);
  }
  (void)ok; (void)pos; (void)first; return 0;
}
