/* The coordinator's program: keygen, sign, reshare. It is not trusted. */
#define _GNU_SOURCE
#include "coord.h"
#include "system.h"
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include "coord_link.h"
/* The coordinator's side */
static conn L[256]; static u64 num[256], up[256]; static int nl;
static void ask(int j, int e, u64 other, const u8 *in, u64 n, const u8 *msg, u64 m) { u8 h[26] = {(u8)e, 0}; put(h + 2, 8, num[j]); put(h + 10, 8, other); put(h + 18, 4, n); put(h + 22, 4, m);
  if (!write_all(L[j].out, h, 26) || !write_all(L[j].out, in, n) || !write_all(L[j].out, msg, m)) stop("a link has failed"); }
static buf hear(int j) { u8 h[4]; buf b; if (!read_all(L[j].in, h, 4) || (b.n = get(h, 4)) > MAXIN || !read_all(L[j].in, b.p = malloc(b.n + 1), b.n)) stop("a link has failed"); up[j] += b.n; return b; }
static int links(char **a, int n, u64 d, u8 *idx) { for (int i = 0; i < n; i++) { char *e = strchr(a[i], '='); if (!e) stop("INDEX=LINK"); *e = 0;
    idx[i] = (u8)number(a[i], 127); if (i && idx[i] <= idx[i - 1]) stop("indices rise"); num[nl] = d; L[nl++] = dial(e + 1); } return n; }
static u8 filepub[FP], S[256];
static int use[256];                           /* the link of each position */
#define ask(j, ...) ask(use[j], __VA_ARGS__)
#define hear(j) hear(use[j])
static findings F; static int unreported, files;
/* The answers to the last reply of a batch are empty, but for complaints. */
static int complaints(int m, const buf *msg) { memset(&F, 0, sizeof F); int w = 0; while (w < m && msg[w].p) w++;      /* the signers */
  for (int j = 0; j < w; j++) if (msg[j].n == 1 && *msg[j].p != S[j] && memchr(S, *msg[j].p, w)) F.pair[F.np][0] = S[j], F.pair[F.np++][1] = *msg[j].p; else if (msg[j].n) F.cheat[F.nc++] = S[j];
  return F.np + F.nc; }
static void identify(coord *r, int m, buf *msg) { buf rep[256] = {{0, 0}}, ans[256] = {{0, 0}}; int how = r ? coord_failed(r, msg, rep, &F) : 0;
  for (int j = 0; j < m; j++) if (how == 1 || rep[j].p) ask(j, how == 1 ? CLOSE : HANDED, 0, rep[j].p, rep[j].n, 0, 0);
  for (int j = 0; j < m; j++) if (how == 1 || rep[j].p) ans[j] = hear(j);
  if (how == 1) coord_replay(r, ans, &F); else if (how) coord_handed(r, rep, ans, &F);
  for (int i = 0; i < F.nc; i++) fprintf(stderr, "cheater %d\n", F.cheat[i]);
  for (int i = 0; i < F.np; i++) fprintf(stderr, "dispute %d %d\n", F.pair[i][0], F.pair[i][1]);
  for (int i = 0; i < F.ns; i++) fprintf(stderr, "silent %d\n", F.silent[i]);
  if (F.open) fputs("no finding\n", stderr);
  for (int j = 0; j < m; j++) { free(rep[j].p); free(ans[j].p); free(msg[j].p); ask(j, DROP, 0, 0, 0, 0, 0); free(hear(j).p); } }
static int run(coord *r, int m, buf *msg) { buf rep[256]; int bl, c; files = 0;
  for (int n = 1; n <= coord_rounds(r); n++) { if ((c = coord_round(r, msg, rep, &bl))) { fprintf(stderr, "round %d fails (%d)\n", n, c);
      if (coord_rounds(r) % 7) identify(r, m, msg); else fputs("key runs are not judged\n", stderr);
      return n; }
    for (int j = 0; j < m; j++) { free(msg[j].p); msg[j].p = 0; msg[j].n = 0; if (rep[j].p) ask(j, n == 1 ? FIRST : STEP, 0, rep[j].p, rep[j].n, 0, 0); }
    for (int j = 0; j < m; j++) if (rep[j].p) { free(rep[j].p); msg[j] = hear(j);
      if (n == coord_rounds(r) - 1 && coord_rounds(r) % 7 == 0 && msg[j].n > FP) { if (files++ && memcmp(filepub, msg[j].p, FP - 1)) stop("the files differ");
        memcpy(filepub, msg[j].p, FP); memmove(msg[j].p, msg[j].p + FP, msg[j].n -= FP); } } }
  if (coord_rounds(r) % 7 && complaints(m, msg)) { fputs("the last reply fails\n", stderr); identify(0, m, msg); return 99; }
  for (int j = 0; j < m; j++) { if (msg[j].p && coord_rounds(r) % 7 == 0 && (msg[j].n != 64 || memcmp(msg[j].p, filepub, 64))) unreported = 3, fprintf(stderr, "no report on link %d (no finding)\n", j);
    free(msg[j].p); }
  return 0; }
/* Many messages on one batch: lines MESSAGE OUT on standard input; OUT is a new name in this folder. */
static char *out; static long mn; static int missed;
static void told(const char *w) { mn = 0; if (*w == 'u') missed = 3; if (dprintf(1, "%s %s\n", w, out) < 0) stop("no output"); }
static void cut(void) { if (mn) told("unsigned"); }
static long next(u8 *M, size_t max) { static char *l; static size_t z; ssize_t r;
  while ((r = getline(&l, &z, stdin)) > 0) { char *s = strrchr(l, ' '); int ok = s && l[r - 1] == '\n' && strlen(l) == (size_t)r && l + r - s < 200; long n;
    if (ok) { l[r - 1] = *s = 0; for (out = s + 1; *++s;) ok &= isgraph((u8)*s) && *s != '/'; }
    if (!ok || !*out || !strcmp(out, "-")) ok = 0, out = "-";
    if (ok && faccessat(AT_FDCWD, out, F_OK, AT_SYMLINK_NOFOLLOW) && errno == ENOENT && (n = slurp(l, M, max)) > 0) return n;
    told("unread"); }
  if (!feof(stdin)) stop("no input");
  return 0; }
int main(int c, char **v) { static u8 r[HEAD + 128 * EK], r2[HEAD + 128 * EK], fp[FP], tk[5000], in[7000], salt[128]; buf msg[256]; long rn;
  if (!getenv("OMP_WAIT_POLICY") && !setenv("OMP_WAIT_POLICY", "passive", 1)) execv("/proc/self/exe", v);      /* threads sleep while parties work */
  for (int j = 0; j < 256; j++) use[j] = j;
  if (c > 4 && !strcmp(v[1], "keygen")) { if ((rn = slurp(v[2], r, sizeof r)) < HEAD || rn != HEAD + EK * r[10] || !valid_keys(r + HEAD, r[10])) stop("no committee"); if (c - 4 != r[10]) stop("links: all parties"); int m = links(v + 4, c - 4, get(r, 8), S);
    for (int t = 0; t < 8; t++) { size_t n = task_bind(tk, task_bytes(tk, 15, 0, 0, 0, num[0], num[0], m, S, 0, 0, 0), r, rn); coins(salt, 128);
      for (int j = 0; j < m; j++) ask(j, KEYGEN, 0, 0, 0, 0, 0);
      for (int j = 0; j < m; j++) msg[j] = hear(j);
      coord *x = coord_new(1, r[9], r[9], 0, 0, m, 0, S, tk, n, 0, salt); int e = run(x, m, msg); coord_free(x);
      if (!e) { spill(".", v[3], filepub, FP, 0); return unreported; } if (files || (e != 11 && e != 28)) break; }
    return 1; }
  if (c > 8 && !strcmp(v[1], "sign")) { static u8 M[1 << 24], sig[32 * 2420]; int many = !strcmp(v[3], "-") && !strcmp(v[4], "-"); out = v[4]; mn = many ? 0 : slurp(v[3], M + 2, sizeof M - 2);     /* KEY MESSAGE OUT K KAPPA W COUNT links */
    if (many) { if (fcntl(0, F_GETFD) < 0 || fcntl(1, F_GETFD) < 0 || fcntl(2, F_GETFD) < 0) return 2; signal(SIGPIPE, SIG_IGN); at_cut = cut; }
    if (slurp(v[2], fp, FP) != FP || mn < !many) stop("no key or message");
    int K = (int)number(v[5], 32), kap = (int)number(v[6], 64), w = (int)number(v[7], 128), want = (int)number(v[8], 32), m = links(v + 9, c - 9, get(fp + 4448, 8), S), nS = kap ? w : m, got = 0, ph = 0,
      tries = getenv("COORD_TRIES") ? (int)number(getenv("COORD_TRIES"), 1000) : 0;
    static chooser ch; u8 all[128]; int nall = m, f = fp[4457]; coord *x; struct timespec t0, t1, t2; memcpy(all, S, m);
    if (nS > m || nS < fp[4456] || 2 * f >= fp[4456] || !f || S[m - 1] >= fp[4458] || fp[4458] > 128 || K != 32 || kap < 2 || 2 * (f + kap) - 1 > m) stop("the parties would refuse this task");
    ch.N = fp[4458]; ch.T = fp[4456] > 2 * f + 3 ? fp[4456] : 2 * f + 3; ch.f = f; memset(ch.id, 1, 128); for (int j = 0; j < m; j++) ch.id[S[j]] = 0;      /* parties without a link stay out */
    for (int t = 0;; t++) { memcpy(in, fp, 64); in[64] = K; in[65] = kap; in[66] = w; in[67] = m; memcpy(in + 68, S, m); coins(salt, 128);
      size_t n = task_bytes(tk, 16, K, kap, w, num[0], num[0], m, S, fp, fp + 64, fp + 64 + PK); clock_gettime(CLOCK_MONOTONIC, &t0);
      for (int j = 0; j < m; j++) ask(j, BATCH, 0, in, 68 + m, 0, 0);
      for (int j = 0; j < m; j++) msg[j] = hear(j);
      x = coord_new(4, f, f, K, kap, nS, m - nS, S, tk, n, fp + 64, salt); coord_keep(x); if (!run(x, m, msg)) break;
      coord_free(x); note(&ch, &F); if (t == tries || !(m = choose(&ch, nall, S))) return 1;      /* a new set without those found */
      while (2 * (f + kap) - 1 > m) if (--kap < 2) return 1;
      nS = w = w < m ? w : m; for (int j = 0; j < m; j++) use[j] = (int)((u8 *)memchr(all, S[j], nall) - all); }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    int gen[32] = {0}, cnt[128] = {0}; setvbuf(stdin, 0, _IONBF, 0);      /* -1: spent; phases begun; later lines stay unread */
    for (; got < want && ph < coord_phases(x); ph++) { u8 I[8]; int k = 0, e = 0, ns = 0, pos = 3; buf rep[128];
      for (int c = 0; c < 1024 && k < 3; c++) if (c % 32 < K && gen[c % 32] == c / 32) put(I + 2 * k++, 2, c);
      if (!k) break;
      if (!mn && !(mn = next(M + 2, sizeof M - 2))) { want = got; break; }
      put(I + 2 * k, 2, 1024 + ph); phase *p = phase_new(x, ph, k, I, M, mn + 2);
      for (int j = 0; j < nS; j++) ask(j, BEGIN, 0, I, 2 * k + 2, M + 2, mn);
      int no = 0; for (int j = 0; j < nS; j++) msg[j] = hear(j), no += many && !msg[j].n;
      if (no) { told("unsigned"); e = 3; if (no == nS) k = 0;      /* those that have begun end the phase */
        for (int j = 0; j < nS; j++) { u8 y[47] = {(u8)cnt[j], 6}; if (msg[j].n) ask(j, FREE, 0, y, sizeof y, 0, 0), free(hear(j).p); else cnt[j]--; free(msg[j].p); } }
      while (!e) { e = phase_round(p, msg, rep, sig + 2420 * got, &ns); for (int j = 0; j < nS; j++) free(msg[j].p);
        if (e == 1) pos = rep[0].p[1] / 2;
        if (ns && many) spill(".", out, sig + 2420 * got, 2420, 1), told("signed"); else if (ns) spill(".", out, sig, 2420 * (got + ns), 0);      /* a link may fail at free */
        if (e >= 0) { for (int j = 0; j < nS; j++) *rep[j].p = (u8)cnt[j], ask(j, e == 1 ? FREE : PHASE, 0, rep[j].p, rep[j].n, 0, 0), free(rep[j].p);
          for (int j = 0; j < nS; j++) { msg[j] = hear(j); if (e) free(msg[j].p); } } }
      for (int u = 0; u < k; u++) gen[I[2 * u] % 32] = u > pos ? gen[I[2 * u] % 32] + 1 : -1;
      for (int j = 0; j < nS; j++) cnt[j]++;
      phase_free(p); if (e < 0) { fputs("a phase has failed\n", stderr); break; } got += ns; }
    if (many) cut();
    clock_gettime(CLOCK_MONOTONIC, &t2);
    fprintf(stderr, "batch %.2f s, %d phases %.3f s, %d signatures, party 0 sent %llu bytes\n", t1.tv_sec - t0.tv_sec + (t1.tv_nsec - t0.tv_nsec) / 1e9, ph,
      t2.tv_sec - t1.tv_sec + (t2.tv_nsec - t1.tv_nsec) / 1e9, got, (unsigned long long)up[0]);
    return got < want ? 1 : missed; }
  if (c > 6 && !strcmp(v[1], "reshare")) { if (slurp(v[2], fp, FP) != FP || (rn = slurp(v[3], r2, sizeof r2)) < HEAD || rn != HEAD + EK * r2[10] || !valid_keys(r2 + HEAD, r2[10])) stop("no key or committee");      /* KEY NEWCOMMITTEE OUT M links */
    int m = (int)number(v[5], 128), N = r2[10]; u64 d = get(fp + 4448, 8), d2 = get(r2, 8); if (c - 6 != m + N) stop("links: the old set, then all new parties");
    links(v + 6, m, d, S); links(v + 6 + m, N, d2, S + m); for (int j = 0; j < N; j++) S[m + j] += 128;
    memcpy(in, fp, 64); in[67] = m; memcpy(in + 68, S, m); memcpy(in + 68 + m, fp + 64, 4384); coins(salt, 128);
    size_t n = task_bind(tk, task_bytes(tk, 17, 0, 0, 0, d, d2, m, S, fp, fp + 64, fp + 64 + PK), r2, rn);
    for (int j = 0; j < m + N; j++) ask(j, j < m ? LEAVE : JOIN, j < m ? d2 : d, in, 68 + m + 4384, 0, 0);
    for (int j = 0; j < m + N; j++) msg[j] = hear(j);
    if (run(coord_new(3, fp[4457], r2[9], 0, 0, m, N, S, tk, n, 0, salt), m + N, msg)) return 1;
    spill(".", v[4], filepub, FP, 0); return unreported; }
  fputs("coord keygen COMMITTEE KEY INDEX=LINK... | sign KEY {MESSAGE OUT | - -} K KAPPA W COUNT INDEX=LINK... | reshare KEY NEWCOMMITTEE NEWKEY M INDEX=LINK...\n", stderr); return 2; }
