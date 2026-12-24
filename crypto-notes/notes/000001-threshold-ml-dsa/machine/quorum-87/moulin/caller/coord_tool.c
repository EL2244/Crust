/* The program of the coordinator: keygen, sign, reshare. It is trusted for progress and findings only. */
#define _GNU_SOURCE
#include "coord.h"
#include "system.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include "coord_link.h"
/* One link for each party. Requests wait in o; answers are read and tested in order,
   also when nobody waits for them any more. */
typedef struct { u8 h[64]; buf *to; int e; double due; } owed;
typedef struct { int fd, up, miss, no, tardy; double next, used; line k; u8 id[16], h[32], *o, *b; u64 sent, got, on, op, at, bytes; owed *q; const char *where; } lane;
static lane L[256]; static int nl, flow, ear = -1; static double wait_, grace, slow, span;
static const u8 most[] = {0, 19, 19, 19, 19, 24, 24, 14, 17, 15, 0, 13, 0, 0, 0, 0, 0};      /* answers have at most 2^most bytes */
static double now(void) { struct timespec t; clock_gettime(CLOCK_BOOTTIME, &t); return t.tv_sec + t.tv_nsec / 1e9; }
static double option(const char *k, double x) { return getenv(k) ? number(getenv(k), 1 << 30) : x; }
static void *more(void *p, size_t n) { if (!(p = realloc(p, n + 1))) stop("memory"); return p; }
static void hang(lane *l) { if (l->fd >= 0) close(l->fd); l->fd = -1; l->up = 0; l->sent = l->got = l->on = l->op = l->at = 0; free(l->b); l->b = 0; }
static owed *open_(lane *l, int e) { for (u64 i = l->got; i < l->sent; i++) if (l->q[i].e == e) return l->q + i; return 0; }
static void ask(lane *l, int e, u64 other, const u8 *in, u64 n, const u8 *msg, u64 m, buf *to) { if (to) to->p = 0, to->n = 0;
  if (l->on >> 28) hang(l);
  if (!l->up) return;
  u8 *h = (l->o = more(l->o, l->on + 90 + n + m)) + l->on; memset(h, 0, 26); h[0] = (u8)e; put(h + 18, 4, n); put(h + 22, 4, m);
  if (e > JOIN) memcpy(h + 2, l->id, 16); else put(h + 2, 8, other);
  if (n) memcpy(h + 26, in, n); if (m) memcpy(h + 26 + n, msg, m);
  owed *q = (l->q = more(l->q, (l->sent + 1) * sizeof *q)) + l->sent; q->to = to; q->e = e; q->due = (l->used = now()) + (e == PING ? wait_ : span) + wait_ * ((open_(l, POLL) || open_(l, BEGIN)) + !!open_(l, ASSIST));      /* behind an approval */
  digest(q->h, h, 26, h + 26, n + m); tag_request(&l->k, l->sent++, q->h, h + 26 + n + m);
  if (e <= JOIN) memcpy(l->id, h + 26 + n + m, 16);
  l->on += 90 + n + m; }
static void take(lane *l) { for (;;) { u64 hn = l->up ? 5 : 32, n = l->at < hn ? 0 : get(l->h, 4); u8 g[64], t[64];
    ssize_t r = l->at < hn ? read(l->fd, l->h + l->at, hn - l->at) : read(l->fd, l->b + l->at - 5, n + 69 - l->at);
    if (r < 0 && (errno == EAGAIN || errno == EINTR)) return;
    if (r <= 0) { hang(l); return; }
    if ((l->at += r) == hn) { if (!l->up) { memcpy(l->k.who + 32, l->h, 32); l->up = 1; l->at = 0; ask(l, PING, 0, 0, 0, 0, 0, 0); continue; }
      if (l->got == l->sent || get(l->h, 4) > (u64)!l->h[4] << most[l->q[l->got].e]) { hang(l); return; }
      l->b = more(0, get(l->h, 4) + 64); continue; }
    if (l->at < hn || l->at < n + 69) continue;
    owed *q = l->q + l->got; digest(g, l->h, 5, l->b, n); tag_answer(&l->k, q->h, g, t); if (!same(t, l->b + n, 64)) { hang(l); return; }      /* missing, and read no more */
    l->got++; l->bytes += n; if (q->to) l->miss = 0, l->tardy |= now() > q->due, l->no |= l->h[4] == 1 && q->e == BEGIN && !l->tardy;
    if (q->to && !l->h[4]) q->to->p = l->b, q->to->n = n; else free(l->b);      /* a declined call is missing */
    l->b = 0; l->at = 0; } }
static int owes(const lane *l) { return l->fd >= 0 && (!l->up || l->got < l->sent); }
static int late(const lane *l) { return owes(l) && now() >= (l->up ? l->q[l->got].due : l->used + wait_); }
static void pump(double end) { struct pollfd f[257]; double w = end - now(); f[nl] = (struct pollfd){ear, POLLIN, 0};
  for (int i = 0; i < nl; i++) { lane *l = &L[i]; if (!owes(l) && now() > l->used + 10) ask(l, PING, 0, 0, 0, 0, 0, 0);      /* idle links stay */
    f[i] = (struct pollfd){l->fd, (short)(POLLIN | (l->op < l->on ? POLLOUT : 0)), 0}; }
  if (poll(f, nl + 1, w > 1 ? 1000 : w > 0 ? (int)(1000 * w) + 1 : 0) > 0) for (int i = 0; i < nl; i++) { lane *l = &L[i];
    if (f[i].revents & POLLOUT) { ssize_t r = write(l->fd, l->o + l->op, l->on - l->op); if (r > 0 && (l->op += r) == l->on) l->op = l->on = 0;
      if (r < 0 && errno != EAGAIN && errno != EINTR) { hang(l); continue; } }
    if (f[i].revents & ~POLLOUT) take(l); } }
static int forget(lane *l, int all) { int n = !l->up && l->fd >= 0; for (u64 i = l->got; i < l->sent; i++) if (l->q[i].to) { n = 1; if (!all) break; l->q[i].to = 0; } return n; }      /* 1 if an answer is awaited */
/* Calls between before and after share a deadline. after waits for the links that were not behind; what comes later is not read. A link that
   misses a deadline is not waited for, nor made anew, for a time that doubles. A poll ends soon after need answers with ayes approvals. */
static u8 behind[256], list[128], aye[128], nay[128], keep[128]; static int need, ayes, named, use[256], of[128]; static chooser ch;      /* the link of each position and of each party, or -1 */
static int resting(const lane *l) { return l->miss && now() < l->next; }
static void missed(lane *l) { l->miss += l->miss < 8; l->next = now() + wait_ * (1 << l->miss); }
static void before(double s) { pump(0); span = s; for (int j = 0; j < nl; j++) behind[j] = (u8)(s == slow ? !L[j].up : late(&L[j]) || resting(&L[j])); }      /* runs need all parties */
static void after(const buf *a) { double t0 = now(), end = t0 + span;
  for (int j = 0; j < nl; j++) for (u64 i = L[j].got; i < L[j].sent && !behind[j]; i++) if (L[j].q[i].to && L[j].q[i].due > end) end = L[j].q[i].due;
  for (; now() < end; pump(end)) { int w = 0, n = 0, y = 0; for (int j = 0; j < nl; j++) w |= !behind[j] && forget(&L[j], 0);
    if (!w) break;
    for (int i = 0; a && i < 128; i++) if (a[i].n == 1) n++, y += a[i].p[0] == 1 && !nay[i] && (!named || list[i]);
    if (a && n >= need && y >= ayes) { a = 0; if (2 * now() - t0 + grace < end) end = 2 * now() - t0 + grace; } }
  pump(0); for (int j = 0; j < nl; j++) { lane *l = &L[j]; if (forget(l, 1) && !behind[j] && (late(l) || span == slow)) { missed(l); if (span == slow) hang(l); } } }
/* Links that have ended, are late or were not tended are made anew; this ends their stores, and named parties get none. Those in keep are left alone. */
static void redial(void) { for (int j = 0; j < nl; j++) if (!keep[L[j].k.who[72]] && (now() > L[j].used + 20 || (flow && L[j].sent >> 14 && !owes(&L[j])))) hang(&L[j]);
  before(wait_); for (int j = 0; j < nl; j++) { lane *l = &L[j]; if (ch.id[l->k.who[72]] || keep[l->k.who[72]] || resting(l) || (l->fd >= 0 && !late(l))) continue;
    hang(l); behind[j] = 0; l->used = now(); if ((l->fd = dial(l->where).in) < 0) { if (!l->miss) fprintf(stderr, "no link to %s\n", l->where); missed(l); continue; }
    fcntl(l->fd, F_SETFL, O_NONBLOCK); memset(l->k.th, 0, 64); nonce(&l->k, 0); memcpy(l->o = more(l->o, 32), l->k.who, l->on = 32); }
  after(0); }
static line own;                               /* salts are hedged by all link keys */
static void salts(u8 *s) { for (int i = 0; i < 128; i += 32) nonce(&own, 0), memcpy(s + i, own.who, 32); }
static int links(char **a, int n, u64 d, u8 *idx) { for (int i = 0; i < n; i++) { char *k = strchr(a[i], '='), *e = k ? strchr(k + 1, '=') : 0; u8 x[128], h[sizeof MARK + 63] = MARK; if (!e) stop("INDEX=KEY=LINK");
    *k = *e = 0; idx[i] = (u8)number(a[i], 127); if (i && idx[i] <= idx[i - 1]) stop("indices rise");
    if (slurp(k + 1, x, 128) != 128 || (sha3_512(h + sizeof MARK - 1, x, 64), sha3_512(h, h, sizeof h), memcmp(h, x + 64, 64))) stop("no link key");
    for (int j = 0; j < nl; j++) if (!memcmp(x, L[j].k.key, 64)) stop("one link key for two parties");
    lane *l = &L[nl]; l->fd = -1; l->where = e + 1; memcpy(l->k.key, x, 64); put(l->k.who + 64, 8, d); l->k.who[72] = idx[i];
    memcpy(x + 64, own.key, 64); sha3_512(own.key, x, 128); nl++; } return n; }

static u8 fp[FP], fh[64];                      /* the file and its hash */
static findings F;
#define R(j) (&L[use[j]])
static int out(int i) { return ch.id[i] || memchr(ch.late, i, ch.nl); }
static void tell(void) { for (int i = 0; i < 128; i++) if (ch.id[i] || memchr(F.cheat, i, F.nc)) fprintf(stderr, "named %d\n", i);
  for (int i = 0; i < F.ns; i++) fprintf(stderr, "late %d\n", F.silent[i]);
  for (int i = 0; i < F.np; i++) fprintf(stderr, "pair %d %d\n", F.pair[i][0], F.pair[i][1]);
  if (F.open == 2 || (F.open && !(F.nc + F.ns + F.np))) fputs(F.open == 2 ? "the findings are cancelled\n" : "no finding\n", stderr); }
/* One call at all parties but those in skip; links that are behind are waited for only if all is set. A poll that is still open serves again, but not
   one on an earlier message, behind which a new one goes only if all are needed. */
static void each(int all, const u8 *skip, int e, const u8 *in, u64 n, const u8 *msg, u64 m, buf *a) { owed *q; before(wait_); if (all) memset(behind, 0, 256);
  for (int i = 0; i < 128; i++) { a[i].p = 0; a[i].n = 0; if (of[i] < 0 || skip[i]) continue;
    if (e == POLL && (q = open_(&L[of[i]], e))) q->to = a + i;
    else if (e != POLL || !open_(&L[of[i]], ASSIST) || !(need || late(&L[of[i]]))) ask(&L[of[i]], e, 0, in, n, msg, m, a + i); }
  after(need ? a : 0); }
static int paired(int i, const u8 *S, int w) { for (int t = 0; t < 2 * ch.nd; t++) if (ch.disp[t / 2][t % 2] == i && memchr(S, ch.disp[t / 2][!(t % 2)], w)) return 1; return 0; }
/* The claims in F become pairs, but those on empty answers are dropped; then names and those left out as late, which the file COORD_STATE keeps for one name. */
enum { KEPT = 64 + sizeof ch };
static u8 kept[KEPT + 64];
static void save(void) { const char *s = getenv("COORD_STATE");
  if (s) memcpy(kept, fh, 64), memcpy(kept + 64, &ch, sizeof ch), sha3_512(kept + KEPT, kept, KEPT), spill(".", s, kept, KEPT + 64, 0); }
static int judge(int failed) { int y = F.ns; findings_pairs(&F); F.ns = y;      /* an empty answer to a reply of a phase may be a victim's, and is no lateness */
  int e = note(&ch, &F, failed); if (e < 0) findings_clear(&F), F.open = 2;
  tell(); findings_clear(&F); for (int i = 0; i < ch.N; i++) if (ch.id[i] && of[i] >= 0) hang(&L[of[i]]);
  save();
  return e; }
static int files;
static int run(coord *r, int m, buf *msg) { buf rep[256]; int bl, c, keys = coord_rounds(r) % 7 == 0, e = 0; static u8 made[FP];
  for (int n = 1; n <= coord_rounds(r) && !e; n++) { if ((c = coord_round(r, msg, rep, &bl))) { fprintf(stderr, "round %d fails (%d)\n", e = n, c);
      if (keys) fputs("key runs are not judged\n", stderr);
      else if ((c = coord_failed(r, msg, rep, &F)) == 2) { buf a[256] = {{0, 0}}; before(slow); for (int j = 0; j < m; j++) if (rep[j].p) ask(R(j), HANDED, 0, rep[j].p, rep[j].n, 0, 0, a + j);
        after(0); coord_handed(r, rep, a, &F); for (int j = 0; j < m; j++) free(rep[j].p), free(a[j].p); }
      else if (c == 1) { before(slow); for (int j = 0; j < m; j++) ask(R(j), CLOSE, 0, 0, 0, 0, 0, rep + j);
        after(0); coord_replay(r, rep, &F); for (int j = 0; j < m; j++) free(rep[j].p); }
      break; }
    before(slow); for (int j = 0; j < m; j++) { free(msg[j].p); msg[j].p = 0; msg[j].n = 0; if (rep[j].p) ask(R(j), n == 1 ? FIRST : STEP, 0, rep[j].p, rep[j].n, 0, 0, msg + j); }
    after(0);
    for (int j = 0; j < m; j++) { if (keys && n == coord_rounds(r) - 1 && msg[j].n > FP) { if (files++ && memcmp(made, msg[j].p, FP - 1)) stop("the files differ");
        memcpy(made, msg[j].p, FP); memmove(msg[j].p, msg[j].p + FP, msg[j].n -= FP); }
      if (keys && n == coord_rounds(r) && rep[j].p && (msg[j].n != 64 || memcmp(msg[j].p, made, 64))) e = -3, fprintf(stderr, "no report on link %d (no finding)\n", j);
      free(rep[j].p); } }
  if (!e && !keys && coord_ready(r, msg, &F)) e = 99, fputs("the last reply fails\n", stderr);
  if (keys && e <= 0) memcpy(fp, made, FP);
  for (int j = 0; j < m; j++) free(msg[j].p);
  return e; }
/* One phase. After each wave it waits for t answers, or all, then as long again for those that have missed no wave; late answers are taken while the
   phase lasts. At the end tardy is 1 for links that have missed a deadline, and -1 for those whose open call had time left. */
static u8 sig[64 * 4627]; static int got, patient;
static int steps(phase *p, int w, int t, const u8 *M, u64 mn, u8 *lag, const char *file) { call c[128]; buf a[128] = {{0, 0}}, none[128] = {{0, 0}}, *b = 0; int e, had = got, seed = 0; double end = 0; u8 slack[128] = {0};
  for (;; b = a) { int sent = 0, come, left = 0, twice = 0; u8 is[128]; double t0 = now(), by; before(wait_); for (int j = 0; j < w; j++) left += R(j)->up && forget(R(j), 0);
    for (int j = 0; j < w && b && t0 >= end; j++) for (u64 i = R(j)->got; i < R(j)->sent; i++) if (R(j)->q[i].to && R(j)->q[i].due > t0 && !R(j)->tardy) R(j)->tardy = -1;      /* cut short */
    e = (b && (!left || t0 >= end) ? phase_end : phase_next)(p, b, c);      /* a deadline: no answer can still come in time */
over: if (got == had && phase_sig(p, sig + 4627 * got)) spill(".", file, sig, 4627 * ++got, 0);
    t0 = now() - t0;
    for (int j = 0; j < w; j++) for (u64 i = R(j)->got; i < R(j)->sent; i++) { owed *q = R(j)->q + i; q->due += t0;      /* the time of the coordinator does not count */
      if (e & 1 && q->to && !R(j)->tardy) R(j)->tardy = now() < q->due ? -1 : 1; }
    for (int j = 0; j < w && (e || !twice); j++) { slack[j] |= lag[j] &= b && !a[j].p; free(a[j].p); a[j].p = 0; is[j] = 0;
      if (e & 1) lag[j] = slack[j], forget(R(j), 1); }
    for (int j = 0; j < w; j++) if (c[j].in.p) { int opens = !(e & 1) && (c[j].e != FREE || c[j].in.p[2]); if (opens) forget(R(j), 1), sent += is[j] = !behind[use[j]] && !slack[j], lag[j] = 1;
      seed |= c[j].e == PHASE && c[j].in.p[1] == 1; ask(R(j), c[j].e, 0, c[j].in.p, c[j].in.n, M, c[j].e == BEGIN ? mn : 0, e & 1 ? 0 : a + j); free(c[j].in.p); }
    for (int j = 0; j < w; j++) if (!R(j)->tardy || !phase_done(p)) for (u64 i = R(j)->got; i < R(j)->sent; i++) if (R(j)->q[i].to && R(j)->q[i].due > end) end = R(j)->q[i].due;
    pump(0); if (e & 1) return e;
    t0 = now(); if (seed == 1 && (seed = 3, left = phase_next(p, none, c)) != 2) { e = left; twice = 1; goto over; }      /* the challenges, while the holders work; without a pair the phase ends */
    by = now() - t0; for (int j = 0; j < w; j++) for (u64 i = R(j)->got; i < R(j)->sent; i++) R(j)->q[i].due += by;
    end += by; u8 y[128]; int cut = !patient && phase_done(p) && phase_keyed(p, y) >= t; for (int j = 0; j < w; j++) cut &= !lag[j] || slack[j];
    if (cut && end > t0 + grace) end = t0 + grace;      /* only returns to holders that have missed a wave are open */
    for (by = end; now() < by; pump(by)) { come = left = 0;
      for (int j = 0; j < w; j++) come += a[j].p && (e || is[j]), left += (e || is[j]) && R(j)->up && forget(R(j), 0);
      if (!left) break;
      if (by == end && come >= (e ? 1 : sent < t ? sent : t) && (by = now() + (e ? 0 : now() - t0) + grace) > end) by = end; } } }
static int wide(const u8 *X, const u8 *A, const u8 *S, int w, int t, int T) { int a = 0, b = 0; for (int j = 0; j < w; j++) a += X[j], b += X[j] && A[S[j]]; return a >= t && b >= T; }
static u8 M[MAXMSG], *m2; static long mn; static int test, count, made, lost; static char *file;
/* A yes that was declined or withdrawn counts as no for this message, and for later ones that are taken during a wait that doubles (nay 2; not under ASKED or in tests), unless approvals lack. */
static double until_[128]; static u8 corruptions[128], said[128];      /* said: yes at the last poll */
static void declined(int i) { nay[i] = 1; until_[i] = now() + wait_ * (2 << corruptions[i]); corruptions[i] += corruptions[i] < 12; fprintf(stderr, "declined %d\n", i); }
static int lift(void) { int n = 0; for (int i = 0; i < 128; i++) if (nay[i] == 2 && said[i]) nay[i] = 0, n = 1; return n; }
static void load(void) { M[62] = M[63] = 0; memcpy(m2 = more(m2, mn + 2), M + 62, mn + 2); sha3_512(M, m2, mn + 2); test = mn > 14 && !memcmp(M + 64, "test of sharing", 15); }
/* The stream: tells how a message has ended (why = 0: signed), and waits for the next good line MESSAGE OUT; 0 at the end. Links are tended, and cut at until. */
static int next(const char *why, double until) { static char s[512]; static int no;
  for (got = 1;; why = "bad line") { char c, t[300]; int n = 0, ok = 1, r, fd; struct pollfd p = {0, POLLIN, 0}; struct stat x;
    if (no && (printf(why ? "%d not signed: %s\n" : "%d signed %s\n", no, why ? why : file), made += !why, lost |= !!why, fflush(stdout))) die("output");
    if (no++ == count) return 0;
    for (;;) { ear = 0; pump(now() + 1); ear = -1; for (int i = 0; i < nl && now() > until; i++) if (!owes(&L[i]) || late(&L[i])) hang(&L[i]);
      if (poll(&p, 1, 0) < 1 || ((r = read(0, &c, 1)) < 0 && (errno == EAGAIN || errno == EINTR))) continue;
      if (r < 1 || c == '\n') break;
      ok &= (u8)c > 31 && c != 127 && n < 511; s[n] = c; n += n < 511; }
    if (r < 1 && !n) return lost |= r < 0, 0;
    s[n] = 0; if (r < 1 || !ok || !(file = strchr(s, ' ')) || strchr(file + 1, ' ') || strlen(file) > 201 || !file[1] || file[1] == '/') continue;
    *file++ = 0; snprintf(t, sizeof t, "%s.%d.tmp", file, (int)getpid());      /* OUT is new and can be written */
    if (!lstat(file, &x) || !strcmp(file, getenv("COORD_STATE") ?: "") || (fd = open(t, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600)) < 0 || close(fd) | unlink(t) || (mn = slurp(s, M + 64, 1 << 24)) < 1) continue;
    for (int j = 0; j < nl; j++) for (owed *q; (q = open_(&L[j], POLL));) q->e = ASSIST;      /* marks polls on earlier messages */
    load(); memset(aye, 0, 128); got = 0; for (int i = 0; i < 128; i++) nay[i] = 2 * (now() < until_[i] && !named && !test), said[i] = 0;
    return 1; } }
static int sign(char **v, int c) { static u8 in[200], tk[7168], salt[128];      /* KEY MESSAGE OUT ASKED COUNT links */
  flow = !strcmp(v[1], "-") && !strcmp(v[2], "-"); file = v[2]; mn = flow ? fcntl(1, F_GETFD) + 1 : slurp(v[1], M + 64, 1 << 24);
  if (slurp(v[0], fp, FP) != FP || mn < 1) stop("no key or message");
  u8 all[128], S[128], yes[128], h[64]; buf a[256]; u64 d = get(fp + FH, 8); const char *st = getenv("COORD_STATE");
  int T = fp[FH + 8], f = fp[FH + 9] - 192, N = fp[FH + 10], n0 = T > 2 * f ? T : 2 * f + 1, want = (int)number(v[4], flow ? 1 << 30 : 64), nall = links(v + 5, c - 5, d, all);
  if (!fit(fp + FH + 8) || all[nall - 1] >= N) stop("the key is of another form, or an index is too high");
  load(); sha3_512(fh, fp, FP - 1); for (int j = 0; j < nall; j++) of[all[j]] = j;
  u8 poll_[144] = {0}; memcpy(poll_, fp, 64); memcpy(poll_ + 80, fh, 64);
  if (strcmp(v[3], "-")) for (char *s = strtok(v[3], ","); s; s = strtok(0, ",")) { int i = (int)number(s, N - 1); named += !list[i]; list[i] = 1; poll_[64 + i / 8] |= 1 << i % 8; }
  if (named && named < T) stop("fewer than T parties are asked");
  if (st && !access(st, F_OK)) { if (slurp(st, kept, KEPT + 64) != KEPT + 64 || memcmp(kept, fh, 64) || (sha3_512(h, kept, KEPT), memcmp(h, kept + KEPT, 64))) stop("COORD_STATE is damaged or of another key");
    memcpy(&ch, kept + 64, sizeof ch); }
  ch.N = N; ch.T = n0; ch.f = f; int full = (int)option("COORD_TRIES", N - n0 + 2); double life = flow ? option("COORD_LIFE", 1800) : 0; const char *why = 0;
  if (flow) count = want, want = 1;
start: if (flow && !next(why, now() + life)) return lost;
  why = "no signature after all tries";
  for (int tries = full; got < want && tries >= 0; tries--) { int k = 0, w, ph = 0, kap = (int)option("COORD_KAPPA", 64), e, had = got; if (kap < 1) stop("COORD_KAPPA must be 1 or more");
    int nd = ch.nd;
    for (int again = 0, here = 0; again < 2 && (k < T || here < n0); again++) { if (again) for (int j = 0; j < nl; j++) L[j].next = 0;
      redial(); each(again, ch.id, POLL, poll_, 144, M, mn + 64, a); k = here = 0;      /* a test of a sharing needs the yes of each holder */
      for (int i = 0; i < N; i++) { int y = (said[i] = a[i].n == 1 && a[i].p[0] == 1) && !nay[i]; here += !(ch.away[i] = a[i].n != 1 || (test && !y)); k += yes[i] = y && (!named || list[i]); aye[i] |= y; free(a[i].p); } }
    if (k < T && lift()) { tries++; continue; }
    if (k < T) { fprintf(stderr, "%s\n", why = "fewer than T parties approve"); break; }
    for (int u = 0; u < 2 * ch.nd; u++) ch.away[ch.disp[u / 2][u % 2]] |= list[ch.disp[u / 2][u % 2]] < list[ch.disp[u / 2][!(u % 2)]];      /* partners of ASKED stay out */
    if (!(w = choose(&ch, N, S))) { fprintf(stderr, "%s\n", why = "too few parties"); break; }
    for (int j = k = 0; j < w; j++) k += yes[S[j]];
    for (int s = 0, few = 1; s < 256 && (few = k < T || named); s++) for (int i = 0; i < N; i++) if (ch.stays[i] == s && !memchr(S, i, w) && (named ? list[i] : few && yes[i] && !paired(i, S, w))) {
      if (ch.away[i]) { why = "a party of ASKED is named or away"; if (flow) goto start; stop(why); }
      if (paired(i, S, w)) { k = -128; continue; }
      int j = w++; for (; j && S[j - 1] > i; j--) S[j] = S[j - 1];      /* approvers left out as late return, those with the fewest stays first */
      S[j] = (u8)i; k++; u8 *b = memchr(ch.late, i, ch.nl); if (b) memmove(b, b + 1, ch.late + --ch.nl - b); }
    if (k < T) { ch.turn++; judge(0); continue; }       /* another cover of the pairs */
    while (kap > 1 && 2 * (f + kap) - 1 > w) kap--;
    memcpy(in, fp, 64); in[64] = 32; in[65] = kap; in[66] = in[67] = w; memcpy(in + 68, S, w); salts(salt); double t0 = now();
    size_t n = task_bytes(tk, 53, 32, kap, w, d, d, w, S, fp, fp + 64, fp + 64 + PK); fputs("holders", stderr);
    before(slow); for (int j = 0; j < w; j++) use[j] = of[S[j]], ask(R(j), BATCH, 0, in, 68 + w, fh, 64, a + j), fprintf(stderr, " %d", S[j]);
    fputc('\n', stderr); after(0); coord *r = coord_new(4, f, f, 32, kap, w, 0, S, tk, n, fp + 64, salt); int t = coord_quorum(r, T, fp[FH + 11], N), went = 0, gone = 0; coord_keep(r, 1);
    if ((e = run(r, w, a))) judge(1);
    double t1 = now(); int gen[32] = {0}; u8 has[32][128], missed_[32][128] = {{0}}, lag[128] = {0}; memset(has, 1, sizeof has);      /* -1: spent; the holders of each item, and those that lack it by lateness */
    for (; !e && got < want && ph < coord_phases(r); ph++) { u8 I[8], X[128], Y[128], Z[128], U[16] = {0}, A[16] = {0};      /* X: ready at the poll; Z: not called */
      for (int u = k = 0; u < 32; u++) k += gen[u] >= 0;
      if (!k) break;
      for (int again = k = 0; again < 2 && !k; again++) { memset(Y, 1, 128); for (int j = 0; j < w; j++) Y[S[j]] = (u8)out(S[j]);
        need = again ? 0 : t; ayes = named && named < T + w - t ? named : T + w - t; each(again, Y, POLL, poll_, 144, M, mn + 64, a); need = 0;
        for (int j = 0; j < w; j++) { int i = S[j], here = a[i].n == 1; if (here && aye[i] && a[i].p[0] != 1 && !nay[i]) declined(i), went++;      /* a yes that is withdrawn counts no more */
          int y = (said[i] = here && a[i].p[0] == 1) && !nay[i]; aye[i] |= y; Z[j] = Y[i] || ((test || list[i]) && (nay[i] || (here && !y))) ||
            (!(again && here) && (test || list[i] || late(R(j))) && open_(R(j), BEGIN));      /* approvals do not queue */
          X[j] = here && !Z[j]; yes[i] = y && (!named || list[i]); ch.away[i] = !here; free(a[i].p); }
        for (int u = 0; u < 1024 && k < 3; u++) if (gen[u % 32] == u / 32) { for (int j = 0; j < w; j++) Y[j] = X[j] && has[u % 32][j];
          if (wide(Y, yes, S, w, t, T)) { memcpy(X, Y, w); put(I + 2 * k++, 2, u); for (int j = 0; j < w; j++) Z[j] |= !has[u % 32][j]; } } }
      if (!k && flow) { int here = 0, y = 0, o = 0, left = w; memset(Y, 0, 128);      /* only approvals lack: those that could still give them are asked, and hold no item from now on */
        for (int j = 0; j < w; j++) here += Y[S[j]] = !ch.away[S[j]], y += yes[S[j]], left -= Y[S[j]] && list[S[j]] && !yes[S[j]];
        if (here >= t && y < T && lift()) { ph--; continue; }
        for (int i = 0; i < N; i++) o += !(Y[i] |= ch.id[i] || nay[i] == 1 || of[i] < 0 || (named && !list[i]));
        if (here >= t && y < T && y + o >= T) { for (int u = 0; u < 32 * w; u++) has[u % 32][u / 32] &= Y[S[u / 32]];
          for (int i = 0; i < N; i++) if (!Y[i]) L[of[i]].next = 0;
          memcpy(keep, Y, 128); redial(); memset(keep, 0, 128); each(0, Y, POLL, poll_, 144, M, mn + 64, a); for (int i = 0; i < N; i++) y += a[i].n == 1 && a[i].p[0] == 1, ch.away[i] &= a[i].n != 1, free(a[i].p); }
        if (here >= t && (y < T || (w == nall && left < t))) { next(y < T ? "fewer than T parties approve" : "a party of ASKED says no", t0 + life);
          tries = full + 1; went = gone; e = now() > t0 + life; ph--; continue; } }
      if (!k) { fputs("the batch is stranded\n", stderr); for (int j = 0; j < w; j++) if (ch.away[S[j]] && !out(S[j])) F.silent[F.ns++] = S[j]; else k += !ch.away[S[j]];
        if (!k) F.ns = 0;      /* nobody has answered: the links have ended */
        judge(!went && !wide(X, yes, S, w, t, T)); break; }
      for (int j = 0; j < w; j++) Y[j] = X[j] && !lag[j];      /* U: those that were prompt in the last phase, if they form a quorum for A */
      if (!wide(Y, yes, S, w, t, T)) memcpy(Y, X, w);
      for (int j = 0; j < w; j++) U[S[j] / 8] |= Y[j] << S[j] % 8, A[S[j] / 8] |= (named ? list[S[j]] : X[j] && yes[S[j]]) << S[j] % 8, R(j)->no = R(j)->tardy = 0;
      put(I + 2 * k, 2, 1024 + ph); phase *p = phase_new(r, k, I, U, A, Z, m2, mn + 2); int s = steps(p, w, t, M, mn + 64, lag, file), g = phase_chal(p), back = phase_keyed(p, X), no = 0, soft = 0;
      phase_found(p, &F); int bare = s < 0 && !(F.nc + F.ns + F.nk);
      for (int j = 0; j < w; j++) { int y = R(j)->no && (test || A[S[j] / 8] >> S[j] % 8 & 1); u8 *b = memchr(F.silent, S[j], F.ns);      /* an approval that is declined in time is no lateness */
        if (b && (y || R(j)->tardy < 0)) *b = F.silent[--F.ns]; else if (!b && R(j)->tardy > 0) F.silent[F.ns++] = S[j];
        if (y) declined(S[j]), no++;
        int lacks = 0, was = 0; for (int u = 0; u < k; u++) lacks |= !has[I[2 * u] % 32][j], was |= missed_[I[2 * u] % 32][j];
        Y[j] = !X[j] && (was || memchr(F.silent, S[j], F.ns)); if (bare && lacks && !out(S[j])) { if (was) F.silent[F.ns++] = S[j]; else soft = !patient; } }      /* holders without an item are judged at a failure without findings */
      for (int u = 0; u < k; u++) { int o = I[2 * u] % 32; if (g >= 0 && g < 6 && u > g / 2 && back >= t) gen[o]++, memcpy(has[o], X, w), memcpy(missed_[o], Y, w); else gen[o] = -1; }
      patient |= soft; for (int u = 0; u < 32 * w * soft; u++) if (!has[u % 32][u / 32] && !missed_[u % 32][u / 32] && !out(S[u / 32])) gen[u % 32] = -1;      /* cut short: these items are spent, the batch stays, once */
      if (s < 0) fputs("a phase has failed\n", stderr); else if ((back >= t && !patient) || g < 0 || g / 2 >= k - 1) F.ns = 0;      /* lateness is free, unless it was waited for */
      went += no; if (s < 0 || F.nc || F.ns || F.nk || F.open) { int y = judge(s < 0 && !went && !soft); e = y < 0 || (s < 0 && y + no + soft == 0); went += y; gone += y;
        for (int j = 0; j < w; j++) e |= paired(S[j], S, w); }      /* cancelled findings, a failure with nobody out, or a pair: a new batch */
      phase_free(p); if (flow && got) next(0, t0 + life), tries = full + 1, went = gone, e |= now() > t0 + life; }
    fprintf(stderr, "batch %.2f s, %d phases %.3f s, %d signatures, the first holder sent %llu bytes\n", t1 - t0, ph, now() - t1, flow ? made : got, (unsigned long long)R(0)->bytes);
    if (got == want) break;
    tries += got > had || ch.nd > nd;      /* a new pair costs no try */
    each(0, ch.id, DROP, 0, 0, 0, 0, a); for (int i = 0; i < 128; i++) free(a[i].p);
    coord_free(r); }
  if (flow && !got) goto start;
  return got < want || lost; }
/* The linked code is that of this program: hashes of the print of the parties, and of the print or binary (x86-64, AArch64) of the coordinator's code for phases and for batches. */
static int linked(void) { static const u64 x[] = {0x5078824843e5c5d7, 0xeaf0b68031bfae7c, 0xac2a9f2fa7836526, 0xbc456b42877ae744, 0xe9090c9de7ddaa55, 0xa99781cd2227537f}; u64 a[3]; coord_prints(a);
  return a[0] == strtoull(PRINT + 1, 0, 16) && (a[1] == x[0] || a[1] == x[1] || a[1] == x[2]) && (a[2] == x[3] || a[2] == x[4] || a[2] == x[5]); }
int main(int c, char **v) { static u8 r[HEAD + 128 * EK], tk[7168], in[9200], salt[128], S[256]; buf msg[256]; long rn; int e;
  if (!getenv("OMP_WAIT_POLICY") && !setenv("OMP_WAIT_POLICY", "passive", 1)) execv("/proc/self/exe", v);      /* threads sleep while parties work */
  if (prctl(PR_SET_DUMPABLE, 0)) die("prctl");
  signal(SIGPIPE, SIG_IGN); signal(SIGCHLD, SIG_IGN); wait_ = option("COORD_WAIT", 5000) / 1000; grace = option("COORD_GRACE", 50) / 1000; slow = option("COORD_SLOW", 120000) / 1000;
  if (!linked()) stop("the linked code is not that of " MARK);
  if (!coord_stack()) stop("the stack is short or unknown (a finite ulimit -s of 4 MB or more, OMP_STACKSIZE, /proc)");
  if (slow <= wait_) stop("COORD_SLOW must exceed COORD_WAIT");
  for (int j = 0; j < 256; j++) use[j] = j, of[j / 2] = -1;
  if (c > 4 && !strcmp(v[1], "keygen")) { if ((rn = slurp(v[2], r, sizeof r)) < HEAD || !fit(r + 8) || rn != HEAD + EK * r[10] || !valid_keys(r + HEAD, r[10])) stop("no committee"); if (c - 4 != r[10]) stop("links: all parties");
    u64 d = get(r, 8); int m = links(v + 4, c - 4, d, S); if (S[m - 1] != m - 1) stop("links: all parties");
    for (int t = 0; t < 8; t++) { size_t n = task_bind(tk, task_bytes(tk, 52, 0, 0, 0, d, d, m, S, 0, 0, 0), r, rn); salts(salt);
      redial(); before(slow); for (int j = 0; j < m; j++) ask(R(j), KEYGEN, 0, 0, 0, 0, 0, msg + j), of[j] = j;
      after(0); coord *x = coord_new(1, r[9] - 192, r[9] - 192, 0, 0, m, 0, S, tk, n, 0, salt); e = run(x, m, msg); coord_free(x);
      if (e <= 0) { spill(".", v[3], fp, FP, 0); return e ? 3 : 0; } if (files || (e != 11 && e != 28)) break; }
    return 1; }
  if (c > 7 && c - 7 <= 128 && !strcmp(v[1], "sign")) return sign(v + 2, c - 2);
  if (c > 6 && !strcmp(v[1], "reshare")) { if (slurp(v[2], fp, FP) != FP || (rn = slurp(v[3], r, sizeof r)) < HEAD || !fit(r + 8) || rn != HEAD + EK * r[10] || !valid_keys(r + HEAD, r[10]) || !fit(fp + FH + 8)) stop("no key or committee");      /* KEY NEWCOMMITTEE OUT M links */
    int m = (int)number(v[5], 128), N = r[10]; u64 d = get(fp + FH, 8), d2 = get(r, 8); if (c - 6 != m + N || N > 128) stop("links: the old set, then all new parties");
    links(v + 6, m, d, S); links(v + 6 + m, N, d2, S + m); if (S[m + N - 1] != N - 1) stop("links: all new parties");
    for (int j = 0; j < N; j++) S[m + j] += 128, of[j] = m + j;
    memcpy(in, fp, 64); in[67] = m; memcpy(in + 68, S, m); memcpy(in + 68 + m, fp + 64, 8736); salts(salt); sha3_512(fh, fp, FP - 1);
    size_t n = task_bind(tk, task_bytes(tk, 54, 0, 0, 0, d, d2, m, S, fp, fp + 64, fp + 64 + PK), r, rn);
    redial(); before(slow); for (int j = 0; j < m + N; j++) ask(R(j), j < m ? LEAVE : JOIN, j < m ? d2 : d, in, 68 + m + 8736, fh, 64, msg + j);
    after(0); if ((e = run(coord_new(3, fp[FH + 9] - 192, r[9] - 192, 0, 0, m, N, S, tk, n, 0, salt), m + N, msg)) > 0) return 1;
    spill(".", v[4], fp, FP, 0); return e ? 3 : 0; }
  fputs("coord keygen COMMITTEE KEY LINKS | sign KEY MESSAGE|- OUT|- ASKED COUNT LINKS | reshare KEY NEWCOMMITTEE NEWKEY M LINKS; a link is INDEX=KEY=WHERE\n", stderr); return 2; }
