/* The calling program of a party: make, link, committee, show, serve, report, retire. See README.md. */
#define _GNU_SOURCE
#include <prog.h>
#include "system.h"
#include "sheet.h"
#include <errno.h>
#include <fcntl.h>
#include <glob.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#include <sys/file.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/stat.h>
typedef void entry(const prog_io *, prog_work *, u8 *, u64, u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64, const u8 *, u64);
static entry *const entries[] = {prog_j_makee, prog_j_keygene, prog_j_batche, prog_j_leavee, prog_j_joine, prog_j_firste, prog_j_stepe, prog_j_begin,
                                 prog_j_phase, prog_j_closee, prog_j_handede, prog_j_free, prog_j_assist};      /* hear is never called */
extern const u64 prog_print, prog_depth;
void sizes(const u8 *hd, u64 *pub, u64 *sec);
#ifndef MOULIN_H
typedef char program_of_this_mark[sizeof(prog_work) == 155456 ? 1 : -1];
#else
typedef char program_of_this_mark[sizeof(prog_work) == 3232640 ? 1 : -1];      /* binary */
#endif
typedef char mark_of_this_length[sizeof MARK - 1 == ML ? 1 : -1];
enum { SLOTS = 8, TH = EK + SK + 1, ID = TH + 64 };
typedef struct { u8 *pub, *sec, committees[128], pk[PK], name[64], id[16]; u64 a, b, born, wall; int kind, busy; } proc;
static struct secrets { u8 priv[SK + FS], coins[128], outsec[FS], file[EK + FP + FS + 64], id[ID + ML + 64], key[64], said[SK + FS]; prog_work work; } *hid_;
#define hid (*hid_)
static proc P[SLOTS];
static int there(const char *f) { struct stat s; errno = EINVAL; int r = lstat(f, &s); if (r ? errno != ENOENT : !S_ISREG(s.st_mode)) die(f); errno = 0; return !r; }
static int seen(const char *f) { struct stat s; int r = lstat(f, &s); if (r && errno != ENOENT) die(f); errno = 0; return !r; }      /* of any kind */
static char *hex(char *o, const u8 *p, int n) { for (int i = 0; i < n; i++) sprintf(o + 2 * i, "%02x", p[i]); return o; }
static int on_commit(void *c, u8 *p, u64 n, const u8 *s, u64 m) { (void)c; (void)p; (void)n; (void)s; (void)m; return 1; }      /* the arrays are the store */
static void on_reveal(void *c, u8 *p, u64 n) { (void)c; (void)p; (void)n; }
static void on_reveal32(void *c, uint32_t *p, u64 n) { (void)c; (void)p; (void)n; }

/* The tests on bytes are the entries of the proved program in ../gen-caller. They read the sheet and four strings, of which priv and coins may be secret. The reply comes to said
   and hid.said, and the result is its first byte: below 16 it tells what to do, else it refuses. desk is their workspace. */
static u8 sheet[SHEET], said[SAID], *desk; static u64 said_len, hid_len;
static void on_said(void *c, const u8 *o, u64 n, const u8 *s, u64 m) { (void)c;
  if (!n || n > sizeof said || m > sizeof hid.said) stop("reply too long");
  memcpy(said, o, said_len = n); memcpy(hid.said, s, hid_len = m); clear_wide(); steady(); }
static int check(int e, const u8 *inp, u64 n, const u8 *msg, u64 m, const u8 *priv, u64 k, const u8 *fresh, u64 c) { static const prog_io io = {0, on_commit, on_reveal, on_said, on_reveal32}; static u8 z[5];
  said[0] = 16; clear_wide(); steady();
  checks(e, &io, desk, sheet, SHEET, z, 0, n ? inp : z + 1, n, m ? msg : z + 2, m, k ? priv : z + 3, k, c ? fresh : z + 4, c);
  clear_wide(); return said[0]; }
static void sha3(u8 *h, const u8 *p, u64 n) { check(C_HASH, p, n, 0, 0, 0, 0, 0, 0); memcpy(h, said, 64); }
static void sha3_secret(u8 *h, const u8 *p, u64 n) { check(C_HASH, 0, 0, 0, 0, p, n, 0, 0); memcpy(h, hid.said, 64); wipe(hid.said, 64); }
static void marked(u8 *h) { check(C_HASH, (const u8 *)MARK, ML, h, 64, 0, 0, 0, 0); memcpy(h, said, 64); }
/* Files end with SHA3-512 of all bytes before; for keys and link keys it is hashed again with the mark. */
static u8 with_mark(const char *f, size_t n) { const char *x = strrchr(f, '.'); return n == FP + FS || (x && !strcmp(x, ".link")); }
static int whole(u8 mark, const u8 *p, size_t n) { int r = check(C_ENDING, &mark, 1, 0, 0, p, n, p + n, 64); wipe(hid.said, 64); return r == 1; }
static void keep(const char *dir, const char *f, u8 *p, size_t n, int once) { u8 mark = with_mark(f, n);
  check(C_ENDING, &mark, 1, 0, 0, p, n, 0, 0); memcpy(p + n, hid.said, 64); wipe(hid.said, 64); spill(dir, f, p, n + 64, once); }
static int fetch(const char *f, u8 *p, size_t n) { return slurp(f, p, n + 64) == (long)n + 64 && whole(with_mark(f, n), p, n); }
static u64 take(const char *f, u8 *p, size_t max) { long n = slurp(f, p, max); return n < 0 ? 0 : (u64)n; }      /* a file that is missing or too long reads as empty */
static void lay(int at, const char *f, size_t max) { put(sheet + at, 8, (u64)(slurp(f, sheet + at + 8, max) + 1)); }      /* a file on the sheet */
static const char *nm(const char *kind, u64 d, const u8 *name) { static char f[200], h[129];
  snprintf(f, sizeof f, "%llu.%s%s", (unsigned long long)d, name ? hex(h, name, 64) : "", kind); return f; }
/* The secret of a party ends with the hash of its text and the mark of the calling program that made it. If it is whole, key, index and hash come on the sheet. */
static int has_place(u64 d) { int r = check(C_PLACE, 0, 0, 0, 0, hid.id, take(nm("id", d, 0), hid.id, sizeof hid.id), 0, 0); wipe(hid.id, sizeof hid.id);
  if (r == 1) memcpy(sheet + S_EK, said + 1, EK), sheet[S_ME] = said[1 + EK], memcpy(sheet + S_TEXT, said + 2 + EK, 64);
  return r == 1; }

static u8 *out; static u64 out_len, out_cap, outsec_len;
static void on_reply(void *c, const u8 *o, u64 n, const u8 *s, u64 m) { (void)c;
  if (m > sizeof hid.outsec) stop("reply too long");
  if (n > out_cap && !(out = realloc(out, out_cap = n))) die("memory");
  if ((out_len = n)) memcpy(out, o, n);
  memcpy(hid.outsec, s, outsec_len = m); clear_wide(); steady(); }
static void call(int e, u8 *pub, u64 a, u8 *sec, u64 b, const u8 *inp, u64 n, const u8 *msg, u64 m, u64 priv, u64 fresh) {
  static const prog_io io = {0, on_commit, on_reveal, on_reply, on_reveal32}; out_len = outsec_len = 0;
  clear_wide(); steady();
  entries[e](&io, &hid.work, pub, a, sec, b, inp, n, msg, m, hid.priv, priv, hid.coins, fresh);
  wipe(hid.priv, sizeof hid.priv); wipe(hid.coins, sizeof hid.coins); }
static u8 *room(u64 n) { u8 *p = mmap(0, n + 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0); if (p == MAP_FAILED) die("memory");
  if (madvise(p, n + 1, MADV_WIPEONFORK) || madvise(p, n + 1, MADV_DONTDUMP) || (madvise(p, n + 1, MADV_UNMERGEABLE) && errno != EINVAL)) die("madvise");
  return p; }
static void wipe_all(void) { wipe(&hid, sizeof hid); wipe(desk, checks_room); for (int i = 0; i < SLOTS; i++) if (P[i].sec) wipe(P[i].sec, 85672);      /* keys and shares first */
  for (int i = 0; i < SLOTS; i++) if (P[i].sec) wipe(P[i].sec, P[i].b), wipe(P[i].pub, P[i].a); }
static u64 clk(clockid_t c) { struct timespec t; if (clock_gettime(c, &t)) die("clock"); return (u64)t.tv_sec; }
static u64 up(void) { return clk(CLOCK_BOOTTIME) + 1; }                   /* counts sleep, and is never set back */
/* The time in ns: of the PTP device MOULIN_CLOCK, which the host of a virtual machine keeps outside its images, or of the system. */
static u64 wall(void) { static int fd = -1; const char *x = getenv("MOULIN_CLOCK"); struct timespec t;
  if (x && fd < 0 && (fd = open(x, O_RDONLY | O_CLOEXEC)) < 0) die(x);
  if (clock_gettime(x ? (clockid_t)(~(unsigned)fd << 3 | 3) : CLOCK_REALTIME, &t)) die("clock");
  return (u64)t.tv_sec * 1000000000 + (u64)t.tv_nsec; }
static u64 gap; static timer_t tm;
static int slept(void) { u64 now = clk(CLOCK_BOOTTIME) - clk(CLOCK_MONOTONIC); if ((int64_t)(now - gap) < 2) return 0; gap = now; return 1; }      /* the machine was suspended */
static void arm(u64 s) { struct itimerspec t = {{0, 0}, {(time_t)s, 0}}; if (timer_settime(tm, 0, &t, 0)) die("timer"); }      /* SIGALRM on the boot clock: alarm stands still in a suspend */
static int ask(const char *ok, const char *key, int me, const u8 *x, u64 n) { int a = approved(ok, key, me, x, (uint32_t)n); if (slept()) stop("suspended during an approval"); return a; }
static int found(const char *f, int flags, glob_t *g) { int r = glob(f, flags | GLOB_ERR, 0, g); if (r && r != GLOB_NOMATCH) die(f); return !r; }
static void env(const char *k, const char *v) { static char b[6][640]; int i = 0; while (*b[i] && strncmp(b[i], k, strlen(k))) i++;      /* setenv keeps all old values */
  snprintf(b[i], sizeof *b, "%s=%s", k, v); if (putenv(b[i])) die(k); }
static int tell(const char *x) { static struct { const char *s; int n; } t[16]; int i = 0; while (t[i].s && strcmp(t[i].s, x)) i++;      /* frames neither fill nor mute the log */
  t[i].s = x; if (t[i].n < 8) t[i].n++, fprintf(stderr, "%s\n", x); return 0; }
static u8 *low, *top, alt[1 << 15]; static volatile int code = 2; static u64 depth = 1 << 17;      /* the ends of the stack; the stack of the handler; the status; the stack to take */
static void cut(int sig) { if ((sig >= SIGILL && sig <= SIGFPE) || sig == SIGSEGV || sig == SIGSYS) code = 128 + sig;
  wipe(low, (size_t)(top - low)); wipe_all(); if (out_len) wipe(out, out_len);
  for (volatile u8 *q = alt + sizeof alt; q > alt;) *--q = 0;      /* the saved registers, and this frame */
  _exit(code); }
static void bare(void) { sigset_t m; wipe_all(); sigemptyset(&m); sigaddset(&m, SIGXFSZ); sigprocmask(SIG_SETMASK, &m, 0); fflush(stdout); }
static void quit(void) { raise(SIGTERM); _exit(2); }
static void done(void) { code = fflush(stdout) || ferror(stdout) ? 2 : 0; quit(); }      /* after harden, main returns 0 only */
__attribute__((noinline)) static void deep(u64 n) { u8 s[n]; for (u64 i = 0; i < n; i += 4096) s[i] = 0; __asm__ __volatile__("" : "=r"(low) : "0"(s) : "memory"); }      /* the stack is taken before any secret, so that no frame can starve it */
/* No core dump, no tracing, no swap; each end wipes. */
static void harden(void) { struct rlimit none = {0, 0}; sigset_t all; umask(077); sigfillset(&all); sigprocmask(SIG_UNBLOCK, &all, 0);
  steady(); prctl(67 /* PR_SET_MEMORY_MERGE */, 0, 0, 0, 0);
  if (setrlimit(RLIMIT_CORE, &none) || prctl(PR_SET_DUMPABLE, 0)) die("cannot turn off core dumps");
  if (getrlimit(RLIMIT_STACK, &none) || none.rlim_cur < depth + (1 << 19)) stop("the stack is short (ulimit -s)");
  u64 n = depth + (1 << 21); void *p = mlockall(MCL_CURRENT | MCL_FUTURE | MCL_ONFAULT) ? MAP_FAILED : mmap(0, n, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);      /* the limit must hold the stack too */
  if (p != MAP_FAILED) munmap(p, n); else if (getenv("MOULIN_UNLOCKED")) munlockall(); else die("cannot lock memory (ulimit -l)");
  deep(depth); stack_t s = {.ss_sp = alt, .ss_size = sizeof alt}; struct sigaction a = {.sa_handler = cut, .sa_mask = all, .sa_flags = SA_ONSTACK};
  wipe(alt, sizeof alt); if (sigaltstack(&s, 0) || raise(0) || atexit(done)) die("signals");
  for (int i = 1; i <= SIGRTMAX; i++) if (i == SIGCHLD || i == SIGURG || i == SIGWINCH) signal(i, SIG_DFL); else sigaction(i, &a, 0);
  at_cut = bare; at_end = quit; errno = 0; }

static void warn(const u8 *h) { if (h[2] - (h[1] - 192) < least(h)) fputs("F parties or fewer can stop this committee\n", stderr);
  if (h[3] < least(h)) fprintf(stderr, "B is low: the margin for repeated coins is %d parties\n", h[3] - 1 - (h[1] - 192)); }
/* The line for the log that the byte of a refusal selects. */
static int refused(int r) { static const char *const why[] = {"the own committee or text is refused", "the other committee or text is refused", "the number is above the time", "a text names another key",
    "the texts are of two families", "a key file is damaged", "the clock ran back, or the file period is damaged"};
  return r > 16 && r < 24 ? tell(why[r - 17]) : 0; }
/* The text and the description of committee d, as the operator has put them. */
static int named(u64 d) { put(sheet + S_NUMBER, 8, d); lay(S_NAMING, nm("text", d, 0), TEXT); return check(C_NAMING, 0, 0, 0, 0, 0, 0, 0, 0) == 1; }
static int described(u64 d, int own) { put(sheet + S_NUMBER, 8, d); sheet[S_THERE] = (u8)own; lay(S_NAMING, nm("text", d, 0), TEXT); lay(S_DESC, nm("committee", d, 0), DESC);
  return check(C_COMMITTEE, 0, 0, 0, 0, 0, 0, 0, 0) == 1; }
static void place(const u8 *h, int own, const u8 *name, u64 n) { char x[129]; fprintf(stderr, "text %s\n", hex(x, h, 64)); if (own) fprintf(stderr, "party %d %.*s\n", sheet[S_ME], (int)n, name); }
/* A number never serves two descriptions or texts. */
static int bind_(u64 d, const u8 *h) { u8 x[128]; memcpy(x, h, 64); if (!there(nm("bound", d, 0))) keep(".", nm("bound", d, 0), x, 64, 1);
  return fetch(nm("bound", d, 0), x, 64) && !memcmp(h, x, 64); }
/* Overwrites and removes the files of party d with one of the endings, which stand between dots; dry: only opens them. */
static void shred(const char *dir, u64 d, const char *ends, int dry) { static const u8 z[FP + FS + 64]; char f[4200]; glob_t g;
  snprintf(f, sizeof f, "%s/%llu.*", dir, (unsigned long long)d);
  if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) { snprintf(f, sizeof f, "%s.", strrchr(g.gl_pathv[i], '.')); if (!strstr(ends, f)) continue;
    int fd = open(g.gl_pathv[i], O_WRONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK); struct stat s; if (fd < 0 || fstat(fd, &s) || !S_ISREG(s.st_mode)) die(g.gl_pathv[i]);
    if (dry) { close(fd); continue; }
    for (size_t l = s.st_size, k; l; l -= k) if (!write_all(fd, z, k = l < sizeof z ? l : sizeof z)) die(g.gl_pathv[i]);
    if (fsync(fd) || close(fd) || unlink(g.gl_pathv[i])) die(g.gl_pathv[i]); }
  globfree(&g); errno = 0; }
/* A party serves one program: it holds no key file of another length or head, or without a mark. */
static int headed(const char *f) { u8 b = 0; int k = open(f, O_RDONLY | O_CLOEXEC | O_NONBLOCK); if (k >= 0) { if (pread(k, &b, 1, FH + 9) != 1) b = 0; close(k); } return b < 64 || b > 191; }      /* a damaged file is no foreign one */
static int plain(const char *f) { int x = slurp(f, hid.file, FP + FS + 64) == FP + FS + 64 && whole(0, hid.file, FP + FS); wipe(hid.file, sizeof hid.file); return x; }
static int foreign(const char *dir, u64 d) { char f[4200]; glob_t g; struct stat s; int x = 0; snprintf(f, sizeof f, "%s/%llu.*.key", dir, (unsigned long long)d);
  if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) x |= !stat(g.gl_pathv[i], &s) && (s.st_size != FP + FS + 64 || !headed(g.gl_pathv[i]) || plain(g.gl_pathv[i]));
  globfree(&g); errno = 0; if (x) tell("the party holds a key file of another length, head or program"); return x; }
/* A party of another program or build: a whole secret with another mark or none. */
static void no_other(u64 d) { long n = slurp(nm("id", d, 0), hid.file, sizeof hid.file); int x = n > 64 && fetch(nm("id", d, 0), hid.file, n - 64) && !has_place(d); wipe_all();
  if (x) stop("the party is not of " MARK); }
static int lock(const char *dir) { char f[4200]; snprintf(f, sizeof f, "%s/lock", dir); int k = open(f, O_RDWR | O_CREAT | O_CLOEXEC, 0600); if (k < 0) die(f); return k; }
static int served(u64 d) { int k = open(nm("served", d, 0), O_RDWR | O_CREAT | O_CLOEXEC, 0600); if (k < 0) die("served"); return k; }      /* each link holds a shared lock */
static void end(proc *p) { u8 *s = p->sec; if (p->pub) { wipe(s, p->b); wipe(p->pub, p->a); *(u8 *volatile *)&p->sec = 0; munmap(p->pub, p->a + 1); munmap(s, p->b + 1); } memset(p, 0, sizeof *p); }
static void outside(int n) { const char *x = getenv("MOULIN_OUTSIDE"); if (!x) return;
  u8 o[576]; struct stat s; int fd = open(x, O_RDONLY | O_CLOEXEC | O_NONBLOCK | O_NOCTTY);
  if (fd < 0 || fstat(fd, &s) || !S_ISCHR(s.st_mode) || fcntl(fd, F_SETFL, 0)) stop("MOULIN_OUTSIDE is no device");
  for (int k = 0; k < n; k += 64) { if (!read_all(fd, o, 576)) die(x);      /* drivers hold the first bytes inside the image */
    sha3_secret(o, o, 576); for (int i = 0; i < 64; i++) hid.coins[k + i] ^= o[i]; }
  close(fd); wipe(o, 576); }
static unsigned life_; static u64 room_, d_; static int lk, kf, turn;      /* a link serves one party */
static void hold(void) { struct stat s; if (flock(kf, LOCK_EX) || flock(turn, LOCK_EX) || flock(lk, LOCK_EX) || flock(turn, LOCK_UN) || fstat(lk, &s) || !s.st_nlink) die("lock"); }      /* one waiter for each coordinator; the holder of the turn is next */
static void loose(void) { flock(lk, LOCK_UN); flock(kf, LOCK_UN); }
static int live(void) { return there(nm("id", d_, 0)) && !there(nm("retired", d_, 0)); }
/* One call of the test of a start, on the secret, the period and, if key is set, the key file of the name in the task. */
static int may_start(const u8 *inp, u64 n, const u8 *want, u64 m, int key) { u64 a = take(nm("id", d_, 0), hid.id, sizeof hid.id), b = key && n >= 64 ? take(nm(".key", d_, inp), hid.file, FP + FS + 64) : 0;
  put(sheet + S_PERIOD, 8, there("period") ? 1 + take("period", sheet + S_PERIOD + 8, 72) : 0); put(sheet + S_NOW, 8, wall());
  int r = check(C_START, inp, n, want, m, hid.id, a, hid.file, b); wipe(hid.id, sizeof hid.id); wipe(hid.file, sizeof hid.file); return r; }
static int start(proc *p, const char *ok, int e, u64 other, const u8 *inp, u64 n, u64 m) { static u8 msg[SAID], per[72], hd[608]; u64 used = 0;
  if (!live() || foreign(".", d_)) return 0;
  if (e != BATCH) lay(S_NAMING, nm("text", d_, 0), TEXT), lay(S_DESC, nm("committee", d_, 0), DESC), lay(S_NAMING2, nm("text", other, 0), TEXT), lay(S_DESC2, nm("committee", other, 0), DESC);
  int r = may_start(inp, n, inp + n, m, e == BATCH);
  if (r == 2) { char a[129]; u64 l = said_len - 193; memcpy(msg, said, said_len);      /* the hashes to bind, the hash of the line, the line */
    env("MOULIN_ASK", "run"); env("MOULIN_SIGNERS", "run"); env("MOULIN_COMMITTEE", "run"); env("MOULIN_NAME", "run"); env("MOULIN_HASH", hex(a, msg + 129, 64));      /* an empty pattern matches all */
    if (!ask(ok, "run", sheet[S_ME], msg + 193, l) || (e != LEAVE && !bind_(d_, msg + 1)) || (e != KEYGEN && !bind_(other, msg + 65))) return 0;
    lay(S_BOUND, nm("bound", d_, 0), 128); lay(S_BOUND2, nm("bound", other, 0), 128);
    memcpy(sheet + S_YES, msg + 129, 64); r = may_start(inp, n, inp + n, m, e == LEAVE); memset(sheet + S_YES, 0, 64); }
  if (r != 1) return r == 22 && (n < 64 || !seen(nm(".key", d_, inp))) ? 0 : refused(r);
  u64 k = said_len - 138, priv = hid_len, c = get(sheet + S_NOW, 8); memcpy(hd, said + 1, 9); memcpy(p->committees, said + 10, 128); memcpy(msg, said + 138, k);
  memcpy(hid.priv, hid.said, priv); wipe(hid.said, sizeof hid.said);
  if (e == BATCH) memcpy(p->pk, msg + EK + 64, PK), memcpy(p->name, inp, 64);
  sizes(hd, &p->a, &p->b); for (int i = 0; i < SLOTS; i++) used += P[i].a + P[i].b;
  if (used > room_) return tell("no room for this store (MOULIN_ROOM)");
  { struct itimerspec t; if (timer_gettime(tm, &t)) die("timer"); if (!t.it_value.tv_sec && !t.it_value.tv_nsec) arm(life_ + 1); } p->pub = room(p->a); p->sec = room(p->b); p->kind = e; p->born = up();
  put(per, 8, p->wall = c); keep(".", "period", per, 8, 0);      /* the period is the time in ns; a clock that ran back starts nothing */
  coins(hid.coins, 64); put(hid.coins + 64, 8, c);
  outside(64);
  call(e, p->pub, p->a, p->sec, p->b, inp, n, msg, k, priv, 72); return out_len != 0; }
/* Stores end that have expired on either clock, or whose clock of the period has left the boot clock behind. An image of the host brings both system clocks back with it; only a clock outside
   the image sees its age. */
static void expire(int all) { for (int i = 0; i < SLOTS; i++) if (P[i].pub) { u8 x[40]; put(x, 8, wall()); put(x + 8, 8, up()); put(x + 16, 8, life_); put(x + 24, 8, P[i].born); put(x + 32, 8, P[i].wall);
    if (check(C_YOUNG, x, 40, 0, 0, 0, 0, 0, 0) != 1 || all) end(P + i); } }
static void say(const u8 *x, u64 n) { on_reply(0, x, n, x, 0); }
/* A request or a poll on the name and key on the sheet. The result is 1 for assist unasked, 2 for begin, 3 for assist and 4 for a poll after a yes of the application, else 0. */
static int may(const char *ok, const u8 *in, u64 n, u64 m) { static const char *const why[] = {"begin", "assist", "poll"}; char k[129], t[600];
  lay(S_NAMING, nm("text", d_, 0), TEXT); lay(S_DESC, nm("committee", d_, 0), DESC); lay(S_REPORT, nm(".report", d_, sheet + S_NAME), 256 + PK);
  int r = check(C_REQUEST, 0, 0, in, n + m, 0, 0, 0, 0); if (r < 2 || r > 4) return r == 1 || refused(r);
  env("MOULIN_HASH", hex(k, said + 1, 64)); env("MOULIN_ASK", why[r - 2]); env("MOULIN_NAME", hex(k, sheet + S_NAME, 64));
  snprintf(t, sizeof t, "%.*s", (int)(said_len - 129), said + 129); env("MOULIN_SIGNERS", t); snprintf(t, sizeof t, "%llu", (unsigned long long)d_); env("MOULIN_COMMITTEE", t); hex(k, said + 65, 64);
  hold(); int yes = named(d_) && said[1] ? ask(ok, k, sheet[S_ME], in + n + 64, m - 64) : refused(17); loose(); return yes ? r : 0; }      /* one approval at a time, under the text of the secret */
/* The calls on a stored share. The result is 0 if the call is declined. */
static int filed(const char *ok, int e, const u8 *in, u64 n, u64 m) { u8 y = 1;
  if (n < 64 || !live()) return 0;
  int r = check(C_SHARE, 0, 0, in, n + m, hid.file, take(nm(".key", d_, in), hid.file, FP + FS + 64), 0, 0); wipe(hid.file, sizeof hid.file);
  if (r != 1) return r == 22 && !seen(nm(".key", d_, in)) ? 0 : refused(r);
  if (e == POLL) memcpy(sheet + S_NAME, said + 1, 64), memcpy(sheet + S_PK, said + 65, PK), y = may(ok, in, n, m) == 4;
  say(&y, 1); return live(); }
static u64 option(const char *k, u64 x) { return getenv(k) ? number(getenv(k), 1 << 30) : x; }
/* After the nonces of party and coordinator, frames: entry, slot, 16 bytes (the other number, or the start of the tag of the frame that started the store),
   lengths of inp and msg (4 each), these, tag. Answer: length, 1 or 2 if declined, bytes, tag. A false tag ends the link; the first frame is empty. */
static void serve_on(conn c, const char *coord, const char *ok) { u8 *h = sheet + S_HEAD, *who = sheet + S_WHO, *in = 0, g[69], *a = g + 64, t[64]; char f[40]; struct timespec now;
  u64 life = option("MOULIN_LIFE", 3600), idle = option("MOULIN_IDLE", 60), pace = option("MOULIN_PACE", 1000); life_ = (unsigned)life; room_ = option("MOULIN_ROOM", 600) << 20;
  lk = lock("."); if (fcntl(lk, F_DUPFD, 100) < 0 || (turn = open(".", O_RDONLY | O_CLOEXEC)) < 0) die("lock");      /* an APPROVE that outlives its link keeps the lock */
  gap = clk(CLOCK_BOOTTIME) - clk(CLOCK_MONOTONIC); if (timer_create(CLOCK_BOOTTIME, 0, &tm)) die("timer");
  if (!live() || flock(served(d_), LOCK_SH) || !live() || !has_place(d_)) stop("no party of " MARK);
  { char x[129]; env("MOULIN_TEXT", hex(x, sheet + S_TEXT, 64)); } snprintf(f, sizeof f, "%s.link", coord); if ((kf = open(nm(f, d_, 0), O_RDONLY | O_CLOEXEC)) < 0 || !fetch(nm(f, d_, 0), hid.file, 64)) stop("no link key");
  memcpy(hid.key, hid.file, 64); wipe(hid.file, sizeof hid.file); put(sheet + S_NUMBER, 8, d_); put(who + 64, 8, d_); who[72] = sheet[S_ME];
  if (clock_gettime(CLOCK_REALTIME, &now)) die("clock");
  g[0] = 3; put(g + 1, 8, (u64)now.tv_sec); put(g + 9, 8, (u64)now.tv_nsec); coins(hid.coins, 64);      /* no coins leave as they are */
  if (check(C_NONCE, g, 17, 0, 0, hid.key, 64, hid.coins, 64) != 1) stop("nonce");
  wipe(hid.coins, 64); memcpy(who + 32, said + 1, 32);
  arm(5); if (!write_all(c.out, who + 32, 32) || !read_all(c.in, who, 32)) return;
  for (u64 no = 0;; no++) { u64 first = 0; for (int i = 0; i < SLOTS; i++) if (P[i].pub && (!first || P[i].born < first)) first = P[i].born;
    u64 at = up(); if (no) arm(first ? (first + life > at ? first + life + 1 - at : 1) : idle);      /* a silent coordinator does not keep secrets alive, nor a link busy */
    if (!read_all(c.in, h, 26) || h[1] >= SLOTS) break; u64 n = get(h + 18, 4), m = get(h + 22, 4); int e = h[0], took = 0, rest = 0, nay = 0; proc *p = P + h[1];
    if (n > MAXIN || m > MAXMSG || (!no && n + m) || !(in = realloc(in, n + m + 1)) || !read_all(c.in, in, n + m) || !read_all(c.in, t, 64)) break;      /* no memory beyond the limits */
    if (p->busy) end(p);
    expire(slept());
    put(sheet + S_COUNT, 8, no); sheet[S_LIVE] = !!p->pub; sheet[S_KIND] = (u8)p->kind; sheet[S_STATE] = p->pub ? p->pub[0] : 0;
    memcpy(sheet + S_TAG, p->id, 16); memcpy(sheet + S_NAME, p->name, 64); memcpy(sheet + S_PK, p->pk, PK);
    int order = check(C_FRAME, t, 64, in, n + m, hid.key, 64, 0, 0); struct stat s, z;
    if (order > 7 || !live() || fstat(kf, &s) || stat(nm(f, d_, 0), &z) || z.st_ino != s.st_ino) break;
    memcpy(g, said + 1, 64);
    if (!first) arm(life + 1);
    out_len = outsec_len = 0; p->busy = 1;
    if (order == 1) { end(p); p->busy = 1; memcpy(p->id, t, 16); hold();
      glob_t l; if (found("period.*.tmp", 0, &l)) for (size_t i = 0; i < l.gl_pathc; i++) unlink(l.gl_pathv[i]);
      globfree(&l); shred(".", d_, ".tmp.", 0); if (!(took = start(p, ok, e, get(h + 2, 8), in, n, m))) end(p);
      loose(); }
    else if (order == 2) end(p), took = rest = 1;
    else if (order == 3) took = rest = 1;
    else if (order == 4) took = filed(ok, e, in, n, m), rest = 1;
    else if (order == 5) { int r = may(ok, in, n, m); expire(0);
      if ((took = r && p->pub && live())) in[n + 62] = in[n + 63] = 0, call(r == 2 ? BEGIN : ASSIST, p->pub, p->a, p->sec, p->b, in, n, in + n + 62, m - 62, 0, 0);      /* M' = 0, 0, M */
      rest = !out_len; nay = !!p->pub; }
    else if (order == 6) { call(e, p->pub, p->a, p->sec, p->b, in, n, in, 0, 0, 0); took = 1;
      rest = !out_len || (e == PHASE && in[1] % 3 == 0); }
    wipe(hid.priv, sizeof hid.priv); wipe(hid.said, sizeof hid.said);
    if (!took) { if (out_len) wipe(out, out_len); out_len = 0; }
    put(a, 4, out_len); a[4] = (u8)(took ? 0 : 2 - nay);
    if (check(C_ANSWER, g, 69, out, out_len, hid.key, 64, 0, 0) != 1) stop("answer");
    memcpy(sheet + S_CHAIN, said + 1, 64); memcpy(t, said + 65, 64);
    p->busy = 0;
    if (outsec_len) { if (outsec_len != FS || out_len < FP) stop("a file of a wrong length");
      memcpy(hid.file, out, FP); memcpy(hid.file + FP, hid.outsec, FS); hold();
      if (!live()) stop("the party has retired");
      keep(".", nm(".key", d_, out), hid.file, FP + FS, 1); loose();
      wipe(hid.file, sizeof hid.file); wipe(hid.outsec, FS); fprintf(stderr, "new: %s\n", nm(".key", d_, out)); }
    if (p->pub && p->pub[0] == 5 && e == STEP && out_len == 64) { u8 r[64 + PK + 192]; memcpy(r, out, 64); memcpy(r + 64, p->pub + 1, PK); memcpy(r + 64 + PK, p->committees, 128);
      hold(); keep(".", nm(".report", d_, out), r, 192 + PK, 1); loose(); }
    if (p->pub && p->pub[0] >= 5) end(p);
    if (!write_all(c.out, a, 5) || !write_all(c.out, out, out_len) || !write_all(c.out, t, 64)) break;
    if (rest || !took) usleep((useconds_t)pace); }      /* calls that change nothing are paced */
  for (int i = 0; i < SLOTS; i++) end(P + i); }

/* The linked code is that of the mark, against objects that another build has left: sizes of two stores, a hash of the printed text and one of the binary. */
static void linked(void) { u8 h[608] = {0, 1, 0, 1, 0, 0, 0, 5}; u64 a, b; sizes(h, &a, &b); int bad = a != 1068347 || b != 2547147;
  h[1] = 4; h[5] = 32; h[6] = 2; sizes(h, &a, &b); bad |= a != 7464754 || b != 85840570;
#if defined MOULIN_H && defined __x86_64__
  extern const u8 moulin_image[]; sha3(h, moulin_image, 457296); bad |= get(h, 8) != 0x504bcdf221e04ac7; a = 445984; b = 784;
#elif defined MOULIN_H
  extern const u8 moulin_image[]; sha3(h, moulin_image, 334704); bad |= get(h, 8) != 0x8f9cb92475e5bbe9; a = 319008; b = 1088;
#endif
#ifdef TARGETS
  for (int i = MAKE; i < HEAR; i++) bad |= (uintptr_t)entries[i] != (uintptr_t)moulin_image + a + b * i;      /* calls go into the binary */
#endif
  { const u8 *p; u64 k = checks_print(&p); if (p) sha3(h, p, k), k = get(h, 8); bad |= k != CHECKS; }      /* the tests: their print or their binary */
#ifdef TARGETS
  { const u8 *p; checks_print(&p); for (int i = C_HASH; i <= C_NONCE; i++) bad |= checks_entry(i) != (uintptr_t)p + CHECKS_AT + CHECKS_STEP * i; }
#endif
  bad |= prog_print != strtoull(PRINT + 1, 0, 16) || !prog_print;
  if (bad) stop("the linked code is not that of " MARK); }
static int missing(u64 d) { char f[200]; glob_t g; int n = 0; snprintf(f, sizeof f, "%llu.*.report", (unsigned long long)d);
  if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) { snprintf(f, sizeof f, "%.*s.key", (int)strlen(g.gl_pathv[i]) - 7, g.gl_pathv[i]); if (!seen(f)) n = 1, printf("MISSING %s\n", f); }
  return n; }
static void clocked(void) { if (!getenv("MOULIN_CLOCK")) fputs("MOULIN_CLOCK is not set: the clock of the system is used\n", stderr);
  if (!getenv("MOULIN_OUTSIDE")) fputs("MOULIN_OUTSIDE is not set: coins come from the kernel only\n", stderr); }
int main(int c, char **v) { static u8 r[HEAD + 128 * EK], z[8]; const u8 *hd = sheet + S_DESC + 16; conn k = {0, 1}; top = (u8 *)v;
  hid_ = (void *)room(sizeof hid); desk = room(checks_room); memcpy(sheet, MARK, ML); linked();
  if (((c == 7 && !strcmp(v[1], "serve")) || (c == 5 && !strcmp(v[1], "link"))) && (!*v[4] || strlen(v[4]) > 16 || v[4][strspn(v[4], "abcdefghijklmnopqrstuvwxyz")])) stop("COORD has 1 to 16 letters");
  if (c == 7 && !strcmp(v[1], "serve")) { if (strcmp(v[5], "-")) clocked(); k = serve(v[5]); }
  if (c == 5) clocked();
  if (c > 3 && strcmp(v[1], "committee")) { if (chdir(v[2])) die(v[2]); v[2] = "."; }
  if (c == 5 && !strcmp(v[1], "make")) { u64 d = number(v[3], -1); char f[4200]; harden(); snprintf(f, sizeof f, "%s/%s", v[2], nm("id", d, 0));
    if (flock(lock("."), LOCK_EX)) die("lock");
    no_other(d); if (there(f)) stop("this party has its keys");
    snprintf(f, sizeof f, "%s/%s", v[2], nm("retired", d, 0)); if (there(f)) stop("this party has retired");
    glob_t g; if (found(nm("{bound,served,*.key,*.link,*.report}", d, 0), GLOB_BRACE, &g)) stop("this number has served");
    if (d > wall() / 1000000000) stop("the number is above the time");
    sheet[S_ME] = (u8)number(v[4], 127); if (!named(d) || sheet[S_ME] >= said[68]) stop("no text of this form and number, or no operator at this index");
    place(said + 2, 1, said + 70, said_len - 70); memcpy(sheet + S_TEXT, said + 2, 64);
    coins(hid.coins, 128); outside(128); call(MAKE, z, 0, z + 1, 0, z + 2, 0, z + 3, 0, 0, 128); if (out_len != EK || outsec_len != SK) stop("make gave other lengths: this program and the printed code are of different parameter sets"); memcpy(hid.file, out, EK); memcpy(hid.file + EK, hid.outsec, SK); hid.file[EK + SK] = sheet[S_ME];
    spill(v[2], nm("ek", d, 0), out, EK, 0); memcpy(hid.file + TH, sheet + S_TEXT, 64); memcpy(hid.file + ID, MARK, ML); keep(v[2], nm("id", d, 0), hid.file, ID + ML, 1); wipe(&hid, sizeof hid); return 0; }
  if (c == 5 && !strcmp(v[1], "link")) { char f[40]; d_ = number(v[3], -1); harden(); if (flock(lock("."), LOCK_EX)) die("lock");
    if (!live() || !has_place(d_)) stop("no party of " MARK);
    wipe_all(); coins(hid.coins, 64); outside(64); put(hid.coins + 64, 8, wall()); sha3_secret(hid.file, hid.coins, 72);      /* no coins leave as they are */
    snprintf(f, sizeof f, "%s.link", v[4]); keep(".", nm(f, d_, 0), hid.file, 64, 1); wipe_all(); return 0; }
  if (c == 4 && !strcmp(v[1], "report")) { char f[200], x[129], y[129]; glob_t g; u8 h[64], o[64], th[64]; u64 d = number(v[3], -1);
    snprintf(f, sizeof f, "%llu.*.key", (unsigned long long)d); harden(); if (flock(lock("."), LOCK_EX)) die("lock");
    no_other(d); int gone = seen(nm("retired", d, 0)), bad = 0, me = has_place(d) ? sheet[S_ME] : -1;
    if (!described(d, me >= 0) || (memcpy(h, said + 1, 64), memcpy(o, said + 65, 64), memcpy(th, said + 129, 64), !bind_(d, h))) stop("no committee and text, or not the bound ones");
    int none = !found(f, 0, &g); snprintf(f, sizeof f, "%llu.*.tmp", (unsigned long long)d); none = !found(f, none ? 0 : GLOB_APPEND, &g) && none;
    for (size_t i = 0; !gone && !none && i < g.gl_pathc; i++) { snprintf(f, sizeof f, "%.*s.report", (int)strlen(g.gl_pathv[i]) - 4, g.gl_pathv[i]);
      if (!fetch(f, r, 192 + PK)) { int good = fetch(g.gl_pathv[i], hid.file, FP + FS) && (me < 0 || hid.file[FP - 1] == me); if (good) sha3(h, hid.file + 64, PK);
        wipe_all();
        printf("%s %s pk %s\n", !seen(f) ? "unreported" : "FOREIGN", g.gl_pathv[i], good ? hex(x, h, 64) : "-"); continue; }
      errno = 0;
      const char *t = memcmp(o, r + 64 + PK, 64) ? "" : !fetch(g.gl_pathv[i], hid.file, FP + FS) ? (errno ? "UNREAD " : "DAMAGED ") : memcmp(hid.file, r, 64 + PK) || (me >= 0 && hid.file[FP - 1] != me) ? "OTHER " : "";
      wipe_all(); bad |= *t; fputs(t, stdout); int join = 0; for (int k = 0; k < 64; k++) join |= r[128 + PK + k];
      sha3(h, r + 64, PK); printf("%s %llu T %d f %d N %d b %d name %s pk %s", join ? "join" : "keygen", (unsigned long long)d, hd[0], hd[1] - 192, hd[2], hd[3], hex(x, r, 64), hex(y, h, 64));
      printf(" all %s", hex(x, r + 192 + PK, 64)); printf(" own %s old %s ", hex(x, r + 64 + PK, 64), hex(y, r + 128 + PK, 64));
      if (memcmp(o, r + 64 + PK, 64)) puts("FOREIGN"); else printf("text %s " MARK "\n", hex(x, th, 64)); }
    bad |= !gone && missing(d);
    if (gone || none || bad) stop(gone ? "retire has begun; only its status 0 shows its end" : none ? "no key" : "a key file is not as reported");
    return 0; }
  if (c == 4 && !strcmp(v[1], "public")) { harden(); if (!fetch(v[3], hid.file, FP + FS) || !fit(hid.file + FH + 8)) stop("no whole key file");
    memcpy(r, hid.file, FP); wipe_all(); if (!write_all(1, r, FP)) die("output"); return 0; }
  /* Each key of the party must stand in a report of a committee with a higher number, on two descriptions that are bound here. */
  if (c > 6 && c % 2 && !strcmp(v[1], "retire")) { char f[200], x[129]; glob_t g; u8 h[64], w[192 + PK], o[128]; u64 d = number(v[3], -1);
    if (flock(lock("."), LOCK_EX)) die("lock");
    if (!fetch(nm("bound", number(v[4], -1), 0), o, 64)) stop("the new committee is not bound here");
    marked(o); memcpy(w + 64 + PK, o, 64); if (!fetch(nm("bound", d, 0), o, 64)) stop("the old committee is not bound here");
    for (int k = 5; k < c; k += 2) if (strcmp(v[k], "drop") && number(v[4], -1) <= d) stop("the new number must be higher");
    snprintf(f, sizeof f, "%llu.*.key", (unsigned long long)d); harden();
    int again = slurp(nm("retired", d, 0), h, 64) == (long)strlen(v[4]) && !memcmp(h, v[4], strlen(v[4]));      /* a retire that was cut leaves damaged files */
    no_other(d);
    if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) { int ok = errno = 0, good = fetch(g.gl_pathv[i], hid.file, FP + FS); if (good) memcpy(r, hid.file, FP); wipe_all();
      if (errno) stop("a key file does not open");      /* unreadable is not damaged */
      if (!good && plain(g.gl_pathv[i])) stop("a key file is of another program");
      if (again && !good) continue;
      for (int k = 5; k < c; k += 2) ok |= !strcmp(v[k], "drop") && !strcmp(v[k + 1], g.gl_pathv[i]);      /* a file that is given up by name */
      snprintf(f, sizeof f, "%.*s.report", (int)strlen(g.gl_pathv[i]) - 4, g.gl_pathv[i]);
      if (ok && (there(f) || (good && there(nm(".report", d, r))))) stop("a reported key is not dropped");
      if (ok) continue;
      if (!good || (there(f) && strcmp(g.gl_pathv[i], nm(".key", d, r)))) stop("a key file is damaged, unread or under another name");
      u64 from = d; for (int k = 5; k < c; k += 2) if (!strcmp(v[k], "from")) from = number(v[k + 1], -1); else if (strcmp(v[k], "drop")) { if (strlen(v[k]) != 128 || strspn(v[k], "0123456789abcdef") != 128) stop("a name has 128 hex digits");
        if (!fetch(nm("bound", from, 0), o, 64)) stop("the old committee is not bound here");
        marked(o); memcpy(w + 128 + PK, o, 64); for (int t = 0; t < 64; t++) sscanf(v[k] + 2 * t, "%2hhx", w + t);
        memcpy(w + 64, r + 64, PK); sha3(h, w, 192 + PK); ok |= !strcmp(hex(x, h, 64), v[k + 1]); }
      if (!ok) stop("a key of this party has not passed to the new committee"); }
    if (!again && missing(d)) stop("a reported key is missing");
    if (!again) shred(".", d, ".key.id.tmp.link.", 1), spill(".", nm("retired", d, 0), (u8 *)v[4], strlen(v[4]), 0);
    shred(".", d, ".key.id.tmp.link.", 0); if (there(nm("id", d, 0))) stop("the party is not erased");
    for (int k = 0; k < 2; k++) { snprintf(f, sizeof f, k ? "%llu.*.key?*" : "%llu.id?*", (unsigned long long)d); if (found(f, 0, &g)) stop("copies of secret or key files are left"); }
    for (int k = served(d), t = 0; flock(k, LOCK_EX | LOCK_NB); usleep(100000)) if (++t > 20) stop("links of this party are still open");
    return 0; }
  if (c == 4 && !strcmp(v[1], "show")) { u64 d = number(v[3], -1), n; char x[129]; harden(); if (flock(lock(v[2]), LOCK_EX)) die("lock");
    no_other(d); int own = there(nm("id", d, 0)); if (own && !has_place(d)) stop("the party is damaged");
    if (!described(d, own) || (memcpy(r, said, n = said_len), !bind_(d, r + 1))) stop("committee or text is refused");
    warn(hd); place(r + 129, own, r + 193, n - 193); printf("%s%llu T %d f %d N %d b %d %s " MARK "\n", own ? "" : "NO PARTY ", (unsigned long long)d, hd[0], hd[1] - 192, hd[2], hd[3], hex(x, r + 65, 64)); return 0; }
  if (c == 3 && !strcmp(v[1], "hash")) { u8 h[64]; char x[129]; if (slurp(v[2], r, FP) != FP || !fit(r + FH + 8)) wipe(r, FP), stop("no public part of a key file");
    fprintf(stderr, "%llu T %d f %d N %d b %d name %s\n", (unsigned long long)get(r + FH, 8), r[FH + 8], r[FH + 9] - 192, r[FH + 10], r[FH + 11], hex(x, r, 64));
    sha3(h, r + 64, PK); return puts(hex(x, h, 64)) < 0; }
  if (c > 6 && !strcmp(v[1], "committee")) { put(r, 8, number(v[2], -1)); r[8] = (u8)number(v[3], 128); r[9] = (u8)(192 + number(v[4], 63)); r[10] = (u8)(c - 6); r[11] = (u8)number(v[5], 128);
    if (c - 6 > 128 || !fit(r + 8)) stop("1 <= F < T, F < B <= max(T, 2F + 1) <= N <= 128");
    warn(r + 8);
    for (int i = 6; i < c; i++) if (slurp(v[i], r + HEAD + EK * (i - 6), EK) != EK) stop("a key has 1,568 bytes");
    if (check(C_VALID, 0, 0, r + HEAD, EK * (c - 6), 0, 0, 0, 0) != 1) stop("a key is blank or out of range");
    return !write_all(1, r, HEAD + EK * (c - 6)); }
  if (c == 7 && !strcmp(v[1], "serve")) { struct stat e, l; if (!v[6][strspn(v[6], " \t\n")]) stop("APPROVE is empty");
    for (int i = 0; i < 2; i++) if (!fstat(2, &e) && !fstat(i ? k.out : k.in, &l) && e.st_dev == l.st_dev && e.st_ino == l.st_ino) _exit(2);      /* APPROVE must not reach the link */
    if (!strcmp(v[5], "-")) clocked();
    d_ = number(v[3], -1); depth = prog_depth; harden(); serve_on(k, v[4], v[6]); wipe(&hid, sizeof hid); return 0; }
  fputs("moulin make DIR NUMBER INDEX | link DIR NUMBER COORD | show DIR NUMBER | report DIR NUMBER | public DIR FILE | retire DIR OLD NEW [from NUMBER] NAME ALL... | hash KEY | committee NUMBER T F B EK... | serve DIR NUMBER COORD LINK APPROVE\n", stderr); return 2; }
