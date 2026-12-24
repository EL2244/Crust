/* The calling program of a party: make, committee, serve, retire. See README.md. */
#define _GNU_SOURCE
#include "prog.h"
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
                                 prog_j_phase, prog_j_closee, prog_j_handede, prog_j_free};
void sizes(const u8 *hd, u64 *pub, u64 *sec);
#define MARK "65 chained"      /* parameter set and program */
typedef char program_of_this_mark[sizeof(prog_work) == 136504 || sizeof(prog_work) == 1152624 ? 1 : -1];      /* C printed from the program, binary */
typedef char mark_of_this_length[sizeof MARK - 1 == ML ? 1 : -1];
enum { SLOTS = 8, TH = EK + SK + 1, ID = TH + 64 };
typedef struct { u8 *pub, *sec, who[600], committees[128], pk[PK], name[64], th[64]; u64 a, b, d, born, wall; int kind, busy, me; } proc;
static struct secrets { u8 priv[SK + FS], coins[128], outsec[FS], file[EK + FP + FS + 64], id[ID + ML + 64], said[SK + FS]; prog_work work; } *hid_;
#define hid (*hid_)
static proc P[SLOTS];
static char *hex(char *o, const u8 *p, int n) { for (int i = 0; i < n; i++) sprintf(o + 2 * i, "%02x", p[i]); return o; }
static int there(const char *f) { struct stat s; errno = EINVAL; int r = lstat(f, &s); if (r ? errno != ENOENT : !S_ISREG(s.st_mode)) die(f); errno = 0; return !r; }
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
/* Files end with SHA3-512 of all bytes before. */
static void keep(const char *dir, const char *f, u8 *p, size_t n, int once) { static const u8 no = 0;
  check(C_ENDING, &no, 1, 0, 0, p, n, 0, 0); memcpy(p + n, hid.said, 64); wipe(hid.said, 64); spill(dir, f, p, n + 64, once); }
static int fetch(const char *f, u8 *p, size_t n) { static const u8 no = 0; if (slurp(f, p, n + 64) != (long)n + 64) return 0;
  int r = check(C_ENDING, &no, 1, 0, 0, p, n, p + n, 64); wipe(hid.said, 64); return r == 1; }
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
static void wipe_all(void) { wipe(&hid, sizeof hid); wipe(desk, checks_room); for (int i = 0; i < SLOTS; i++) if (P[i].sec) wipe(P[i].sec, P[i].b), wipe(P[i].pub, P[i].a); }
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
static void env(const char *k, const char *v) { if (setenv(k, v, 1)) die(k); }
static u8 *low, *top, alt[1 << 15]; static volatile int code = 2;      /* the ends of the stack; the stack of the handler; the status */
static void cut(int sig) { if ((sig >= SIGILL && sig <= SIGFPE) || sig == SIGSEGV || sig == SIGSYS) code = 128 + sig;
  wipe_all(); wipe(low, (size_t)(top - low));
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
  struct rlimit most; int test = !!getenv("MOULIN_UNLOCKED"), small = test && !getrlimit(RLIMIT_MEMLOCK, &most) && most.rlim_cur < 1 << 28;      /* tests under a small limit lock nothing */
  if (!small && mlockall(MCL_CURRENT | MCL_FUTURE | MCL_ONFAULT) && !test) die("cannot lock memory (ulimit -l)");
  deep(1 << 17); stack_t s = {.ss_sp = alt, .ss_size = sizeof alt}; struct sigaction a = {.sa_handler = cut, .sa_mask = all, .sa_flags = SA_ONSTACK};
  wipe(alt, sizeof alt); if (sigaltstack(&s, 0) || raise(0) || atexit(done)) die("signals");
  for (int i = 1; i <= SIGRTMAX; i++) if (i == SIGCHLD || i == SIGURG || i == SIGWINCH) signal(i, SIG_DFL); else sigaction(i, &a, 0);
  at_cut = bare; at_end = quit; errno = 0; }

/* The naming and the description of committee d, as the operator has put them; key, known: the key and the hash of the naming on the sheet are tested. */
static int named(u64 d) { put(sheet + S_NUMBER, 8, d); lay(S_NAMING, nm("text", d, 0), TEXT); return check(C_NAMING, 0, 0, 0, 0, 0, 0, 0, 0) == 1; }
static int described(u64 d, int key, int known) { put(sheet + S_NUMBER, 8, d); sheet[S_THERE] = (u8)key; sheet[S_KNOWN] = (u8)known; lay(S_NAMING, nm("text", d, 0), TEXT); lay(S_DESC, nm("committee", d, 0), DESC);
  return check(C_COMMITTEE, 0, 0, 0, 0, 0, 0, 0, 0) == 1; }
/* A number never serves two descriptions. */
static int bind_(u64 d, const u8 *h) { u8 x[128]; memcpy(x, h, 64); if (!there(nm("bound", d, 0))) keep(".", nm("bound", d, 0), x, 64, 1);
  return fetch(nm("bound", d, 0), x, 64) && !memcmp(h, x, 64); }
/* Overwrites and removes the files of party d with one of the endings; dry: only opens them. */
static void shred(const char *dir, u64 d, const char *a, const char *b, const char *c, int dry) { static const u8 z[FP + FS + 64]; char f[4200]; glob_t g;
  snprintf(f, sizeof f, "%s/%llu.*", dir, (unsigned long long)d);
  if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) { const char *x = strrchr(g.gl_pathv[i], '.'); if (strcmp(x, a) && strcmp(x, b) && strcmp(x, c)) continue;
    int fd = open(g.gl_pathv[i], O_WRONLY | O_NOFOLLOW | O_CLOEXEC | O_NONBLOCK); struct stat s; if (fd < 0 || fstat(fd, &s) || !S_ISREG(s.st_mode)) die(g.gl_pathv[i]);
    if (dry) { close(fd); continue; }
    for (size_t l = s.st_size, k; l; l -= k) if (!write_all(fd, z, k = l < sizeof z ? l : sizeof z)) die(g.gl_pathv[i]);
    if (fsync(fd) || close(fd) || unlink(g.gl_pathv[i])) die(g.gl_pathv[i]); }
  globfree(&g); errno = 0; }
/* A party serves one program: it holds no key file of another length. */
static int foreign(const char *dir, u64 d) { char f[4200]; glob_t g; struct stat s; int x = 0; snprintf(f, sizeof f, "%s/%llu.*.key", dir, (unsigned long long)d);
  if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) x |= !stat(g.gl_pathv[i], &s) && s.st_size != FP + FS + 64;
  globfree(&g); errno = 0; if (x) fputs("the party holds a key of another program\n", stderr); return x; }
/* A party of another program or build: a whole secret with another mark or none. */
static void no_other(u64 d) { long n = slurp(nm("id", d, 0), hid.file, sizeof hid.file); int x = n > 64 && fetch(nm("id", d, 0), hid.file, n - 64) && !has_place(d); wipe_all();
  if (x) stop("the party is not of " MARK); }
static int lock(const char *dir) { char f[4200]; snprintf(f, sizeof f, "%s/lock", dir); int k = open(f, O_RDWR | O_CREAT | O_CLOEXEC, 0600); if (k < 0) die(f); return k; }
static void end(proc *p) { u8 *s = p->sec; if (p->pub) { wipe(s, p->b); wipe(p->pub, p->a); *(u8 *volatile *)&p->sec = 0; munmap(p->pub, p->a + 1); munmap(s, p->b + 1); } memset(p, 0, sizeof *p); }
static void outside(int n) { const char *x = getenv("MOULIN_OUTSIDE"); if (!x) return;
  u8 o[576]; struct stat s; int fd = open(x, O_RDONLY | O_CLOEXEC | O_NONBLOCK | O_NOCTTY);
  if (fd < 0 || fstat(fd, &s) || !S_ISCHR(s.st_mode) || fcntl(fd, F_SETFL, 0)) stop("MOULIN_OUTSIDE is no device");
  for (int k = 0; k < n; k += 64) { if (!read_all(fd, o, 576)) die(x);      /* drivers hold the first bytes inside the image */
    sha3_secret(o, o, 576); for (int i = 0; i < 64; i++) hid.coins[k + i] ^= o[i]; }
  close(fd); wipe(o, 576); }
static unsigned life_;
/* One call of the test of a start, on the secret, the period and, if key is set, the key file of the name in the task. */
static int may_start(u64 d, const u8 *inp, u64 n, int key) { u64 a = take(nm("id", d, 0), hid.id, sizeof hid.id), b = key && n >= 64 ? take(nm(".key", d, inp), hid.file, FP + FS + 64) : 0;
  put(sheet + S_PERIOD, 8, there("period") ? 1 + take("period", sheet + S_PERIOD + 8, 72) : 0); put(sheet + S_NOW, 8, wall());
  int r = check(C_START, inp, n, 0, 0, hid.id, a, hid.file, b); wipe(hid.id, sizeof hid.id); wipe(hid.file, sizeof hid.file); return r; }
static int start(proc *p, const char *ok, int e, u64 d, u64 other, const u8 *inp, u64 n) { static u8 msg[SAID], per[72], hd[608];
  if (there(nm("retired", d, 0)) || foreign(".", d)) return 0;
  if (e != BATCH) lay(S_NAMING, nm("text", d, 0), TEXT), lay(S_DESC, nm("committee", d, 0), DESC), lay(S_NAMING2, nm("text", other, 0), TEXT), lay(S_DESC2, nm("committee", other, 0), DESC);
  int r = may_start(d, inp, n, e == BATCH);
  if (r == 2) { char a[129]; u64 l = said_len - 258; memcpy(msg, said, said_len);      /* index, hash of the naming, the hashes to bind, the hash of the line, the line */
    env("MOULIN_SIGNERS", "run"); env("MOULIN_COMMITTEE", "run"); env("MOULIN_NAME", "run"); env("MOULIN_TEXT", hex(a, msg + 2, 64)); env("MOULIN_HASH", hex(a, msg + 194, 64));      /* an empty pattern matches all */
    if (!ask(ok, "run", msg[1], msg + 258, l) || (e != LEAVE && !bind_(d, msg + 66)) || (e != KEYGEN && !bind_(other, msg + 130))) return 0;
    lay(S_BOUND, nm("bound", d, 0), 128); lay(S_BOUND2, nm("bound", other, 0), 128);
    memcpy(sheet + S_YES, msg + 194, 64); r = may_start(d, inp, n, e == LEAVE); memset(sheet + S_YES, 0, 64); }
  if (r == 23) fputs("the clock ran back, or the file period is damaged\n", stderr);
  if (r != 1) return 0;
  u64 w = get(said + 203, 2), k = said_len - 205 - w, priv = hid_len, c = get(sheet + S_NOW, 8); p->me = said[1]; memcpy(p->th, said + 2, 64); memcpy(hd, said + 66, 9); memcpy(p->committees, said + 75, 128);
  snprintf((char *)p->who, sizeof p->who, "%.*s", (int)w, said + 205); memcpy(msg, said + 205 + w, k); memcpy(hid.priv, hid.said, priv); wipe(hid.said, sizeof hid.said);
  if (e == BATCH) memcpy(p->pk, msg + EK + 64, PK), memcpy(p->name, inp, 64);
  sizes(hd, &p->a, &p->b); { struct itimerspec t; if (timer_gettime(tm, &t)) die("timer"); if (!t.it_value.tv_sec && !t.it_value.tv_nsec) arm(life_ + 1); } p->pub = room(p->a); p->sec = room(p->b); p->d = d; p->kind = e; p->born = up();
  put(per, 8, p->wall = c); keep(".", "period", per, 8, 0);      /* the period is the time in ns; a clock that ran back starts nothing */
  coins(hid.coins, 64); put(hid.coins + 64, 8, c);
  outside(64);
  call(e, p->pub, p->a, p->sec, p->b, inp, n, msg, k, priv, 72); return out_len != 0; }
/* Expired on either clock, or the clock of the period has left the boot clock behind. An image of the host brings both system clocks back with it; only a clock outside the image sees its age. */
static int old(const proc *p) { u8 x[40]; put(x, 8, wall()); put(x + 8, 8, up()); put(x + 16, 8, life_); put(x + 24, 8, p->born); put(x + 32, 8, p->wall); return check(C_YOUNG, x, 40, 0, 0, 0, 0, 0, 0) != 1; }
static int live(u64 d) { return there(nm("id", d, 0)) && !there(nm("retired", d, 0)); }
/* A request for the message M on the store p: the tests, then the application, one approval at a time and under the naming of the secret. */
static int may(const proc *p, const char *ok, int lk, const u8 *M, u64 m) { char k[129], t[24];
  put(sheet + S_NUMBER, 8, p->d); memcpy(sheet + S_TEXT, p->th, 64); memcpy(sheet + S_NAME, p->name, 64); memcpy(sheet + S_PK, p->pk, PK); lay(S_REPORT, nm(".report", p->d, p->name), 256 + PK);
  if (check(C_REQUEST, 0, 0, M, m, 0, 0, 0, 0) != 2) return 0;
  env("MOULIN_HASH", hex(k, said + 1, 64)); env("MOULIN_SIGNERS", (const char *)p->who); snprintf(t, sizeof t, "%llu", (unsigned long long)p->d); env("MOULIN_COMMITTEE", t);
  env("MOULIN_NAME", hex(k, p->name, 64)); env("MOULIN_TEXT", hex(k, p->th, 64)); hex(k, said + 65, 64);
  if (flock(lk, LOCK_EX)) die("lock");
  int yes = named(p->d) && said[1] && ask(ok, k, p->me, M, m); flock(lk, LOCK_UN); return yes; }
/* Frames: entry, slot, own number, other number (18 bytes), length of inp and of the message (4 each), then these. Answer: length, bytes. */
static void serve_on(conn c, const char *dir, const char *ok) { u8 *h = sheet + S_HEAD, *in = 0;
  u64 life = getenv("MOULIN_LIFE") ? number(getenv("MOULIN_LIFE"), 1 << 30) : 3600; life_ = (unsigned)life;
  u64 idle = getenv("MOULIN_IDLE") ? number(getenv("MOULIN_IDLE"), 1 << 30) : 60;
  int lk = lock(dir); if (fcntl(lk, F_DUPFD, 100) < 0) die("lock");      /* an APPROVE that outlives its link keeps the lock */
  gap = clk(CLOCK_BOOTTIME) - clk(CLOCK_MONOTONIC); if (timer_create(CLOCK_BOOTTIME, 0, &tm)) die("timer");
  for (;;) { u64 first = 0; for (int i = 0; i < SLOTS; i++) if (P[i].pub && (!first || P[i].born < first)) first = P[i].born;
    u64 at = up(); arm(first ? (first + life > at ? first + life + 1 - at : 1) : idle);      /* a silent coordinator does not keep secrets alive, nor a link busy */
    if (!read_all(c.in, h, 26)) break; u64 n = get(h + 18, 4), m = get(h + 22, 4); int e = h[0]; proc *p = P + h[1] % SLOTS;
    if (n > MAXIN || m > 1 << 24 || !(in = realloc(in, n + m + 3)) || !read_all(c.in, in, n) || !read_all(c.in, in + n + 2, m)) break;
    if (!first) arm(life + 1);
    out_len = outsec_len = 0;
    if (p->busy) end(p);
    int woke = slept();
    for (int i = 0; i < SLOTS; i++) if (P[i].pub && (old(P + i) || woke || !live(P[i].d))) end(P + i);
    sheet[S_LIVE] = !!p->pub; sheet[S_KIND] = (u8)p->kind; sheet[S_STATE] = p->pub ? p->pub[0] : 0;
    int order = check(C_FRAME, 0, 0, 0, 0, 0, 0, 0, 0); p->busy = 1;
    if (order == 1) { end(p); if (flock(lk, LOCK_EX)) die("lock");
      glob_t g; if (found("period.*.tmp", 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) unlink(g.gl_pathv[i]);
      globfree(&g); shred(dir, get(h + 2, 8), ".tmp", ".tmp", ".tmp", 0); if (!start(p, ok, e, get(h + 2, 8), get(h + 10, 8), in, n)) { out_len = 0; end(p); } flock(lk, LOCK_UN);
      wipe(hid.priv, sizeof hid.priv); wipe(hid.said, sizeof hid.said); }
    else if (order == 2) end(p);
    else if (order == 5) { int a = may(p, ok, lk, in + n + 2, m);
      for (int i = 0; i < SLOTS; i++) if (P[i].pub && old(P + i)) end(P + i);
      if (a && p->pub && live(p->d)) in[n] = in[n + 1] = 0, call(BEGIN, p->pub, p->a, p->sec, p->b, in, n, in + n, m + 2, 0, 0); }      /* M' = 0, 0, M */
    else if (order == 6) call(e, p->pub, p->a, p->sec, p->b, in, n, in, 0, 0, 0);
    p->busy = 0;
    if (outsec_len) { if (outsec_len != FS || out_len < FP) stop("a file of a wrong length");
      memcpy(hid.file, out, FP); memcpy(hid.file + FP, hid.outsec, FS); if (flock(lk, LOCK_EX)) die("lock");
      if (!live(p->d)) stop("the party has retired");
      keep(dir, nm(".key", p->d, out), hid.file, FP + FS, 1); flock(lk, LOCK_UN);
      wipe(hid.file, sizeof hid.file); wipe(hid.outsec, FS); }
    if (p->pub && p->pub[0] == 5 && e == STEP && out_len == 64) { u8 r[64 + PK + 192]; memcpy(r, out, 64); memcpy(r + 64, p->pub + 1, PK); memcpy(r + 64 + PK, p->committees, 128);
      if (flock(lk, LOCK_EX)) die("lock");
      keep(dir, nm(".report", p->d, out), r, 192 + PK, 1); flock(lk, LOCK_UN); }
    if (p->pub && p->pub[0] >= 5) end(p);
    u8 a[4]; put(a, 4, out_len); if (!write_all(c.out, a, 4) || !write_all(c.out, out, out_len)) break; }
  for (int i = 0; i < SLOTS; i++) end(P + i); }

/* The linked code is that of the mark, against objects that another build has left: sizes of a store, and a hash of the whole binary. */
static void linked(void) { u8 h[608] = {0, 1, 0, 1, 0, 0, 0, 5}; u64 a, b; sizes(h, &a, &b); int bad = a != 844256 || b != 1931664;
#if defined MOULIN_H && defined __x86_64__
  extern const u8 moulin_image[]; sha3(h, moulin_image, 437760); bad |= get(h, 8) != 0x93288f485894b684; a = 428016; b = 784;
#elif defined MOULIN_H
  extern const u8 moulin_image[]; sha3(h, moulin_image, 321328); bad |= get(h, 8) != 0xfe6318362ff655bd; a = 307808; b = 1088;
#endif
  { const u8 *p; u64 k = checks_print(&p); if (p) sha3(h, p, k), k = get(h, 8); bad |= k != CHECKS; }      /* the tests: their print or their binary */
#ifdef TARGETS
  for (int i = MAKE; i <= FREE; i++) bad |= (uintptr_t)entries[i] != (uintptr_t)moulin_image + a + b * i;      /* calls go into the binaries */
  { const u8 *p; checks_print(&p); for (int i = C_HASH; i <= C_FRAME; i++) bad |= checks_entry(i) != (uintptr_t)p + CHECKS_AT + CHECKS_STEP * i; }
#endif
  if (bad) stop("the linked code is not that of " MARK); }
static int missing(u64 d) { char f[200]; glob_t g; int n = 0; snprintf(f, sizeof f, "%llu.*.report", (unsigned long long)d);
  if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) { snprintf(f, sizeof f, "%.*s.key", (int)strlen(g.gl_pathv[i]) - 7, g.gl_pathv[i]); if (!there(f)) n = 1, printf("MISSING %s\n", f); }
  return n; }
int main(int c, char **v) { static u8 r[HEAD + 128 * EK], z[8]; const u8 *hd = sheet + S_DESC + 16; conn k = {0, 1}; top = (u8 *)v;
  hid_ = (void *)room(sizeof hid); desk = room(checks_room); memcpy(sheet, MARK, ML); linked();
  if (c == 5 && !strcmp(v[1], "serve")) k = serve(v[3]);
  if (c > 3 && strcmp(v[1], "committee")) { if (chdir(v[2])) die(v[2]); v[2] = "."; }
  if (c == 5 && !strcmp(v[1], "make")) { u64 d = number(v[3], -1); char f[4200]; harden(); snprintf(f, sizeof f, "%s/%s", v[2], nm("id", d, 0));
    if (flock(lock("."), LOCK_EX)) die("lock");
    no_other(d); if (there(f)) stop("this party has its keys");
    snprintf(f, sizeof f, "%s/%s", v[2], nm("retired", d, 0)); if (there(f)) stop("this party has retired");
    if (!named(d)) stop("no naming of this form and number");
    memcpy(sheet + S_TEXT, said + 2, 64);
    coins(hid.coins, 128); outside(128); call(MAKE, z, 0, z + 1, 0, z + 2, 0, z + 3, 0, 0, 128); if (out_len != EK || outsec_len != SK) stop("make gave other lengths: this program and the printed code are of different parameter sets"); memcpy(hid.file, out, EK); memcpy(hid.file + EK, hid.outsec, SK); hid.file[EK + SK] = (u8)number(v[4], 127);
    spill(v[2], nm("ek", d, 0), out, EK, 0); memcpy(hid.file + TH, sheet + S_TEXT, 64); memcpy(hid.file + ID, MARK, ML); keep(v[2], nm("id", d, 0), hid.file, ID + ML, 1); wipe(&hid, sizeof hid); return 0; }
  if (c == 4 && !strcmp(v[1], "report")) { char f[200], x[129], y[129]; glob_t g; u8 h[64], o[64]; u64 d = number(v[3], -1);
    snprintf(f, sizeof f, "%llu.*.key", (unsigned long long)d); harden(); if (flock(lock("."), LOCK_EX)) die("lock");
    no_other(d); int own = has_place(d); if (!described(d, 0, own) || (memcpy(h, said + 1, 64), memcpy(o, said + 65, 64), !bind_(d, h))) stop("no committee, or not the bound one");
    if (there(nm("retired", d, 0))) stop(there(nm("id", d, 0)) ? "retire has not ended" : "this party has retired");
    int bad = 0, me = own ? sheet[S_ME] : -1;
    int none = !found(f, 0, &g); snprintf(f, sizeof f, "%llu.*.tmp", (unsigned long long)d); if (!found(f, none ? 0 : GLOB_APPEND, &g) && none) missing(d), stop("no key");
    for (size_t i = 0; i < g.gl_pathc; i++) { snprintf(f, sizeof f, "%.*s.report", (int)strlen(g.gl_pathv[i]) - 4, g.gl_pathv[i]);
      if (!fetch(f, r, 192 + PK)) { int good = fetch(g.gl_pathv[i], hid.file, FP + FS); if (good) sha3(h, hid.file + 64, PK);
        wipe_all();
        printf("%s %s pk %s\n", !there(f) ? "unreported" : "FOREIGN", g.gl_pathv[i], good ? hex(x, h, 64) : "-"); continue; }
      errno = 0;
      const char *t = memcmp(o, r + 64 + PK, 64) ? "" : !fetch(g.gl_pathv[i], hid.file, FP + FS) ? (errno ? "UNREAD " : "DAMAGED ") : memcmp(hid.file, r, 64 + PK) || (me >= 0 && hid.file[FP - 1] != me) ? "OTHER " : "";
      wipe_all(); bad |= *t; fputs(t, stdout); int join = 0; for (int k = 0; k < 64; k++) join |= r[128 + PK + k];
      sha3(h, r + 64, PK); printf("%s %llu T %d f %d N %d name %s pk %s", join ? "join" : "keygen", (unsigned long long)d, hd[0], hd[1], hd[2], hex(x, r, 64), hex(y, h, 64));
      printf(" all %s", hex(x, r + 192 + PK, 64));
      printf(" own %s old %s %s\n", hex(x, r + 64 + PK, 64), hex(y, r + 128 + PK, 64), memcmp(o, r + 64 + PK, 64) ? "FOREIGN" : MARK); }
    if (missing(d) || bad) stop("a key file is not as reported");
    return 0; }
  /* Each key of the party must stand in a report of a committee with a higher number, on two descriptions that are bound here. */
  if (c > 6 && c % 2 && !strcmp(v[1], "retire")) { char f[200], x[129]; glob_t g; u8 h[64], w[192 + PK], o[128]; u64 d = number(v[3], -1);
    if (flock(lock("."), LOCK_EX)) die("lock");
    if (!fetch(nm("bound", number(v[4], -1), 0), o, 64)) stop("the new committee is not bound here");
    marked(o); memcpy(w + 64 + PK, o, 64); if (!fetch(nm("bound", d, 0), o, 64)) stop("the old committee is not bound here");
    for (int k = 5; k < c; k += 2) if (strcmp(v[k], "drop") && number(v[4], -1) <= d) stop("the new number must be higher");
    snprintf(f, sizeof f, "%llu.*.key", (unsigned long long)d); harden();
    int again = there(nm("retired", d, 0));                      /* a retire that was cut leaves damaged files */
    no_other(d);
    if (found(f, 0, &g)) for (size_t i = 0; i < g.gl_pathc; i++) { int ok = errno = 0, good = fetch(g.gl_pathv[i], hid.file, FP + FS); if (good) memcpy(r, hid.file, FP); wipe_all();
      if (again && !good && !errno) continue;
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
    if (!again) shred(".", d, ".key", ".id", ".tmp", 1), spill(".", nm("retired", d, 0), (u8 *)v[4], strlen(v[4]), 0);
    shred(".", d, ".key", ".id", ".tmp", 0); if (there(nm("id", d, 0))) stop("the party is not erased");
    for (int k = 0; k < 2; k++) { snprintf(f, sizeof f, k ? "%llu.*.key?*" : "%llu.id?*", (unsigned long long)d); if (found(f, 0, &g)) stop("copies of secret or key files are left"); }
    return 0; }
  if (c == 4 && !strcmp(v[1], "show")) { u64 d = number(v[3], -1); char x[129]; harden(); if (flock(lock(v[2]), LOCK_EX)) die("lock");
    no_other(d); int own = there(nm("id", d, 0)); if (own && !has_place(d)) stop("the party is damaged");
    if (!described(d, own, own) || (memcpy(r, said, 129), !bind_(d, r + 1))) stop("the committee is refused");
    if (hd[2] - hd[1] < hd[0] || hd[2] < 3 * hd[1] + 3) fputs("F parties or fewer can stop this committee\n", stderr);
    printf("%s%llu T %d f %d N %d %s " MARK "\n", own ? "" : "NO PARTY ", (unsigned long long)d, hd[0], hd[1], hd[2], hex(x, r + 65, 64)); return 0; }
  if (c == 3 && !strcmp(v[1], "hash")) { u8 h[64]; char x[129]; if (slurp(v[2], r, FP) != FP) wipe(r, FP), stop("no public part of a key file");
    fprintf(stderr, "%llu T %d f %d N %d name %s\n", (unsigned long long)get(r + FP - 12, 8), r[FP - 4], r[FP - 3], r[FP - 2], hex(x, r, 64));
    sha3(h, r + 64, PK); return puts(hex(x, h, 64)) < 0; }
  if (c > 5 && !strcmp(v[1], "committee")) { put(r, 8, number(v[2], -1)); r[8] = (u8)number(v[3], 128); r[9] = (u8)number(v[4], 63); r[10] = (u8)(c - 5);
    if (c - 5 > 128) stop("at most 128 keys");
    if (r[10] - r[9] < r[8] || r[10] < 3 * r[9] + 3) fputs("F parties or fewer can stop this committee\n", stderr);
    for (int i = 5; i < c; i++) if (slurp(v[i], r + HEAD + EK * (i - 5), EK) != EK) stop("a key has 1,184 bytes");
    if (check(C_VALID, 0, 0, r + HEAD, EK * (c - 5), 0, 0, 0, 0) != 1) stop("a key is blank or out of range");
    return !write_all(1, r, HEAD + EK * (c - 5)); }
  if (c == 5 && !strcmp(v[1], "serve")) { struct stat e, l; if (!v[4][strspn(v[4], " \t\n")]) stop("APPROVE is empty");
    for (int i = 0; i < 2; i++) if (!fstat(2, &e) && !fstat(i ? k.out : k.in, &l) && e.st_dev == l.st_dev && e.st_ino == l.st_ino) _exit(2);      /* APPROVE must not reach the link */
    if (!getenv("MOULIN_CLOCK")) fputs("MOULIN_CLOCK is not set: the clock of the system is used\n", stderr);
    harden(); deep(1800000); serve_on(k, v[2], v[4]); wipe(&hid, sizeof hid); return 0; }
  fputs("moulin make DIR NUMBER INDEX | show DIR NUMBER | report DIR NUMBER | retire DIR OLD NEW [from NUMBER] NAME ALL... | hash KEY | committee NUMBER T F EK... | serve DIR LINK APPROVE\n", stderr); return 2; }
