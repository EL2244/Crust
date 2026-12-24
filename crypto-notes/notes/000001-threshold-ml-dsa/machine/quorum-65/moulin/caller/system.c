#define _GNU_SOURCE
#include "system.h"
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/random.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#ifdef __x86_64__
#include <cpuid.h>
#endif
void (*at_cut)(void), (*at_end)(void);
void wipe(void *p, size_t len) { explicit_bzero(p, len); clear_wide(); }
void die(const char *what) {
  int e = errno; if (at_cut) at_cut();
  fprintf(stderr, "moulin: %s%s%s\n", what, e ? ": " : "", e ? strerror(e) : "");
  if (at_end) at_end();
  _exit(2);
}
void stop(const char *why) { errno = 0; die(why); }
u64 get(const u8 *p, int n) { u64 x = 0; while (n--) x = x << 8 | p[n]; return x; }
void put(u8 *p, int n, u64 x) { for (int i = 0; i < n; i++) p[i] = (u8)(x >> 8 * i); }
u64 number(const char *s, u64 hi) {
  char *e; errno = 0; u64 x = strtoull(s, &e, 10);
  if (*s < '0' || *s > '9' || *e || errno || x > hi) stop("number out of range");
  return x;
}
long slurp(const char *f, u8 *p, size_t max) {
  int fd = open(f, O_RDONLY | O_CLOEXEC | O_NOFOLLOW | O_NONBLOCK); struct stat a;
  if (fd < 0) return -1;
  if (fstat(fd, &a) || !S_ISREG(a.st_mode) || (size_t)a.st_size > max || !read_all(fd, p, (size_t)a.st_size)) { close(fd); return -1; }
  close(fd); return a.st_size;
}
void spill(const char *dir, const char *f, const u8 *p, size_t n, int once) {
  char t[4200], g[4200]; snprintf(g, sizeof g, "%s/%s", dir, f); snprintf(t, sizeof t, "%s/%s.%d.tmp", dir, f, (int)getpid());
  sigset_t all, old; sigfillset(&all); sigprocmask(SIG_BLOCK, &all, &old);      /* no signal cuts a file */
  int fd = open(t, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW | O_CLOEXEC, 0600);
  if (fd < 0) die(f);
  if (!write_all(fd, p, n) || fsync(fd) || (once ? renameat2(AT_FDCWD, t, AT_FDCWD, g, RENAME_NOREPLACE) : rename(t, g))) {
    static const u8 z[4096]; int e = errno; off_t k = lseek(fd, 0, SEEK_END);
    for (off_t i = 0; i < k; i += 4096) if (pwrite(fd, z, k - i < 4096 ? (size_t)(k - i) : 4096, i) < 0) break;
    fsync(fd); unlink(t); errno = e; die(f);
  }
  if (close(fd) || (fd = open(dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC)) < 0 || fsync(fd) || close(fd)) die(f);
  sigprocmask(SIG_SETMASK, &old, 0);
}
#if __has_attribute(noipa)
__attribute__((noipa))
#endif
__attribute__((noinline)) void clear_wide(void) {
#if defined(__x86_64__)
  if (__builtin_cpu_supports("avx512f"))
    __asm__ __volatile__(".irp n,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n vpxord %%zmm\\n,%%zmm\\n,%%zmm\\n\n .endr\n"
                         ".irp n,0,1,2,3,4,5,6,7\n kxorw %%k\\n,%%k\\n,%%k\\n\n .endr" ::: "memory");
  if (__builtin_cpu_supports("avx")) __asm__ __volatile__("vzeroall" ::: "memory");
  else __asm__ __volatile__(".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n pxor %%xmm\\n,%%xmm\\n\n .endr" ::: "memory");
#elif defined(__aarch64__)
  __asm__ __volatile__(".irp n,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n movi v\\n\\().16b,#0\n .endr\n"
                       ".irp n,8,9,10,11,12,13,14,15\n mov v\\n\\().d[1],xzr\n .endr" ::: "memory");
#ifndef __ANDROID__
  __asm__ __volatile__("mov x18,xzr" ::: "x18");
#endif
#endif
}
void steady(void) {
#if defined(__x86_64__)
  static int asked; unsigned a, b, c, d;      /* no store bypass on Intel's cores but models 0x55 and 0x8f, for this thread and its children; a refusal is passed over */
  if (!asked++) { __cpuid(0, a, b, c, d); int intel = b == signature_INTEL_ebx; __cpuid(1, a, b, c, d); a &= 0xfff0ff0;
    if (intel && a != 0x50650 && a != 0x806f0) prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0); }
  static const uint32_t sticky = 0x1fbf; __asm__ __volatile__("ldmxcsr %0\n lfence" :: "m"(sticky) : "memory");
#elif defined(__aarch64__)
  if (getauxval(AT_HWCAP) >> 24 & 1) __asm__ __volatile__(".inst 0xd503415f\n dsb nsh\n isb" ::: "memory");      /* msr dit, #1, then a barrier */
#endif
}
void coins(uint8_t *out, size_t len) {
  while (len) {
    ssize_t n = getrandom(out, len, 0);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) die("no coins from the system");
    out += n; len -= (size_t)n;
  }
}
int least(const u8 *h) { int g = 2 * (h[1] - 192) + 1; return h[0] > g ? h[0] : g; }
int fit(const u8 *h) { int g = h[1] - 192; return g >= 1 && g < h[0] && least(h) <= h[2] && h[2] <= 128 && g < h[3] && h[3] <= least(h); }
int write_all(int fd, const void *p, size_t len) {
  while (len) {
    ssize_t n = write(fd, p, len);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) return 0;
    p = (const char *)p + n; len -= (size_t)n;
  }
  return 1;
}
int read_all(int fd, void *p, size_t len) {
  while (len) {
    ssize_t n = read(fd, p, len);
    if (n < 0 && errno == EINTR) continue;
    if (n <= 0) return 0;
    p = (char *)p + n; len -= (size_t)n;
  }
  return 1;
}
static int sock(const char *where, int listening) {
  int fd, one = 1; struct addrinfo *a, un = {0}, hint = {.ai_socktype = SOCK_STREAM, .ai_flags = listening ? AI_PASSIVE : AI_NUMERICHOST};
  struct sockaddr_un u = {.sun_family = AF_UNIX}; char host[256], *port;
  if (!strncmp(where, "unix:", 5) && where[5] && strlen(where + 5) < sizeof u.sun_path) {
    strcpy(u.sun_path, where + 5); un.ai_family = AF_UNIX; un.ai_addr = (struct sockaddr *)&u; un.ai_addrlen = sizeof u; a = &un;
  } else if (!strncmp(where, "tcp:", 4) && strlen(where) < sizeof host && (port = strrchr(strcpy(host, where + 4), ':')) && port > host && port[1]) {
    *port++ = 0; if (!number(port, 65535)) stop("no port"); if (getaddrinfo(host, port, &hint, &a)) return -2;
  } else if (!strncmp(where, "unix:", 5) || !strncmp(where, "tcp:", 4)) stop("unix:PATH or tcp:HOST:PORT");
  else return -1;
  if ((fd = socket(a->ai_family, SOCK_STREAM | SOCK_CLOEXEC | (listening ? 0 : SOCK_NONBLOCK), 0)) < 0) die("socket");
  if (a != &un) { setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one); setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
    int s = 15, ms = 60000; setsockopt(fd, SOL_SOCKET, SO_KEEPALIVE, &one, sizeof one); setsockopt(fd, IPPROTO_TCP, TCP_KEEPIDLE, &s, sizeof s);      /* a dead peer frees its link */
    setsockopt(fd, IPPROTO_TCP, TCP_KEEPINTVL, &s, sizeof s); setsockopt(fd, IPPROTO_TCP, TCP_USER_TIMEOUT, &ms, sizeof ms); }
  int bad = listening ? bind(fd, a->ai_addr, a->ai_addrlen) || listen(fd, 16) : connect(fd, a->ai_addr, a->ai_addrlen) && errno != EINPROGRESS;
  if (a != &un) freeaddrinfo(a);
  if (bad) { close(fd); return -2; }
  errno = 0; return fd;
}
/* Runs cmd with the given descriptors as stdin and stdout. */
static pid_t spawn(const char *cmd, int in, int out, int apart) {
  pid_t p = fork();
  if (p < 0) die("fork");
  if (p) return p;
  if (dup2(in, 0) < 0 || dup2(out, 1) < 0 || (apart && setsid() < 0)) _exit(127);
  signal(SIGPIPE, SIG_DFL); execl("/bin/sh", "sh", "-c", apart ? "/bin/sh -c -- \"$0\"; exit $?" : cmd, cmd, (char *)0); _exit(127);      /* the outer shell keeps the lock */
}
conn dial(const char *where) {
  int fd = sock(where, 0), s[2];
  if (fd != -1) return fd < 0 ? (conn){-1, -1} : (conn){fd, fd};
  if (socketpair(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0, s)) die("socketpair");
  spawn(where, s[1], s[1], 0); close(s[1]); return (conn){s[0], s[0]};
}
static void ended(int s) { sigset_t m; signal(s, SIG_DFL); sigfillset(&m); sigprocmask(SIG_UNBLOCK, &m, 0); raise(s);      /* a stop is no failure */
  if (getpid() == 1) { kill(-1, s); while (wait(0) > 0 || errno == EINTR); } _exit(0); }      /* process 1 outlives the signal and lets the links wipe */
conn serve(const char *where) {
  if (!strcmp(where, "-")) { if (isatty(0) || isatty(1)) die("the link is a terminal"); errno = 0; return (conn){0, 1}; }
  sigset_t all; signal(SIGTERM, ended); signal(SIGCHLD, SIG_DFL); sigfillset(&all); sigprocmask(SIG_UNBLOCK, &all, 0);      /* also if the starter ignores or blocks it */
  int fd = sock(where, 1); pid_t me = getpid();
  if (fd < 0) die("listen on unix:PATH or tcp:HOST:PORT");
  for (int live = 0;;) {                       /* at most four links at a time */
    while (live && waitpid(-1, 0, live < 4 ? WNOHANG : 0) > 0) live--;
    int c = accept4(fd, 0, 0, SOCK_CLOEXEC); pid_t p;
    if (c < 0) continue;
    if ((p = fork()) == 0) { close(fd); if (prctl(PR_SET_PDEATHSIG, SIGTERM) || getppid() != me) _exit(2); return (conn){c, c}; }      /* a link ends with the listener */
    live += p > 0; close(c);
  }
}
int approved(const char *cmd, const char *name, int peer, const uint8_t *msg, uint32_t len) {
  int f = -1, status; char who[8]; pid_t p;
  if (!len) return 0;                          /* nothing shows that the command has read it */
  snprintf(who, sizeof who, "%d", peer);
  if (setenv("MOULIN_KEY", name, 1) || setenv("MOULIN_INDEX", who, 1) || (f = memfd_create("message", MFD_CLOEXEC | MFD_ALLOW_SEALING)) < 0) die("approval");
  if (!write_all(f, msg, len) || fcntl(f, F_ADD_SEALS, F_SEAL_WRITE | F_SEAL_SHRINK | F_SEAL_GROW) || lseek(f, 0, SEEK_SET)) die("approval");      /* whole before the command starts: a cut leaves no prefix */
  p = spawn(cmd, f, 2, 1);                     /* in a session of its own: /dev/tty may be the peer's */
  while (waitpid(p, &status, 0) < 0) if (errno != EINTR) die("approval");
  int all = lseek(f, 0, SEEK_CUR) == (off_t)len; if (close(f)) die("approval");      /* the command must have read all bytes */
  errno = 0; return all && WIFEXITED(status) && WEXITSTATUS(status) == 0;
}
