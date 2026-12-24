/* The calling program with a look at its secrets at each call out. The name of an empty file in the folder LOG gives the function, the call and the buffers that are not zero;
   wide is a vector register that was marked when secrets were copied or an entry returned, or sticky flags that are not set; stores also stands for a lock that is held or coins that are not mixed. Built by left.sh. */
#define _GNU_SOURCE
#include <prog.h>
#include "system.h"
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <sys/file.h>
#include <string.h>
#include <unistd.h>
#include <time.h>
#include <sys/mman.h>
#include <sys/stat.h>
static void look(const char *, const char *, int, const void *, size_t); static void *copy(void *, const void *, size_t);
static const u64 sign = 0x5ec2e75ec2e7;
#ifdef __x86_64__
static inline void mark(void) { __asm__ __volatile__("vmovq %0, %%xmm15\n vinsertf128 $1, %%xmm15, %%ymm15, %%ymm15" :: "r"(sign) : "xmm15"); }
static inline int wide(void) { u64 x[4]; __asm__ __volatile__("vmovdqu %%ymm15, %0" : "=m"(x)); return x[0] == sign || x[2] == sign; }
static inline int loose_flags(void) { int x = __builtin_ia32_stmxcsr() != 0x1fbf; __builtin_ia32_ldmxcsr(0x1fbf); return x; }      /* the sticky flags are set at entries and after replies */
#define DROP_FLAGS __builtin_ia32_ldmxcsr(0x1f80)
#else
static inline void mark(void) { __asm__ __volatile__("fmov d31, %0" :: "r"(sign) : "v31"); }
static inline int wide(void) { u64 x; __asm__ __volatile__("fmov %0, d31" : "=r"(x)); return x == sign; }
#define loose_flags() 0
#define DROP_FLAGS
#endif
static const prog_io *real;
static void replied(void *c, const u8 *o, u64 n, const u8 *s, u64 m) { mark(); DROP_FLAGS; real->reply(c, o, n, s, m); if (wide() | loose_flags()) look("reply", "return", 1, 0, 0); }
static const prog_io *enter(const void *io, const char *what) { static prog_io own; look(what, "entry", wide() | loose_flags(), 0, 0); own = *(real = io); own.reply = replied; return &own; }
#define WRAP(e, f) static void left_##e(const prog_io *io, prog_work *w, u8 *p, u64 pn, u8 *s, u64 sn, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d, u64 dn) { \
  f(enter(io, #e), w, p, pn, s, sn, a, an, b, bn, c, cn, d, dn); mark(); DROP_FLAGS; }
#include "entries.h"
#define OUT(f, ...) (look(__func__, #f, wide(), 0, 0), f(__VA_ARGS__))
#define slurp(...) OUT(slurp, __VA_ARGS__)
#define spill(...) OUT(spill, __VA_ARGS__)
static u8 drawn[16];      /* bytes of the device for coins, which must leave the stack */
static int got(const char *where, int fd, u8 *p, size_t n) { int r = read_all(fd, p, n); if (r && *where == 'o') memcpy(drawn, p + 100, 16); return r; }
static int clock_of(clockid_t c, struct timespec *t) { struct stat s; return clock_gettime(c % 8 == -5 && !fstat(~(c >> 3), &s) && s.st_rdev == 0x105 ? CLOCK_REALTIME : c, t); }      /* /dev/zero serves as a clock */
#define clock_gettime clock_of
#define read_all(...) (look(__func__, "read_all", wide(), 0, 0), got(__func__, __VA_ARGS__))
#define write_all(...) OUT(write_all, __VA_ARGS__)
#define approved(...) OUT(approved, __VA_ARGS__)
static u8 kernel[128]; static u64 locks;      /* the last coins; the files that are locked */
#define coins(p, n) (OUT(coins, p, n), __builtin_memcpy(kernel, p, n))
#define printf(...) OUT(printf, __VA_ARGS__)
#define fprintf(...) OUT(fprintf, __VA_ARGS__)
#define flock(f, how) (look(__func__, "flock", wide(), 0, 0), locks = (locks & ~(1ull << (f))) | (u64)((how) == LOCK_EX) << (f), flock(f, how))
#define raise(...) OUT(raise, __VA_ARGS__)
#define close(...) OUT(close, __VA_ARGS__)
#define munmap(p, n) (look(__func__, "munmap", 0, p, *__func__ == 'e' ? n : 0), munmap(p, n))
#define _exit(c) (look(__func__, "_exit", 0, low, low ? top - low : 0), _exit(c))
#define memcpy copy
#define checks left_checks
#include "moulin.c"
#undef memcpy
#undef close
#undef checks
extern __typeof__(left_checks) checks;
void left_checks(int e, const void *io, void *w, u8 *p, u64 pn, u8 *s, u64 sn, const u8 *a, u64 an, const u8 *b, u64 bn, const u8 *c, u64 cn, const u8 *d, u64 dn) {
  checks(e, enter(io, "checks"), w, p, pn, s, sn, a, an, b, bn, c, cn, d, dn); mark(); DROP_FLAGS; }
static int some(const void *p, size_t n) { return n && (*(const u8 *)p || memcmp(p, (const u8 *)p + 1, n - 1)); }
/* system calls that do a part of their work */
ssize_t __real_write(int, const void *, size_t), __real_getrandom(void *, size_t, unsigned);
ssize_t __wrap_write(int f, const void *p, size_t n) { return __real_write(f, p, n > 9999 ? 9999 : n); }
ssize_t __wrap_getrandom(void *p, size_t n, unsigned x) { return __real_getrandom(p, n > 9 ? 9 : n, x); }
int __real_unlink(const char *); int __wrap_unlink(const char *f) { static u8 b[1 << 16]; int e = errno, k = open(f, O_RDONLY | O_CLOEXEC); long n = k < 0 ? 0 : read(k, b, sizeof b); close(k);      /* secret files are cleared first */
  look("file", "unlink", 0, b, n > 0 && !strstr(f, "period") ? n : 0); errno = e; return __real_unlink(f); }
static void *copy(void *to, const void *from, size_t n) { memcpy(to, from, n); if ((size_t)((u8 *)to - (u8 *)hid_) < sizeof hid || (size_t)((u8 *)from - (u8 *)hid_) < sizeof hid) mark(); return to; }
static void look(const char *where, const char *call, int w, const void *p, size_t n) { static char seen[512][400]; static int k; char line[400]; int e = errno, last = *call == '_', stores = 0; if (!hid_) return;
  for (int i = 0; last && i < SLOTS; i++) stores |= P[i].sec && (some(P[i].sec, P[i].b) || some(P[i].pub, P[i].a));
  if (*where == 'o' && *call == 'c' && !some(drawn, 16)) for (int i = 0; i < 64; i++) stores |= (hid.coins[i] ^ kernel[i]) != (u8[]){ZEROS}[i];      /* the hash of what /dev/zero gives */
  if (*where == 's' && *call == 'r') stores |= !!locks;      /* no lock while a link waits */
#define F(x) some(hid.x, sizeof hid.x) ? " " #x : ""
  snprintf(line, sizeof line, LOG "/%s %s%s%s%s%s%s%s%s%s%s%s%s%s", where, call, F(priv), F(coins), F(outsec), F(file), F(id), some(hid.said + 64, sizeof hid.said - 64) || (some(hid.said, 64) && get(hid.said, 8) != 0xc59a3aa2cc739fa6) ? " said" : "",      /* not the hash of no secret */ some(desk, checks_room) ? " desk" : "",
    w ? " wide" : *drawn + drawn[1] && *where != 'o' && strcmp(where, "checks") && memmem(low, top - low, drawn, 16) ? " stack" : "", some(p, n) ? " memory" : "", stores ? " stores" : "", last && *where == 'c' && (some(&hid, sizeof hid) || some(alt, sizeof alt / 2)) ? " rest" : "", last && some(out, out_len) ? " out" : "");
  int i = 0; while (i < k && strcmp(seen[i], line)) i++;
  if (i == k) { close(open(line, O_WRONLY | O_CREAT | O_CLOEXEC, 0600)); if (k < 512) strcpy(seen[k++], line); }
  if (w) mark(); errno = e; }
