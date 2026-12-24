/* Links, files, coins and wipes. */
#ifndef SYSTEM_H
#define SYSTEM_H
#include <stdint.h>
#include <stddef.h>
typedef uint8_t u8; typedef uint64_t u64;
typedef struct { int in, out; } conn;
enum { EK = 1184, SK = 1248, FP = 6636, FS = 25280, PK = 1952, HEAD = 11, MAXIN = 1 << 28,
       MAKE = 0, KEYGEN, BATCH, LEAVE, JOIN, FIRST, STEP, BEGIN, PHASE, CLOSE, HANDED, FREE, DROP };
extern void (*at_cut)(void), (*at_end)(void);  /* run by die, before and after its message */
void die(const char *what) __attribute__((noreturn));
void stop(const char *why) __attribute__((noreturn));
void wipe(void *p, size_t len);
void clear_wide(void);
void steady(void);                             /* sticky flags of the vector unit; data-independent timing where the core has it; no store bypass on most of Intel's cores */
void coins(u8 *out, size_t len);
int write_all(int fd, const void *p, size_t len), read_all(int fd, void *p, size_t len);
conn dial(const char *where);                  /* unix:PATH, tcp:HOST:PORT, or a command that speaks on stdin and stdout */
conn serve(const char *where);                 /* "-": stdin and stdout; else listens, and returns in one child for each connection */
int approved(const char *cmd, const char *name, int peer, const u8 *msg, uint32_t len);
u64 get(const u8 *p, int n), number(const char *s, u64 hi);
void put(u8 *p, int n, u64 x);
long slurp(const char *f, u8 *p, size_t max);  /* -1: missing, no plain file, or longer than max */
void spill(const char *dir, const char *f, const u8 *p, size_t n, int once);   /* whole and durable; once: a file is never replaced */
#endif
