/* What a call of the C implementation leaves in the writable memory of the process, wherever its frames were put.
 * Children forked from one state call fastp_ecdh or fastp_sign, on P-384 and then on P-521, and copy out all private writable memory.  A byte counts if it
 * differs between two keys and not between two runs on one key.  This file is built without the flags under test. */
#define _GNU_SOURCE
#include <fcntl.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#include "fastp.h"

#define ROOM (64u << 20)
static struct shared { uint8_t k[66], d[66], e[66], p384[96], p521[132], out[132]; size_t n[3]; uint8_t dump[3][ROOM]; } *s;
static char maps[1 << 16];

static fastp_curve c384, c521;
static fastp_work w;
static const uint8_t seed[32] = {7};
static int points(void) {
  return fastp_init(&c384, &w, 384, fastp_cpu()) || fastp_init(&c521, &w, 521, fastp_cpu()) ||
         fastp_public_key(&c384, &w, s->p384, s->k + 18) || fastp_public_key(&c521, &w, s->p521, s->k);
}
#define CALL(c)                                                            \
  (c == 0   ? fastp_ecdh(&c384, &w, s->out, s->k + 18, s->p384, seed)      \
   : c == 1 ? fastp_sign(&c384, &w, s->out, s->d + 18, s->k + 18, s->e, 48) \
   : c == 2 ? fastp_ecdh(&c521, &w, s->out, s->k, s->p521, seed)           \
            : fastp_sign(&c521, &w, s->out, s->d, s->k, s->e, 64))

/* The call starts 64 KiB below the frames that the copying uses. */
static __attribute__((noinline)) void call(int c) {
  volatile char pad[1 << 16];
  pad[0] = 0;
  if (CALL(c)) _exit(1);
  pad[1] = 0;
}

static void child(int c, int i) {
  call(c);
  int f = open("/proc/self/maps", O_RDONLY);
  size_t m = 0;
  for (ssize_t r; (r = read(f, maps + m, sizeof maps - 1 - m)) > 0;) m += r;
  for (char *l = maps; *l; l = strchr(l, '\n') + 1) {
    char *q;
    size_t a = strtoul(l, &q, 16), b = strtoul(q + 1, &q, 16);
    if (strncmp(q + 1, "rw-p", 4)) continue;
    if (s->n[i] + (b - a) > ROOM) _exit(2);
    memcpy(s->dump[i] + s->n[i], (void *)a, b - a);
    s->n[i] += b - a;
  }
  _exit(0);
}

int main(void) {
  s = mmap(0, sizeof *s, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANONYMOUS, -1, 0);
  int random = open("/dev/urandom", O_RDONLY), kept[2], status;
  if (s == MAP_FAILED || random < 0 || pipe(kept)) return 1;
  cpu_set_t one; /* the C library keeps the number of the processor in the thread's memory */
  CPU_ZERO(&one);
  CPU_SET(sched_getcpu(), &one);
  if (sched_setaffinity(0, sizeof one, &one)) return 1;
  memset(s->e + 1, 5, 65);
  memset(s->k + 1, 3, 65);
  if (points()) return 1;
  for (int c = 0; c < 4; c++) {
    /* One key, another, the first again.  They go from the kernel into the shared block and pass through no private memory. */
    for (int i = 0; i < 3; i++) {
      int from = i < 2 ? random : kept[0];
      if (read(from, s->k + 1, 65) != 65 || read(from, s->d + 1, 65) != 65) return 1;
      if (i == 0 && (write(kept[1], s->k + 1, 65) != 65 || write(kept[1], s->d + 1, 65) != 65)) return 1;
      s->k[18] = s->d[18] = 1;
      s->n[i] = 0;
      pid_t id = fork();
      if (!id) child(c, i);
      if (waitpid(id, &status, 0) < 0) return 1;
      if (WIFSIGNALED(status)) raise(WTERMSIG(status));
      if (status) return 1;
    }
    if (s->n[0] != s->n[1] || s->n[0] != s->n[2]) return 1;
    size_t left = 0;
    for (size_t j = 0; j < s->n[0]; j++) left += s->dump[0][j] == s->dump[2][j] && s->dump[0][j] != s->dump[1][j];
    dprintf(1, c < 3 ? "%zu, " : "%zu\n", left);
  }
  return 0;
}
