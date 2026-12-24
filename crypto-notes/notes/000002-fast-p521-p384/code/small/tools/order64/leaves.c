/* leaves SECONDS SEED [START]: timed search for the orders of the pieces of timedA64, on the core that runs it. It moves
 * words of the loaded code. pieces.h comes from leaves.sh. Orders are read and printed as in gen/orders.txt. */
#include "fastp.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include "pieces.h"
#ifdef __APPLE__
#include <libkern/OSCacheControl.h>
#include <mach/mach.h>
static void writable(void *a, int yes) {
  vm_protect(mach_task_self(), (vm_address_t)a & ~16383ul, 32768, 0, yes ? VM_PROT_READ | VM_PROT_WRITE | VM_PROT_COPY : VM_PROT_READ | VM_PROT_EXECUTE);
}
#else
#include <sys/mman.h>
static void writable(void *a, int yes) { mprotect((void *)((uintptr_t)a & ~4095ul), 8192, yes ? PROT_READ | PROT_WRITE : PROT_READ | PROT_EXEC); }
#endif
enum { P = sizeof pieces / sizeof *pieces, M = 512 };
static uint32_t word[P][M];
static short order[P][M], best[P][M];
static uint8_t needs[P][M][M];
static fastp_curve c;
static fastp_work w;
static void install(int p) {
  writable(pieces[p].at, 1);
  for (int i = 0; i < pieces[p].n; i++) pieces[p].at[i] = word[p][order[p][i]];
  writable(pieces[p].at, 0);
  __builtin___clear_cache((char *)pieces[p].at, (char *)(pieces[p].at + pieces[p].n));
}
static double timed(int rounds) {
  uint8_t d[66] = {0, 3, 5}, q[132];
  double least = 1e9;
  while (rounds--) {
    struct timespec a, b;
    clock_gettime(CLOCK_MONOTONIC_RAW, &a);
    for (int i = 0; i < CALLS; i++) fastp_public_key(&c, &w, q, d);
    clock_gettime(CLOCK_MONOTONIC_RAW, &b);
    double t = ((b.tv_sec - a.tv_sec) * 1e9 + b.tv_nsec - a.tv_nsec) / CALLS;
    if (t < least) least = t;
  }
  return least;
}
int main(int count, char **v) {
  time_t end = time(0) + atoi(v[1]);
  srandom(atoi(v[2]));
  fastp_init(&c, &w, BITS, fastp_cpu());
  for (int p = 0; p < P; p++) {
    memcpy(word[p], pieces[p].at, 4 * pieces[p].n);
    for (int i = 0; i < pieces[p].n; i++) order[p][i] = i;
    for (const short *e = pieces[p].needs; *e >= 0; e += 2) needs[p][e[0]][e[1]] = 1;
  }
  FILE *f = count > 3 ? fopen(v[3], "r") : 0;
  for (int p; f && fscanf(f, "%d", &p) == 1; install(p))
    for (int i = 0; i < pieces[p].n; i++) fscanf(f, "%hd", &order[p][i]);
  memcpy(best, order, sizeof best);
  double first = timed(40), now = first;
  for (int step = 1; time(0) < end; step++) {
    int p = random() % 3 ? 0 : random() % P, n = pieces[p].n;
    short *o = order[p];
    for (int moves = 1 + random() % 6; moves--;) {
      int i = random() % n, by = random() % 2 ? 1 : -1;
      for (int far = 1 + random() % 24; far-- && i + by >= 0 && i + by < n && !needs[p][o[i]][o[i + by]] && !needs[p][o[i + by]][o[i]]; i += by) {
        short x = o[i];
        o[i] = o[i + by], o[i + by] = x;
      }
    }
    install(p);
    double t = timed(3);
    if (t < now * 1.001 && (t = timed(6)) <= now * 1.0003) now = t, memcpy(best[p], o, sizeof best[p]);
    else memcpy(o, best[p], sizeof best[p]), install(p);
    if (step % 256 == 0) now = timed(20);
  }
  printf("# %.0f %.0f\n", first, timed(40));
  for (int p = 0; p < P; p++, puts("")) {
    printf("%d", p);
    for (int i = 0; i < pieces[p].n; i++) printf(" %d", best[p][i]);
  }
}
