// fault_rig flash state jobs out limit : runs the signer image from a given state, one forked run a job.  state = 18 words (r0-r12, lr, sp, pc, handler entry, 0), RAM 32 KB
// job (u32 x 40): first mark ordinal, mask of ordinals, pc, occurrence (0 = every), kind (0 none 1 skip 2 reg 3 ram 4 flash 5 stuck RAM bit), a, bit, noise offset (0: inputs kept), 128 B seed key msg noise
// SNAP = "record pc pointer count": keeps, at the end of the output field, the last 56 words passed to the function at pc (registers pointer, count) and the 128 bytes at record when the first bytes leave
// The ordinal moves on at the end of the block that sets a mark. A trap, a reset request or a hang enters the handler, if there is one.
#include "core.h"
#include "waits.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>
enum { FLASH = 0x08000000, RAM = 0x20038000, TOP = 0x20040000, PORTS = 0x40000000, IO = 0x50000000, SYSTEM = 0xE000E000, OUT = 12288 };
enum { FIRST, MASK, AT, NTH, KIND, A, BIT, NOISE, INPUTS };   // words of a job
static u8 flash[1 << 18], ram[32768], io[4096];
static u32 start[18], (*jobs)[40], njobs, *J, ordinal, seen, child, waits, profile, latch = 0x3c96a55a, lowest = ~0, snap[4], marks[8][2], marked, follows;
static u64 limit, last_mark, hang = ~0ull; static FILE *out;
static struct { u32 job, status, sent, end, hit, left, w0, w1, stack, t0, t1, first, mark[52][2]; u8 o[OUT]; } R;
static void finish(struct m4 *c, int status) {
  if (!child) exit(0);
  R.status = status; R.end = c->cycles; R.w0 = waited[0]; R.w1 = waited[1]; R.stack = TOP - lowest; R.t0 = c->trace; R.t1 = c->trace >> 32;
  for (int i = 0; i < 32768; i++) R.left += !!ram[i];
  for (int i = 0; i < 512; i++) R.left += !!io[i];
  static u64 secret[128]; FILE *f = fopen(getenv("SECF"), "rb"); int n = f ? fread(secret, 8, 128, f) : 0;
  for (int i = 0; i < 32761; i++) for (int j = 0; j < n; j++) if (!memcmp(ram + i, secret + j, 8)) R.left += 65536;
  write(fileno(out), &R, sizeof R); fflush(stdout); _exit(0);
}
static int before(struct m4 *c, u32 pc) {
  if (pc == snap[1] && c->r[snap[3]] == 56 && c->r[snap[2]] - RAM < 32768 - 224) memcpy(R.o + OUT - 352, ram + c->r[snap[2]] - RAM, 224);
  if (!child || pc != J[AT] || J[KIND] > 3 || !(J[MASK] >> ordinal & 1) || (++seen != J[NTH] && J[NTH])) return 0;
  R.hit++;
  if (J[KIND] == 2) c->r[J[A] == 13 ? LR : J[A]] ^= J[BIT];
  if (J[KIND] == 3) ram[J[A]] ^= J[BIT];
  return J[KIND] == 1;
}
static void stuck(struct m4 *c, u32 a, u32 size, int write) {
  if (write || RAM + J[A] - a >= size) return;
  R.hit = 1; if (J[NTH]) ram[J[A]] |= J[BIT]; else ram[J[A]] &= ~J[BIT];
}
static void start_jobs(struct m4 *c) {
  static u32 k;
  for (; !child && k < njobs && jobs[k][FIRST] == ordinal; k++) {
    if (fork()) { wait(0); continue; }
    child = 1; J = jobs[R.job = k];
    if (J[NOISE]) {
      for (int lane = 0; lane < 2; lane++) { u8 *p = ram + 0x4200 + 148 * lane; memcpy(p + 36, J + INPUTS, 32); memcpy(p + 112, J + INPUTS + 8, 32); memcpy(p + 68, J + INPUTS + 16, 32); }
      memcpy(ram + J[NOISE], J + INPUTS + 24, 32);
    }
    if (J[KIND] == 4) flash[J[A]] ^= J[BIT], m4_recode(c, FLASH + J[A], 1);
    else if (J[KIND] == 5) c->access = stuck, m4_watch(c, RAM);
    else if (J[KIND]) m4_hook(c, J[AT], 1);
  }
  if (!child && k >= njobs) exit(0);
}
static void read_marks(struct m4 *c) {
  for (u32 k = 0; k < marked; k++) {
    if (profile && child) {
      struct m4_count *n = c->map[FLASH >> 24].counts;
      for (u32 i = 0; i < sizeof flash / 2; i++) if (n[i].runs) printf("b %u %u %u\n", ordinal, FLASH + 2 * i, (u32)n[i].runs), n[i].runs = 0;
      printf("t %u %u %llx\n", R.job, ordinal, (unsigned long long)c->trace); c->trace = 0;
    }
    if (ordinal < 52) memcpy(R.mark[ordinal], marks[k], 8);
    if (ordinal < 31) ordinal++;
    seen = 0; last_mark = c->cycles;
    if (marks[k][0] == 99) finish(c, 0);
    start_jobs(c);
  }
  marked = 0;
}
static void after_block(struct m4 *c, u32 begin, u32 end, u32 cycles) {
  if (waits) { if (c->r[SP] < lowest) lowest = c->r[SP]; fetch_lines(begin - FLASH, end - begin, cycles, begin != follows); follows = end; }
  if (c->cycles > limit) finish(c, 3);
  if (marked) read_marks(c);
  if (c->cycles - last_mark > hang) last_mark = c->cycles, c->stop = 1;
}
static u32 port(struct m4 *c, u32 a, int write, u32 x) {
  a -= PORTS;
  if (!write) return a < 20 ? latch : 0;
  if (a == 8 && x == 0x5a3c96e1) {
    if (!R.sent) R.first = c->cycles, memcpy(R.o + OUT - 128, ram + snap[0], 128);
    if (R.sent < OUT) memcpy(R.o + R.sent, io, 512);
    R.sent += 512;
  }
  if (a == 16) latch = 0;
  if (a == 0 && marked < 8) marks[marked][0] = x, marks[marked++][1] = c->cycles;
  return 0;
}
static u32 system_port(struct m4 *c, u32 a, int write, u32 x) { if (write && a == SYSTEM + 0xd0c) c->stop = 1; return 0; }
int main(int n, char **v) {
  fread(flash, 1, sizeof flash, fopen(v[1], "rb")); FILE *f = fopen(v[2], "rb"); fread(start, 4, 18, f); fread(ram, 1, sizeof ram, f);
  jobs = malloc(160 << 16); njobs = fread(jobs, 160, 1 << 16, fopen(v[3], "rb")); out = fopen(v[4], "wb"); limit = atoi(v[5]) * 1000000ull;
  struct m4 *c = m4_new(); c->before = before; c->after_block = after_block; c->delay = c->model.taken; c->lenient = 1;
  m4_map(c, FLASH, sizeof flash, M4_READ | M4_EXECUTE, flash); m4_map(c, RAM, sizeof ram, M4_READ | M4_WRITE, ram); m4_map(c, IO, sizeof io, M4_READ | M4_WRITE, io);
  m4_port(c, PORTS, 4096, port); m4_port(c, SYSTEM, 4096, system_port);
  memcpy(c->r, start, 52); c->r[LR] = start[13]; c->r[SP] = start[14];
  waits = !!getenv("WS"); profile = !!getenv("PR"); if (profile) m4_count(c, FLASH);
  if (getenv("TR")) m4_watch(c, FLASH), m4_watch(c, RAM), m4_watch(c, IO), m4_watch(c, PORTS);
  if (getenv("SNAP")) sscanf(getenv("SNAP"), "%u %u %u %u", snap, snap + 1, snap + 2, snap + 3), m4_hook(c, snap[1], 1);
  if (start[16]) hang = 80000000;
  start_jobs(c);
  for (int k = 0; k < 9; k++) { m4_run(c, start[15 + !!k], 1, -1); read_marks(c); if (!start[16] || ordinal < 2) break; c->it = 0; R.mark[51][0]++; }
  finish(c, 2);
}
