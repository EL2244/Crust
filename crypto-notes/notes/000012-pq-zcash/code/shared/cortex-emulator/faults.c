// faults flash.bin entry input jobs out limit : runs an image once, and forks a faulted run for each job when its phase begins (at reset for phase 0).
// The board is that of board.h. A phase begins with the first block after a mark, and phase 0 at reset. The run ends with the block that sets mark 99.
// A job is struct job below, sorted by phase. Each run appends a struct result, then the bytes sent, then (if asked) all of RAM and the registers.
// PROFILE in the environment prints, for job 0, how often each instruction ran in each phase.
#include "board.h"
#include <unistd.h>
#include <sys/wait.h>
enum { NONE, SKIP, REG, MEM, CODE, STUCK, PAINT };   // op: 0 xor, 1 clear, 2 set
struct fault { u32 kind, phase, pc, nth, where, mask, op, seen; };   // nth = 0: every execution from this phase on
struct job { u32 phase, dump, at, len; struct fault f[4]; u8 patch[256]; };   // patch: len bytes written over the input at offset at
struct result { u32 job, status, hits, sent, marks, counts, dump, pad; u64 cycles, first, mark[64][2]; u32 count[32]; };   // status 0 exit, 2 trap, 3 time limit
static u32 phase, child, njobs, profile, marked, last; static u64 limit;
static struct job *jobs, *J; static struct result R; static int out;
#define EACH(f) for (struct fault *f = J->f; f < J->f + 4; f++)
static u32 apply(u32 x, struct fault *f) { return f->op == 0 ? x ^ f->mask : f->op == 1 ? x & ~f->mask : x | f->mask; }
static void print_counts(struct m4 *c) {
  struct m4_count *n = c->map[FLASH >> 24].counts;
  for (u32 i = 0; profile && child && i < sizeof flash / 2; i++) if (n[i].runs) printf("%u %u %u\n", phase, FLASH + 2 * i, (u32)n[i].runs), n[i].runs = 0;
}
static void finish(struct m4 *c, int status) {
  if (!child) exit(0);
  print_counts(c); fflush(stdout); R.status = status; R.cycles = c->cycles; R.dump = J->dump; if (R.sent > INPUT) R.sent = INPUT;
  write(out, &R, sizeof R); write(out, io, R.sent);
  if (R.dump) { u32 xpsr = m4_xpsr(c); write(out, ram, sizeof ram); write(out, c->r, 60); write(out, &xpsr, 4); write(out, c->s, 128); write(out, &c->fpscr, 4); }
  _exit(0);
}
static int before(struct m4 *c, u32 pc) {
  int skip = 0;
  EACH(f) {
    if (f->pc != pc || (f->nth ? phase != f->phase || ++f->seen != f->nth : phase < f->phase)) continue;
    R.hits++;
    if (f->kind == SKIP) skip = 1;
    else if (f->kind == MEM) ram[f->where - RAM] = apply(ram[f->where - RAM], f);
    else if (f->kind == REG && f->where < 15) c->r[f->where] = apply(c->r[f->where], f);
    else if (f->kind == REG) m4_set_xpsr(c, apply(m4_xpsr(c), f));
    else {   // PAINT: all but r0 and sp; of the two status registers, the bits that data can set
      for (int i = 1; i < 15; i++) if (i != SP) c->r[i] = f->mask;
      for (int i = 0; i < 32; i++) c->s[i] = f->mask;
      m4_set_xpsr(c, m4_xpsr(c) | 0xf80f0000); c->fpscr |= 0xf000009f;
    }
  }
  return skip;
}
static void sent(struct m4 *c, u32 end) { if (!R.first) R.first = c->cycles; if (end > R.sent) R.sent = end; }
static void access_(struct m4 *c, u32 a, u32 size, int write) {
  if (write) { if (a - IO < INPUT) sent(c, a + size - IO); return; }
  if (child) EACH(f) if (f->kind == STUCK && phase >= f->phase && f->where - a < size) R.hits++, ram[f->where - RAM] = apply(ram[f->where - RAM], f);
}
static void start_jobs(struct m4 *c) {
  static u32 k;
  for (; !child && k < njobs && jobs[k].phase == phase; k++) {
    if (fork()) { wait(0); continue; }
    child = 1; J = jobs + (R.job = k); memcpy(io + INPUT + J->at, J->patch, J->len);
    EACH(f)
      if (f->kind == CODE) flash[f->where - FLASH] = apply(flash[f->where - FLASH], f), m4_recode(c, f->where, 1), R.hits++;
      else if (f->kind == STUCK) m4_watch(c, RAM);
      else if (f->kind) m4_hook(c, f->pc, 1);
  }
  if (!child && k >= njobs) exit(0);
}
static void after_block(struct m4 *c, u32 start, u32 end, u32 cycles) {
  if (c->cycles > limit) finish(c, 3);
  if (!marked) return;
  if (last) finish(c, 0);
  marked = 0; print_counts(c); phase++; start_jobs(c);
}
static u32 port(struct m4 *c, u32 a, int write, u32 x) {
  if (!write) return 0;
  if (a == PORTS + 8) sent(c, strobe());
  else if (a == PORTS + 4) { if (R.counts < 32) R.count[R.counts++] = x; }
  else if (a == PORTS) { if (R.marks < 64) R.mark[R.marks][0] = x, R.mark[R.marks++][1] = c->cycles; marked = 1; last |= x == 99; }
  return 0;
}
int main(int n, char **v) {
  read_file(v[1], flash, sizeof flash); read_file(v[3], io + INPUT, 0x10000); memset(ram + sizeof ram / 2, 0xa5, sizeof ram / 2);
  FILE *f = fopen(v[4], "rb"); fseek(f, 0, SEEK_END); njobs = ftell(f) / sizeof *jobs; rewind(f); jobs = malloc(njobs * sizeof *jobs); fread(jobs, sizeof *jobs, njobs, f);
  out = fileno(fopen(v[5], "wb")); limit = strtoull(v[6], 0, 0); profile = !!getenv("PROFILE");
  struct m4 *c = board(port); c->before = before; c->access = access_; c->after_block = after_block; c->delay = c->model.taken; c->lenient = 1;
  m4_watch(c, IO); if (profile) m4_count(c, FLASH);
  start_jobs(c); m4_run(c, strtoul(v[2], 0, 0), 1, -1); finish(c, last ? 0 : 2);
}
