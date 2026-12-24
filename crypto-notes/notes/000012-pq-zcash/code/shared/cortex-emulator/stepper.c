// Runs short pieces of code from given states: struct start on the input, struct end on the output.
// Compiled for the host it runs them on core.c. Compiled for Arm Linux it runs them on the processor, or on an emulator of it.
// The code stands at CODE among breakpoints, and RAM is filled from the seed, with some addresses of code.
typedef unsigned word;
struct start { word r[15], flags, fpscr, s[32], seed; unsigned short code[4]; };
struct end { word why, r[16], flags, fpscr, s[32], memory; };   // why: enum m4_end, or a signal
enum { FLASH = 0x08000000, CODE = FLASH + 0x800, RAM = 0x20000000, SIZE = 4096, OWN = 0x7e5 };
static struct start in; static struct end out;
static void fill(word *ram) { word x = in.seed | 1; for (int i = 0; i < SIZE / 4; i++) x ^= x << 13, x ^= x >> 17, x ^= x << 5, ram[i] = x & 0x7000 ? x : FLASH + (x & 0xfff); }
static word digest(word *ram) { word h = 0; for (int i = 0; i < SIZE / 4; i++) h = (h << 5 | h >> 27) * 0x9e3779b1 + ram[i]; return h; }
static void lay(unsigned short *flash, int all) {
  for (int i = 0; all && i < SIZE / 2; i++) flash[i] = 0xbe00;
  for (int i = 0; i < 4; i++) flash[(CODE - FLASH) / 2 + i] = in.code[i];
}

#ifndef __arm__
#include "core.h"
#include <stdio.h>
#include <string.h>
int main(void) {
  static word ram[SIZE / 4]; static unsigned short flash[SIZE / 2]; struct m4 *c = m4_new();
  m4_map(c, FLASH, SIZE, M4_READ | M4_EXECUTE, (u8 *)flash); m4_map(c, RAM, SIZE, M4_READ | M4_WRITE, (u8 *)ram);
  for (int first = 1; fread(&in, sizeof in, 1, stdin); first = 0) {
    lay(flash, first); m4_recode(c, CODE, 8); fill(ram);
    memcpy(c->r, in.r, sizeof in.r); memcpy(c->s, in.s, sizeof in.s); m4_set_xpsr(c, in.flags);
    c->fpscr = in.fpscr; c->fpu = 1; c->control = 4; c->exclusive = -1; c->fault = 0;
    out.why = m4_run(c, CODE, 1, 8);
    if (out.why == M4_MEMORY && (c->fault >> 20 == OWN || c->pc >> 20 == OWN)) out.why = M4_LIMIT;   // left out: the Arm build lies there
    memcpy(out.r, c->r, sizeof in.r); out.r[15] = c->pc; memcpy(out.s, c->s, sizeof in.s);
    out.flags = m4_xpsr(c) & 0xf80f0000; out.fpscr = c->fpscr; out.memory = digest(ram);
    fwrite(&out, sizeof out, 1, stdout);
  }
}
#else
// Every piece ends with a signal. The handler never returns: it records the state and enters the next piece.
static int call(int n, word a, word b, word c, word d, word e, word f) {
  register word r0 asm("r0") = a, r1 asm("r1") = b, r2 asm("r2") = c, r3 asm("r3") = d, r4 asm("r4") = e, r5 asm("r5") = f, r7 asm("r7") = n;
  asm volatile("svc 0" : "+r"(r0) : "r"(r1), "r"(r2), "r"(r3), "r"(r4), "r"(r5), "r"(r7) : "memory");
  return r0;
}
enum { EXIT = 1, READ = 3, WRITE = 4, MUNMAP = 91, MPROTECT = 125, SIGACTION = 174, SIGALTSTACK = 186, MMAP2 = 192 };
static void next(int first) {
  for (word got = 0; got < sizeof in;) { int n = call(READ, 0, (word)&in + got, sizeof in - got, 0, 0, 0); if (n <= 0) call(EXIT, 0, 0, 0, 0, 0, 0); got += n; }
  call(MPROTECT, FLASH, SIZE, 3, 0, 0, 0); lay((void *)FLASH, first); call(MPROTECT, FLASH, SIZE, 5, 0, 0, 0); fill((void *)RAM);
  asm volatile("clrex; vldm %1, {s0-s31}; vmsr fpscr, %2; msr apsr_nzcvqg, %3; ldr sp, [%0, #52]; ldr lr, [%0, #56]; ldm %0, {r0-r12}; ldr pc, 1f; .align 2; 1: .word %c4"
               :: "r"(in.r), "r"(in.s), "r"(in.fpscr), "r"(in.flags), "i"(CODE + 1));
}
static void handler(int signal, void *info, word *context) {
  asm volatile("vstm %1, {s0-s31}; vmrs %0, fpscr" : "=r"(out.fpscr) : "r"(out.s) : "memory");
  for (int i = 0; i < 16; i++) out.r[i] = context[8 + i];   // struct sigcontext
  out.why = signal; out.flags = context[24] & 0xf80f0000; out.memory = digest((void *)RAM);
  call(WRITE, 1, (word)&out, sizeof out, 0, 0, 0);
  next(0);
}
static word stack[4096] __attribute__((aligned(8)));
__attribute__((used)) static void begin(word old_stack) {
  word alternate[3] = {(word)stack, 0, sizeof stack / 2}, action[5] = {(word)handler, 0x48000004};   // SA_NODEFER, SA_ONSTACK, SA_SIGINFO
  call(MUNMAP, (old_stack & ~4095) - (8 << 20), 9 << 20, 0, 0, 0, 0);
  call(MMAP2, FLASH, SIZE, 3, 0x32, -1, 0); call(MMAP2, RAM, SIZE, 3, 0x32, -1, 0);
  call(SIGALTSTACK, (word)alternate, 0, 0, 0, 0, 0);
  for (int s = 4; s < 12; s++) if (s != 9) call(SIGACTION, s, (word)action, 0, 8, 0, 0);
  next(1);
}
__attribute__((naked)) void _start(void) { asm("mov r0, sp; ldr r1, =%0; mov sp, r1; b begin" :: "i"(stack + 4096)); }
#endif
