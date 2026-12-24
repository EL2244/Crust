// The board that emulator.c, faults.c and ../device-shell/batch.c share.
// Flash at 0x08000000, RAM at 0x20000000, output at 0x50000000 and input at 0x50030000.
// Ports at 0x40000000: +0 mark (99 ends the run), +4 count, +8 strobe (copies CK bytes from the start of RAM to the output).
#include "core.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
enum { FLASH = 0x08000000, RAM = 0x20000000, PORTS = 0x40000000, IO = 0x50000000, INPUT = 0x30000 };
static u8 flash[1 << 20], ram[1 << 18], io[1 << 18];
static void read_file(const char *name, void *to, size_t most) { FILE *f = fopen(name, "rb"); if (!f) perror(name), exit(1); fread(to, 1, most, f); fclose(f); }
static struct m4 *board(u32 (*port)(struct m4 *, u32, int, u32)) {
  struct m4 *c = m4_new();
  m4_map(c, FLASH, sizeof flash, M4_READ | M4_EXECUTE, flash); m4_map(c, RAM, sizeof ram, M4_READ | M4_WRITE, ram);
  m4_map(c, IO, sizeof io, M4_READ | M4_WRITE, io); m4_port(c, PORTS, 4096, port);
  c->fpu = 1; c->r[SP] = RAM + sizeof ram;
  return c;
}
static u32 strobe(void) {   // returns the bytes strobed so far
  static u32 at; u32 n = getenv("CK") ? atoi(getenv("CK")) : 256;
  if (at < 65536) memcpy(io + at, ram, n);
  return at += n;
}
