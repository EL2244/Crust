"""timed(f, s, reps): cycles of a call, by a chain of additions; lower quartiles of 41 rounds."""
import ctypes, os, subprocess, sys, tempfile

FAULT = os.environ.get("FAULT") == "text"

TIMER = r'''
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef void fn(uint64_t *);
static inline uint64_t now(void) { uint64_t t; __asm__ volatile("isb; mrs %0, cntvct_el0; isb" : "=r"(t) :: "memory"); return t; }
static __attribute__((noinline)) void chain(uint64_t n) { uint64_t a = 1, b = 3;
  __asm__ volatile(".p2align 6; 1: .rept 80; add %0, %0, %2; .endr; subs %1, %1, 1; b.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc"); }
static int less(const void *a, const void *b) { return *(double *)a < *(double *)b ? -1 : 1; }
double timed(fn *f, uint64_t *s, int reps) {
  enum { N = 41 }; double t[N], c[N];
  for (int i = 0; i < N; i++) { uint64_t a = now(); chain(2000); uint64_t b = now(); for (int k = 0; k < reps; k++) f(s); uint64_t d = now(); c[i] = b - a; t[i] = d - b; }
  qsort(t, N, sizeof *t, less); qsort(c, N, sizeof *c, less);
  return t[N / 4] / c[N / 4] * 160000 / reps; }
'''


def build(text, fault=FAULT):
    """The functions of the assembly text, with timed.  FAULT=text drops a carry or turns a sign in each of them."""
    if fault:
        spoil = lambda f: next((f.replace(a, b, 1) for a, b in (("adcs ", "adds "), ("smaddl ", "smsubl "), ("smlal ", "smlsl ")) if a in f), f)
        text = ".globl".join(map(spoil, text.split(".globl")))
    with tempfile.TemporaryDirectory() as t:
        open(t + "/t.c", "w").write(TIMER), open(t + "/k.s", "w").write(".text\n" + text)
        subprocess.run(["cc", "-O2", "-shared", "-fPIC", "-Wl,-z,noexecstack", "-o", t + "/k.so", t + "/t.c", t + "/k.s"], check=True)
        lib = ctypes.CDLL(t + "/k.so")
    lib.timed.restype = ctypes.c_double
    return lib


def judge(title, right):
    """Stops at a wrong result, and under FAULT=text at a right one."""
    if right == FAULT:
        sys.exit(("the fault passes: " if FAULT else "wrong: ") + title)
