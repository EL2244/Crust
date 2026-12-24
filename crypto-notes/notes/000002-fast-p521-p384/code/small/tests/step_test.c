/* Follows secrets through the instructions of this build, on each field of the host (Linux, objdump, ptrace; not under
 * an emulator). A child runs one call step by step. Beside each register and each byte of memory lies a mark that says
 * whether it may depend on a secret. Marks do not depend on values, so one run speaks for all secrets; prepare_peer
 * alone is compared with runs on two other seeds instead. It fails if
 * - a mark reaches a branch, an address (of a prefetch too), a mask on memory, the count of a shift that Intel does not
 *   list, or an instruction that the lists in step_x86.h and step_a64.h lack, such as a division;
 * - an instruction runs whose operands decode does not know;
 * - a key or nonce is touched without DIT where cpu asks for it, is multiplied under another MXCSR, or comes before the
 *   barrier behind either;
 * - a load breaks the rule beside LOOSE, or a load or store those beside limbs in step_a64.h;
 * - a call or jump goes by a register or by memory while the register of a first argument points to a key or nonce;
 * - the AArch64 assembly finds anything in x18;
 * - a key, nonce or digest is left after the call, or the call refuses;
 * - a control does not draw its message. */
#define _GNU_SOURCE
#include "choices.h"
#include <elf.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/uio.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t set; /* of registers */
typedef struct {
  int size, base, index, shift, extend;
  int64_t by;
} place; /* size 0: none; base, index -1: none */
typedef struct {
  char *text, *function;
  int first; /* of its function */
  int untimed; /* may not see a secret */
  int target;  /* loads where to go on, or MXCSR; 2 if it calls or jumps */
  int aimed;   /* calls or jumps by a register or by memory, and does not return */
  int upper;   /* x86-64, bits from 128 on of the registers in above are written, not cleared */
  int read, unknown, repeat, mask, element, mode, parts, part[4]; /* parts: registers that lie one after the other */
  set in, out, clean, in8, out8, wide, above; /* the low byte (AArch64: half) alone; read beyond bit 127 */
  place load, store;
} op;
enum { WRITE = 1, HALF, BARRIER, PRODUCT }; /* mode: what an instruction has to do with DIT or MXCSR */
#define BIT(r) ((r) < 0 ? 0 : (set)1 << (r))

static int listed(const char *list, const char *m) { /* a name that ends in * is a prefix */
  for (size_t n; *list; list += n + (list[n] == ' '))
    if (n = strcspn(list, " "), list[n - 1] == '*' ? !strncmp(m, list, n - 1) : n == strlen(m) && !strncmp(m, list, n))
      return 1;
  return 0;
}

static int assembly(const char *function) { return *function == 'L' || strstr(function, "fastp_run_"); }

#ifdef __x86_64__
#include "step_x86.h"
#else
#include "step_a64.h"
#endif

/* The C library's forms of these lie outside what objdump shows (ld --wrap). */
__attribute__((noinline)) void *__wrap_memmove(void *to, const void *from, size_t n) {
  volatile uint8_t *a = to;
  const uint8_t *b = from;
  for (size_t i = 0; i < n; i++) a[a < b ? i : n - 1 - i] = b[a < b ? i : n - 1 - i];
  return to;
}
void *__wrap_memcpy(void *to, const void *from, size_t n) { return __wrap_memmove(to, from, n); }
void *__wrap_memset(void *to, int x, size_t n) {
  typedef volatile uint64_t word __attribute__((aligned(1), may_alias));
  size_t i = 0;
  for (; !x && i + 8 <= n; i += 8) *(word *)((char *)to + i) = 0;
  for (; i < n; i++) ((volatile char *)to)[i] = (char)x;
  return to;
}

/* Where assembly runs, what has the mark LOOSE feeds no branch or address. step_x86.h and step_a64.h say what gets it. */
enum { KEY = 1, SEED = 2, LOOSE = 4, STACK = 1 << 16 };
extern char __executable_start[], end[];
static op *ops;
static uint8_t *image, stack[STACK], nowhere;
static uintptr_t top;
static set marked[3], low[3], high[3];
static fastp_curve c;
static union {
  fastp_work w;
  uint64_t crate[9216];
} room; /* the crate's Work is larger */
#define w room.w
static union {
  fastp_peer p;
  uint64_t crate[10384];
} peers[2];
#define peer peers[0].p
#define other peers[1].p
static fastp_curve stale;
enum { EIGHT = 8 * 66 }; /* bytes of keys or nonces */
static uint8_t d[2 * EIGHT], k[2 * EIGHT], digest[EIGHT], seed[32], point[132], apart[2 * EIGHT], *out = apart;
static fastp_extra extra;
static size_t length = 64;
static volatile uint64_t table[256], sink;

static uint8_t *shadow(uintptr_t a) {
  if (a - (uintptr_t)__executable_start < (size_t)(end - __executable_start))
    return image + (a - (uintptr_t)__executable_start);
  return top - a - 1 < STACK ? stack + (top - a - 1) : &nowhere;
}
static void mark(const void *p, size_t n, int x) {
  for (size_t i = 0; i < n; i++) *shadow((uintptr_t)p + i) = (uint8_t)x;
}
static int marks(uintptr_t a, size_t n) {
  int x = 0;
  while (n--) x |= *shadow(a + n);
  return x;
}
static int of(set s) { return !!(marked[0] & s) + 2 * !!(marked[1] & s) + 4 * !!(marked[2] & s); }
static void put(set s, set s8, int x) {
  for (int i = 0; i < 3; i++)
    if (x >> i & 1)
      marked[i] |= s | s8, low[i] |= s | s8;
    else
      marked[i] &= ~s, low[i] &= ~(s | s8);
}
static void store(uintptr_t a, int x) {
  uint8_t *s = shadow(a);
#ifdef __x86_64__
  *s = (uint8_t)(x & ~LOOSE);
#else
  *s = (uint8_t)(x | (*s & (KEY | LOOSE) ? LOOSE : 0));
#endif
}
static uintptr_t at(const place *p, const uint64_t *r) {
  uint64_t i = p->index < 0 ? 0 : r[p->index];
  i = p->extend == 's' ? (uint64_t)(int32_t)i : p->extend ? (uint32_t)i : i;
  return (p->base < 0 ? 0 : r[p->base]) + (i << (p->shift & 63)) + (uint64_t)p->by;
}

enum { ECDH, SIGN, PUBLIC_KEY, PREPARED, REFUSALS, PEER, MULTIPLY, KEYS8, SIGN8, CONTROLS };
static const char *const calls[] = {"ecdh", "sign", "public_key", "ecdh_prepared", "refusals", "prepare_peer",
    "multiply", "public_keys8", "sign8"};

static int gives(int which) { return which < REFUSALS || (which > PEER && which < CONTROLS); } /* a result */

static __attribute__((noinline)) int call(int which) {
  switch (which) {
  case ECDH: return fastp_ecdh(&c, &w, out, d, point, seed);
  case SIGN: return fastp_sign(&c, &w, out, d, k, digest, length);
  case PUBLIC_KEY: return fastp_public_key(&c, &w, out, d);
  case PREPARED: return fastp_ecdh_prepared(&c, &w, out, d, &peer);
  case PEER: return fastp_prepare_peer(&c, &w, &peer, point, seed);
  case MULTIPLY: return fastp_multiply(&c, &extra, &w, out, d, point, seed);
  case KEYS8: return fastp_public_keys8(&c, &extra, &w, out, d);
  case SIGN8: return fastp_sign8(&c, &extra, &w, out, d, k, digest, 64);
  default: /* another peer, no point, no seed, another curve */
    return fastp_ecdh_prepared(&c, &w, out, d, &other) + fastp_ecdh(&c, &w, out, d, apart, seed) +
           fastp_ecdh(&c, &w, out, d, point, 0) + fastp_prepare_peer(&c, &w, &other, apart, seed) +
           fastp_sign(&stale, &w, out, d, k, digest, length) - 5;
  }
}

#ifdef __x86_64__
static const char LOADED[] = "branch or address from a loose load";
#else
static const char LOADED[] = "branch or address from a place that has held a secret";
#endif
static const char ADDRESS[] = "branch or address", UNLISTED[] = "target, or instruction not listed",
                  UNKNOWN[] = "instruction not known", OPEN[] = "no barrier after the mode was set",
                  RESTORED[] = "no barrier before the mode is restored", FLAGS_UNSET[] = "a product under other flags",
                  NO_DIT[] = "without DIT", LEFT[] = "a secret is left", UNSEEN[] = "code that objdump does not show",
                  LOST[] = "a mark was lost before", AIMED[] = "a jump by address with a key as first argument";

/* Each control breaks one rule, under the value of cpu that it needs, and has to draw its message. On x86-64 the rule
 * on loads begins at a barrier in the control, behind the table of its switch. */
static const struct {
  const char *name, *message;
  unsigned cpu;
} controls[] = {
    {"branch", ADDRESS, 0},
    {"rare branch", ADDRESS, 0},
    {"load", ADDRESS, 0},
    {"prefetch", ADDRESS, 0},
    {"copy", LEFT, 0},
    {"word on the stack", LEFT, 0},
    {"static word", LEFT, 0},
    {"library", UNSEEN, 0},
#ifdef __x86_64__
    {"division", UNLISTED, 0},
    {"target", UNLISTED, 0},
    {"bit test", ADDRESS, 0},
    {"thread's words", UNLISTED, 0},
    {"product", FLAGS_UNSET, FASTP_MULX},
    {"mode set", OPEN, FASTP_MULX},
    {"mode restored", RESTORED, FASTP_MULX},
    {"loose load", LOADED, FASTP_MULX},
    {"mask", ADDRESS, FASTP_MULX | FASTP_IFMA},
    {"count", ADDRESS, FASTP_MULX},
    {"unknown", UNKNOWN, 0},
    {"loose target", LOADED, FASTP_MULX},
    {"upper half", ADDRESS, FASTP_MULX},
    {"stack pointer", ADDRESS, 0},
    {"count in ecx", ADDRESS, 0},
    {"copies as stores", LOADED, FASTP_MULX},
    {"shift by 0", ADDRESS, 0},
    {"twin's stack pointer", LOST, 0},
    {"barrier alone", 0, FASTP_MULX},
    {"segment register", UNKNOWN, 0},
    {"locked exchange", UNKNOWN, 0},
    {"flags as a word", UNKNOWN, 0},
    {"low half", ADDRESS, 0},
    {"key as argument", AIMED, 0},
    {"move from memory", ADDRESS, 0},
#else
    {"division", ADDRESS, 0},
    {"unknown", UNKNOWN, 0},
    {"shared place", LOADED, FASTP_A64},
    {"DIT", NO_DIT, FASTP_DIT},
    {"mode set", OPEN, FASTP_DIT},
    {"short load", UNLISTED, 0},
    {"short store", UNLISTED, 0},
    {"predicate", UNLISTED, FASTP_A64 | FASTP_SVE2},
    {"form", UNLISTED, 0},
    {"predicate loaded", UNKNOWN, FASTP_A64 | FASTP_SVE2},
    {"twin's stack pointer", LOST, 0},
    {"register without a size", ADDRESS, FASTP_A64 | FASTP_SVE2},
    {"status register", UNKNOWN, 0},
    {"exclusive store", UNKNOWN, 0},
    {"low half", ADDRESS, 0},
    {"other lanes", ADDRESS, 0},
    {"key as argument", AIMED, 0},
    {"low half kept", ADDRESS, 0},
    {"high half kept", ADDRESS, 0},
#endif
    {"nothing", 0, 0}, /* the frame of the others has no fault */
};
enum { ALL = CONTROLS + sizeof controls / sizeof *controls };

static __attribute__((noinline, no_stack_protector)) int fastp_run_control(int which) { /* named as assembly is */
  volatile uint64_t word = 0;
  typedef volatile uint64_t whole __attribute__((aligned(1), may_alias));
  uint64_t x = *(whole *)d >> 8 & 255;
  switch (which - CONTROLS) {
  case 0:
    if (x & 2) sink = 1;
    break;
  case 1:
    sink = (x * x - 25) >> 63;
    if (!sink) sink = 2;
    break;
  case 2: (void)table[x & 255]; break;
  case 3: __builtin_prefetch((void *)(table + x)); break;
  case 4: w.opaque[1] = x; break;
  case 5: word = x; break;
  case 6: sink = x; break;
  case 7: return getppid() < 0;
  case 8: sink = table[0] / x; break;
#ifdef __x86_64__
  case 9:
    __asm__ volatile("lea 1f(%%rip), %%rax; add %0, %%rax; sub %0, %%rax; push %%rax; ret; 1:" : : "r"(x) : "rax");
    break;
  case 10: __asm__ volatile("btq %0, %1" : : "r"(x & 255), "m"(table[0])); break;
  case 11: __asm__ volatile("movq %0, %%fs:0x38" : : "r"(x)); break; /* unused */
  case 12: __asm__ volatile("movq %0, %%xmm0; pmuludq %%xmm0, %%xmm0" : : "r"(x) : "xmm0"); break;
  case 13: __asm__ volatile("vldmxcsr %0; movzbl %1, %%eax" : : "m"((int){0x1fbf}), "m"(d[1]) : "rax"); break;
  case 14: __asm__ volatile("vldmxcsr %0" : : "m"((int){0x1f80})); break;
  case 15:
    __asm__ volatile("lfence" : : : "memory");
    (void)table[table[0]];
    break;
  case 16: __asm__ volatile("kmovw %k0, %%k1; vmovdqu64 %1, %%ymm16%{%%k1%}" : : "r"(x), "m"(table[0])); break;
  case 17: __asm__ volatile("sarx %0, %%rax, %%rax" : : "r"(x) : "rax"); break;
  case 18: __asm__ volatile("lddqu %0, %%xmm0" : : "m"(table[0]) : "xmm0"); break;
  case 19:
    __asm__ volatile("lfence; lea 1f(%%rip), %%rax; mov %%rax, %0; notrack jmp *%0; 1:" : "=m"(word) : : "rax");
    break;
  case 20:
    __asm__ volatile("vpbroadcastq %0, %%ymm0; pxor %%xmm0, %%xmm0" : : "m"(d[0]) : "xmm0");
    __asm__ volatile("vptest %ymm0, %ymm0; jz 1f; 1:");
    break;
  case 21: __asm__ volatile("sub %0, %%rsp; push %%rax; pop %%rax; add %0, %%rsp" : : "r"(x + 128)); break;
  case 22: __asm__ volatile("jecxz 1f; 1:" : : "c"(x)); break;
  case 23:
    __asm__ volatile("lfence" : : : "memory");
    __wrap_memmove(apart, apart + 1, 72);
    (void)table[table[0]];
    break;
  case 24: __asm__ volatile("test %0, %0; shl $0, %%rax; jz 1f; 1:" : : "r"(x) : "rax"); break;
  case 25: __asm__ volatile("sub %0, %%rsp; add %0, %%rsp" : : "r"(16 * x)); break;
  case 26: __asm__ volatile("lfence"); break;
  case 27: __asm__ volatile("mov %%ds, %%eax" : : : "rax"); break;
  case 28: __asm__ volatile("lock cmpxchg %1, %0" : "+m"(word) : "r"(x) : "rax"); break;
  case 29: __asm__ volatile("test %0, %0; lahf" : : "r"(x) : "rax"); break;
  case 30: __asm__ volatile("mov %k0, %%eax; test %%al, %%al; jz 1f; 1:" : : "r"(x) : "rax"); break;
  case 31: __asm__ volatile("lea 1f(%%rip), %%rax; notrack jmp *%%rax; 1:" : : "D"(d) : "rax"); break;
  case 32: __asm__ volatile("test %0, %0; cmove %1, %%rax" : : "r"(x), "m"(word) : "rax"); break;
#else
  case 9: __asm__ volatile("mov x9, %0\n\t.inst 0x9ac94d29" /* crc32x */ : : "r"(x) : "x9"); break;
  case 10:
    word = x;
    word = 0;
    (void)table[word];
    break;
  case 11: break;
  case 12: __asm__ volatile(".inst 0xd503415f\n\tldrb w9, %0" : : "m"(d[1]) : "x9"); break;
  case 13: __asm__ volatile("ldr w9, [%0]" : : "r"(d) : "x9"); break;
  case 14: __asm__ volatile("str %w0, %1" : : "r"(x), "m"(word)); break;
  case 15: __asm__ volatile("dup v0.2d, %0\n\t.inst 0x25c08010" : : "r"(x) : "v0"); break; /* cmpne p0.d */
  case 16: __asm__ volatile("dup v0.2d, %0\n\tsqrdmulh s0, s0, s0" : : "r"(x) : "v0"); break; /* listed for SVE */
  case 17: __asm__ volatile("mov x9, %0\n\t.inst 0x85800120" : : "r"(d) : "x9"); break; /* ldr p0, [x9] */
  case 18: __asm__ volatile("sub sp, sp, %0\n\tadd sp, sp, %0" : : "r"(16 * x)); break;
  case 19: /* movprfx z1, z0; add z1.d, z1.d, #0 */
    __asm__ volatile("movi v1.2d, #0\n\tdup v0.2d, %0\n\t.inst 0x0420bc01, 0x25e0c001\n\tumov x9, v1.d[0]\n\tcbz x9, 1f\n1:"
                     : : "r"(x) : "v0", "v1", "x9");
    break;
  case 20: __asm__ volatile("mrs x9, fpsr" : : : "x9"); break;
  case 21: __asm__ volatile("stxr w9, %1, %0" : "=Q"(word) : "r"(x) : "x9"); break;
  case 22: __asm__ volatile("cbz %w0, 1f\n1:" : : "r"(x)); break;
  case 23:
    __asm__ volatile("dup v0.2d, %0\n\tld2 {v0.d, v1.d}[0], [%1]\n\tumov x9, v0.d[1]\n\tcbz x9, 1f\n1:"
                     : : "r"(x), "r"(table) : "v0", "v1", "x9");
    break;
  case 24: __asm__ volatile("mov x0, %0\n\tadr x16, 1f\n\tbr x16\n1:\n\thint 36" : : "r"(d) : "x0", "x16"); break;
  case 25: __asm__ volatile("mov x9, %0\n\tbfi x9, %1, #32, #32\n\tcbz x9, 1f\n1:" : : "r"(x), "r"(table) : "x9"); break;
  case 26: __asm__ volatile("lsl x9, %0, #32\n\tbfxil x9, %1, #0, #32\n\tcbz x9, 1f\n1:" : : "r"(x), "r"(table) : "x9"); break;
#endif
  }
  return (int)(0 & word);
}
static __attribute__((noinline)) void done(int status) { _exit(status); }

/* The status is public from the return of a machine on. The crate is inlined into its caller here, so the rule on
 * loads is kept for the assembly alone; the crate has a test of its own. */
#ifdef RUST
enum { CRATE = 1 };
static int machine(const char *f) { return strstr(f, "fastp_run_") || strstr(f, "5words6run"); }
#else
enum { CRATE = 0 };
static int machine(const char *f) { return strstr(f, "fastp_run_") || !strncmp(f, "run", 3); }
#endif

/* The call that is followed. */
static int bits, which, faults, drawn;
static unsigned cpu, random_seed; /* 0: none */
static pid_t child, twin;

static void fault(const char *what, const op *o) {
  if (which >= CONTROLS) {
    drawn |= what == controls[which - CONTROLS].message;
  } else if (faults < 5) {
    printf("P-%d, cpu %u, %s: %s: %s in %s\n", bits, cpu, calls[which], what, o->text, o->function);
  }
  faults++;
}

static void registers(pid_t of_whom, uint64_t *r) {
  ptrace(PTRACE_GETREGSET, of_whom, NT_PRSTATUS, &(struct iovec){r, 40 * sizeof *r});
}

/* Compilers may pop a word that they have not written, so twins begin on equal stacks. */
static __attribute__((noinline)) void scrub(void) {
  volatile uint8_t below[STACK / 2];
  for (size_t i = 0; i < sizeof below; i++) below[i] = 0;
}

/* start makes a process that stops, and then makes the call. */
static pid_t start(int other_secrets) {
  pid_t pid = fork();
  if (pid) return pid;
  if (other_secrets) { /* all bits differ but those of the first bytes; of a random seed about half */
    for (int i = 0; i < EIGHT; i++)
      if (i % ((bits + 7) / 8)) d[i] ^= 255, k[i] ^= 255;
    memset(digest, 255, sizeof digest);
    srand(random_seed);
    for (int i = 0; i < 32; i++) seed[i] ^= (uint8_t)(random_seed ? rand() : 255);
    fastp_prepare_peer(&c, &w, &peer, point, seed);
  }
  scrub();
  prctl(PR_SET_PDEATHSIG, SIGKILL);
  ptrace(PTRACE_TRACEME, 0, 0, 0);
  raise(SIGSTOP);
  done(which < CONTROLS ? call(which) : fastp_run_control(which));
  return 0;
}

/* The twin runs on other secrets. It tests the marks: general registers without one are the same in both. It returns
 * the registers that differ. */
static set compare_twin(const op *o, uint64_t *r, int begun) {
  uint64_t s[40];
  set differ = 0;
  waitpid(twin, 0, 0);
  registers(twin, s);
  if (r[PC] == (uintptr_t)call) ptrace(PTRACE_SETREGSET, twin, NT_PRSTATUS, &(struct iovec){r, 8 * (PC + 2)});
  if (!begun || !strcmp(o->function, "call")) return 0;
  if (r[PC] != s[PC] || r[SP] != s[SP]) fault(LOST, o);
  for (int i = 0; i < PC && i < SP && which < CONTROLS; i++) {
    if (r[i] == s[i]) continue;
    if (which != PEER && !(of(BIT(i)) & ~LOOSE)) fault(LOST, o);
    differ |= BIT(i);
  }
  if (o->mask && lanes(child, o->mask) != lanes(twin, o->mask)) differ |= BIT(o->mask);
  return differ;
}

/* check_mode: a barrier (lfence; sb, or dsb and isb) lies between the write of the mode and the first secret. */
static void check_mode(const op *o, int x, const uint64_t *r, uintptr_t from) {
  static int open, before;
  if (o->mode == BARRIER && (*o->text != 'i' || before == HALF)) open = 0;
  if (x & KEY && open) fault(OPEN, o);
  open |= o->mode == WRITE;
#ifdef __x86_64__
  static long mxcsr;
  (void)r, (void)NO_DIT;
  if (o->mode == WRITE) {
    mxcsr = ptrace(PTRACE_PEEKDATA, child, from, 0) & 0xffff;
    open = mxcsr == 0x1fbf;
    if (!open && before != BARRIER) fault(RESTORED, o);
  }
  if (x & (KEY | SEED) && o->mode == PRODUCT && mxcsr != 0x1fbf) fault(FLAGS_UNSET, o);
#else
  (void)RESTORED, (void)FLAGS_UNSET;
  /* run of words.h loads the status from its frame and returns it after DIT is restored */
  int status = !assembly(o->function) && machine(o->function) && (!o->load.size || top - from <= STACK);
  if (x & KEY && cpu & FASTP_DIT && !(r[STATE] >> 24 & 1) && !status) fault(NO_DIT, o);
#endif
  before = o->mode;
}

/* check_x18: the AArch64 assembly finds x18 clear. The test fills it at the call, and again in each run for the next. */
static void check_x18(const op *o, const uint64_t *r) {
#if defined(__aarch64__) && __has_attribute(zero_call_used_regs)
  int entry = o->first && assembly(o->function) && machine(o->function);
  if (which >= CONTROLS || !(entry || r[PC] == (uintptr_t)call)) return;
  if (entry && r[18]) fault("x18 is not clear", o);
  for (int i = 0; i < 2; i++) {
    uint64_t s[40];
    registers(i ? twin : child, s);
    s[18] = 1;
    ptrace(PTRACE_SETREGSET, i ? twin : child, NT_PRSTATUS, &(struct iovec){s, 8 * (PC + 2)});
  }
#else
  (void)o, (void)r;
#endif
}

/* hand_on moves the marks to what the instruction writes. */
static void hand_on(const op *o, int x, int keep, uintptr_t from, uintptr_t to) {
  for (int i = 0; i < o->parts; i++) {
    if (o->load.size) put(BIT(o->part[i]), 0, keep & marks(from + (size_t)(i * o->load.size), (size_t)o->load.size));
    for (int j = 0; j < o->store.size; j++) store(to + (size_t)(i * o->store.size + j), of(BIT(o->part[i])));
  }
  if (o->parts) return;
  put(o->out, o->out8, x);
  for (int i = 0; i < 3; i++) high[i] = (high[i] & ~o->above) | (o->upper && x >> i & 1 ? o->above : 0);
  uint64_t mask = o->mask && o->store.size ? lanes(child, o->mask) : 0;
  for (int i = 0; i < o->store.size; i++) {
    if (!o->mask || (o->element && mask >> i / o->element & 1)) store(to + (size_t)i, x);
    if (o->mask && !o->element) store(to + (size_t)i, x | *shadow(to + (size_t)i));
  }
}

/* returned takes the mark off the status. The crate has points and signatures on its stack at first. They are public
 * now: they get the mark that may stay, and their bytes are counted. */
static size_t returned(const op *o, const uint64_t *r) {
  size_t given = 0;
  if ((uint8_t)r[RESULT] > 1) fault("the status is not 0 or 1", o);
  put(BIT(RESULT), 0, 0);
  for (uintptr_t a = r[SP]; CRATE && (which == SIGN || which == PUBLIC_KEY) && a < top; a++) {
    if (!(*shadow(a) & KEY)) continue;
    *shadow(a) = SEED;
    given++;
  }
  return given;
}

/* check_end: no key is left, but for one word on the stack of the portable machine that holds the status, 0. */
static void check_end(int lost, size_t given) {
  size_t size = (size_t)(bits + 7) / 8 * (which >= KEYS8 ? 16 : which == ECDH || which >= PREPARED ? 1 + (which == MULTIPLY) : 2), reached = 0, left = 0;
  int spare = gives(which) && !(cpu & (FASTP_MULX | FASTP_A64));
  for (uintptr_t a = top - 8; a >= top - STACK; a -= 8) {
    if (!(marks(a, 8) & KEY)) continue;
    if (spare && !ptrace(PTRACE_PEEKDATA, child, a, 0) && !ptrace(PTRACE_PEEKDATA, twin, a, 0)) {
      spare = 0;
    } else {
      left += 8;
    }
  }
  while (reached < size && *shadow((uintptr_t)out + reached) & (given ? SEED : KEY)) reached++;
  if (gives(which)) mark(out, size, 0);
  mark(d, EIGHT, 0);
  mark(k, EIGHT, 0);
  mark(digest, sizeof digest, 0);
  for (size_t i = 0; i < (size_t)(end - __executable_start); i++) left += image[i] & KEY;
  char text[80];
  snprintf(text, sizeof text, "%zu bytes, registers %llx", left, (unsigned long long)(marked[0] | high[0]));
  op o = {.text = text, .function = lost ? "other memory" : "static storage and stack"};
  if (lost || left || (given && given != size) || (which < CONTROLS && marked[0] | high[0])) fault(LEFT, &o);
  if (gives(which) && reached < size) fault("the output does not depend on the key", &o);
}

/* follow returns 0 if a call has no fault, or a control draws its message. */
static int follow(int turn) {
  /* Here registers hold public and blinded words side by side, and marks are too coarse for that. Addresses and
   * branches are compared with those of a twin. */
  int coarse = which == PEER;
  if (!CRATE && turn == 1 && gives(which)) out = which == SIGN || which == SIGN8 ? k : d; /* in place */
  if (turn == 0 && bits == 384) length = 128;
  for (int i = 0; i < EIGHT; i++) {
    d[i] = (uint8_t)(i % ((bits + 7) / 8) ? 2 + i : 1);
    k[i] = (uint8_t)(i % ((bits + 7) / 8) ? 99 + i : 1);
  }
  for (int i = 0; i < 32; i++) seed[i] = (uint8_t)(37 * i + 53);
  memset(&stale, 1, sizeof stale);
  memset(&other, 1, sizeof other);
  fastp_init(&c, &w, bits, cpu);
  fastp_extend(&c, &extra);
  fastp_public_key(&c, &w, point, k);
  fastp_prepare_peer(&c, &w, &peer, point, seed);
  top = (uintptr_t)__builtin_frame_address(0);
  mark(d, EIGHT, KEY);
  mark(k, EIGHT, KEY);
  mark(digest, sizeof digest, KEY);
  mark(seed, sizeof seed, SEED);
  /* What a work area held before steers nothing. Where points are checked, whole registers are too coarse for that. */
  if ((which >= SIGN && which <= PREPARED) || which == KEYS8 || which == SIGN8) mark(&room, sizeof room, SEED);
  mark(peers, sizeof *peers, SEED);
  if (!CRATE) mark((char *)(&peer + 1) - 40, 8, 0); /* the stamp, between the tables and the seed */
  child = start(0);
  twin = which < CONTROLS || controls[which - CONTROLS].message == LOST ? start(1) : 0;

  int status, lost = 0, begun = 0, depth = 0;
  int ruled = which < CONTROLS || !(cpu & FASTP_MULX);
#ifdef __x86_64__
  int stored = which == PEER ? 64 : 0;
#endif
  long steps = 0;
  size_t given = 0;
  uint64_t r[40], entered[4]; /* the stack pointers at which machines were entered */
  for (; waitpid(child, &status, 0) == child && WIFSTOPPED(status); steps++) {
    static op unseen = {.text = "", .function = "a library", .read = 1};
    registers(child, r);
    lost |= nowhere;
    nowhere = 0;
    if (r[PC] == (uintptr_t)done && (int)r[ARGUMENT]) fault("the call refuses", &unseen);
    if (r[PC] == (uintptr_t)done || (which < CONTROLS && faults >= 5)) break;
    op *o = r[PC] < (uintptr_t)end ? ops + (r[PC] - (uintptr_t)__executable_start) : &unseen;
    if (!o->text) o = &unseen;
    begun |= r[PC] == (uintptr_t)call || r[PC] == (uintptr_t)fastp_run_control;
    if (begun && WSTOPSIG(status) != SIGTRAP) fault("a signal", o);
    if (begun && o == &unseen) fault(UNSEEN, o);
    if (!o->read) decode(o);
    o->read = 1;
    set differ = twin ? compare_twin(o, r, begun) : 0;

    uintptr_t from = at(&o->load, r), to = at(&o->store, r);
    int x = of(o->in) | marks(from, (size_t)o->load.size * (size_t)(o->parts ? o->parts : 1));
    for (int i = 0; i < 3; i++) x |= !!((low[i] & o->in8) | (high[i] & o->wide)) << i;
    int strict = CRATE ? assembly(o->function) : strcmp(o->function, "call") != 0;
    ruled |= begun && o->mode == BARRIER;
    int keep = begun && strict && ruled && cpu & (FASTP_MULX | FASTP_A64) ? ~0 : ~LOOSE;
#ifdef __x86_64__
    int counts = !o->repeat && !strstr(o->function, "__wrap_"); /* copies may be made of wide stores */
    if (stored < 64 && keep == ~0 && o->target == 2) fault(LOADED, o);
    if (o->store.size && keep == ~0) stored = x & KEY ? 0 : stored + counts; /* stores since the last secret */
    if (stored < 64 && o->load.size && ((o->out | o->out8) & (flags | (BIT(VECTOR) - 1)))) x |= LOOSE;
    if (o->mode == BARRIER || stored == 64) marked[2] = low[2] = high[2] = 0;
#endif
    x &= keep;

    if (coarse ? (differ & o->clean) != 0 : of(o->clean) & ~LOOSE) fault(ADDRESS, o);
    if (of(o->clean) == LOOSE) fault(LOADED, o);
    if ((o->target || o->untimed) && x & ~LOOSE) fault(UNLISTED, o);
    if (begun && o->unknown) fault(UNKNOWN, o);
    if (begun && o->aimed && marks(r[ARGUMENT], 8) & KEY) fault(AIMED, o);
    check_mode(o, x, r, from);
    check_x18(o, r);
    if (!o->repeat || r[CX] || !o->store.size) hand_on(o, x, keep, from, to);
    if (o->first && machine(o->function) && depth < 4) entered[depth++] = r[SP];
    for (; depth && !strncmp(o->text, "ret", 3) && entered[depth - 1] == r[SP]; depth--) given += returned(o, r);

    ptrace(PTRACE_SINGLESTEP, child, 0, 0);
    if (twin) ptrace(PTRACE_SINGLESTEP, twin, 0, 0);
  }
  if (!begun || r[PC] != (uintptr_t)done) fault("the call does not end", &(op){.text = "", .function = ""});
  if (twin) waitpid(twin, 0, 0);
  check_end(lost, given);
  if (twin) kill(twin, SIGKILL);
  kill(child, SIGKILL);
  if (which >= CONTROLS) {
    if (!controls[which - CONTROLS].message) drawn = !faults;
    printf("control, %s: %s\n", controls[which - CONTROLS].name, drawn ? "ok" : "NOT SEEN");
    return !drawn;
  }
  if (!faults) printf("P-%d, cpu %u, %s: %ld steps, ok\n", bits, cpu, calls[which], steps);
  return faults != 0;
}

static void read_listing(void) {
  size_t size = (size_t)(end - __executable_start);
  char line[300], name[200], *function = "";
  int first = 0;
  ops = calloc(size, sizeof *ops);
  image = calloc(size, 1);
  snprintf(line, sizeof line, DUMP, getpid());
  FILE *f = popen(line, "r");
  while (fgets(line, sizeof line, f)) {
    unsigned long a;
    int n = 0;
    line[strcspn(line, "\n")] = 0;
    if (sscanf(line, "%lx <%199[^>]", &a, name) == 2) {
      function = strdup(name);
      first = 1;
    } else if (sscanf(line, " %lx:\t%n", &a, &n) == 1 && n) {
      ops[a - (uintptr_t)__executable_start] = (op){.text = strdup(line + n), .function = function, .first = first};
      first = 0;
    }
  }
  pclose(f);
}

/* launch runs follow on the core that the scheduler gives it: with the child on the same core, steps are several times
 * quicker. At most JOBS run at once, or as many as the control group has cores, or 8: the machine may be shared. */
static int launch(int turn) {
  static long jobs, running;
  int status = 0;
  if (!jobs) {
    long quota, period;
    FILE *f = fopen("/sys/fs/cgroup/cpu.max", "r");
    jobs = getenv("JOBS") ? atol(getenv("JOBS")) : f && fscanf(f, "%ld %ld", &quota, &period) == 2 ? quota / period : 8;
    if (f) fclose(f);
    if (jobs < 1) jobs = 1;
  }
  if (running++ >= jobs) wait(&status);
  fflush(stdout);
  if (fork()) return status;
  cpu_set_t mine;
  CPU_ZERO(&mine);
  CPU_SET(sched_getcpu(), &mine);
  sched_setaffinity(0, sizeof mine, &mine);
  exit(follow(turn));
}

int main(int argc, char **argv) { /* argument: the calls to follow, as digits */
  const char *wanted = argc > 1 ? argv[1] : "012345678";
  unsigned list[CHOICES];
  int count = choices(list), bad = 0, status;
  unsigned now = (unsigned)time(0);
  if (!*wanted || wanted[strspn(wanted, "012345678")]) return puts("calls are digits from 0 to 8"), 2;
  read_listing();
  if (strchr(wanted, '0' + PEER)) printf("seeds from %u\n", now);
  for (int i = 0; i < CONTROLS; i++) {
    which = (i + PEER) % CONTROLS; /* the longest first */
    if (!strchr(wanted, '0' + which)) continue;
    for (bits = 521; bits >= 384; bits -= 137)
      for (int turn = 0; turn < count; turn++) {
        cpu = list[turn];
        if (which == PEER && cpu & (FASTP_PACED | FASTP_SPACED)) continue; /* other fences only */
        if (which == PEER && cpu & FASTP_DIT && !(cpu & (FASTP_PAIRS | FASTP_SVE2))) continue; /* portable again */
        random_seed = 0;
        bad |= launch(turn);
        random_seed = ++now;
        if (which == PEER) bad |= launch(turn);
      }
  }
  for (which = CONTROLS, bits = 384; which < ALL; which++) {
    cpu = controls[which - CONTROLS].cpu;
    if (cpu & ~fastp_cpu()) {
      printf("control, %s: SKIPPED, this processor does not run it\n", controls[which - CONTROLS].name);
    } else {
      bad |= launch(2);
    }
  }
  while (wait(&status) > 0) bad |= status;
  return bad != 0;
}
