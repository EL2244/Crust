/* What calls leave in registers and on the stack, and the processor's mode within them (Linux on x86-64 and AArch64,
 * macOS on AArch64). */
#define _GNU_SOURCE
#define _DARWIN_C_SOURCE
#if !(defined(__linux__) && defined(__x86_64__)) && !((defined(__linux__) || defined(__APPLE__)) && defined(__aarch64__))
#include <stdio.h>
int main(void) { return puts("SKIPPED: what calls leave") < 0; }
#else
#include "choices.h"
#include "comb.h"
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/ucontext.h>

/* call runs f(r[0], …, r[5]) on the stack top, with the other registers taken from r and v, and writes them all back.
 */
void call(void *f, uint64_t *r, void *v, void *top) __asm__("call");
#ifdef __x86_64__
#include <cpuid.h>
enum { STATUS = 6, SCRATCH = 10, KEPT = 6, DEPTH = 16000, FRAME = 160 }; /* rdi rsi rdx rcx r8 r9 rax r10 r11 flags, rbx rbp r12 to r15; XSAVE */
#define EACH(m)                                                                                                        \
  m(rdi, 0) m(rsi, 1) m(rdx, 2) m(rcx, 3) m(r8, 4) m(r9, 5) m(r10, 7) m(rbx, 10) m(rbp, 11) m(r12, 12) m(r13, 13)      \
      m(r14, 14) m(r15, 15)
#define IN(r, i) "mov " #i "*8(%rax), %" #r ";"
#define OUT(r, i) "mov %" #r ", " #i "*8(%rax);"
/* clang-format off */
__asm__(".text\ncall:\n"
        "push %rbx; push %rbp; push %r12; push %r13; push %r14; push %r15\n"
        "mov %rsp, -8(%rcx); mov %rsi, -16(%rcx); mov %rdx, -24(%rcx); lea -32(%rcx), %rsp\n"
        "mov %rdi, %r11; mov %rdx, %rcx; mov $0xe6, %eax; xor %edx, %edx; xrstor (%rcx)\n"
        "mov %rsi, %rax\n" EACH(IN)
        "call *%r11\n"
        "pushfq; push %rax; mov 32(%rsp), %rax; pop 48(%rax); pop 72(%rax); mov %r11, 64(%rax)\n" EACH(OUT)
        "mov 8(%rsp), %rcx; mov $0xe6, %eax; xor %edx, %edx; xsave (%rcx); vzeroupper\n"
        "mov 24(%rsp), %rsp\n"
        "pop %r15; pop %r14; pop %r13; pop %r12; pop %rbp; pop %rbx; ret");
/* clang-format on */
#define REGISTERS(u) (u)->uc_mcontext.gregs
#define MODE(u) (u)->uc_mcontext.fpregs->mxcsr
#define CALLERS 0xffc1 /* an MXCSR unlike the default and the assembly's: other rounding, no denormals, one flag */
#define MODE_WANTED(cpu) (cpu & 3 ? 0x1fbf : CALLERS)
#else
enum { STATUS = 0, SCRATCH = 19, KEPT = 11, DEPTH = 16000, FRAME = 640 }; /* x0 to x18, x19 to x29, flags; vectors */
#define PAIRS(op) ".irp i,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28\n pair " op ",\\i,%(\\i+1)\n.endr\n"
#define UP_TO_15 ".irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15"
#define UP_TO_31 UP_TO_15 ",16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
#define QUADS(op) UP_TO_31 op " q\\i, [x30, #16*\\i]\n.endr\n"
#define SCALABLE(op) /* z0 to z31, and 8 KiB further p0 to p15 */                                                      \
  UP_TO_31 op " z\\i, [x30, #\\i, mul vl]\n.endr\n add x30, x30, #8192\n" UP_TO_15 "\n" op " p\\i, [x30, #\\i, mul vl]\n.endr\n"
#define KEPT_HALVES(op)                                                                                                \
  op " d8, d9, [sp, #272]\n" op " d10, d11, [sp, #288]\n" op " d12, d13, [sp, #304]\n" op " d14, d15, [sp, #320]\n"
/* clang-format off */
#define CALL(name, VECTORS)                                                                                            \
  ".p2align 2\n.globl " name "\n" name ":\n"                                                                        \
  "stp x29, x30, [sp, #-400]!\n add x30, sp, #16\n" PAIRS("stp") KEPT_HALVES("stp")                                    \
  "mov x9, sp\n stp x9, x1, [x3, #-16]\n stp x0, x2, [x3, #-32]\n sub sp, x3, #32\n"                                   \
  "mov x30, x2\n" VECTORS("ldr")                                                                                       \
  "mov x30, x1\n" PAIRS("ldp")                                                                                         \
  "ldr x30, [sp]\n blr x30\n"                                                                                          \
  "ldr x30, [sp, #24]\n" PAIRS("stp") "mrs x9, nzcv\n str x9, [x30, #240]\n"                                           \
  "ldr x30, [sp, #8]\n" VECTORS("str")                                                                                 \
  "ldr x9, [sp, #16]\n mov sp, x9\n add x30, sp, #16\n" PAIRS("ldp") KEPT_HALVES("ldp")                                \
  "ldp x29, x30, [sp], #400\n ret\n"
__asm__(".text\n.altmacro\n.macro pair op,i,j\n \\op x\\i, x\\j, [x30, #8*\\i]\n.endm\n" CALL("call", QUADS)
#ifdef __linux__
        ".arch_extension sve\n" CALL("call_sve", SCALABLE)
#endif
        ".noaltmacro");
/* clang-format on */
#ifdef __APPLE__
#define REGISTERS(u) &(u)->uc_mcontext->__ss.__x[19]
#define MODE(u) ((u)->uc_mcontext->__ss.__cpsr >> 24 & 1)
#else
#include <sys/prctl.h>
void call_sve(void *f, uint64_t *r, void *v, void *top) __asm__("call_sve");
#define REGISTERS(u) &(u)->uc_mcontext.regs[19] /* to x30, sp, pc, pstate */
#define MODE(u) ((u)->uc_mcontext.pstate >> 24 & 1)
#endif
#define MODE_WANTED(cpu) (cpu & FASTP_DIT ? 1u : 0u)
#endif

#define FAIL(...) (printf("%s, P-%d: ", field_of(x)->name, x->bits), printf(__VA_ARGS__), printf("\n"), exit(1))
#define PAINT 0xa5a5a5a5a5a5a5a5
static fastp_curve storage;
static curve *const x = (curve *)&storage;
static struct {
  __attribute__((aligned(64))) uint64_t v[1088], r[32], stack[40000];
  fastp_work work;
} now, kept;
#define OWN(i) (PAINT ^ (uint64_t)(i) << 40 ^ (i)) /* what the caller keeps in register i */
static uint64_t *m, within[33];
static void (*caller)(void *, uint64_t *, void *, void *) = call;
#ifdef __aarch64__
static int width = 2; /* words of a vector register */
#endif

static void on_fault(int signal, siginfo_t *info, void *u) {
  (void)signal, (void)info;
  memcpy(within, REGISTERS((ucontext_t *)u), 8 * (SCRATCH == 10 ? 16 : 14));
  within[31] = MODE((ucontext_t *)u);
#if defined(__aarch64__) && defined(__linux__)
  const struct fpsimd_context *saved = (void *)((ucontext_t *)u)->uc_mcontext.__reserved;
  within[32] = 0;
  for (int i = 0; i < 32; i++) within[32] |= saved->vregs[i] != 0;
#endif
#ifdef __x86_64__
  static const char none[256];
  within[32] = memcmp(((ucontext_t *)u)->uc_mcontext.fpregs->_xmm, none, sizeof none) != 0;
#endif
  mprotect(m, 8 * MEMORY, PROT_READ | PROT_WRITE);
}

static int allowed = 21504; /* bytes of stack without routines */
static int lower; /* words by which the stack begins further down */
static void watch(void *f, const void *const args[6]) {
  for (uint64_t *w = now.v; w < (uint64_t *)(&now + 1); w++) *w = PAINT;
#ifdef __x86_64__
  uint64_t parts;
  __asm__("xgetbv" : "=a"(parts) : "c"(0) : "rdx");
  for (int i = 72; i < 336; i++) now.v[i] ^= (uint64_t)i; /* no two masks are equal */
  memset(now.v + 64, 0, 64), now.v[64] = parts & 0xe6, now.v[3] = CALLERS;
#endif
  memcpy(now.r, args, 48);
  for (int i = SCRATCH; i < SCRATCH + KEPT; i++) now.r[i] = OWN(i);
#ifdef __aarch64__
  for (int i = 8; i < 16; i++) now.v[width * i] = OWN(64 + i);
#endif
#ifdef __APPLE__
  now.r[18] = 0; /* the system's */
#endif
  caller(f, now.r, now.v, now.stack + 40000 - lower);
#ifdef __APPLE__
  now.r[18] = PAINT;
#endif
  for (int i = SCRATCH; i < SCRATCH + KEPT; i++)
    if (now.r[i] != OWN(i)) FAIL("register %d is not restored", i);
#ifdef __x86_64__
  __builtin_ia32_ldmxcsr(0x1f80);
  if ((uint32_t)now.v[3] != CALLERS) FAIL("MXCSR is not restored");
#endif
#ifdef __aarch64__
  for (int i = 8; i < 16; i++)
    if (now.v[width * i] != OWN(64 + i)) FAIL("d%d is not restored", i);
#endif
  for (int i = 0; i < 40000 - (x->constants[CHOICE] ? 57344 : allowed) / 8; i++)
    if (now.stack[i] != PAINT) FAIL("the stack is used %d bytes down", 8 * (40000 - i));
}

/* Compiled code overwrites the vector registers that the build knows and a callee may change. */
static void test_painted(void) {
#if __has_attribute(zero_call_used_regs) && defined(__x86_64__)
  unsigned parts = 2; /* xmm */
#ifdef __AVX512F__
  parts = 8; /* ymm, k, zmm */
#endif
  for (unsigned part = 1; part < parts; part++) {
    unsigned size = 256, at = 160, ecx, edx;
    if (part > 1) __cpuid_count(13, part, size, at, ecx, edx);
    for (unsigned i = at / 8; now.v[64] >> part & 1 && i < (at + size) / 8; i++)
      if ((now.v[i] ^ PAINT) < 512) FAIL("vector word %u is as before", i);
  }
#elif __has_attribute(zero_call_used_regs)
  for (int i = 0; i < 32 * width; i++)
    if (i / width / 8 != 1 && i % width < 2 && now.v[i] == PAINT) FAIL("vector word %d is as before", i);
#endif
}

/* The assembly clears all registers that it may change. At its first store to the memory, which faults here, the vector
 * registers (on x86-64 xmm0 to xmm15) and those that the caller keeps are clear already; on AArch64 the order of the
 * others is not seen. All machines clear the stack where a signal has its frame. */
static void test_end(unsigned cpu) {
  uint64_t program[] = {END | 1 << 8 | 1 << 16}; /* with d unlike a */
  memcpy(m, x->constants, sizeof x->constants);
  mprotect(m, 8 * MEMORY, PROT_READ);
  watch((void *)field_of(x)->run, (const void *const[6]){program, m});
  if (within[31] != MODE_WANTED(cpu)) FAIL("mode %x within a call", (unsigned)within[31]);
  for (int i = 40000 - DEPTH / 8; i < 40000 - 128; i++)
    if (now.stack[i]) FAIL("the stack is not cleared %d bytes down", 8 * (40000 - i));
#ifdef __aarch64__
  for (uint64_t was = 1 << 24, dit; fastp_cpu() & FASTP_DIT && was < 2 << 24; was -= 1 << 24) { /* set, then clear */
    __asm__ volatile("msr s3_3_c4_c2_5, %0" ::"r"(was));
    field_of(x)->run((uint64_t[]){END}, memcpy(m, x->constants, sizeof x->constants), 0, 0, 0, 0);
    __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(dit));
    if (dit != was) FAIL("DIT is not restored");
  }
#endif
  if (!strcmp(field_of(x)->name, "portable")) {
    test_painted();
    return;
  }
  if (now.stack[40000 - (FRAME + 16384) / 8]) FAIL("less than 16 KiB are cleared below the frame");
#ifdef __aarch64__
  for (int i = 40000 - FRAME / 8; i < 40000 - (FRAME - 448) / 8; i++) /* down from the saved registers */
    if (now.stack[i]) FAIL("the frame is not cleared %d bytes down", 8 * (40000 - i));
#endif
#ifdef __x86_64__
  for (int n = 3; n > 0; n--) /* behind TIMES, behind BASE and else, at each place in a cache line; the last run is as the first */
    for (lower = 6; lower >= 0; lower -= 2) {
      int pages = n > 1 ? x->constants[CHOICE] >> 8 * (n - 2) & 255 : 0, bytes = pages < 4 ? 16384 : 4096 * pages + 256;
      program[0] = END | (uint64_t)n << 8 | 1 << 16;
      memcpy(m, x->constants, sizeof x->constants);
      mprotect(m, 8 * MEMORY, PROT_READ);
      watch((void *)field_of(x)->run, (const void *const[6]){program, m});
      for (int i = FRAME / 8 + 1; i <= (FRAME + bytes) / 8; i++)
        if (now.stack[40000 - lower - i]) FAIL("a word is left %d bytes down", 8 * i);
      if (now.stack[40000 - lower - (FRAME + bytes + 72) / 8] != PAINT) FAIL("more than %d bytes and a line are written", bytes);
    }
  lower = 0;
  for (unsigned part = 1; part < (cpu & FASTP_IFMA ? 8u : 3u); part++) { /* xmm, ymm, k, zmm; their places differ by maker */
    unsigned size = 256, at = 160, ecx, edx;
    if (part > 1) __cpuid_count(13, part, size, at, ecx, edx);
    for (unsigned i = at / 8; now.v[64] >> part & 1 && i < (at + size) / 8; i++)
      if (now.v[i]) FAIL("vector word %u is not cleared", i);
  }
  if (within[32]) FAIL("the vector registers are not cleared before the memory");
  for (int i = REG_R8; i <= REG_RDX; i++)
    if (i != REG_R14 && i != REG_R15 && within[i]) FAIL("word %d of the signal's registers is not zero", i);
  uint64_t left[SCRATCH];
  memcpy(left, now.r, sizeof left), program[0] = END;
  watch((void *)field_of(x)->run, (const void *const[6]){program, m});
  for (int i = 72; i < 104; i++)
    if (now.v[64] & 4 && now.v[i]) FAIL("a call on public data leaves the upper halves in use");
  memcpy(now.r, left, sizeof left);
  now.r[9] = 0; /* flags */
#else
  now.r[18] ^= PAINT; /* the register of the platform */
  for (int i = 0; i < 32 * width; i++)
    if (now.v[i] != (i / width / 8 == 1 && i % width == 0 ? OWN(64 + i / width) : 0)) FAIL("vector word %d is not cleared", i);
  if (within[32]) FAIL("the vector registers are not cleared before the memory");
#endif
  for (int i = 0; i < SCRATCH + KEPT; i++)
    if (i < SCRATCH && now.r[i]) FAIL("register %d is not cleared: %lx", i, (unsigned long)now.r[i]);
    else if ((uint32_t)within[i] >> 8 == (uint32_t)PAINT >> 8) FAIL("word %d of the signal's registers is not cleared", i);
}

static int sign(const fastp_curve *c, fastp_work *w, uint8_t *out, const uint8_t *d, const uint8_t *k,
                const uint8_t *digest) {
  return fastp_sign(c, w, out, d, k, digest, 64);
}

static fastp_extra extra;
static int multiply(const fastp_curve *c, fastp_work *w, uint8_t *out, const uint8_t *d, const uint8_t *point, const uint8_t *seed) {
  return fastp_multiply(c, &extra, w, out, d, point, seed);
}
static int keys8(const fastp_curve *c, fastp_work *w, uint8_t *out, const uint8_t *d) { return fastp_public_keys8(c, &extra, w, out, d); }
static int sign8(const fastp_curve *c, fastp_work *w, uint8_t *out, const uint8_t *d, const uint8_t *k, const uint8_t *digest) {
  return fastp_sign8(c, &extra, w, out, d, k, digest, 64);
}

static int control(const fastp_curve *c, fastp_work *w, uint8_t *out, const uint8_t *d) {
  int status = fastp_public_key(c, w, out, d);
  w->opaque[1000] = d[0] & 1;
  return status;
}

/* steady is watch until two runs agree. After a switch of tasks AMD's cores report cleared registers as unused: XSAVE
 * marks that in word 64, and the loader's XSAVEC skips them. */
static void steady(void *f, const void *const args[6]) {
  static uint64_t before[40000];
  watch(f, args);
  for (int n = 0; n < 9 && (!n || memcmp(before, now.stack, sizeof before)); n++) {
    memcpy(before, now.stack, sizeof before);
    watch(f, args);
  }
#ifdef __x86_64__
  now.v[64] = 0;
#endif
}

/* Calls with other secrets leave the same, but for the control. */
enum { TURNS = 8 };
static void test_calls(void) {
  static uint8_t d[8 * 66], k[8 * 66], digest[8 * 64], point[132], out[8 * 132];
  void *f[] = {(void *)fastp_public_key, (void *)fastp_ecdh, (void *)fastp_ecdh_prepared, (void *)sign, (void *)control,
      (void *)multiply, (void *)keys8, (void *)sign8};
  static fastp_peer peer;
  const void *second[] = {0, point, &peer, k, 0, point, 0, k};
  d[0] = 0, d[9] = 1;
  fastp_extend(&storage, &extra);
  fastp_public_key(&storage, &now.work, point, d);
  fastp_prepare_peer(&storage, &now.work, &peer, point, point);
  for (int i = 0; i < 8 * TURNS; i++) {
    int call = i / TURNS, complement = i % 2;
    for (size_t j = 0; j < sizeof d; j++) {
      d[j] = (uint8_t)(complement ? ~d[j] : rand());
      k[j] = (uint8_t)(complement ? ~k[j] : rand());
    }
    for (size_t j = 0; j < sizeof digest; j++) digest[j] = (uint8_t)(complement ? ~digest[j] : rand());
    for (int j = 0; j < 8 && x->bits == 521; j++) d[66 * j] &= 1, k[66 * j] &= 1;
    steady(f[call], (const void *const[6]){&storage, &now.work, out, d, second[call], second[call] == point ? point : digest});
    if ((uint32_t)now.r[STATUS]) FAIL("call %d fails", call);
#if defined(__aarch64__) && defined(__linux__) && __has_attribute(zero_call_used_regs)
    if (now.r[18] && !getenv("LD_BIND_NOT")) FAIL("call %d leaves x18", call); /* the loader uses it */
#endif
    int differs = memcmp(&now, &kept, sizeof now) != 0;
    if (i % TURNS > 1 && call != 4 && differs) FAIL("call %d leaves what depends on secrets", call);
    if (call == 4 && complement && !differs) FAIL("the control passes");
    kept = now;
  }
}

/* Batches of claims keep within the stack, also where they end in single checks: s = a + r and h = 1. */
static int batch(const fastp_curve *c, fastp_work *w, const uint8_t *claims, const int *count) {
  static fastp_room room;
  return fastp_check_claims(c, &extra, w, &room, claims, claims, (size_t)*count);
}
static void test_batches(void) {
  static uint8_t claims[90 * 6 * 66];
  int size = x->size;
  memset(claims, 0, sizeof claims);
  for (int i = 0; i < 90; i++) {
    uint8_t *to = claims + 6 * size * i;
    uint8_t a[66] = {0, (uint8_t)(1 + i)}, r[66] = {0, 0, (uint8_t)(1 + i)};
    fastp_public_key(&storage, &now.work, to, a), fastp_public_key(&storage, &now.work, to + 2 * size, r);
    to[4 * size + 1] = to[4 * size + 2] = a[1], to[6 * size - 1] = 1;
  }
  memcpy(claims + 6 * size * 8, claims, 6 * (size_t)size); /* equal teeth meet */
  allowed = 26624;
  for (int i = 0; i < 4; i++) {
    watch((void *)batch, (const void *const[6]){&storage, &now.work, claims, &(int[]){2, 8, 9, 90}[i]});
    if ((uint32_t)now.r[STATUS]) FAIL("batch %d fails", i);
  }
  allowed = 21504;
}

/* So do other seeds: for a refused point everywhere, for a prepared peer outside its tables, and for a shared secret
 * or a product outside the work area, where no word of the seed stays. */
static void test_seeds(void) {
  static uint8_t d[66] = {[9] = 1}, seed[32], point[132], out[132], none[32];
  static fastp_peer peer;
  fastp_public_key(&storage, &now.work, point, d);
  for (int i = 0; i < 20; i++) {
    for (int j = 0; j < 32; j++) seed[j] = (uint8_t)rand();
    point[9] ^= i == 4 || i == 12;
    if (i < 8) steady((void *)fastp_prepare_peer, (const void *const[6]){&storage, &now.work, &peer, point, seed});
    else steady(i < 16 ? (void *)fastp_ecdh : (void *)multiply, (const void *const[6]){&storage, &now.work, out, d, point, seed});
    if ((uint32_t)now.r[STATUS] != (i >= 4 && i < 12)) FAIL("call %d has another status", i / 4);
    for (size_t at = 0; i >= 12 && at + 8 <= sizeof now.work; at++)
      for (int j = 0; j < 4; j++) {
        uint64_t word, there;
        memcpy(&word, seed + 8 * j, 8), memcpy(&there, (char *)&now.work + at, 8);
        if (there == word || there == __builtin_bswap64(word)) FAIL("the seed stays in the work area");
      }
    if (i >= 12) kept.work = now.work;
    if (i % 4 > 1 && memcmp(&now, &kept, sizeof now)) FAIL("call %d leaves what depends on the seed", i / 4);
    if (i >= 4 && memcmp((char *)(&peer + 1) - 32, none, 32)) FAIL("a refused peer keeps its seed");
    kept = now;
  }
}

/* Under LD_BIND_NOT the loader binds every call of libc as if it were the first. It has run if the stack is used. */
static int bound(const char *name) { return getenv(name) != 0; }
static void test_loader(void) {
  int used = 0;
  watch((void *)bound, (const void *const[6]){"LD_BIND_NOT"});
  for (int i = 0; i < 40000; i++) used += now.stack[i] != PAINT;
  if (used < 40) FAIL("the loader does not bind lazily");
}

int main(int argc, char **argv) { /* with an argument: the assembly alone */
  (void)argv;
  static uint8_t room[262144];
  stack_t other = {.ss_sp = room, .ss_size = sizeof room};
  struct sigaction action = {.sa_sigaction = on_fault, .sa_flags = SA_SIGINFO | SA_ONSTACK};
  m = mmap(0, 8 * MEMORY, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  sigaltstack(&other, 0), sigaction(SIGSEGV, &action, 0), sigaction(SIGBUS, &action, 0);
#if defined(__aarch64__) && defined(__linux__)
  if (fastp_cpu() & FASTP_SVE2) caller = call_sve, width = (prctl(PR_SVE_GET_VL) & PR_SVE_VL_LEN_MASK) / 8;
#endif
  unsigned cpu[CHOICES];
  for (int i = 0, count = choices(cpu); i < count; i++)
    for (int bits = 384; bits <= 521; bits += 137) {
      fastp_init(&storage, &now.work, bits, cpu[i]);
      if (argc > 1 && !strcmp(field_of(x)->name, "portable")) continue;
      if (getenv("LD_BIND_NOT")) test_loader();
      test_end(cpu[i]);
      test_calls();
      test_batches();
      test_seeds();
    }
  puts("nothing left");
  return 0;
}
#endif
