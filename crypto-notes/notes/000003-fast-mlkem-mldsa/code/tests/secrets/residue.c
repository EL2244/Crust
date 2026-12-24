/* Checks that calls leave nothing secret-dependent on the stack or in registers, and restore callee-saved registers and
 * processor modes. Prints the stack depth of each call. */
#define REPLAY
#include <stdio.h>
#include "calls.h"
#define in api_in /* these names are variables here */
#define out api_out
#include "api.h"
#undef in
#undef out

/* trampoline runs f(r[0], ..., r[5]) on the stack that ends at top, loads the other registers from r and v, and stores them all back. */
void trampoline(void *f, uint64_t *r, void *v, void *top) __asm__("trampoline");
#ifdef __x86_64__
enum { SCRATCH = 10, KEPT = 6, MODE = 0x1fbf }; /* rdi rsi rdx rcx r8 r9 rax r10 r11 flags, rbx rbp r12 to r15; XSAVE */
#define EACH(m)                                                                                                        \
  m(rdi, 0) m(rsi, 1) m(rdx, 2) m(rcx, 3) m(r8, 4) m(r9, 5) m(r10, 7) m(rbx, 10) m(rbp, 11) m(r12, 12) m(r13, 13)      \
      m(r14, 14) m(r15, 15)
#define IN(r, i) "mov " #i "*8(%rax), %" #r ";"
#define OUT(r, i) "mov %" #r ", " #i "*8(%rax);"
__asm__(".text\ntrampoline:\n"
        "push %rbx; push %rbp; push %r12; push %r13; push %r14; push %r15\n"
        "mov %rsp, -8(%rcx); mov %rsi, -16(%rcx); mov %rdx, -24(%rcx); lea -32(%rcx), %rsp\n"
        "mov %rdi, %r11; mov %rdx, %rcx; mov $0xe6, %eax; xor %edx, %edx; xrstor (%rcx)\n"
        "mov %rsi, %rax\n" EACH(IN)
        "call *%r11\n"
        "pushfq; push %rax; mov 32(%rsp), %rax; pop 48(%rax); pop 72(%rax); mov %r11, 64(%rax)\n" EACH(OUT)
        "mov 8(%rsp), %rcx; mov $0xe6, %eax; xor %edx, %edx; xsave (%rcx); vzeroupper\n"
        "mov 24(%rsp), %rsp\n"
        "pop %r15; pop %r14; pop %r13; pop %r12; pop %rbp; pop %rbx; ret");
#else
enum { SCRATCH = 19, KEPT = 11, MODE = 0 }; /* x0 to x18, x19 to x29, flags; q0 to q31 */
#define PAIRS(op) ".irp i,0,2,4,6,8,10,12,14,16,18,20,22,24,26,28\n pair " op ",\\i,%(\\i+1)\n.endr\n"
#define QUADS(op)                                                                                                      \
  ".irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n " op                 \
  " q\\i, [x30, #16*\\i]\n.endr\n"
#define KEPT_HALVES(op)                                                                                                \
  op " d8, d9, [sp, #272]\n" op " d10, d11, [sp, #288]\n" op " d12, d13, [sp, #304]\n" op " d14, d15, [sp, #320]\n"
__asm__(".text\n.altmacro\n.macro pair op,i,j\n \\op x\\i, x\\j, [x30, #8*\\i]\n.endm\n"
        ".p2align 2\ntrampoline:\n"
        "stp x29, x30, [sp, #-400]!\n add x30, sp, #16\n" PAIRS("stp") KEPT_HALVES("stp")
        "mov x9, sp\n stp x9, x1, [x3, #-16]\n stp x0, x2, [x3, #-32]\n sub sp, x3, #32\n"
        "mov x30, x2\n" QUADS("ldr")
        "mov x30, x1\n" PAIRS("ldp")
        "msr nzcv, xzr\n ldr x30, [sp]\n blr x30\n"
        "ldr x30, [sp, #24]\n" PAIRS("stp") "mrs x9, nzcv\n str x9, [x30, #240]\n"
        "ldr x30, [sp, #8]\n" QUADS("str")
        "ldr x9, [sp, #16]\n mov sp, x9\n add x30, sp, #16\n" PAIRS("ldp") KEPT_HALVES("ldp")
        "ldp x29, x30, [sp], #400\n ret\n.noaltmacro");
#endif

#define PAINT 0xa5a5a5a5a5a5a5a5
enum { WORDS = 1 << 16 };
static struct { _Alignas(64) uint64_t v[512], r[32], stack[WORDS]; } now, first;
static _Alignas(64) uint8_t in[IN], secret[IN], out[OUT];

/* Runs a call and returns a description of any callee-saved register or mode that was not restored. */
static const char *watch(const call *c, unsigned cpu) {
  for (uint64_t *w = now.v; w < (uint64_t *)(&now + 1); w++) *w = PAINT;
  for (int i = 0; i < 512; i++) now.v[i] += (uint64_t)i; /* distinct values, to detect swapped registers */
  for (int i = 0; i < 32; i++) now.r[i] += (uint64_t)i;
  memset(out, 0, OUT);
  now.r[0] = cpu, now.r[1] = (uintptr_t)out, now.r[2] = (uintptr_t)in;
#ifdef __x86_64__
  uint64_t parts;
  __asm__("xgetbv" : "=a"(parts) : "c"(0) : "rdx");
  memset(now.v + 64, 0, 64), now.v[64] = parts & 0xe6, now.v[3] = 0x7f80; /* round toward zero */
  trampoline((void *)c->run, now.r, now.v, now.stack + WORDS);
  if (((uint32_t)now.v[3] & ~0x3fu) != 0x7f80) return "MXCSR is not restored";
#else
  uint64_t dit = 0;
#ifdef __APPLE__
  now.r[18] = 0; /* reserved by the platform */
#endif
  trampoline((void *)c->run, now.r, now.v, now.stack + WORDS);
  if (cpu & FASTPQ_DIT) __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(dit));
  if (dit) return "DIT is not restored";
  for (int i = 8; i < 16; i++)
    if (now.v[2 * i] != PAINT + 2 * (uint64_t)i) return "d8 to d15 are not restored";
#endif
  for (int i = SCRATCH; i < SCRATCH + KEPT; i++)
    if (now.r[i] != PAINT + (uint64_t)i) return "a register is not restored";
  return 0;
}

/* Verification has no secrets; only the callee-saved registers and modes are checked. */
#define VERIFY(N)                                                                                       \
  static void make_verify##N(uint8_t *in, uint8_t *secret, unsigned round) {                            \
    uint8_t sk[SK##N];                                                                                  \
    fill(in, 64, 1), fastpq_mldsa##N##_keygen(0, in + 64, sk, in), (void)secret, (void)round;           \
    fastpq_mldsa##N##_sign_mu(0, in + 64 + PK##N, sk, in, in);                                          \
  }                                                                                                     \
  static int verify##N(unsigned cpu, uint8_t *out, const uint8_t *in) {                                 \
    return fastpq_mldsa##N##_verify_mu(cpu, in + 64, in + 64 + PK##N, in) &&                            \
           fastpq_mldsa##N##_prepare_pk(cpu, (void *)(out + KEY), in + 64) &&                           \
           fastpq_mldsa##N##_verify_prepared_mu((void *)(out + KEY), in + 64 + PK##N, in);              \
  }
VERIFY(44) VERIFY(65) VERIFY(87)
static const call verifying[] = {{"mldsa44_verify", make_verify44, verify44}, {"mldsa65_verify", make_verify65, verify65},
                                 {"mldsa87_verify", make_verify87, verify87}};

/* The rare paths of the samplers, forced through the values that are made public. */
#define RARE(N) {"mldsa" #N "_keygen failing", make_seed, dsa_keygen##N}, {"mldsa" #N "_keygen_prepared failing", make_seed, dsa_keygen_prepared##N}, \
  {"mldsa" #N "_sign slow", make_sign##N, sign##N}, {"mldsa" #N "_sign_prepared slow", make_sign##N, sign_prepared##N},
static const call rare[] = {RARE(44) RARE(65) RARE(87)};
enum { RARE_CALLS = sizeof rare / sizeof *rare };

/* After signing, no word of the commitment hash or of the bytes expanded from it is on the stack; after a failed key generation the private key is zero. */
static const char *leftover(const char *name) {
  int set = name[5] == '4' ? 0 : name[5] == '6' ? 1 : 2;
  if (strstr(name, "keygen failing"))
    for (int i = 0; i < (int[]){SK44, SK65, SK87}[set]; i++)
      if (out[(int[]){PK44, PK65, PK87}[set] + i]) return "a private key is left after a failure";
  if (strncmp(name, "mldsa", 5) || !strstr(name, "sign")) return 0;
  uint64_t ball[38];
  fastpq_sha3 h;
  fastpq_shake256_init(0, &h), fastpq_sha3_absorb(&h, out, 32 + 16 * (size_t)set), fastpq_sha3_squeeze(&h, (uint8_t *)ball, 272);
  memcpy(ball + 34, out, 32);
  for (int i = 0; i < WORDS; i++)
    for (int j = 0; now.stack[i] != PAINT && j < 38; j++)
      if (now.stack[i] == ball[j]) return "the challenge is left";
  return 0;
}

/* Whether the caller-saved vector and mask registers of the target are zero. */
static inline int vectors_clear(unsigned cpu) {
#ifdef __x86_64__
  static const struct { int bit, from, to; unsigned cpu; } part[] = {{1, 20, 52, 0}, {2, 72, 104, 1}, {5, 136, 144, 2}, {6, 144, 208, 2}, {7, 208, 336, 2}};
  for (int p = 0; p < 5; p++)
    for (int i = part[p].from; cpu >= part[p].cpu && now.v[64] >> part[p].bit & 1 && i < part[p].to; i++)
      if (now.v[i]) return 0;
  return !cpu || !(now.v[64] & 0x44); /* the upper halves are not in use */
#else
  for (int i = 0; i < 64; i++)
    if ((i < 16 || i >= 32) && now.v[i]) return 0;
  return (void)cpu, 1;
#endif
}

/* The entry, exit, wipe and copy routines, called directly. */
static unsigned edges(unsigned cpu) {
  unsigned bad = 0;
#define EXPECT(c) (void)((c) || (bad = 1, printf("FAIL cpu %u: %s\n", cpu, #c)))
#if defined(FASTPQ_X86)
  int (*leave)(uint64_t, int) = !cpu ? fastpq_edge_leave_sse2 : cpu == FASTPQ_AVX2 ? fastpq_edge_leave_avx2 : fastpq_edge_leave_avx512;
  uint32_t mode = 0x3f81;
  __asm__ volatile("ldmxcsr %0" : : "m"(mode));
  uint64_t saved = fastpq_edge_enter_x86();
  __asm__ volatile("stmxcsr %0" : "=m"(mode));
  EXPECT(saved == 0x3f81 && mode == 0x1fbf);
  EXPECT(leave(saved, 77) == 77);
  __asm__ volatile("stmxcsr %0" : "=m"(mode));
  EXPECT(mode == 0x3fbf);
  leave(0x1f80, 0);
  watch(&(call){0, 0, (void *)leave}, 0x7f80);
  EXPECT(vectors_clear(cpu));
  for (int i = 0; i < 9; i++) EXPECT(now.r[i] == (i == 6 ? (uint32_t)(uintptr_t)out : 0));
  EXPECT((now.r[9] & 0x8c5) == 0x44);
#elif defined(FASTPQ_ARM)
  uint64_t dit, status = 1 << 27;
  for (uint64_t before = 0; cpu & FASTPQ_DIT && before < 4; before++) {
    uint64_t was = (before & 1) << 24;
    __asm__ volatile("msr s3_3_c4_c2_5, %0" : : "r"(was));
    uint64_t saved = before & 2 && cpu & FASTPQ_SB ? fastpq_edge_enter_dit_sb() : fastpq_edge_enter_dit();
    __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(dit));
    EXPECT(saved == was && dit == 1 << 24 && fastpq_edge_leave_dit(saved, 77) == 77);
    __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(dit));
    EXPECT(dit == was);
    fastpq_edge_leave_dit(0, 0);
  }
  if (cpu & FASTPQ_DIT) { /* a call without the flag leaves the mode alone */
    fastpq_edge_enter_dit(), shake(cpu & 255, out, in);
    __asm__ volatile("mrs %0, s3_3_c4_c2_5" : "=r"(dit));
    EXPECT(dit == 1 << 24);
    fastpq_edge_leave_dit(0, 0);
  }
  for (int with = 0; with <= !!(cpu & FASTPQ_DIT); with++) {
    __asm__ volatile("msr fpsr, %0" : : "r"(status));
    watch(&(call){0, 0, (void *)(with ? fastpq_edge_leave_dit : fastpq_edge_leave_neon)}, 0);
    __asm__ volatile("mrs %0, fpsr" : "=r"(dit));
    EXPECT(vectors_clear(cpu) && !dit && now.r[30] == 0x60000000);
    for (int i = 0; i < 18; i++) EXPECT(now.r[i] == (i ? 0 : (uint32_t)(uintptr_t)out));
  }
#endif
  void (*wipe)(void *, size_t) = fastpq_edge_wipe_portable, (*copy)(void *, const void *, size_t) = 0;
#if defined(FASTPQ_X86)
  if (cpu) wipe = cpu == FASTPQ_AVX512 ? fastpq_edge_wipe_avx512 : fastpq_edge_wipe_avx2, copy = fastpq_edge_copy_avx2;
#elif defined(FASTPQ_ARM)
  if (cpu & 255) wipe = fastpq_edge_wipe_neon, copy = fastpq_edge_copy_neon;
#endif
  for (size_t n = 32; n < 400; n++) {
    fill(in, 1024, n), memcpy(out, in, 1024);
    if (n % 64 == 0) wipe(out + 64, n), memset(in + 64, 0, n);
    if (copy) copy(out + 500, out + 532 + n % 7, n), memmove(in + 500, in + 532 + n % 7, n);
    EXPECT(!memcmp(in, out, 1024));
  }
  return bad;
}

/* The bytes that api.c clears after a call of the portable target. */
static int cleared(const char *name) {
#define DEPTH(stack, type, f, ...) if (!strcmp(name, #f)) return 1024 * (stack);
  FUNCTIONS(DEPTH)
  return 8 * WORDS;
}

int main(void) {
  unsigned list[8], n = targets(list), bad = 0;
  void *code[8];
  for (unsigned t = 0; t < n; t++) {
    bad |= edges(list[t]);
    calls[1].make(in, secret, 0), calls[1].run(list[t], out, in), code[t] = caller; /* each target must run its own code */
#if defined(FASTPQ_X86) || defined(FASTPQ_ARM)
    if (mode != (list[t] < FASTPQ_DIT ? MODE : 1u << 24)) printf("FAIL cpu %u: the mode is not set\n", list[t]), bad = 1;
#endif
    for (unsigned u = 0; u < t; u++)
      if (code[u] == code[t]) printf("FAIL cpu %u runs the code of cpu %u\n", list[t], list[u]), bad = 1;
    for (const call *c = verifying; c < verifying + 3; c++) {
      c->make(in, secret, 0), watch(c, list[t]);
      const char *wrong = watch(c, list[t]);
      if (wrong) printf("FAIL cpu %u %s: %s\n", list[t], c->name, wrong), bad = 1;
    }
  }
  for (unsigned t = 0; t < n; t++)
    for (int k = 0; k < CALLS + RARE_CALLS; k++) {
      const call *c = k < CALLS ? calls + k : rare + (k - CALLS);
      int depth = 0, stack = 0, registers = 0, from = 0, to = 0, which = 0;
      const char *wrong = 0;
      for (unsigned round = 0; round < 4 && !wrong; round++) {
        c->make(in, secret, round);
        if (round == 0) watch(c, list[t]); /* the dynamic loader resolves symbols on the first call */
        replay_round(round), refuse = k < CALLS ? 0 : strstr(c->name, "failing") ? 8 : 136;
        wrong = watch(c, list[t]);
        replay.on = refuse = 0;
        if (!wrong && round == 0) wrong = leftover(c->name);
#if defined(FASTPQ_X86) || defined(FASTPQ_ARM)
        if (!wrong && strncmp(c->name, "control", 7) && !vectors_clear(list[t] & 255)) wrong = "vector registers are not cleared";
#endif
        if (round == 0) first = now;
        if (replay.lost || (round && replay.at != replay.recorded)) wrong = "another course than the first round";
        for (int i = 0; i < WORDS; i++) {
          if (now.stack[i] != PAINT && !depth) depth = 8 * (WORDS - i);
          if (now.stack[i] != first.stack[i]) stack++, to = 8 * (WORDS - i), from = from > to ? from : to;
        }
        for (int i = 0; i < (list[t] <= FASTPQ_AVX2 ? 136 : 512); i++) /* from 136 on: AVX-512, which the C library may use */
          if (now.v[i] != first.v[i]) registers++, which = -i;
        for (int i = 0; i < 32; i++)
          if (now.r[i] != first.r[i]) registers++, which = i;
      }
      if (!wrong && depth > (strncmp(c->name, "mldsa", 5) ? 40 : 150) << 10) wrong = "deeper than fastpq.h allows";
      /* 512 bytes for the frames above and below the area that is cleared */
      if (!wrong && !(list[t] & 255) && depth > cleared(c->name) + 512) wrong = "deeper than the area that is cleared";
      for (int i = WORDS - depth / 8 + 64; !wrong && !(list[t] & 255) && cleared(c->name) < 8 * WORDS && i < WORDS - 128; i++)
        if (now.stack[i]) wrong = "the stack is not cleared as deep as it was used";
      int fine = !wrong && (!strcmp(c->name, "control_left") ? stack > 0 : !stack && !registers);
      printf("%s cpu %u %s: stack of %d bytes; words that differ: %d on it", fine ? "ok  " : "FAIL", list[t], c->name, depth, stack);
      if (stack) printf(" (%d to %d down)", to, from);
      printf(", %d in registers", registers);
      if (registers) printf(" (%s word %d)", which < 0 ? "vector" : "general", which < 0 ? -which : which);
      printf("%s%s\n", wrong ? "; " : "", wrong ? wrong : "");
      bad |= !fine;
    }
  return bad;
}
