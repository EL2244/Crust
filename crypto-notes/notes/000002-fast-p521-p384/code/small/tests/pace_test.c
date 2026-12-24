/* PACE changes no result, so its effects are counted in single steps (x86-64, Linux): fences, instructions on 512 bits,
 * and the lines of code that are asked for ahead. */
#define _GNU_SOURCE
#include "oracle.h"
#if defined(FASTP_X86) && defined(__linux__)
#include <signal.h>
#include <ucontext.h>

static int fences, wide, asks, misses;
static uintptr_t asked[4096];

static void on_step(int signal, siginfo_t *info, void *context) {
  const greg_t *r = ((ucontext_t *)context)->uc_mcontext.gregs;
  const uint8_t *i = (const uint8_t *)r[REG_RIP];
  (void)signal, (void)info;
  if (!memcmp(i, "\x0f\xae\xe8", 3)) fences++;
  if (i[0] == 0x62 && (i[3] >> 5 & 3) == 2) wide++;
  if (!memcmp(i, "\x0f\x18", 2) && (i[2] & 7) == 0) { /* prefetcht0 or prefetcht1 at rax */
    if (asks < 4096) asked[asks++] = ((uintptr_t)r[REG_RAX] + (i[2] & 64 ? i[3] : 0)) / 64;
  } else if (fences == 1 && memcmp(i, "\x0f\xae\xe8", 3)) { /* between the fences of entry and exit */
    int found = 0;
    for (int j = 0; j < asks; j++) found |= asked[j] == (uintptr_t)i / 64;
    misses += !found;
  }
}

static uint64_t behind = END;
static void count(uint64_t pace, uint64_t instruction) {
  uint64_t program[] = {instruction, behind, END};
  m.w[PACE] = pace;
  fences = wide = asks = misses = 0;
  __asm__ volatile("sub $128, %%rsp; pushf; orw $256, (%%rsp); popf; add $128, %%rsp" : : : "cc", "memory");
  field_of(c)->run(program, m.w, c->store + c->base[1], 0, 0, 0);
  __asm__ volatile("sub $128, %%rsp; pushf; andw $~256, (%%rsp); popf; add $128, %%rsp" : : : "cc", "memory");
  fences -= 2;
}

static void test(int steps) {
  int ifma = !strcmp(field_of(c)->name, "ifma");
  static char done[16];
  (void)steps;
  if (c->field < KIND_MULX || done[c->field]++) return;
  sigaction(SIGTRAP, &(struct sigaction){.sa_sigaction = on_step, .sa_flags = SA_SIGINFO}, 0);
  memset(m.w + FIELD_AT, 0, 8 * (MEMORY - FIELD_AT));
  const uint64_t paces[] = {0, PACED | WIDE | COLD | SPACED, PACED, WIDE | COLD, COLD, SPACED};
  for (int i = 0; i < (ifma ? 6 : 2); i++) {
    uint64_t pace = paces[i];
    int paced = ifma && pace & PACED, eight = ifma && pace & WIDE, spaced = ifma && pace & SPACED;
    count(pace, op(MUL, 7, at(0), at(16), at(32)));
    if (fences != 2 * paced || wide) FAIL("MUL of 7 under PACE %d", (int)pace);
    count(pace, op(MUL, 16, at(0), at(16), at(32)));
    if (fences != (eight ? 2 : 4) * paced || !wide != !eight) FAIL("MUL of 16 under PACE %d", (int)pace);
    if (!asks != !(pace & COLD) || (asks && !paced && misses > 1)) FAIL("the code of MUL under PACE %d", (int)pace);
    for (int n = 4; n <= 8; n += 4) { /* eight at a time, and only then, in 512 bits */
      const uint64_t others[] = {op(ADD, n, at(0), at(16), at(32)), op(MOV, n, at(0), at(16), 0), op(SQR, n, at(0), at(16), 0),
          op(SCAN, n, at(0), at(16), 0), op(CHORD, n, at(0), at(16), at(32))};
      for (int k = 0; k < (knows(field_of(c), CHORD) ? 5 : 4); k++) {
        behind = k == 3 ? (uint64_t)32 << 32 : k == 4 ? op(0, 0, at(64), at(80), at(96)) | (uint64_t)at(48) : END;
        count(pace, others[k]);
        if (!wide != !(eight && n == 8) || fences != paced * (k == 2 ? 1 : k == 4 ? 4 : 0) * (eight ? 1 : n / 4))
          FAIL("instruction %d on %d elements under PACE %d", k, n, (int)pace);
      }
      behind = END;
    }
    count(pace, op(TWICE, 5, at(0), 0, 0));
    int chain = eight && !(pace & SPACED); /* gen/chain.go */
    if (chain ? fences != 1 || !wide : fences != 10 * paced + (c->bits == 521 ? 2 : 5) * spaced || wide) FAIL("TWICE under PACE %d", (int)pace);
    count(pace, op(STEP, 1, at(0), at(40), at(48)));
    if (fences != 5 * paced || wide) FAIL("STEP under PACE %d", (int)pace);
    count(pace, op(STEP, 16, at(0), at(40), at(60)));
    if (chain ? fences != 1 || !wide : fences != 80 * paced || wide) FAIL("a long STEP under PACE %d", (int)pace);
    count(pace, op(INVERT, c->limbs, SLOT * T2 | 1 << 11, SLOT * ONE, SLOT * P));
    if (fences || wide || (asks && misses > 1)) FAIL("INVERT under PACE %d", (int)pace);
    for (int i = 0; i < 4; i++) {
      int zen5 = eight && !spaced, paired = i % 2 * PAIRED | i / 2 * WIDE_PAIR;
      behind = op(INVERT, c->limbs, SLOT * T3 | 1 << 11, SLOT * ONE, SLOT * N);
      count(pace | paired, op(INVERT, c->limbs, SLOT * T2 | 1 << 11, SLOT * ONE, SLOT * P));
      behind = END;
      if (fences || !wide != !(ifma && i == 3) || (asks && misses > 1 && !(zen5 && i == 1))) FAIL("two INVERTs under PACE %d", (int)pace | paired);
    }
  }
}
#else
static void test(int steps) { (void)steps, puts("SKIPPED: PACE"); }
#endif
