/* What the portable machines (words.h) share. */
#include "machine.h"
#include "fastp.h"
#include <string.h>

/* four returns the digits of 2k − n for the teeth lo to top in the columns j to j + 3, 16 bits each: an index, and
 * below it 1 to negate. The signs are the bits of u = k + offset (chapter 5). The top bit of each is set, see digit. */
static uint64_t four(const uint64_t *u, int columns, int lo, int top, int j) {
  uint64_t high = (uint64_t)1 << (top - lo), signs = 0, digits = 0x8000800080008000;
  for (int v = top; v >= lo; v--) {
    int place = columns * v + j;
    uint64_t tooth = u[place / 64] >> place % 64 | u[place / 64 + (place < 512)] << 1 << (63 - place % 64);
    /* u has nine words; the product moves bit i of the low four to bit 16i */
    signs = signs << 1 | ((tooth & 15) * 0x200040008001 & 0x1000100010001);
  }
  for (int k = 0; k < 4; k++, signs >>= 16) {
    /* the top tooth is negative: complement the index and negate */
    uint64_t minus = opaque(((signs & high) - 1) >> 63);
    digits |= (((signs ^ -minus) & (high - 1)) << 1 | minus) << 16 * k;
  }
  return digits;
}

/* Digits lie four in a word. Those behind the last in its word are lost, so that nothing unwritten is read. */
void fastp_digits(uint64_t *w, int d, const uint64_t *u, int columns, int lo, int top) {
  uint64_t x = 0;
  for (int j = 0; j < columns; j++, d++, x >>= 16) {
    if (j % 4 == 0) x = four(u, columns, lo, top, j);
    w[d / 4] = (d % 4 ? w[d / 4] & ~(uint64_t)0 >> (64 - d % 4 * 16) : 0) | (x & 65535) << d % 4 * 16;
  }
}

uint64_t fastp_check(uint64_t ok, const uint64_t *a, const uint64_t *m) { return ok & opaque(-fastp_in_range(a, m)); }
void fastp_store(uint8_t *out, const uint64_t *a, int n, uint64_t ok) {
  for (int i = 0; i < n; i++) out[n - 1 - i] = (uint8_t)(a[i / 8] >> i % 8 * 8 & ok);
}

static void wipe(void *p, size_t n) {
  memset(p, 0, n);
  __asm__("" : : "r"(p) : "memory");
}

/* What compiled code leaves on the stack and in registers is cleared by a best effort (chapter 13):
 * the registers first, then 16 KiB, which hold the frames of run and of a signal below them. */
#if __has_attribute(zero_call_used_regs) /* gcc 11, clang 15 */
#if defined(__mips__) || (defined(__powerpc__) && (__GNUC__ < 12 || !defined(__VSX__))) /* these refuse "all" */
__attribute__((zero_call_used_regs("all-gpr")))
#else
__attribute__((zero_call_used_regs("all")))
#endif
#endif
static __attribute__((noinline)) void clear_registers(void) {
#ifdef __AVX512F__ /* the attribute skips xmm16 to 31 */
#define Z(i) __asm__ volatile("vmovd %0, %%xmm" #i : : "r"(0) : "xmm" #i);
  Z(16) Z(17) Z(18) Z(19) Z(20) Z(21) Z(22) Z(23) Z(24) Z(25) Z(26) Z(27) Z(28) Z(29) Z(30) Z(31)
#define K(i) __asm__ volatile("kxorw %%k0, %%k0, %%k" #i : : : "k" #i);
  K(0) K(1) K(2) K(3) K(4) K(5) K(6) K(7)
#endif
  __asm__("");
}
/* In steps downwards, so that no guard page is skipped. */
static __attribute__((noinline, no_sanitize_address)) void burn(void) {
  char *last = 0;
  for (int i = 0; i < 8; i++) {
    char *p = __builtin_alloca(opaque(2048)); /* a constant size would make one frame of them */
    __asm__("" : "+r"(p)); /* the gaps between the pieces are cleared too */
    wipe(p, last ? (uintptr_t)last - (uintptr_t)p : 2048);
    last = p;
  }
}

/* Compiled code copies tables and seeds, and may leave a word of them in x18, which the AArch64 assembly does not
 * touch. A signal during END would save it below the cleared stack, so each run begins with this call. The compiler
 * leaves x18 alone where it is the platform's. */
#if defined(__aarch64__) && __has_attribute(zero_call_used_regs)
__attribute__((noinline, zero_call_used_regs("all-gpr")))
void fastp_clear_x18(void) { __asm__(""); }
#endif

#ifdef __aarch64__
/* PSTATE.DIT for a run, with a barrier behind the write on every path (chapter 13). The words are msr dit, #1 and sb.
 * enter returns the old value, or 1, which DIT never reads as, if there is nothing to restore. */
uint64_t fastp_enter(uint64_t cpu) {
  uint64_t was = 1;
  if (cpu & FASTP_DIT) __asm__ volatile("mrs %0, s3_3_c4_c2_5\n\t.inst 0xd503415f" : "=r"(was)::"memory");
  if (cpu & FASTP_SB) __asm__ volatile(".inst 0xd50330ff" ::: "memory");
  else __asm__ volatile("dsb nsh\n\tisb" ::: "memory");
  return was;
}
static void leave(uint64_t was) {
  if (was != 1) __asm__ volatile("msr s3_3_c4_c2_5, %0" ::"r"(was) : "memory");
}
#else
uint64_t fastp_enter(uint64_t cpu) { return cpu; }
static void leave(uint64_t was) { (void)was; }
#endif

void fastp_leave(uint64_t was, uint64_t *memory, int clear) {
  if (clear) {
    clear_registers();
    wipe(memory, 8 * FIELD_AT);
    burn();
  }
  leave(was);
}
