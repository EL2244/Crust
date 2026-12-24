/* What the callbacks of the shell give back (-DSET=..; shell.c is included). Each is called with junk in all registers.
   held: the registers that the model of calls keeps (Machine.Target.held), which both have to give back, as they do their arguments in memory
   and the processor's mode. reply gives back no other register. With -DCONTROL=1 more have to come back: x18 and all of v8 to v15, or r10. */
#include "shell.c"
#include <stdio.h>
#ifndef CONTROL
#define CONTROL 0
#endif
/* Words 0 to 31: general registers; from 32 on: vector registers, two words each. around loads in, calls f and stores out. */
void around(const uint64_t *in, uint64_t *out, void *f);
#ifdef __aarch64__
#define V ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n"
#define X ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29\n"
#define HOST(x) ".irp n,19,20,21,22,23,24,25,26,27,28,29,30\n" x " x\\n,[sp,8*\\n-152]\n .endr\n .irp n,8,9,10,11,12,13,14,15\n" x " d\\n,[sp,8*\\n+32]\n .endr\n"
__asm__(".text\naround: sub sp,sp,176\n" HOST("str") "stp x1,x2,[sp,160]\n mov x30,x0\n" V "ldr q\\n,[x30,256+16*\\n]\n .endr\n" X "ldr x\\n,[x30,8*\\n]\n .endr\n"
        "ldr x30,[sp,168]\n blr x30\n ldr x30,[sp,160]\n" V "str q\\n,[x30,256+16*\\n]\n .endr\n" X "str x\\n,[x30,8*\\n]\n .endr\n" HOST("ldr") "add sp,sp,176\n ret");
static uint64_t mode(void) { uint64_t m = 0, f;      /* DIT and FPCR */
  if (getauxval(AT_HWCAP) >> 24 & 1) __asm__ __volatile__("mrs %0, s3_3_c4_c2_5" : "=r"(m));
  __asm__ __volatile__("mrs %0, fpcr" : "=r"(f)); return m << 32 | f; }
static const int arg[] = {0, 1, 2, 3, 4};
static int used(int r) { return r >= 32 || r < 30; }
static int held(int r) { return r < 32 ? r >= 19 - CONTROL : (CONTROL || r % 2 == 0) && r / 16 == 3; }      /* x19 to x29, the lower halves of v8 to v15 */
#else
#define V ".irp n,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n"
#define X(x) ".set k,0\n .irp r,rax,rcx,rdx,rbx,,rbp,rsi,rdi,r8,r9,r10,,r12,r13,r14,r15\n .ifnb \\r\n" x "\n .endif\n .set k,k+8\n .endr\n"
__asm__(".text\naround: .irp r,rbx,rbp,r12,r13,r14,r15,rsi,rdx,rdx\n push %\\r\n .endr\n mov %rdi,%r11\n" V "movdqu 256+16*\\n(%r11),%xmm\\n\n .endr\n" X("mov k(%r11),%\\r")
        "mov 88(%r11),%r11\n call *(%rsp)\n xchg 16(%rsp),%r11\n" V "movdqu %xmm\\n,256+16*\\n(%r11)\n .endr\n" X("mov %\\r,k(%r11)") "pop %rdx\n pop %rdx\n pop 88(%r11)\n .irp r,r15,r14,r13,r12,rbp,rbx\n pop %\\r\n .endr\n ret");
static uint64_t mode(void) { uint32_t m; __asm__ __volatile__("stmxcsr %0" : "=m"(m)); return m; }
static const int arg[] = {7, 6, 2, 1, 8};
static int used(int r) { return r < 32 ? r < 16 && r != 4 : r < 64; }
static int held(int r) { return r == 3 || r == 5 || (r >= 12 && r < 16) || (CONTROL && r == 10); }           /* rbx, rbp, r12 to r15 */
#endif

int main(void) {
  static uint8_t a[SIG], b[SK], c[SIG], d[SK]; uint64_t in[96], out[96], x = 88172645463325252ull; int lost = 0, more = 0, kept = 0;
  guard g; if (!enter(&g)) return 1;
  uint64_t m = mode();
  for (int t = 0; t < 300; t++) {
    sink k = {c, d, SIG, SK, 0};
    const uint64_t v[] = {(uint64_t)&k, (uint64_t)a, SIG - t % 3 / 2, (uint64_t)b, SK};      /* reveal, reply, reply of another length */
    for (int r = 0; r < 96; r++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; in[r] = x; }
    for (int j = 0; j < 5; j++) in[arg[j]] = v[j];
    memset(a, t, SIG); memset(b, t, SK);
    around(in, out, t % 3 ? (void *)reply : (void *)reveal);
    lost += k.ok != (t % 3 == 1) || mode() != m || a[0] != (uint8_t)t || memcmp(a, a + 1, SIG - 1) || b[0] != (uint8_t)t || memcmp(b, b + 1, SK - 1);
    for (int r = 0; r < 96; r++) if (used(r)) { kept += held(r) && !t; lost += held(r) && in[r] != out[r]; more += t % 3 && !held(r) && in[r] == out[r]; }
  }
  end(&g);
  printf("%d callbacks: %d registers besides sp, arguments and mode have to come back; %d did not, %d other registers did after reply; %s\n", SET, kept, lost, more, lost || more ? "FAILED" : "passed");
  return lost || more;
}
