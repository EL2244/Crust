/* CALL(f)(...) calls f with random values in the registers that carry no argument and below the stack pointer, and sets
 * kept.broken if a callee-saved register has changed. kept.wide is 1 with AVX2, 2 with AVX-512. */
struct { uint64_t saved[24], noise[24], broken, wide; void *f; } kept __asm__("kept_state");
void kept_call(void) __asm__("kept_call");
#if defined(FASTPQ_X86)
#define EACH(m) m(rbx, 0) m(rbp, 1) m(r12, 2) m(r13, 3) m(r14, 4) m(r15, 5)
#define SAVE(r, i) "mov %" #r ", 8*" #i "(%r11); mov 192+8*" #i "(%r11), %" #r ";"
#define BACK(r, i) "xor 192+8*" #i "(%r11), %" #r "; or %" #r ", 384(%r11); mov 8*" #i "(%r11), %" #r ";"
__asm__(".text\nkept_call: lea kept_state(%rip), %r11; pop 48(%r11)\n" EACH(SAVE)
        "mov $-512, %rax\n1: mov %rbx, (%rsp,%rax); add $8, %rax; jne 1b\n"
        "cmpq $1, 392(%r11); jb 3f; ja 2f\n"
        ".irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15\n vmovdqu 192+8*\\i(%r11), %ymm\\i\n.endr\n jmp 3f\n"
        "2:\n.irp i,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n vmovdqu64 192+4*\\i(%r11), %zmm\\i\n.endr\n"
        ".irp i,0,1,2,3,4,5,6,7\n kmovq 192+8*\\i(%r11), %k\\i\n.endr\n"
        "3: mov %r12, %rax; mov %r13, %r10; cmp %r14, %r15; call *400(%r11)\n"
        "lea kept_state(%rip), %r11\n" EACH(BACK) "cmpq $1, 392(%r11); jb 4f; vzeroupper\n4: jmp *48(%r11)");
#elif defined(FASTPQ_ARM)
#ifdef __APPLE__
#define STATE "adrp x16, kept_state@PAGE\n add x16, x16, kept_state@PAGEOFF\n"
#else
#define STATE "adrp x16, kept_state\n add x16, x16, :lo12:kept_state\n"
#endif
#define GENERAL ".irp i,19,20,21,22,23,24,25,26,27,28,29\n"
#define HALVES ".irp i,8,9,10,11,12,13,14,15\n"
__asm__(".text\n.p2align 2\nkept_call:\n" STATE "str x30, [x16, #64]\n"
        ".irp i,0,1,2,3,4,5,6,7,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31\n ldur q\\i, [x16, #192+\\i]\n.endr\n"
        GENERAL "str x\\i, [x16, #8*\\i-80]\n ldr x\\i, [x16, #8*\\i+112]\n.endr\n"
        HALVES "str d\\i, [x16, #8*\\i-64]\n ldr d\\i, [x16, #8*\\i+128]\n.endr\n"
        ".irp i,8,9,10,11,12,13,14,15\n ldr x\\i, [x16, #8*\\i+136]\n.endr\n"
        "sub x17, sp, #512\n1: str x19, [x17], #8\n cmp sp, x17\n b.ne 1b\n"
        "cmp x20, x21\n ldr x17, [x16, #400]\n blr x17\n" STATE "ldr x9, [x16, #384]\n"
        GENERAL "ldr x10, [x16, #8*\\i+112]\n eor x10, x10, x\\i\n orr x9, x9, x10\n ldr x\\i, [x16, #8*\\i-80]\n.endr\n"
        HALVES "ldr x10, [x16, #8*\\i+128]\n fmov x11, d\\i\n eor x10, x10, x11\n orr x9, x9, x10\n ldr d\\i, [x16, #8*\\i-64]\n.endr\n"
        "str x9, [x16, #384]\n ldr x30, [x16, #64]\n ret");
#endif

#if defined(FASTPQ_X86) || defined(FASTPQ_ARM)
static void *kept_aim(void *f) {
  static uint64_t s = 0x243f6a8885a308d3;
  for (int i = 0; i < 24; i++)
    kept.noise[i] = (s ^= s << 13, s ^= s >> 7, s ^= s << 17); /* Marsaglia's xorshift */
  kept.f = f;
  return (void *)kept_call;
}
#define CALL(f) ((__typeof__(&*(f)))kept_aim((void *)(f)))
#else
#define CALL(f) (f)
#endif
