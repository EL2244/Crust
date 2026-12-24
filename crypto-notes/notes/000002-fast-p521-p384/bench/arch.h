/* arch.h: everything in bench.c that depends on the processor architecture. */
#include <stdint.h>

#if defined(__x86_64__)
#include <cpuid.h>
#include <x86intrin.h>

static inline uint64_t counter(void) { return __rdtsc(); } /* fixed rate, not serialising */
static inline uint64_t now(void)
{
    uint32_t lo, hi;
    __asm__ volatile("lfence; rdtsc; lfence" : "=a"(lo), "=d"(hi)::"memory");
    return (uint64_t)hi << 32 | lo;
}
/* 80 n dependent additions of one cycle each.  Register operands: some cores fold immediates. */
static __attribute__((noinline)) void chain(uint64_t n)
{
    uint64_t a = 1, b = 3;
    __asm__ volatile(".p2align 6; 1: .rept 80; add %2, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n) : "r"(b));
}
/* n independent slow chains, 160 instructions apart. */
static __attribute__((noinline)) void window(uint64_t n)
{
    double x = 1.2345e200, t;
    __asm__ volatile(".p2align 6; 1: movsd %2, %1; .rept 8; sqrtsd %1, %1; .endr;"
                     ".rept 150; nop; .endr; dec %0; jnz 1b" : "+r"(n), "=&x"(t) : "m"(x));
}
/* 60000 cycles by other means than chain(): 20000 dependent multiplications of three cycles. */
static inline void control(void)
{
    uint64_t a = 3, n = 500;
    __asm__ volatile(".p2align 6; 1: .rept 40; imul %0, %0; .endr; dec %1; jnz 1b" : "+r"(a), "+r"(n));
}
static inline void after_call(void) { __asm__ volatile("vzeroupper"); } /* not timed; needs AVX */
static inline void jump_through_code(void) { __asm__ volatile(".rept 2048; jmp 1f; .p2align 6; 1:; .endr"); }
static inline void flush_line(char *p) { __asm__ volatile("clflushopt %0" : "+m"(*p)); }
static inline void flush_done(void) { _mm_mfence(); }
#define PERF_CONFIG1 0
static inline int pmc_readable(uint32_t index) { return index != 0; }
static inline uint64_t read_pmc(uint32_t index) { return __rdpmc(index); }
/* AMD's RDPRU reads APERF, the cycles of this core in any mode, without help from the kernel. */
static inline int all_cycles_readable(void)
{
    unsigned a, b, c, d;
    return __get_cpuid(0x80000008, &a, &b, &c, &d) && b >> 4 & 1;
}
static inline uint64_t all_cycles(void)
{
    uint32_t lo, hi;
    __asm__ volatile(".byte 0x0f, 0x01, 0xfd" : "=a"(lo), "=d"(hi) : "c"(1) : "cc", "memory");
    return (uint64_t)hi << 32 | lo;
}
static inline const char *virtual_machine(void)
{
    unsigned a, b, c, d;
    __cpuid(1, a, b, c, d);
    return c >> 31 ? "yes" : "no";
}

#elif defined(__aarch64__)

static inline uint64_t counter(void)
{
    uint64_t t;
    __asm__ volatile("mrs %0, cntvct_el0" : "=r"(t));
    return t;
}
static inline uint64_t now(void)
{
    uint64_t t;
    __asm__ volatile("isb\nmrs %0, cntvct_el0\nisb" : "=r"(t)::"memory");
    return t;
}
static __attribute__((noinline)) void chain(uint64_t n)
{
    uint64_t a = 1, b = 3;
    __asm__ volatile(".p2align 6\n1: .rept 80\nadd %0, %0, %2\n.endr\nsubs %1, %1, 1\nb.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc");
}
static __attribute__((noinline)) void window(uint64_t n)
{
    double x = 1.2345e200, t;
    __asm__ volatile(".p2align 6\n1: ldr %d1, %2\n.rept 8\nfsqrt %d1, %d1\n.endr\n"
                     ".rept 150\nnop\n.endr\nsubs %0, %0, 1\nb.ne 1b" : "+r"(n), "=&w"(t) : "m"(x) : "cc");
}
/* The latency of a multiplication differs between Arm cores; exclusive-or takes one cycle. */
static inline void control(void)
{
    uint64_t a = 3, b = 5, n = 500;
    __asm__ volatile(".p2align 6\n1: .rept 120\neor %0, %0, %2\n.endr\nsubs %1, %1, 1\nb.ne 1b" : "+r"(a), "+r"(n) : "r"(b) : "cc");
}
static inline void after_call(void) {}
static inline void jump_through_code(void) { __asm__ volatile(".rept 2048\nb 1f\n.p2align 6\n1:\n.endr"); }
static inline void flush_line(char *p) { __asm__ volatile("dc civac, %0" ::"r"(p) : "memory"); }
static inline void flush_done(void) { __asm__ volatile("dsb ish" ::: "memory"); }
#define PERF_CONFIG1 3 /* 64 bits, readable from user space (sysctl kernel.perf_user_access=1) */
static inline int pmc_readable(uint32_t index) { return index == 32; } /* the dedicated cycle counter */
static inline uint64_t read_pmc(uint32_t index)
{
    uint64_t c;
    __asm__ volatile("isb\nmrs %0, pmccntr_el0" : "=r"(c));
    return (void)index, c;
}
static inline int all_cycles_readable(void) { return 0; }
static inline uint64_t all_cycles(void) { return 0; }
static inline const char *virtual_machine(void) { return "unknown"; }

#else
#error "bench supports x86-64 and aarch64 only"
#endif
