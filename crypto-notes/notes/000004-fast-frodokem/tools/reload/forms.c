/* forms: which ways of loading a pointer let the time follow another word of the cache.
 * A loop reads the other half of a line that holds a word W, works for a while, loads a pointer from a slot
 * and uses it. With "alias" the slot and W share the cache set and the way-predictor tag; with "apart" only the set.
 * With "queue" the loop fills the store queue with W, stores the pointer to the slot as the late result of the
 * work, and loads it back.
 * A line of output has the ticks of a pass for each W, and t of the last four words against the first four. */
#define _GNU_SOURCE
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>

typedef uint64_t u64;
typedef void (*loop)(u64 *slot, u64 *word, u64 pointer);
enum { WORDS = 8, BLOCKS = 2000, PASSES = 1000 };

/* rdi the slot, rsi the word, rdx the pointer that the slot holds. */
#define READ "vmovdqu 32(%%rsi), %%ymm1;"
#define WORK ".rept 24; vpmullw 1024(%%rdx), %%ymm1, %%ymm3; vpaddw %%ymm3, %%ymm4, %%ymm4; .endr;" \
             "vmovq %%xmm4, %%r9; and $0, %%r9;"
#define WAIT "vmovq %%xmm2, %%r8; and $0, %%r8; add %%r8, %%rsi;"
#define ASM(name, text)                                                                          \
    static void name(u64 *slot, u64 *word, u64 pointer) {                                        \
        u64 n = PASSES;                                                                          \
        __asm__ volatile(text "vzeroupper" : "+c"(n), "+D"(slot), "+S"(word) : "d"(pointer)      \
                         : "rax", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "memory", "cc"); \
    }
#define FILL "vmovq (%%rsi), %%xmm1; vmovq %%xmm1, %%r11; .rept 70; mov %%r11, 1536(%%rdx); .endr;"
#define LOOP(name, form, use)                                                                    \
    ASM(name, ".p2align 6; 1:" READ WORK "add %%r9, %%rdi;" form use WAIT "dec %%rcx; jne 1b;")  \
    ASM(name##_Q, ".p2align 6; 1:" FILL WORK "add %%rdx, %%r9; xor %%r10d, %%r10d; mov %%r9, (%%rdi,%%r10);" form use WAIT "dec %%rcx; jne 1b;")

#define MOV "mov (%%rdi), %%rax;"
#define ADD "xor %%eax, %%eax; add (%%rdi), %%rax;"
#define VMOVQ "vmovq (%%rdi), %%xmm0; vmovq %%xmm0, %%rax;"
#define BROADCAST "vpbroadcastq (%%rdi), %%xmm0; vmovq %%xmm0, %%rax;"
#define EVEX "vpbroadcastq (%%rdi), %%xmm21; vmovq %%xmm21, %%rax;"
#define VMOVD "vmovd (%%rdi), %%xmm0; vmovd %%xmm0, %%eax; bts $45, %%rax;"
#define XMM "vmovdqu (%%rdi), %%xmm0; vmovq %%xmm0, %%rax;"
#define YMM "vmovdqu (%%rdi), %%ymm0; vmovq %%xmm0, %%rax;"
#define ZMM "vmovdqu64 (%%rdi), %%zmm21; vmovq %%xmm21, %%rax;"
#define FOLDED "vpxor %%xmm0, %%xmm0, %%xmm0; vpor (%%rdi), %%ymm0, %%ymm0; vmovq %%xmm0, %%rax;"
/* The pointer plus 61 times the low bit of what is loaded. */
#define BIT "and $1, %%eax; imul $61, %%rax; add %%rdx, %%rax;"
#define SIGNS "vmovdqu (%%rdi), %%ymm0; vpsllw $7, %%ymm0, %%ymm0; vpmovmskb %%ymm0, %%eax;" BIT
#define MASK "vmovdqu64 (%%rdi), %%zmm21; vpsllw $7, %%zmm21, %%zmm21; vpmovb2m %%zmm21, %%k1; kmovq %%k1, %%rax;" BIT
#define PERMUTE "vmovdqa64 (%%rdi), %%zmm21; vpermb 3072(%%rdx), %%zmm21, %%zmm21; vpmovb2m %%zmm21, %%k1; kmovq %%k1, %%rax; popcnt %%rax, %%rax;" BIT
#define FENCED MOV "lfence;"
#define ADD_FENCED ADD "lfence;"

#define TWELVE(text) "vpxor %%xmm2, %%xmm2, %%xmm2; .set o, 0; .rept 12;" text ".set o, o + 32; .endr;"
#define CHAIN TWELVE("vpxor o(%%rax), %%ymm2, %%ymm2;")
#define BESIDE TWELVE("vmovdqu o(%%rax), %%ymm5; vpxor o(%%rdx), %%ymm2, %%ymm2;")
#define WORDS8 TWELVE("mov o(%%rax), %%r10; vpxor o(%%rdx), %%ymm2, %%ymm2;")
#define STORES TWELVE("vmovdqu %%ymm5, o(%%rax); vpxor 2048+o(%%rdx), %%ymm2, %%ymm2;")
#define JUMP "cmp %%rdx, %%rax; jne 2f;" TWELVE("vpxor o(%%rdx), %%ymm2, %%ymm2;") "2:"
#define ROW(f) LOOP(f##_CHAIN, f, CHAIN) LOOP(f##_BESIDE, f, BESIDE) LOOP(f##_WORDS8, f, WORDS8) \
    LOOP(f##_STORES, f, STORES) LOOP(f##_JUMP, f, JUMP)
ROW(MOV) ROW(ADD) ROW(VMOVQ) ROW(BROADCAST) ROW(EVEX) ROW(FENCED) ROW(ADD_FENCED)
ROW(VMOVD) ROW(XMM) ROW(YMM) ROW(ZMM) ROW(FOLDED) ROW(SIGNS) ROW(MASK) ROW(PERMUTE)

/* The slot holds the return address, and 70 stores push it out of the store queue. */
ASM(returns, "mov %%rsp, %%r11; lea 8(%%rdi), %%rsp; .p2align 6; 1: call 3f;" TWELVE("vpxor o(%%rdx), %%ymm2, %%ymm2;") WAIT
    "dec %%rcx; jne 1b; jmp 4f; 3: .rept 70; movq $0, 1536(%%rdx); .endr;" READ WORK
    "add %%r9, %%rsp; ret; 4: mov %%r11, %%rsp; mov %%rdx, (%%rdi);")
/* The slot holds the target of a call. */
ASM(calls, "lea 3f(%%rip), %%rax; mov %%rax, (%%rdi); mfence; sub $128, %%rsp; .p2align 6; 1:" READ WORK
    "add %%r9, %%rdi; call *(%%rdi);" TWELVE("vpxor o(%%rdx), %%ymm2, %%ymm2;") WAIT
    "dec %%rcx; jne 1b; jmp 4f; 3: ret; 4: add $128, %%rsp; mov %%rdx, (%%rdi);")

#define USE(f, name, use, evex) {name, use, f, f##_Q, evex}
#define CASE(f, name, evex)                                                                       \
    USE(f##_CHAIN, name, "chain of loads", evex), USE(f##_BESIDE, name, "loads beside", evex),    \
    USE(f##_WORDS8, name, "8-byte loads", evex), USE(f##_STORES, name, "stores", evex), USE(f##_JUMP, name, "jump", evex)
static const struct { const char *form, *use; loop run, queue; int evex; } CASES[] = {
    CASE(MOV, "mov", 0), CASE(ADD, "add", 0), CASE(VMOVQ, "vmovq, vmovq", 0), CASE(BROADCAST, "vpbroadcastq, vmovq", 0),
    CASE(EVEX, "the same, EVEX", 1), CASE(FENCED, "mov, lfence", 0), CASE(ADD_FENCED, "add, lfence", 0),
    CASE(VMOVD, "vmovd, vmovd", 0),
    CASE(XMM, "16 bytes, vmovq", 0), CASE(YMM, "32 bytes, vmovq", 0), CASE(ZMM, "64 bytes, vmovq", 1),
    CASE(FOLDED, "vpor 32, vmovq", 0), CASE(SIGNS, "32, vpmovmskb", 0), CASE(MASK, "64, vpmovb2m, kmovq", 1),
    CASE(PERMUTE, "64, vpermb, popcnt", 1),
    {"ret", "return", returns, 0, 0}, {"call *", "call", calls, 0, 0}};

static u64 ticks(void) {
    unsigned low, high;
    __asm__ volatile("lfence; rdtsc; lfence" : "=a"(low), "=d"(high));
    return (u64)high << 32 | low;
}

static char *map(u64 address, u64 pages) {
    char *p = mmap((void *)address, 4096 * pages, PROT_READ | PROT_WRITE,
                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_POPULATE, -1, 0);
    if (p != (void *)address) perror("mmap"), exit(1);
    return p;
}

static int order(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }

int main(void) {
    const u64 base = 1ul << 45;
    u64 *slot = (u64 *)(map(base - 4096, 2) + 4096 + 64), pointer = (u64)map(base + 0x123000, 2) + 512;
    u64 *places[] = {(u64 *)(map(base + (1ul << 28), 1) + 64), (u64 *)(map(base + (1ul << 16), 1) + 64)};
    /* Multiples of 64, then words at which an access crosses a line: mapped, zero page, not mapped, not canonical. */
    const u64 words[WORDS] = {pointer, 0, 1ul << 44, 1ul << 63, pointer + 61, 61, (1ul << 44) + 61, (1ul << 63) + 61};
    static double time[WORDS][BLOCKS], difference[BLOCKS];
    u64 state = ticks() | 1;
    *slot = pointer;
    ((char *)pointer)[3072 + 61] = -1;
    for (int mode = 0; mode < 3; mode++)
        for (unsigned c = 0; c < sizeof CASES / sizeof *CASES; c++) {
            loop run = mode == 2 ? CASES[c].queue : CASES[c].run;
            u64 *place = places[mode > 0];
            if (!run || (CASES[c].evex && !__builtin_cpu_supports("avx512vbmi"))) continue;
            int turn[WORDS] = {0, 1, 2, 3, 4, 5, 6, 7};
            for (int b = 0; b < BLOCKS; b++) {
                u64 now[WORDS], took[WORDS];
                for (int i = WORDS - 1; i >= 0; i--) {
                    state ^= state << 13, state ^= state >> 7, state ^= state << 17;
                    int j = state % (i + 1), w = turn[j];
                    turn[j] = turn[i], turn[i] = w, now[i] = words[w];
                }
                /* No branch or address in this loop depends on the word's number. */
                for (int i = 0; i < WORDS; i++) {
                    *place = now[i];
                    run(slot, place, pointer);
                    u64 start = ticks();
                    run(slot, place, pointer);
                    took[i] = ticks() - start;
                }
                difference[b] = 0;
                for (int i = 0; i < WORDS; i++) {
                    time[turn[i]][b] = (double)took[i] / PASSES;
                    difference[b] += time[turn[i]][b] * (turn[i] < WORDS / 2 ? -1 : 1);
                }
            }
            printf("%s %-20s %-15s", (const char *[]){"alias", "apart", "queue"}[mode], CASES[c].form, CASES[c].use);
            for (int w = 0; w < WORDS; w++) {
                double sum = 0;
                qsort(time[w], BLOCKS, sizeof(double), order);
                for (int b = BLOCKS / 10; b < 6 * BLOCKS / 10; b++) sum += time[w][b];
                printf(" %7.3f", sum / (BLOCKS / 2));
            }
            /* The sign test. */
            int up = 0, down = 0;
            for (int b = 0; b < BLOCKS; b++) up += difference[b] > 1e-9, down += difference[b] < -1e-9;
            printf("  t %6.1f\n", (up - down) / sqrt(up + down + 1e-9));
        }
}
