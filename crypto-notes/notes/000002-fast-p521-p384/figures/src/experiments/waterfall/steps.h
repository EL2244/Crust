/* steps.h: counts the mulx instructions that a function executes, by single steps: all of them, those that square their factor,
 * and both again from the first visit of one address to the first visit of another. */
#include <signal.h>
#include <ucontext.h>

static struct { long all, squares, all_within, squares_within; } seen;
static const void *from, *to;
static int within, high = -1, low;
static uint64_t factor;

static void step(int s, siginfo_t *info, void *u)
{
    static const int reg[16] = {REG_RAX, REG_RCX, REG_RDX, REG_RBX, REG_RSP, REG_RBP, REG_RSI, REG_RDI,
                                REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15};
    greg_t *r = ((ucontext_t *)u)->uc_mcontext.gregs;
    const uint8_t *ip = (const uint8_t *)r[REG_RIP];
    (void)s, (void)info;
    if (high >= 0) { /* the instruction before was a mulx */
        int square = ((unsigned __int128)(uint64_t)r[high] << 64 | (uint64_t)r[low]) == (unsigned __int128)factor * factor && factor;
        seen.all++, seen.squares += square, seen.all_within += within == 1, seen.squares_within += square && within == 1;
        high = -1;
    }
    within += ip == (within ? to : from);
    if (ip[0] == 0xc4 && (ip[1] & 31) == 2 && (ip[2] & 0x87) == 0x83 && ip[3] == 0xf6)
        high = reg[(ip[4] >> 3 & 7) | (~ip[1] >> 4 & 8)], low = reg[~ip[2] >> 3 & 15], factor = r[REG_RDX];
}

static void count(const char *name, void (*f)(void), const void *a, const void *b)
{
    static char stack[1 << 16];
    stack_t st = {.ss_sp = stack, .ss_size = sizeof stack};
    struct sigaction sa = {.sa_sigaction = step, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigaltstack(&st, NULL), sigaction(SIGTRAP, &sa, NULL);
    memset(&seen, 0, sizeof seen), from = a, to = b, within = 0;
    __asm__ volatile("add $-128, %%rsp; pushf; orl $256, (%%rsp); popf; sub $-128, %%rsp" ::: "memory", "cc");
    f();
    __asm__ volatile("add $-128, %%rsp; pushf; andl $-257, (%%rsp); popf; sub $-128, %%rsp" ::: "memory", "cc");
    printf("%s,%ld,%ld,%ld,%ld\n", name, seen.all, seen.squares, seen.all_within, seen.squares_within);
}
