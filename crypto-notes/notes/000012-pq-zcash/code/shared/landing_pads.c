// Calls every AArch64 routine through a pointer while branch target identification is enforced on its pages.
// As a control, a call that lands one instruction behind the entry has to stop the process. Built by landing_pads.py.
#include <signal.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

typedef long routine(long, long, long, long, long, long, long, long, long, long);
routine b3_half, b3_full, b3_fifteen, fft_pass1, fft_pass2, fft_pass3, fft_bottom, fft_bottom_twice, fft_bottom_hash,
    fft_bottom_twice_hash, keccak4, keccak4_12, b3vN, b3vA, b3vB, kec1;
extern char guarded[], unguarded[];
static long memory[8][4096] __attribute__((aligned(64))), *pointers[5] = {memory[5], memory[6], memory[7]};
#define A(i) ((long)memory[i])
#define P ((long)pointers)
#define HASH A(0), A(1), A(2), A(3), 64, 11
#define PASS A(0), 1024, 256, 2, A(1), 0, A(2), 0, 0, A(3)
#define BOTTOM A(0), A(1), A(2), P, A(3), 0, A(4)
#define LANES A(0), A(1), 25
#define ALONE A(0), A(1), A(2), A(3), 0, 64, 11
#define BOTH A(0), A(1), A(2), A(3), P, A(4), 0, 64, 11
#define NAMED(f) #f, f
static const struct call {
    const char *name;
    routine *f;
    long a[10];
} calls[] = {
    {NAMED(b3_half), {HASH}},
    {NAMED(b3_full), {HASH}},
    {NAMED(b3_fifteen), {HASH}},
    {NAMED(fft_pass1), {PASS}},
    {NAMED(fft_pass2), {PASS}},
    {NAMED(fft_pass3), {PASS}},
    {NAMED(fft_bottom), {BOTTOM}},
    {NAMED(fft_bottom_twice), {BOTTOM}},
    {NAMED(fft_bottom_hash), {BOTTOM}},
    {NAMED(fft_bottom_twice_hash), {BOTTOM}},
    {NAMED(keccak4), {LANES}},
    {NAMED(keccak4_12), {LANES}},
    {NAMED(b3vN), {ALONE}},
    {NAMED(b3vA), {BOTH}},
    {NAMED(b3vB), {BOTH}},
    {NAMED(kec1), {P}},
};

static const char *outcome(const struct call *c, int skip) {
    int status, child = fork();
    if (!child) {
        routine *volatile to = (routine *)((char *)c->f + skip);
        const long *a = c->a;
        to(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8], a[9]);
        _exit(0);
    }
    waitpid(child, &status, 0);
    return !status ? "returns" : WIFSIGNALED(status) && WTERMSIG(status) == SIGILL ? "is refused" : "crashes";
}

int main(void) {
    setrlimit(RLIMIT_CORE, &(struct rlimit){0, 0});
    if (mprotect(guarded, unguarded - guarded, PROT_READ | PROT_EXEC | 16 /* PROT_BTI */)) return puts("no BTI"), 1;
    for (const struct call *c = calls; c < calls + sizeof calls / sizeof *calls; c++)
        printf("  %s %s; behind the pad it %s\n", c->name, outcome(c, 0), outcome(c, 4));
}
