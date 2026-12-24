/* step.c: the address of every instruction that one call executes.
 *
 *     step ecdh|key|verify BITS CPU TRACE        (x86-64 Linux; linked statically against the C implementation)
 *
 * CPU is the feature word given to fastp_init, which selects the backend. The trap flag raises SIGTRAP after each
 * instruction. The result of the call is compared with that of the portable code. */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ucontext.h>
#include "fastp.h"

enum { ROOM = 1 << 24 };
static uint64_t trace[ROOM], steps;
static uint8_t stack[1 << 16], d[66], e[66], seed[32], point[133], signature[132], out[132], want[132];
static fastp_curve curve, portable;
static fastp_work work;

static void trap(int s, siginfo_t *info, void *u)
{
    (void)s, (void)info;
    if (steps < ROOM)
        trace[steps++] = ((ucontext_t *)u)->uc_mcontext.gregs[REG_RIP];
}

static int call(char what, const fastp_curve *c, uint8_t *result)
{
    return what == 'e'   ? fastp_ecdh(c, &work, result, d, point, seed)
           : what == 'k' ? fastp_public_key(c, &work, result, d)
                         : fastp_verify(c, &work, point, seed, sizeof seed, signature);
}

int main(int argc, char **argv)
{
    stack_t other = {.ss_sp = stack, .ss_size = sizeof stack};
    struct sigaction how = {.sa_sigaction = trap, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    if (argc != 5 || sigaltstack(&other, 0) || sigaction(SIGTRAP, &how, 0))
        return 2;
    int bits = atoi(argv[2]), n = (bits + 7) / 8;
    for (int i = 1; i < n; i++)
        d[i] = 37 * i + 11, e[i] = 91 * i + 5;
    memset(seed, 7, sizeof seed);
    fastp_init(&portable, &work, bits, 0);
    fastp_init(&curve, &work, bits, atoi(argv[3]));
    fastp_public_key(&portable, &work, point, e);
    if (fastp_sign(&portable, &work, signature, e, d, seed, sizeof seed) || call(*argv[1], &portable, want))
        return 2;
    __asm__ volatile("pushfq; orl $256, (%%rsp); popfq" ::: "memory", "cc");
    int status = call(*argv[1], &curve, out);
    __asm__ volatile("pushfq; andl $~256, (%%rsp); popfq" ::: "memory", "cc");
    if (steps == ROOM || status || memcmp(out, want, sizeof out))
        return fprintf(stderr, "wrong result\n"), 1;
    FILE *file = fopen(argv[4], "wb");
    return fwrite(trace, 8, steps, file) != steps || fclose(file);
}
