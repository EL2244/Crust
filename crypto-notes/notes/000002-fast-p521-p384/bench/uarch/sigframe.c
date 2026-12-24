/* sigframe.c: the size of the frame that Linux writes for a signal on x86-64, before and after the thread has used AMX tiles.
 *
 *   cc -O2 -o sigframe sigframe.c && ./sigframe
 *
 * state: the register state with its closing word (extended_size); tiles_at: where the tile data starts in it; below: bytes from the
 * interrupted stack pointer down to the start of the state and to the handler's entry. */
#define _GNU_SOURCE
#include <cpuid.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <ucontext.h>
#include <unistd.h>

static unsigned state;
static long to_state, to_frame;
static void handler(int sig, siginfo_t *info, void *context)
{
    ucontext_t *u = context;
    char *fp = (char *)u->uc_mcontext.fpregs, *sp = (char *)u->uc_mcontext.gregs[REG_RSP];
    memcpy(&state, fp + 464 + 4, 4); /* struct _fpx_sw_bytes: magic1, extended_size */
    to_state = sp - fp, to_frame = sp - ((char *)context - 8);
    (void)sig, (void)info;
}
static void show(const char *when, unsigned tiles_at)
{
    raise(SIGUSR1);
    printf("%s,%u,%u,%ld,%ld\n", when, state, tiles_at, to_state, to_frame);
}

int main(void)
{
    struct sigaction action = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO};
    unsigned a, b, c, d;
    sigaction(SIGUSR1, &action, 0);
    puts("thread,state,tiles_at,below_to_state,below_to_frame");
    show("plain", 0);
    if (syscall(SYS_arch_prctl, 0x1023, 18)) return 0; /* asks for the tile data */
    __cpuid_count(0xd, 18, a, b, c, d);
    static _Alignas(64) uint8_t config[64] = {[0] = 1, [16] = 64, [48] = 16};
    __asm__ volatile("ldtilecfg %0; tilezero %%tmm0" ::"m"(config));
    show("amx", b);
}
