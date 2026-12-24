/* For learning which pages of two arrays a call touches.  watch() closes them; each first access opens and marks its page. */
#include <signal.h>
#include <stdint.h>
#include <sys/mman.h>
static struct { uint8_t *at, *seen; size_t len; } a[2];
static void opened(int s, siginfo_t *i, void *c) {
    (void)c;
    for (int k = 0; k < 2; k++) {
        size_t o = (size_t)((uint8_t *)i->si_addr - a[k].at);
        if (o < a[k].len) { a[k].seen[o / 4096] = 1, mprotect(a[k].at + o / 4096 * 4096, 4096, PROT_READ | PROT_WRITE); return; }
    }
    signal(s, SIG_DFL);
}
void watch(int k, uint8_t *at, size_t len, uint8_t *seen) {
    struct sigaction s = {.sa_sigaction = opened, .sa_flags = SA_SIGINFO};
    sigaction(SIGSEGV, &s, 0);
    a[k].at = at, a[k].len = len, a[k].seen = seen, mprotect(at, len, seen ? PROT_NONE : PROT_READ | PROT_WRITE);
}
