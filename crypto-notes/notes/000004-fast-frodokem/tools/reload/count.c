/* count LIBRARY OPERATION < offsets: runs one operation of a library of bench/plug in a child, with a
 * breakpoint at each offset, and prints how often each is reached. */
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <link.h>
#include <signal.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/ptrace.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

static pid_t child;

/* Writes a byte of the child's code, and returns the byte that was there. */
static long poke(unsigned long at, long byte) {
    errno = 0;
    long word = ptrace(PTRACE_PEEKTEXT, child, at, 0);
    if (errno || ptrace(PTRACE_POKETEXT, child, at, (word & ~255L) | byte)) kill(child, SIGKILL), exit(1);
    return word & 255;
}

int main(int argc, char **argv) {
    static unsigned long at[1 << 16], hits[1 << 16], kept[1 << 16];
    void *library = argc == 3 ? dlopen(argv[1], RTLD_NOW) : NULL;
    struct link_map *map;
    int n = 0, i = 0, status;
    if (!library || dlinfo(library, RTLD_DI_LINKMAP, &map)) return 2;
    ((void (*)(void))dlsym(library, "kb_setup"))();
    const char *(*name)(int) = dlsym(library, "kb_name");
    void (*run)(int) = dlsym(library, "kb_op");
    int operations = ((int (*)(void))dlsym(library, "kb_n"))();
    while (i < operations && strcmp(name(i), argv[2])) i++;
    if (i == operations) return 2;
    if (!(child = fork())) {
        ptrace(PTRACE_TRACEME, 0, 0, 0);
        raise(SIGSTOP);
        run(i);
        _exit(0);
    }
    waitpid(child, &status, 0);
    for (; n < 1 << 16 && scanf("%lx", &at[n]) == 1; n++) kept[n] = poke(map->l_addr + at[n], 0xcc);
    if (scanf(" %*c") != EOF) return kill(child, SIGKILL), 2; /* too many offsets, or other text */
    for (;;) {
        ptrace(PTRACE_CONT, child, 0, 0);
        waitpid(child, &status, 0);
        if (!WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) break;
        unsigned long rip = ptrace(PTRACE_PEEKUSER, child, offsetof(struct user, regs.rip), 0) - 1;
        for (i = 0; i < n && at[i] != rip - map->l_addr; i++) {}
        if (i == n) return 1;
        hits[i]++;
        poke(rip, kept[i]);
        ptrace(PTRACE_POKEUSER, child, offsetof(struct user, regs.rip), rip);
        ptrace(PTRACE_SINGLESTEP, child, 0, 0);
        waitpid(child, &status, 0);
        poke(rip, 0xcc);
    }
    for (i = 0; i < n; i++) printf("%lx %lu\n", at[i], hits[i]);
    return !WIFEXITED(status) || WEXITSTATUS(status);
}
