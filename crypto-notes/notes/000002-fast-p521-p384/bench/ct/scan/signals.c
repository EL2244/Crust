/* signals CPU BITS CALL [amx | sve | control]: what a signal during a call of ../../../code/small leaves behind (Linux; x86-64, AArch64).
 * Two processes step through one call on different keys, nonces, digests and seeds.  At the first 500 instructions, the last 3,000, 3,000 between
 * and wherever the stack pointer is lower than ever before, both take a signal on the call's stack and run to the end, and their stacks are compared; then, from the same place, one on an alternate stack.
 * amx, sve: the thread has used these registers.  control: the handler copies its frame 24 KiB further down, which has to be found.
 * Prints the places at which something is left, the size of the frame, the cleared stack below the lowest frame that depends on a secret,
 * and the share of instructions at which the frame does.  Fails if something is left (control: if nothing is). */
#define _GNU_SOURCE
#include <elf.h>
#include <sched.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/mman.h>
#include <sys/ptrace.h>
#include <sys/random.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <ucontext.h>
#include <unistd.h>
#include "fastp.h"

enum { DEEP = 16384, ALT = 4096, HEAD = 500, TAIL = 3000, BETWEEN = 3000 };
#define PAINT 0xa5a5a5a5a5a5a5a5
typedef struct { /* all that a call writes, at the same address in both processes */
    uint64_t stack[DEEP], alt[ALT];
    fastp_work work __attribute__((aligned(64)));
    fastp_peer peer __attribute__((aligned(64)));
    uint8_t room[256], out[8 * 132]; /* ../small_shim.rs needs the room after a peer */
    struct { uint8_t d[8 * 66], k[8 * 66], e[8 * 64], seed[32]; } s;
} arena;
#define AT ((arena *)0x2000000000)
typedef struct { struct user_regs_struct r; size_t n; uint8_t v[16384]; } state;
#ifdef __x86_64__
#define PC rip
#define SP rsp
enum { RED = 128, TRAP = 0 }; /* the red zone; what is left to skip of a trap */
static int vectors = NT_X86_XSTATE;
__asm__(".text\nstop: int3\n ret");
#else
#define PC pc
#define SP sp
enum { RED = 0, TRAP = 4 };
static int vectors = NT_PRFPREG;
__asm__(".text\nstop: brk 0\n ret");
#endif
void stop(void) __asm__("stop");

static fastp_curve curve __attribute__((aligned(64)));
static fastp_extra extra __attribute__((aligned(64)));
static uint8_t point[132], public[65536];
static int which, size, control;
static pid_t child[2];
static arena *a[2], saved[2];

static void call(void) {
    arena *m = AT;
    stop();
    if (which == 0) fastp_public_key(&curve, &m->work, m->out, m->s.d);
    if (which == 1) fastp_sign(&curve, &m->work, m->out, m->s.d, m->s.k, m->s.e, size == 48 ? 48 : 64);
    if (which == 2) fastp_ecdh(&curve, &m->work, m->out, m->s.d, point, m->s.seed);
    if (which == 3) fastp_prepare_peer(&curve, &m->work, &m->peer, point, m->s.seed);
    if (which == 4) fastp_ecdh_prepared(&curve, &m->work, m->out, m->s.d, &m->peer);
    if (which == 5) fastp_multiply(&curve, &extra, &m->work, m->out, m->s.d, point, m->s.seed);
    if (which == 6) fastp_public_keys8(&curve, &extra, &m->work, m->out, m->s.d);
    if (which == 7) fastp_sign8(&curve, &extra, &m->work, m->out, m->s.d, m->s.k, m->s.e, size == 48 ? 48 : 64);
    stop();
}
static void handler(int s, siginfo_t *i, void *frame) {
    (void)i;
    if (s == SIGUSR1 && control) {
        volatile uint8_t below[24576];
        for (int j = 0; j < 1024; j++) below[j] = ((uint8_t *)frame)[j];
        (void)below[0];
    }
}
static void start(const char *mode) {
    static ucontext_t c;
    stack_t alt = {.ss_sp = AT->alt, .ss_size = sizeof AT->alt};
    struct sigaction own = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO}, other = {.sa_sigaction = handler, .sa_flags = SA_SIGINFO | SA_ONSTACK | SA_NODEFER};
    sigaltstack(&alt, 0), sigaction(SIGUSR1, &own, 0), sigaction(SIGUSR2, &other, 0);
    if (which == 4) fastp_prepare_peer(&curve, &AT->work, &AT->peer, point, AT->s.seed);
    getcontext(&c), c.uc_stack.ss_sp = AT->stack, c.uc_stack.ss_size = sizeof AT->stack, makecontext(&c, call, 0);
#ifdef __x86_64__
    static const struct { uint8_t palette, start, unused[14]; uint16_t columns[16]; uint8_t rows[16]; } tiles = {1, 0, {0}, {64}, {16}};
    if (!strcmp(mode, "amx")) {
        if (syscall(SYS_arch_prctl, 0x1023, 18)) _exit(1); /* ARCH_REQ_XCOMP_PERM, tile data */
        __asm__ volatile("ldtilecfg %0; tilezero %%tmm0" : : "m"(tiles));
    }
#else
    if (!strcmp(mode, "sve")) __asm__ volatile(".arch_extension sve\n ptrue p0.b");
#endif
    ptrace(PTRACE_TRACEME, 0, 0, 0);
    setcontext(&c);
}

static void registers(int how, state *s) { /* of both processes */
    for (int i = 0; i < 2; i++) {
        struct iovec r = {&s[i].r, sizeof s[i].r}, v = {s[i].v, how == PTRACE_GETREGSET ? sizeof s[i].v : s[i].n};
        if (ptrace(how, child[i], NT_PRSTATUS, &r) || ptrace(how, child[i], vectors, &v)) perror("registers"), exit(2);
        s[i].n = v.iov_len;
    }
#ifdef __x86_64__ /* which parts of the state count as in use depends on the scheduler */
    for (int i = 512; i < 520; i++) s[0].v[i] = s[1].v[i] |= s[0].v[i];
#endif
}
static uint64_t place(int i, uint64_t *sp) {
    struct user_regs_struct r;
    struct iovec v = {&r, sizeof r};
    return ptrace(PTRACE_GETREGSET, child[i], NT_PRSTATUS, &v) ? 0 : (*sp = r.SP, r.PC);
}
static void go(int how, int signal, int n) {
    int status;
    for (int i = 0; i < n; i++) ptrace(how, child[i], 0, signal);
    for (int i = 0; i < n; i++)
        if (waitpid(child[i], &status, 0) < 0 || !WIFSTOPPED(status) || WSTOPSIG(status) != SIGTRAP) puts("unexpected stop"), exit(2);
}
static void back(state *s) { memcpy(a[0], saved, sizeof(arena)), memcpy(a[1], saved + 1, sizeof(arena)), registers(PTRACE_SETREGSET, s); }
static void save(state *s) { memcpy(saved, a[0], sizeof(arena)), memcpy(saved + 1, a[1], sizeof(arena)), registers(PTRACE_GETREGSET, s); }
/* Whether words differ otherwise than public results do.  XSAVE may skip a part that is in its initial state, or the four bytes behind PKRU. */
static int differ(const uint64_t *x, const uint64_t *y, long n) {
    if (!memcmp(x, y, 8 * n)) return 0;
    const uint32_t *u = (const uint32_t *)x, *v = (const uint32_t *)y;
    for (long i = 0; i < 2 * n; i++)
        if ((u[i] != (uint32_t)PAINT || v[i]) && (v[i] != (uint32_t)PAINT || u[i]))
            for (int j = 0; j < 32; j += 8)
                if ((u[i] ^ v[i]) >> j & 255 && !public[(u[i] >> j & 255) << 8 | (v[i] >> j & 255)]) return 1;
    return 0;
}
static long where;
static int residue(void) { /* whether the stacks differ after a call, and where */
    for (where = 0; memcmp(a[0]->stack, a[1]->stack, sizeof a[0]->stack) && where < DEEP; where++)
        if (differ(a[0]->stack + where, a[1]->stack + where, 1)) return 1;
    return 0;
}

int main(int argc, char **argv) {
    static const char *names[] = {"public_key", "sign", "ecdh", "prepare_peer", "ecdh_prepared", "multiply", "public_keys8", "sign8"};
    static state first[2], here[2], there[2];
    if (argc < 4) return 2;
    const char *mode = argc > 4 ? argv[4] : "plain";
    int bits = atoi(argv[2]);
    while (which < 8 && strcmp(names[which], argv[3])) which++;
    size = (bits + 7) / 8, control = !strcmp(mode, "control");
#ifdef __aarch64__
    if (getauxval(AT_HWCAP) >> 22 & 1) vectors = NT_ARM_SVE;
#endif
    cpu_set_t one; /* the three processes take turns */
    CPU_ZERO(&one);
    CPU_SET(sched_getcpu(), &one);
    sched_setaffinity(0, sizeof one, &one);
    uint8_t three[66] = {0};
    three[size - 1] = 3;
    if (which == 8 || fastp_init(&curve, &saved->work, bits, atoi(argv[1])) || fastp_public_key(&curve, &saved->work, point, three) || fastp_extend(&curve, &extra)) return 2;
    for (int i = 0, status; i < 2; i++) {
        int file = memfd_create("arena", 0);
        if (ftruncate(file, sizeof(arena))) return 2;
        a[i] = mmap(0, sizeof(arena), PROT_READ | PROT_WRITE, MAP_SHARED, file, 0);
        if (getrandom(&a[i]->s, sizeof a[i]->s, 0) < 0) return 2;
        for (int j = 0; j < 8; j++) a[i]->s.d[j * size] = a[i]->s.k[j * size] = i;
        for (int j = 0; j < DEEP + ALT; j++) ((uint64_t *)a[i])[j] = PAINT;
        if (!(child[i] = fork())) mmap(AT, sizeof(arena), PROT_READ | PROT_WRITE, MAP_SHARED | MAP_FIXED, file, 0), start(mode);
        if (waitpid(child[i], &status, 0) < 0 || !WIFSTOPPED(status)) return puts("no start"), 2;
        ptrace(PTRACE_SETOPTIONS, child[i], 0, PTRACE_O_EXITKILL);
    }
    save(first);
    memcpy(first[1].v, first[0].v, first[0].n), memcpy(saved[1].stack, saved[0].stack, sizeof saved->stack); /* what the set-up left */
    first[0].r.PC += TRAP, first[1].r = first[0].r;
    uint64_t top = first[0].r.SP, was = 0, sp, low = top;
    back(first), go(PTRACE_CONT, 0, 2); /* without a signal */
    for (int i = 0; i < (which < 2 ? 2 : which > 5 ? 16 : 0) * size; i++) public[a[0]->out[i] << 8 | a[1]->out[i]] = 1;
    long cleared = 0, steps = 0, tail, points = 0, frame = 0, need = 0, quiet = residue(), left = quiet;
    while (a[0]->stack[cleared] == PAINT) cleared++;
    cleared = top - (uint64_t)(AT->stack + cleared);
    back(first); /* counted; a turn of rep stays in its place */
    static uint8_t again[1 << 25], lowest[1 << 25];
    for (uint64_t pc; (pc = place(0, &sp)) != (uint64_t)stop; was = pc, go(PTRACE_SINGLESTEP, 0, 1))
        lowest[steps] = sp < low, low = sp < low ? sp : low, again[steps++] = pc == was;
    tail = steps;
    for (int k = 0; k < TAIL; k += !again[tail]) tail--;
    back(first);
    long stride = steps / BETWEEN + 1, phase = getpid() % stride;
    double all = 0, secret = 0;
    for (long j = 0; j < steps; j++, go(PTRACE_SINGLESTEP, 0, 2)) {
        int dense = j < HEAD || j >= tail;
        int counts = dense ? !again[j] : j % stride == phase;
        if (!counts && !lowest[j] && (!dense || j % 61)) continue;
        if (place(0, &sp) != place(1, &sp)) return puts("the paths differ"), 1;
        points++, save(here), back(here);
        go(PTRACE_CONT, SIGUSR1, 2);
        int r = residue();
        if (r && !left && !control) printf("step %ld: %lx and %lx, %ld bytes below sp; ", j, a[0]->stack[where], a[1]->stack[where], (long)(here[0].r.SP - (uint64_t)(AT->stack + where)));
        left += r;
        back(here), go(PTRACE_SINGLESTEP, SIGUSR2, 2), registers(PTRACE_GETREGSET, there);
        long bytes = (uint64_t)(AT->alt + ALT) - there[0].r.SP, depth = top - here[0].r.SP + RED + bytes;
        int depends = differ(a[0]->alt, a[1]->alt, ALT);
        if (bytes > frame) frame = bytes;
        if (depends && depth > need) need = depth;
        if (counts && !again[j]) all += dense ? 1 : stride, secret += depends * (dense ? 1 : stride);
        back(here);
    }
    printf("cpu %s P-%d %s %s: %ld steps, %ld places, left at %ld; frame %ld bytes, cleared below it %ld; secret at %.0f%%", argv[1], bits, argv[3], mode,
        steps, points, left, frame, cleared - need, 100 * secret / all);
    puts(quiet ? "; also without a signal" : "");
    return control ? !left : left > 0;
}
