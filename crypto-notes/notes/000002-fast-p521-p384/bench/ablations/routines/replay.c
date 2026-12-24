/* replay.c: the time of one piece of the shared assembly, called again and again.
 *
 *     replay LIST [-A] [-w window] [-t]
 *
 * The pieces have private conventions, so none is set up by hand.  A real call, whose results are first compared with
 * the portable code, is executed by single steps up to the n-th entry of the piece; from there the piece is repeated
 * with the general registers of that moment, on the stack and the data of that call.
 * Lines of LIST: backend cpu curve call label n items out in what.  Two readings: "repeated", with the same registers
 * every time, so that calls depend on one another only through vector registers or memory that the piece both reads
 * and writes; and, if registers "out" and "in" are named, "chained": these change places after each call, so that each
 * call reads what the one before wrote.  No other pointer may equal "out".
 * label/reg loops as often as that register says, and is read per turn; label,reg=value,.. sets registers first.
 * With -t nothing is timed: the piece is executed once by single steps, and the addresses that it executes are printed for count.py. */
#define SOURCE ""
#define main bench_main
#include "../../bench.c"
#undef main
#include <setjmp.h>
#include <signal.h>
#include <ucontext.h>
#include "fastp.h"

uint64_t replay_regs[2][16], replay_left, replay_target, replay_rsp;
void replay_loop(void), replay_back(void);
__asm__(".text\n.p2align 6\nreplay_loop:\n mov replay_rsp(%rip), %rsp\n"
        ".macro set o\n"
        " mov replay_regs+\\o+0(%rip), %r8; mov replay_regs+\\o+8(%rip), %r9; mov replay_regs+\\o+16(%rip), %r10; mov replay_regs+\\o+24(%rip), %r11\n"
        " mov replay_regs+\\o+32(%rip), %r12; mov replay_regs+\\o+40(%rip), %r13; mov replay_regs+\\o+48(%rip), %r14; mov replay_regs+\\o+56(%rip), %r15\n"
        " mov replay_regs+\\o+64(%rip), %rdi; mov replay_regs+\\o+72(%rip), %rsi; mov replay_regs+\\o+80(%rip), %rbp; mov replay_regs+\\o+88(%rip), %rbx\n"
        " mov replay_regs+\\o+96(%rip), %rdx; mov replay_regs+\\o+104(%rip), %rax; mov replay_regs+\\o+112(%rip), %rcx\n"
        " call *replay_target(%rip)\n.endm\n"
        "1: set 0\n set 128\n decq replay_left(%rip)\n jnz 1b\n"
        " sub $65536, %rsp; and $-64, %rsp; call replay_back; jmp replay_loop\n"
        "replay_nothing: ret\n");
void replay_nothing(void);

enum { RUNS = 41 };
static int pairs;
static const char *const names[] = {"r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "rdi", "rsi", "rbp", "rbx", "rdx", "rax", "rcx"};
static uintptr_t routine;
static int entries_left, out_reg, in_reg, phase, kept, tries;
static int count_reg, count, n_set, set_reg[4];
static long set_value[4];
static sigjmp_buf done;
static double reading[RUNS], middle[3], ticks_of[RUNS], ns_of[3];
static uint64_t t0;
static struct probe before;
static int tracing;
static uintptr_t trace_rsp;
static uint32_t executed[1 << 23]; /* by address; the program is linked at a fixed, low one */

static void trap(int s, siginfo_t *info, void *u)
{
    greg_t *r = ((ucontext_t *)u)->uc_mcontext.gregs;
    (void)s, (void)info;
    if (trace_rsp) {
        if ((uintptr_t)r[REG_RSP] > trace_rsp)
            siglongjmp(done, 1);
        executed[r[REG_RIP] & ((1 << 23) - 1)]++;
        return;
    }
    if ((uintptr_t)r[REG_RIP] != routine || --entries_left)
        return;
    for (int i = 0; i < n_set; i++)
        r[set_reg[i]] = set_value[i];
    for (int i = 0; i < 15; i++)
        replay_regs[0][i] = replay_regs[1][i] = r[i]; /* REG_R8 .. REG_RCX, in the order of names */
    for (int i = REG_R8; out_reg >= 0 && i <= REG_RCX; i++)
        if (i != out_reg && r[i] == r[out_reg])
            die("the result takes the place of an operand; choose another entry", NULL);
    count = count_reg >= 0 ? (uint32_t)r[count_reg] : 1, pairs = count > 32 ? 4 : 200;
    if (tracing) {
        trace_rsp = r[REG_RSP], executed[routine]++;
        return;
    }
    replay_rsp = r[REG_RSP] + 8, replay_target = routine, replay_left = pairs;
    r[REG_RIP] = (uintptr_t)replay_loop, r[REG_EFL] &= ~256;
}

/* Between two runs of the loop.  It touches no vector register that the routine could miss: they hold what the last call left. */
__attribute__((target("general-regs-only"), used)) static void restart(void)
{
    replay_left = pairs, t0 = now();
}
static _Alignas(64) char saved[4096];
void replay_back(void)
{
    uint64_t t1 = now();
    __asm__ volatile("xsave %0" : "=m"(saved) : "a"(0xe7), "d"(0) : "memory");
    __asm__ volatile("vzeroupper");
    uint32_t plain = 0x1f80;
    __asm__ volatile("ldmxcsr %0" ::"m"(plain));
    if (t0 && tries++ > 8) { /* the first runs warm up */
        struct probe after = probe();
        if (alone(before) && alone(after) && before.chain < 1.01 * after.chain + tsc_step && after.chain < 1.01 * before.chain + tsc_step) {
            ticks_of[kept] = (t1 - t0) / (2.0 * pairs);
            reading[kept++] = (t1 - t0) * 2 * CHAIN_CYCLES / (before.chain + after.chain) / (2 * pairs);
        } else if (tries % 16 == 0)
            settle();
        if (kept == RUNS || tries > 100 * RUNS) {
            middle[phase] = kept > RUNS / 2 ? quantile(reading, kept, 0.25) : 0;
            ns_of[phase] = kept > RUNS / 2 ? quantile(ticks_of, kept, 0.25) / tsc_ghz : 0;
            kept = tries = 0;
            if (++phase == 1 && in_reg >= 0)
                replay_regs[1][out_reg] = replay_regs[0][in_reg], replay_regs[1][in_reg] = replay_regs[0][out_reg];
            else if (phase < 3)
                phase = 2, replay_target = (uintptr_t)replay_nothing;
            if (phase == 3)
                siglongjmp(done, 1);
        }
    }
    before = probe();
    __asm__ volatile("xrstor %0" ::"m"(saved), "a"(0xe7), "d"(0) : "memory");
    restart();
}

static int reg(const char *name)
{
    for (int i = 0; i < 15; i++)
        if (!strcmp(name, names[i]))
            return i;
    return -1;
}

/* One call on random inputs; its result goes to out. */
static fastp_curve curve, plain;
static fastp_work area;
static struct { uint8_t k[66], point[132], digest[64], signature[132]; } input;
static uint8_t out[132];
static void draw(int bits)
{
    for (size_t i = 0; i < sizeof input; i++)
        ((uint8_t *)&input)[i] = rnd();
    input.k[0] &= bits == 521 ? 1 : 127;
    if (fastp_public_key(&plain, &area, input.point, input.k) || (input.k[9] ^= 1, fastp_sign(&plain, &area, input.signature, input.k, input.k, input.digest, 48)))
        die("no input", NULL);
}
static int call_on(const fastp_curve *c, const char *what)
{
    memset(out, 0, sizeof out);
    if (!strcmp(what, "keygen"))
        return fastp_public_key(c, &area, out, input.k);
    if (!strcmp(what, "ecdh"))
        return fastp_ecdh(c, &area, out, input.k, input.point, input.digest);
    return fastp_verify(c, &area, input.point, input.digest, 48, input.signature);
}
static int agrees(const char *what, int bits)
{
    for (int i = 0; i < 32; i++) {
        uint8_t first[sizeof out];
        draw(bits);
        if (what[0] == 'v' && i % 2) /* every second signature is for the key that verifies it */
            fastp_public_key(&plain, &area, input.point, input.k);
        int status = call_on(&plain, what);
        memcpy(first, out, sizeof out);
        if (status != (what[0] == 'v' && i % 2 == 0) || status != call_on(&curve, what) || memcmp(first, out, sizeof out))
            return 0;
    }
    return 1;
}

int main(int argc, char **argv)
{
    static int opt;
    static double known;
    optind = 2;
    while ((opt = getopt(argc, argv, "Atw:c:")) != -1)
        opt == 'w' ? known = atof(optarg), 0 : (one_thread |= opt == 'A' || opt == 't', tracing |= opt == 't');
    seed = now();
    sched_getaffinity(0, sizeof allowed, &allowed);
    pin(sched_getcpu());
    calibrate(), survey(one_thread ? 1 : known), settle(), calibrate();
    static char alt[1 << 17], line[512];
    stack_t ss = {alt, 0, sizeof alt};
    struct sigaction sa = {.sa_sigaction = trap, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigaltstack(&ss, NULL), sigaction(SIGTRAP, &sa, NULL);
    if (!tracing)
        printf("backend,curve,routine,what,items,repeated,chained,empty,ns\n");
    static FILE *list;
    list = fopen(argv[1], "r");
    while (fgets(line, sizeof line, list)) {
        static char backend[64], operation[32], name[128], to[8], from[8], label[128], command[300];
        static int cpu, bits, n, products;
        if (line[0] == '#')
            continue;
        if (sscanf(line, "%63s %d P-%d %31s %127s %d %d %7s %7s %127[^\n]", backend, &cpu, &bits, operation, name, &n, &products, to, from, label) != 10)
            die("cannot read:", line);
        n_set = 0;
        for (char *comma; (comma = strrchr(name, ',')) && n_set < 4; *comma = 0, n_set++) {
            char *is = strchr(comma, '=');
            *is = 0, set_reg[n_set] = reg(comma + 1), set_value[n_set] = atol(is + 1);
        }
        char *slash = strchr(name, '/');
        count_reg = slash ? (*slash = 0, reg(slash + 1)) : -1;
        if (cpu & ~fastp_cpu() & (FASTP_IFMA | FASTP_MULX)) {
            fprintf(stderr, "left out: %s", line);
            continue;
        }
        if (fastp_init(&plain, &area, bits, 0) || fastp_init(&curve, &area, bits, cpu) || !agrees(operation, bits))
            die("wrong results:", line);
        unsigned long address = 0;
        snprintf(command, sizeof command, "nm '%s' | grep ' %s$'", argv[0], name);
        FILE *nm = popen(command, "r");
        if (fscanf(nm, "%lx", &address) != 1)
            die("not found:", line);
        pclose(nm);
        routine = address, entries_left = n, out_reg = reg(to), in_reg = reg(from), trace_rsp = 0;
        phase = kept = tries = 0, t0 = 0, memset(middle, 0, sizeof middle);
        settle();
        if (!sigsetjmp(done, 1)) {
            __asm__ volatile("sub $128,%%rsp; pushfq; orq $256,(%%rsp); popfq; add $128,%%rsp" ::: "memory", "cc");
            call_on(&curve, operation);
            die("not reached:", line);
        }
        if (tracing) {
            printf("routine %s %s P-%d %s %d %s\n", argv[0], backend, bits, name, products * count, label);
            for (size_t i = 0; i < sizeof executed / sizeof *executed; i++)
                if (executed[i])
                    printf("%zx %u\n", i, executed[i]), executed[i] = 0;
            continue;
        }
        printf("%s,P-%d,%s,%s,%d,%.1f,%.1f,%.1f,%.2f\n", backend, bits, name, label, products, middle[0] / count, middle[1] / count, middle[2], ns_of[0] / count);
        fflush(stdout);
    }
    return 0;
}
