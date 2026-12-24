// Fuzzing in place. A parser or verifier starts with
//
//     if (fuzz_start("name", bytes, length, 0)) while (fuzz_next(&data, &size)) the same call on data, size;
//
// With FUZZ_SEEDS set, fuzz_start stores the inputs that the program itself gives. Otherwise libFuzzer runs on a second
// stack from call number FUZZ_CALL on, and hands each input to the loop.
#define _GNU_SOURCE
#include "hook.h"
#include <fcntl.h>
#include <pthread.h>
#include <sanitizer/common_interface_defs.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

__attribute__((weak)) void __asan_init(void);
int LLVMFuzzerRunDriver(int *argc, char ***argv, int (*callback)(const uint8_t *, size_t));

enum { STACK = 64 << 20, SEEDS = 200 };
static ucontext_t program, fuzzer;
static const void *other_stack;
static size_t other_size, size, fixed_size;
static unsigned char *input;
static long calls;
static pthread_t thread;

// Coverage of C and C++, for GCC and Clang alike: each edge of the control flow counts in one slot of a table.
enum { SLOTS = 1 << 18 };
void __sanitizer_cov_8bit_counters_init(uint8_t *, uint8_t *);
void __sanitizer_cov_pcs_init(const uintptr_t *, const uintptr_t *);
static uint8_t counters[SLOTS];
static uintptr_t places[2 * SLOTS];
static int counting;

void __wrap___sanitizer_cov_trace_pc(void) {
    static __thread uintptr_t last;
    if (!counting) return;
    uintptr_t here = ((uintptr_t)__builtin_return_address(0) - (uintptr_t)places) * 0x9e3779b97f4a7c15u >> 40;
    counters[(here ^ last) % SLOTS]++;
    last = here >> 1;
}
void __sanitizer_cov_trace_cmpf(float a, float b) {}
void __sanitizer_cov_trace_cmpd(double a, double b) {}

static void jump(ucontext_t *from, ucontext_t *to) {
    void *save;
    __sanitizer_start_switch_fiber(&save, other_stack, other_size);
    swapcontext(from, to);
    __sanitizer_finish_switch_fiber(save, &other_stack, &other_size);
}

// The copy has the exact length, so that the sanitizer sees a read past its end.
static int callback(const uint8_t *data, size_t length) {
    size = fixed_size ? fixed_size : length;
    input = calloc(size, 1);
    memcpy(input, data, length < size ? length : size);
    jump(&fuzzer, &program);
    free(input);
    return 0;
}

static void leave(void) { _exit(0); }

static void drive(void) {
    // The limit is on single allocations, since the program holds memory of its own.
    static char *words[64] = {"fuzz", "-rss_limit_mb=0", "-malloc_limit_mb=2048"}, **argv = words;
    int argc = 3;
    __sanitizer_finish_switch_fiber(0, &other_stack, &other_size);
    for (char *w = strtok(strdup(getenv("FUZZ_ARGUMENTS")), " "); w && argc < 63; w = strtok(0, " ")) words[argc++] = w;
    for (size_t i = 0; i < SLOTS; i++) places[2 * i] = i + 1;
    __sanitizer_cov_8bit_counters_init(counters, counters + SLOTS);
    __sanitizer_cov_pcs_init(places, places + 2 * SLOTS);
    counting = 1;
    atexit(leave); // the program's own destructors must not run in the middle of its call
    LLVMFuzzerRunDriver(&argc, &argv, callback);
}

// libFuzzer notices a hang only in the thread that gets the signal.
static void *alarms(void *unused) {
    for (;; sleep(5)) pthread_kill(thread, SIGALRM);
}

static int create(const char *folder, const char *name) {
    char path[4096];
    snprintf(path, sizeof path, "%s/%s", folder, name);
    return open(path, O_CREAT | O_EXCL | O_WRONLY, 0644);
}

int fuzz_start(const char *target, const void *honest, size_t length, int fixed) {
    const char *wanted = getenv("FUZZ_TARGET"), *seeds = getenv("FUZZ_SEEDS"), *work = getenv("FUZZ_WORK");
    if (!wanted || !honest || strcmp(wanted, target)) return 0;
    long call = __atomic_add_fetch(&calls, 1, __ATOMIC_SEQ_CST), first = atol(getenv("FUZZ_CALL"));
    if (seeds) {
        uint64_t hash = 14695981039346656037u;
        for (size_t i = 0; i < length; i++) hash = (hash ^ ((const uint8_t *)honest)[i]) * 1099511628211u;
        char name[32];
        snprintf(name, sizeof name, "%016llx", (unsigned long long)hash);
        int file = call < first + SEEDS ? create(seeds, name) : -1;
        if (file >= 0 && write(file, honest, length) == (ssize_t)length) close(file);
        if (call == first) close(create(work, "reached"));
        if (call >= first + SEEDS) close(create(work, "done"));
        return 0;
    }
    int log = call == first ? create(work, "log") : -1;
    if (log < 0) return 0;
    dup2(log, 2);
    __sanitizer_set_report_fd((void *)2);
    if (__asan_init) fputs("with __asan_init\n", stderr);
    int file = create(getenv("FUZZ_CORPUS"), "honest"); // the input that fits this run's keys and state
    if (file >= 0 && write(file, honest, length) == (ssize_t)length) close(file);
    fixed_size = fixed ? length : 0;
    getcontext(&fuzzer);
    fuzzer.uc_stack.ss_sp = mmap(0, STACK, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    fuzzer.uc_stack.ss_size = other_size = STACK;
    other_stack = fuzzer.uc_stack.ss_sp;
    makecontext(&fuzzer, drive, 0);
    pthread_t watcher;
    signal(SIGALRM, SIG_IGN);
    thread = pthread_self();
    pthread_create(&watcher, 0, alarms, 0);
    return 1;
}

int fuzz_next(unsigned char **data, size_t *length) {
    jump(&program, &fuzzer);
    *data = input, *length = size;
    return 1;
}
