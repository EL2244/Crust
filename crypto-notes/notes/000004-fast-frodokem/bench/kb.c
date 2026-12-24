/* kb LIBRARY 'OPERATION': single calls outside a warm loop, the median of 41 samples in each mode.
 *   coldL2            after a walk over 6 MB of other data and 512 KB of other code
 *   cold              the same, and then the process's own memory, but for the data and code of the walks,
 *                     flushed from all caches
 *   pause             after 10 ms of scalar code
 *   mixS, mixM, mixL  after a pass of a workload: a pointer chase over 32, 512 or 896 KB and 24 KB of code;
 *                     lost is what the next pass takes more than a pass that follows a pass
 * With GATE, a sample counts only between two idle readings; exit 3 if under a third of them count. */
#include "clock.h"
#include <sys/mman.h>

enum { SAMPLES = 41, OTHER_DATA = 6 << 20 };
static const size_t SET[3] = {32 << 10, 512 << 10, 896 << 10};
static uint8_t *other_data;
static void (*long_code)(void), (*short_code)(void);
static void **working_set[3];
static volatile uintptr_t sink;
static struct { uint8_t *from, *to; } own[256], tools[8];
static int owned, tooled;

/* n bytes. Data is on huge pages, so that it spreads evenly over the cache sets. */
static void *map(size_t n, int exec) {
    size_t huge = 2 << 20;
    uint8_t *p = mmap(0, n + 2 * huge, PROT_READ | PROT_WRITE | exec, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) abort();
    tools[tooled].from = p;
    tools[tooled++].to = p + n + 2 * huge;
    p = (uint8_t *)(((uintptr_t)p + huge - 1) & ~(huge - 1));
    if (!exec) madvise(p, (n + huge - 1) & ~(huge - 1), MADV_HUGEPAGE);
    return memset(p, 0, n);
}

/* n bytes of code. Each line of 64 has seven additions, a branch not taken and a jump to the next. */
static void (*code(size_t n))(void) {
    uint8_t *c = map(n + 64, PROT_EXEC);
    for (size_t at = 0; at < n; at += 64) {
#ifdef __x86_64__
        for (int i = 0; i < 7; i++) memcpy(c + at + 4 * i, "\x48\x8d\x40\x01", 4); /* lea 1(%rax), %rax */
        memcpy(c + at + 28, "\x48\x85\xc0\x70\x00\xeb\x1d", 7);                  /* test; jo +0; jmp +29 */
#else
        uint32_t *w = (uint32_t *)(c + at);
        for (int i = 0; i < 7; i++) w[i] = 0x91000529; /* add x9, x9, #1 */
        w[7] = 0xb400003e;                             /* cbz x30, +4 */
        w[8] = 0x14000008;                             /* b +32 */
#endif
    }
#ifdef __x86_64__
    c[n] = 0xc3;
#else
    *(uint32_t *)(c + n) = 0xd65f03c0;
    __builtin___clear_cache((char *)c, (char *)c + n + 64);
#endif
    return (void (*)(void))c;
}

/* One random cycle through the lines of n bytes (Sattolo's shuffle). */
static void **cycle(size_t n) {
    size_t lines = n / 64, *next = malloc(lines * sizeof *next);
    uint8_t *b = map(n, 0);
    for (size_t i = 0; i < lines; i++) next[i] = i;
    for (size_t i = lines - 1; i > 0; i--) {
        size_t j = random() % i, t = next[i];
        next[i] = next[j];
        next[j] = t;
    }
    for (size_t i = 0; i < lines; i++) *(void **)(b + 64 * i) = b + 64 * next[i];
    free(next);
    return (void **)b;
}

static void work(int w) {
    void **p = working_set[w];
    for (size_t i = 0; i < SET[w] / 64; i++) p = *p;
    sink += (uintptr_t)p;
    short_code();
}

static void evict_l2(void) {
    for (size_t i = 0; i < OTHER_DATA; i += 64) ((volatile uint8_t *)other_data)[i]++;
    long_code();
}

/* The readable mappings that no other process shares: anonymous memory, heap, stack, files below this folder. */
static void list_own_memory(void) {
    char line[512], perms[8], path[400], here[400];
    FILE *f = fopen("/proc/self/maps", "r");
    if (!getcwd(here, sizeof here)) abort();
    for (owned = 0; fgets(line, sizeof line, f) && owned < 256;) {
        *path = 0;
        sscanf(line, "%p-%p %7s %*s %*s %*s %399s", (void **)&own[owned].from, (void **)&own[owned].to, perms, path);
        int mine = !*path || !strcmp(path, "[heap]") || !strcmp(path, "[stack]") || !strncmp(path, here, strlen(here));
        owned += mine && *perms == 'r';
    }
    fclose(f);
}

static void flush_own_memory(void) {
    list_own_memory();
    evict_l2();
    for (int m = 0; m < owned; m++)
        for (uint8_t *p = own[m].from; p < own[m].to; p += 64) {
            for (int t = 0; t < tooled; t++)
                if (p >= tools[t].from && p < tools[t].to) p = tools[t].to;
            if (p >= own[m].to) break;
#ifdef __x86_64__
            __asm__ volatile("clflushopt (%0)" : : "r"(p) : "memory");
#else
            __asm__ volatile("dc civac, %0" : : "r"(p) : "memory");
#endif
        }
#ifdef __x86_64__
    _mm_mfence();
#else
    __asm__ volatile("dsb sy" : : : "memory");
#endif
}

static double timed_work(int w) {
    uint64_t t = ticks();
    work(w);
    return (ticks() - t) / ticks_per_us;
}

int main(int argc, char **argv) {
    static const char *MODES[] = {"coldL2", "cold", "pause", "mixS", "mixM", "mixL"};
    if (argc != 3) return 2;
    library l = load(argv[1]);
    int op = find(&l, argv[2]);
    clock_init();
    other_data = map(OTHER_DATA, 0);
    long_code = code(512 << 10);
    short_code = code(24 << 10);
    for (int w = 0; w < 3; w++) working_set[w] = cycle(SET[w]);
    for (int mode = 0; mode < 6; mode++) {
        double us[SAMPLES], after_call[SAMPLES] = {0}, after_pass[SAMPLES] = {0};
        int w = mode - 3, kept = 0, tried = -2;
        for (; kept < SAMPLES; tried++) {
            if (tried == 3 * SAMPLES) return 3;
            int ok = idle();
            if (mode == 0) evict_l2();
            if (mode == 1) flush_own_memory();
            if (mode == 2)
                for (uint64_t t = ticks(); ticks() - t < 10e3 * ticks_per_us;) chain(10);
            if (w >= 0) l.op(op), work(w);
            uint64_t t = ticks();
            l.op(op);
            us[kept] = (ticks() - t) / ticks_per_us;
            if (w >= 0) after_call[kept] = timed_work(w), work(w), after_pass[kept] = timed_work(w);
            kept += idle() && ok && tried >= 0;
        }
        printf("%s %s %s us %.3f lost %.3f kept %d/%d\n", MODES[mode], l.label, argv[2], quantile(us, SAMPLES, 0.5),
               quantile(after_call, SAMPLES, 0.5) - quantile(after_pass, SAMPLES, 0.5), kept, tried);
    }
}
