/* pages LIBRARY 'OPERATION': whether the time of repeated calls follows the pages that hold the library's code.
 * The code is copied 200 times. Each copy in turn is mapped at the address of the code, so that virtual addresses,
 * heap and stack stay the same, and is timed; then all are timed again in the reverse order.
 *   file           the time before any copy is mapped
 *   copy K         the two times of copy K
 *   page ADDRESS   the fastest copy with this one page from the slowest; the slowest with this page from the fastest
 * Addresses are those that nm prints. Times are in thousands of cycles, the least of nine blocks of 2 ms: from
 * the counter, or without one from time and clock. */
#include "clock.h"
#include <sys/mman.h>

enum { COPIES = 200, PAGE = 4096 };
static library l;
static int op, store;
static uint8_t *base, *code;
static size_t size;

/* Maps n bytes of a copy, from at, over the same bytes of the code. */
static void place(int copy, size_t at, size_t n) {
    if (mmap(code + at, n, PROT_READ | PROT_EXEC, MAP_SHARED | MAP_FIXED | MAP_POPULATE, store, copy * size + at) == MAP_FAILED) abort();
}

static double timed(void) {
    double least = 1e18;
    for (int block = -2; block < 9; block++) {
        uint64_t c = cycles(), t = ticks(), calls = 0;
        for (; ticks() - t < 2e3 * ticks_per_us; calls++) l.op(op);
        double each = (counter < 0 ? (ticks() - t) / ticks_per_us * core_ghz() : (cycles() - c) / 1e3) / calls;
        if (block >= 0 && each < least) least = each;
    }
    return least;
}

int main(int argc, char **argv) {
    char line[512], perms[8], *path;
    if (argc != 3 || !(path = realpath(argv[1], NULL))) return 2;
    l = load(path);
    op = find(&l, argv[2]);
    clock_init();
    FILE *maps = fopen("/proc/self/maps", "r");
    while (fgets(line, sizeof line, maps)) {
        uint8_t *from, *to;
        sscanf(line, "%p-%p %7s", (void **)&from, (void **)&to, perms);
        line[strcspn(line, "\n")] = 0;
        if (!strchr(line, '/') || strcmp(strchr(line, '/'), path)) continue;
        if (!base) base = from;
        if (perms[2] == 'x') code = from, size = to - from;
    }
    if (!code) return 2;
    store = memfd_create("copies", 0);
    for (int k = 0; k < COPIES; k++)
        if (write(store, code, size) != (ssize_t)size) abort();
    printf("file %s %s %.1f\n", l.label, argv[2], timed());
    static double time[COPIES][2];
    for (int k = 0; k < 2 * COPIES; k++) {
        int copy = k < COPIES ? k : 2 * COPIES - 1 - k;
        place(copy, 0, size);
        time[copy][k / COPIES] = timed();
    }
    int fast = 0, slow = 0;
    for (int k = 0; k < COPIES; k++) {
        double *t = time[k], both = t[0] < t[1] ? t[0] : t[1];
        printf("copy %s %s %d %.1f %.1f\n", l.label, argv[2], k, t[0], t[1]);
        t[0] = both;
        if (both < time[fast][0]) fast = k;
        if (both > time[slow][0]) slow = k;
    }
    for (size_t at = 0; at < size; at += PAGE) {
        place(fast, 0, size);
        place(slow, at, PAGE);
        double in = timed();
        place(slow, 0, size);
        place(fast, at, PAGE);
        printf("page %s %s %zx %.1f %.1f\n", l.label, argv[2], code - base + at, in, timed());
    }
}
