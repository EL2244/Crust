/* aim.c: does a call make a data-dependent prefetcher load from a word of a secret?  x86-64.
 *
 *   aim ADAPTER[:ARG] CURVE OP TABLE CALLS [-b] [-s stride | -w from-to]
 *     TABLE  from aim.py: for each form, eight records of 256 bytes in which the words of a secret, in that form, are addresses of nine lines of this program
 *     -b     disable speculative store bypass
 *     -s     train the prefetcher before each call (train.h) with this stride, at offsets 0 .. 15, then 16 .. 31, and so on to 1023
 *     -w     untrained, with the stack moved through 1 MiB in steps of 32 bytes; places are its addresses modulo 1 MiB, those in the range (hex) are tried,
 *            and for each form the one with the most hits on a line is printed
 *   The operation "control" is one load at code offset 200, sixteen words before a word of the record.
 *
 * The lines are flushed before the call and timed after it.  One line of output for each form and training: form, first offset (-1: none) or place, calls
 * that succeeded, and for each of the nine lines the calls after which it was in the cache.  The program touches only lines of its own.
 */
#define _GNU_SOURCE
#include <sys/prctl.h>
#include <unistd.h>
#include "load.h"
#include "train.h"

#define BASE 0x3c5a10000000ull /* as in aim.py */
#define LINE(j) ((volatile char *)(BASE + (j) * 0x11000 + 0x840))
enum { FORMS = 16, SIZE = 256, GROUP = 16, FAST = 200 /* ticks */ };

static int control(const struct ct_op *op, uint8_t *out, const uint8_t *in) {
    uint64_t x;
    (void)op;
    __asm__ volatile("jmp 1f\n\t.p2align 10\n\t.skip 200, 0x90\n1:\tmov (%1),%0" : "=r"(x) : "r"(in - 120) : "memory");
    for (volatile int i = 0; i < 300; i++) {}
    *out = (uint8_t)x;
    return 0;
}

static uintptr_t where;
static __attribute__((noinline)) int below(int bytes, const struct ct_op *op, uint8_t *out, const uint8_t *in) {
    volatile char *p = __builtin_alloca(bytes + 16);
    *p = 0;
    where = (uintptr_t)p;
    int status = op->run(op, out, in);
    __asm__ volatile("" ::: "memory");
    return status;
}

static void print(int form, int at, int good, const int *hits) {
    printf("%d %d %d", form, at, good);
    for (int j = 0; j < 9; j++) printf(" %d", hits[j]);
    printf("\n");
}

int main(int argc, char **argv) {
    int trained = 0, places = 1, c;
    unsigned from = 0, to = ~0u;
    while ((c = getopt(argc, argv, "bs:w:")) != -1) {
        if (c == 's') trained = 1, train_stride = atoi(optarg);
        else if (c == 'w') places = 1 << 15, sscanf(optarg, "%x-%x", &from, &to);
        else if (c != 'b' || prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0)) return 2;
    }
    argv += optind;
    if (argc - optind != 5) return fprintf(stderr, "usage: see the head of aim.c\n"), 2;
    static const struct ct_op own = {.run = control};
    const struct ct_op *op = strcmp(argv[2], "control") ? find(load(argv[0]), argv[1], argv[2]) : &own;
    if (mmap((void *)BASE, 1 << 20, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE, -1, 0) == MAP_FAILED) return 2;
    madvise((void *)BASE, 1 << 20, MADV_NOHUGEPAGE);
    memset((void *)BASE, 1, 1 << 20);

    static uint8_t records[FORMS][8][SIZE], out[SIZE] __attribute__((aligned(64))), page[8192] __attribute__((aligned(4096)));
    uint8_t *work = page + 1024 + getpid() % 32 * 64;
    FILE *f = fopen(argv[3], "rb");
    if (!f) return 2;
    int forms = (int)fread(records, sizeof *records, FORMS, f), calls = atoi(argv[4]);
    train_setup();
    train_count = trained ? GROUP : 0;
    memcpy(work, records[0][0], SIZE), below(0, op, out, work);
    uintptr_t first = where;
    static struct { int most, place, good, hits[9]; } top[FORMS];
    for (int place = 0; trained ? train_first < 1024 : place < places; trained ? (int)(train_first += GROUP) : place++)
        for (unsigned form = 0, at = (first - 32 * place) & 0xfffff; (int)form < forms && from <= at && at < to; form++) {
            int hits[9] = {0}, good = 0;
            for (int i = 0; i < calls; i++) {
                memcpy(work, records[form][i & 7], SIZE);
                for (int j = 0; j < 9; j++) _mm_clflush((void *)LINE(j));
                train();
                for (int j = trained ? 1024 : 0; j; j--) __asm__ volatile(""); /* until the loads of the training are back */
                _mm_lfence();
                good += below(32 * place, op, out, work) == 0;
                _mm_mfence();
                for (int k = 0; k < 9; k++) {
                    int j = (4 * k + i) % 9;
                    unsigned aux;
                    _mm_lfence();
                    uint64_t t = __rdtscp(&aux);
                    _mm_lfence();
                    (void)*LINE(j);
                    _mm_lfence();
                    hits[j] += __rdtscp(&aux) - t < FAST;
                }
            }
            if (places == 1) print(form, trained ? (int)train_first : -1, good, hits);
            for (int j = 0; j < 9; j++)
                if (hits[j] > top[form].most || !top[form].good) top[form].most = hits[j], top[form].place = at, top[form].good = good, memcpy(top[form].hits, hits, sizeof hits);
        }
    for (int form = 0; places > 1 && form < forms; form++) print(form, top[form].place, top[form].good, top[form].hits);
    return 0;
}
