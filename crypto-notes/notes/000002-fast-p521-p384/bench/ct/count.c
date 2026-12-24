/* count.c: counts a raw event of the core in each call, by class of the secret scalar (x86-64, perf readable by user code).
 *
 *   count ADAPTER[:ARG] CURVE OP CALLS EVENT [-b] [-q step] [-s stride] [-t]
 *     CALLS  calls a class      EVENT  raw code in hex; 114 follows the page walks of Granite Rapids' data-dependent prefetcher
 *     -b     disable speculative store bypass
 *     -q     train the prefetcher before each call (train.h) at offsets 0 .. step - 1, then step .. 2 step - 1, and so on to 1023
 *     -s     the stride of the training in bytes, a multiple of 8 up to 2048 in size
 *     -t     other classes: random scalars with a zero in the top byte of each word, of the bytes as they lie in memory, of the number, of its half
 *
 * 128 scalars of each of four classes (random; runs of 8 and of 13 equal bits; one bit in 64 set) are called in random order.
 * The classed scalar is the only input, or the second of several; the others are random.  Calls that take far longer than most are left out.
 * One line for each training: lib,curve,op,ssbd,first offset,mean count of the random class, then difference and error for each other class.
 */
#define _GNU_SOURCE
#include <math.h>
#include <linux/perf_event.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#include "load.h"
#include "train.h"

typedef uint64_t u64;
typedef uint8_t u8;
enum { K = 4, R = 128, N = K * R, LEN = 200 };

static u64 state[2] = {88172645463325252ull, 77};
static u64 rnd(void) {
    u64 a = state[0], b = state[1];
    state[0] = b;
    a ^= a << 23;
    state[1] = a ^ b ^ (a >> 17) ^ (b >> 26);
    return state[1] + b;
}
static void shuffle(int *v) {
    for (int i = N - 1; i > 0; i--) {
        int k = (int)((rnd() >> 32) % (i + 1)), t = v[i];
        v[i] = v[k], v[k] = t;
    }
}
static int by_value(const void *a, const void *b) { return (*(u64 *)a > *(u64 *)b) - (*(u64 *)a < *(u64 *)b); }

static volatile struct perf_event_mmap_page *open_event(unsigned type, u64 config) {
    struct perf_event_attr a = {.type = type, .size = sizeof a, .config = config, .pinned = 1, .exclude_kernel = 1, .exclude_hv = 1};
    int fd = (int)syscall(SYS_perf_event_open, &a, 0, -1, -1, 0);
    struct perf_event_mmap_page *p = fd < 0 ? MAP_FAILED : mmap(0, 4096, PROT_READ, MAP_SHARED, fd, 0);
    if (p == MAP_FAILED || !p->cap_user_rdpmc || !p->index) fprintf(stderr, "count: no counter\n"), exit(2);
    return p;
}
#define READ(p) __rdpmc((int)(p)->index - 1)

static void fill(u8 *b, int len, int class) {
    int bits = len == 48 ? 384 : 521, run = class == 1 ? 8 : 13;
    memset(b, 0, len);
    for (int i = 0, on = 0; i < bits; i++) {
        if (class == 0) on = rnd() >> 40 & 1;
        else if (class == 3) on = (rnd() >> 40) % 64 == 0;
        else if (i % run == 1) on = rnd() >> 40 & 1;
        if (i == 0 && class) on = 1;
        if (on) b[len - 1 - i / 8] |= 1 << i % 8;
    }
    if (bits == 384 ? b[0] == 255 && b[8] == 255 && b[16] == 255 : b[1] == 255 && b[9] == 255 && b[17] == 255 && b[25] == 255) b[1] = 0; /* below n */
}

static void fill_tops(u8 *b, int at, int len, int class) { /* b + at is the scalar, big-endian; b is aligned */
    fill(b + at, len, 0);
    for (int i = 0; i < len; i++)
        if (class == 1 ? (at + i) % 8 == 7 : class && (len - 1 - i) % 8 == 7) b[at + i] = 0;
    if (class == 3) {
        if (len == 66) b[at] = 0;
        for (int i = 0; i < len; i++) b[at + i] = (u8)(b[at + i] << 1 | (i + 1 < len ? b[at + i + 1] >> 7 : 0));
    }
}

int main(int argc, char **argv) {
    int ssbd = 0, tops = 0, c;
    while ((c = getopt(argc, argv, "bq:s:t")) != -1) {
        if (c == 'b') ssbd = 1;
        else if (c == 'q') train_count = atoi(optarg);
        else if (c == 's') train_stride = atoi(optarg);
        else if (c == 't') tops = 1;
        else return 2;
    }
    argv += optind;
    if (argc - optind != 5) return fprintf(stderr, "usage: see the head of count.c\n"), 2;
    const struct ct_lib *lib = load(argv[0]);
    const struct ct_op *op = find(lib, argv[1], argv[2]);
    if (op->flags || inputs_len(op, NULL) > LEN) return fprintf(stderr, "count: no such operation on scalars\n"), 2;
    if (ssbd && prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE, 0, 0)) return fprintf(stderr, "count: cannot set SSBD\n"), 2;

    static u8 records[N][LEN], dealt[N][LEN], out[256] __attribute__((aligned(64))), page[8192] __attribute__((aligned(4096)));
    static int place[N], order[N];
    static u64 events[N], cycles[N], sorted[N];
    u8 *work = page + 1024 + getpid() % 32 * 64;
    int len = strcmp(op->set, "P-521") ? 48 : 66, parts = strchr(op->inputs, ',') ? 3 : 1;
    long sweeps = atol(argv[3]) / R;
    state[1] += getpid();
    for (int i = 0; i < 32; i++) rnd();
    for (int i = 0; i < N; i++) {
        place[i] = order[i] = i;
        for (int j = 0; j < parts; j++) fill(records[i] + j * len, len, j == (parts > 1) ? i % K : 0);
        if (tops) fill_tops(records[i], (parts > 1) * len, len, i % K);
    }
    volatile struct perf_event_mmap_page *clock = open_event(PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES);
    volatile struct perf_event_mmap_page *event = open_event(PERF_TYPE_RAW, strtoull(argv[4], 0, 16));
    train_setup();

    for (train_first = 0; train_first < (train_count ? 1024 : 1); train_first += train_count ? train_count : 1) {
        static double sum[N], kept[N];
        u64 top = 0;
        memset(sum, 0, sizeof sum), memset(kept, 0, sizeof kept);
        for (long t = -2; t < sweeps; t++) { /* two sweeps to warm up and to set the bound on cycles */
            shuffle(place);
            for (int i = 0; i < N; i++) memcpy(dealt[i], records[place[i]], LEN);
            shuffle(order);
            for (int j = -8; j < N; j++) {
                memcpy(work, dealt[order[j & (N - 1)]], LEN);
                train();
                _mm_lfence();
                u64 e0 = READ(event), c0 = READ(clock);
                _mm_lfence();
                op->run(op, out, work);
                _mm_lfence();
                u64 c1 = READ(clock), e1 = READ(event);
                _mm_lfence();
                if (j >= 0) events[j] = (e1 - e0) & 0xffffffffffff, cycles[j] = (c1 - c0) & 0xffffffffffff;
            }
            if (t < 0) {
                memcpy(sorted, cycles, sizeof sorted);
                qsort(sorted, N, sizeof *sorted, by_value);
                top = 3 * sorted[N * 9 / 10] - 2 * sorted[N / 2] + 20;
            } else
                for (int j = 0; j < N; j++)
                    if (cycles[j] <= top) kept[place[order[j]]]++, sum[place[order[j]]] += events[j];
        }
        double mean[K], error[K];
        for (int k = 0; k < K; k++) { /* the unit is the scalar */
            double x = 0, y = 0, n = 0;
            for (int r = k; r < N; r += K)
                if (kept[r]) x += sum[r] / kept[r], y += sum[r] * sum[r] / kept[r] / kept[r], n++;
            mean[k] = x / n, error[k] = sqrt(fmax(0, y / n - mean[k] * mean[k]) / (n - 1));
        }
        printf("%s,%s,%s,%d,%d,%.3f", lib->name, op->set, op->name, ssbd, train_count ? (int)train_first : -1, mean[0]);
        for (int k = 1; k < K; k++) printf(",%.3f,%.3f", mean[k] - mean[0], hypot(error[0], error[k]));
        printf("\n");
    }
    return 0;
}
