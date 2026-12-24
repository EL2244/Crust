/* Adds 1,280 pieces, each times the W coordinates of a weight, into W planes, for a new weight in each round.
   The last two lines are for residues with no reduction: 23 bits times 23, and 64 bits times 49, summed in twice the width.
   Use: PROGRAM ROUNDS. A line gives W, the bits of a word, nanoseconds of processor time for one piece, and the sum of all planes. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
enum { N = 1280 };

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}

static uint64_t next(uint64_t *s) { return *s = *s * 6364136223846793005ull + 1442695040888963407ull; }

#define TIMED(T, BITS)                                                                  \
    static void timed##BITS(int w, long rounds) {                                       \
        static T plane[8][N] __attribute__((aligned(64))), x[N] __attribute__((aligned(64))); \
        uint64_t s = 1, sum = 0;                                                        \
        for (int i = 0; i < N; i++) x[i] = (T)(next(&s) >> (64 - BITS));                \
        for (int k = 0; k < 8; k++)                                                     \
            for (int i = 0; i < N; i++) plane[k][i] = 0;                                \
        double start = now();                                                           \
        for (long r = 0; r < rounds; r++) {                                             \
            for (int k = 0; k < w; k++) {                                               \
                T m = (T)(next(&s) >> (64 - BITS)), *p = plane[k];                      \
                for (int i = 0; i < N; i++) p[i] += (T)((uint##BITS##_wide)m * x[i]);   \
            }                                                                           \
            x[r % N] ^= (T)(s >> (64 - BITS)); /* the pieces change, so no round repeats */ \
        }                                                                               \
        double ns = (now() - start) / rounds / N * 1e9;                                 \
        for (int k = 0; k < w; k++)                                                     \
            for (int i = 0; i < N; i++) sum += plane[k][i];                             \
        printf("%d %d %.4f %llu\n", w, BITS, ns, (unsigned long long)sum);              \
    }

typedef uint32_t uint16_wide, uint32_wide;
typedef uint64_t uint64_wide;
TIMED(uint16_t, 16)
TIMED(uint32_t, 32)
TIMED(uint64_t, 64)

#define SUMMED(T, WIDE, BITS, WEIGHT)                                                   \
    static void summed##WEIGHT(long rounds) {                                           \
        static T x[N] __attribute__((aligned(64)));                                     \
        static WIDE plane[N] __attribute__((aligned(64)));                              \
        uint64_t s = 1, sum = 0;                                                        \
        for (int i = 0; i < N; i++) x[i] = (T)(next(&s) >> (64 - BITS));                \
        double start = now();                                                           \
        for (long r = 0; r < rounds; r++) {                                             \
            T m = (T)(next(&s) >> (64 - WEIGHT));                                       \
            for (int i = 0; i < N; i++) plane[i] += (WIDE)m * x[i];                     \
            x[r % N] ^= (T)(s >> (64 - BITS));                                          \
        }                                                                               \
        double ns = (now() - start) / rounds / N * 1e9;                                 \
        for (int i = 0; i < N; i++) sum += (uint64_t)(plane[i] >> (4 * sizeof(T)));     \
        printf("1 %d %.4f %llu\n", WEIGHT, ns, (unsigned long long)sum);                \
    }

SUMMED(uint32_t, uint64_t, 23, 23)
SUMMED(uint64_t, unsigned __int128, 64, 49)

int main(int argc, char **argv) {
    long rounds = argc > 1 ? atol(argv[1]) : 1;
    if (rounds < 1) { fprintf(stderr, "rounds must be a positive integer\n"); return 2; }
    for (int w = 5; w <= 8; w++) {
        if (w == 7) continue;
        timed16(w, rounds);
        timed32(w, rounds);
        timed64(w, rounds);
    }
    summed23(rounds);
    summed49(rounds);
}
