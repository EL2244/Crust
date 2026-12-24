/* The rank test and the search of hash_seeds_families.py, which builds and runs this file.
   A set of parties is a mask, with bit i - 1 for party i at the point a_i = i of GF(2^16), modulus 0x1100B.
   A set A of s holders among N gives d - (N - s) + 1 vectors (a_i^e p_A(a_i))_i, where p_A vanishes outside A.

   test N d t part parts ranks < masks
     visits each set C of t parties whose two lowest members stand at a place equal to part modulo parts. It counts the
     sets of the family that miss C and, if ranks is 1, finds the rank of their vectors. These vanish on C and have degree
     at most d, so their values at d + 1 - t points outside C fix them, and d + 1 - t is the full rank. It prints up to
     64 sets C with a lower rank, and then: sets visited, with a lower rank, missed by no set, least count.
   search N d t s tries ratio seed
     adds whole orbits under rotation until the sets that miss each C give d + 1 - t vectors or more. A step takes a random C
     with the least count and adds the best of tries random sets that miss it, where a set scores ratio^k for each C that it
     misses and that lacks k + 1 more sets. It prints one set of each orbit, and tests no rank. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
enum { ORDER = 65535, ZERO = 2 * ORDER, MOST = 1 << 16 };
static uint16_t EXP[ZERO + ORDER];              /* zero from place ZERO on, which stands for the logarithm of 0 */
static int LOG[1 << 16], N, d, t, M, ranks, *logs, *lists;
static u64 fam[MOST], seen, low, none, least = ~0ULL;

static int full_rank(u64 C, const int *list, int count) {
    int need = d + 1 - t, col[64], row[64][64], r = 0, n = 0;
    for (int i = 0; n < need; i++) if (!(C >> i & 1)) col[n++] = i;
    for (int x = 0; x < count && r < need; x++) {
        const int *p = logs + (size_t)list[x] * N;
        for (int e = 0; e <= d - N + __builtin_popcountll(fam[list[x]]) && r < need; e++) {
            uint16_t v[64];
            for (int k = 0; k < need; k++) v[k] = EXP[p[col[k]] + (e ? e * LOG[col[k] + 1] % ORDER : 0)];
            for (int k = 0; k < r; k++) {           /* row k has 1 in column k and zeros before it */
                if (!v[k]) continue;
                int q = LOG[v[k]];
                for (int i = k + 1; i < need; i++) v[i] ^= EXP[q + row[k][i]];
            }
            int at = r;
            while (at < need && !v[at]) at++;
            if (at == need) continue;
            if (at != r) {                          /* the new pivot moves to column r */
                int c = col[at]; col[at] = col[r]; col[r] = c;
                uint16_t w = v[at]; v[at] = v[r]; v[r] = w;
                for (int k = 0; k < r; k++) { c = row[k][at]; row[k][at] = row[k][r]; row[k][r] = c; }
            }
            int inverse = ORDER - LOG[v[r]];
            for (int i = r + 1; i < need; i++) row[r][i] = !v[i] ? ZERO : LOG[v[i]] + inverse - (LOG[v[i]] + inverse >= ORDER) * ORDER;
            r++;
        }
    }
    return r == need;
}

static int without(const int *list, int count, int p, int *out) {
    int n = 0;
    for (int x = 0; x < count; x++) { out[n] = list[x]; n += !(fam[list[x]] >> p & 1); }
    return n;
}

static void visit(int from, int k, u64 C, int *list, int count) {
    if (k == t) {
        seen++;
        none += count == 0;
        if ((u64)count < least) least = count;
        if (ranks && !full_rank(C, list, count) && low++ < 64) printf("%llx\n", (unsigned long long)C);
        return;
    }
    for (int p = from; p <= N - (t - k); p++) visit(p + 1, k + 1, C | 1ULL << p, list + M + 1, without(list, count, p, list + M + 1));
}

static int test(int part, int parts) {
    if (parts < 1 || t < 2) return fputs("bad t or parts\n", stderr), 2;
    unsigned long long mask;
    unsigned x = 1;
    for (int i = 0; i < ORDER; i++) {
        if (i && x == 1) return puts("x does not generate the field"), 1;
        EXP[i] = EXP[i + ORDER] = x; LOG[x] = i;
        x = x << 1 ^ (x >> 15) * 0x1100B;
    }
    while (scanf("%llx", &mask) == 1) { if (M == MOST) return fputs("too many sets\n", stderr), 2; fam[M++] = mask; }
    logs = malloc(sizeof(int) * M * N);
    lists = malloc(sizeof(int) * (M + 1) * (t + 1));
    if (!logs || !lists) return fputs("out of memory\n", stderr), 2;
    for (int b = 0; b < M; b++) {
        lists[b] = b;
        for (int i = 0; i < N; i++) {
            int sum = 0;
            for (int j = 0; j < N; j++) if (!(fam[b] >> j & 1) && j != i) sum = (sum + LOG[(i + 1) ^ (j + 1)]) % ORDER;
            logs[(size_t)b * N + i] = fam[b] >> i & 1 ? sum : ZERO;
        }
    }
    int place = 0, *one = lists + M + 1, *two = one + M + 1;
    for (int a = 0; a < N; a++) {
        int n = without(lists, M, a, one);
        for (int b = a + 1; b < N; b++) if (place++ % parts == part) visit(b + 1, 2, 1ULL << a | 1ULL << b, two, without(one, n, b, two));
    }
    printf("%llu %llu %llu %llu\n", (unsigned long long)seen, (unsigned long long)low, (unsigned long long)none, (unsigned long long)least);
    return 0;
}

static u64 binom[65][65], state = 0x2545F4914F6CDD1DULL;
static unsigned char *counts;
static double weight[256];
static int outside[64];
static u64 draw(void) { state ^= state << 13; state ^= state >> 7; state ^= state << 17; return state; }
static u64 turn(u64 A, int r) { return r ? (A << r | A >> (N - r)) & ((1ULL << N) - 1) : A; }

/* Walks over the sets of k among the first n parties outside A. The set {c_1 < ... < c_t} has the place sum of binom(c_i, i). */
static double walk(int n, int k, u64 place, int add) {
    double sum = 0;
    if (k > 1) for (int j = k - 1; j < n; j++) sum += walk(j, k - 1, place + binom[outside[j]][k], add);
    else if (add) for (int j = 0; j < n; j++) counts[place + outside[j]] += counts[place + outside[j]] < 255;
    else for (int j = 0; j < n; j++) sum += weight[counts[place + outside[j]]];
    return sum;
}

static double over(u64 A, int add) {
    int n = 0;
    for (int i = 0; i < N; i++) if (!(A >> i & 1)) outside[n++] = i;
    return walk(n, t, 0, add);
}

static int search(int s, int tries, double ratio) {
    if (N > 63 || s < 1 || s > N - t || d - N + s < 0) return fputs("bad N or s\n", stderr), 2;
    int each = d - N + s + 1, goal = (d + 1 - t + each - 1) / each;
    for (int i = 0; i < 65; i++) for (int j = 0; j <= i; j++) binom[i][j] = j && j < i ? binom[i - 1][j - 1] + binom[i - 1][j] : 1;
    u64 all = binom[N][t];
    if (!(counts = calloc(all, 1))) return fputs("out of memory\n", stderr), 2;
    for (int c = goal - 1; c >= 0; c--) weight[c] = c == goal - 1 ? 1 : weight[c + 1] * ratio;
    for (;;) {
        unsigned char min = 255;
        u64 ties = 0, place = 0, C = 0, best = 0;
        for (u64 i = 0; i < all; i++) min = counts[i] < min ? counts[i] : min;
        if (min >= goal) return 0;
        for (u64 i = 0; i < all; i++) ties += counts[i] == min;
        for (u64 skip = draw() % ties + 1; skip; skip--) place = (unsigned char *)memchr(counts + place, min, all - place) - counts + 1;
        place--;
        for (int k = t, c = N - 1; k; k--, c--) {
            while (binom[c][k] > place) c--;
            C |= 1ULL << c; place -= binom[c][k];
        }
        double top = -1;
        for (int k = 0; k < tries; k++) {
            int pool[64], n = 0, known = 0;
            u64 A = 0;
            for (int i = 0; i < N; i++) if (!(C >> i & 1)) pool[n++] = i;
            for (int i = 0; i < s; i++) { int j = i + draw() % (n - i); A |= 1ULL << pool[j]; pool[j] = pool[i]; }
            for (int b = 0; b < M; b++) known |= fam[b] == A;
            double score = known ? -1 : over(A, 0);
            if (score > top) top = score, best = A;
        }
        if (!best) continue;
        printf("%llx\n", (unsigned long long)best);
        fflush(stdout);
        for (int r = 0; r < N && (!r || turn(best, r) != best); r++) { fam[M++] = turn(best, r); over(turn(best, r), 1); }
        if (M + N > MOST) return puts("the family outgrows its table"), 1;
    }
}

int main(int argc, char **argv) {
    if (argc < 8) return 2;
    N = atoi(argv[2]); d = atoi(argv[3]); t = atoi(argv[4]);
    if (N < 1 || N > 64 || t < 1 || t > N || d >= N) return fputs("bad N, d or t\n", stderr), 2;
    if (!strcmp(argv[1], "test")) return ranks = atoi(argv[7]), test(atoi(argv[5]), atoi(argv[6]));
    if (argc < 9) return 2;
    state ^= atoll(argv[8]) * 0x9E3779B97F4A7C15ULL;
    return search(atoi(argv[5]), atoi(argv[6]), atof(argv[7]));
}
