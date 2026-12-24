/* The inner loop of search.py: lays a routine out in memory in a given order, gives its names registers,
 * and times it against another. */
#include "../../bench/clock.h"
#include <alloca.h>
#include <math.h>
#include <sched.h>
#include <sys/mman.h>

typedef int64_t i64;
typedef uint64_t u64;
enum { ROOM = 1 << 16, LONGEST = 2048, NOP = 0xd503201f };

/* Registers are bits of a mask: general ones from 0, vector ones from 32. A name from 1 << 16 is of a
 * vector register, and field has a one at the low end of each place of it in the instruction word. */
typedef struct { i64 at, length, name[4], field[4], reads, writes, load, target; } instruction;
/* Instructions that stay together. With choice >= 0 the unit is there when state[choice] is form. */
typedef struct { i64 first, count, choice, form; } unit;
/* The first units go in the order at state + order, and the others follow. state[place] is the place of the
 * block in a line of 16 instructions, or -1. */
typedef struct { i64 first, count, order, ordered, place; } block;
/* What a move may change: an order, with its first block and the pairs of units that keep their order, a
 * choice in it, or a place. */
typedef struct { i64 kind, at, count, block; const char *clash; } knob;
enum { ORDER, CHOICE, PLACE };
typedef struct {
    const uint8_t *bytes;
    const instruction *code;
    const unit *units;
    const block *blocks;
    const knob *knobs;
    const u64 (*calls)[8];
    i64 blocks_count, knobs_count, calls_count, size, spare;
} job;

static int present(const unit *u, const int *state) { return u->choice < 0 || state[u->choice] == u->form; }

/* While registers are missing, only the units that bear on them count. */
static int fitting;
static int counts(const job *j, const unit *u) {
    const instruction *first = j->code + u->first;
    return !fitting || first->name[0] >= 0 || first->reads || first->writes;
}

/* The rule of allocated in gen_frodo_aarch64.py, for both kinds of register. Returns zero if every name got a register, and otherwise
 * the sum over the others of the places by which the nearest free register is taken too long or wanted too soon. */
static int allocate(const job *j, const instruction **line, int n, uint32_t *word) {
    static int last[1 << 17], given[1 << 17];
    struct { int from, to, r; } gap[256];
    int gaps = 0, read[64] = {0}, missing = 0;
    for (u64 m = j->spare; m; m &= m - 1) gap[gaps].from = 0, gap[gaps].to = n, gap[gaps++].r = __builtin_ctzll(m);
    for (int at = 0; at < n; at++) {
        for (const i64 *v = line[at]->name; *v >= 0; v++) last[*v] = at, given[*v] = -1;
        for (u64 m = line[at]->reads; m; m &= m - 1) read[__builtin_ctzll(m)] = at;
        for (u64 m = line[at]->writes; m; m &= m - 1) {
            int r = __builtin_ctzll(m);
            gap[gaps].from = read[r], gap[gaps].to = at, gap[gaps++].r = r;
        }
    }
    for (int at = 0; at < n; at++) {
        word[at] = 0;
        for (int k = 0, v; (v = line[at]->name[k]) >= 0; k++) {
            if (given[v] < 0) {
                int now = at && line[at]->load ? at - 1 : at, best = -1, least = 1 << 30;
                for (int g = 0; g < gaps; g++) {
                    int late = gap[g].from - now, early = last[v] - gap[g].to;
                    int key = ((late > 0 ? late : 0) + (early > 0 ? early : 0)) << 17 | gap[g].to << 6 | gap[g].r;
                    if (gap[g].r >> 5 == v >> 16 && key < least) least = key, best = g;
                }
                missing += least >> 17;
                given[v] = gap[best].r & 31;
                gap[best].from = last[v] > at ? last[v] : at + 1;
            }
            word[at] |= given[v] * line[at]->field[k];
        }
    }
    return missing;
}

/* Writes the routine to out and returns its length, or minus what allocate found missing.
 * Without out, looks only at the blocks in the order at state + only. */
int lay(const job *j, const int *state, uint8_t *out, int only) {
    static const instruction *line[LONGEST];
    static uint32_t word[LONGEST];
    int start[64], jump[64], target[64], jumps = 0, length = 0, missing = 0;
    for (int b = 0; b < j->blocks_count; b++) {
        const block *p = j->blocks + b;
        int n = 0;
        if (!out && (p->order != only || (fitting == 1 && b != j->knobs->block))) continue;
        for (int i = 0; i < p->count; i++) {
            const unit *u = j->units + p->first + (i < p->ordered ? state[p->order + i] : i);
            for (int k = 0; k < u->count && present(u, state) && counts(j, u); k++) line[n++] = j->code + u->first + k;
        }
        missing += allocate(j, line, n, word);
        if (!out) continue;
        for (; p->place >= 0 && state[p->place] >= 0 && length / 4 % 16 != state[p->place]; length += 4)
            *(uint32_t *)(out + length) = NOP;
        start[b] = length;
        for (int i = 0; i < n; length += line[i++]->length) {
            memcpy(out + length, j->bytes + line[i]->at, line[i]->length);
            if (word[i]) *(uint32_t *)(out + length) |= word[i];
            if (line[i]->target >= 0) jump[jumps] = length, target[jumps++] = line[i]->target;
        }
    }
    while (jumps--) *(uint32_t *)(out + jump[jumps]) |= ((start[target[jumps]] - jump[jumps]) / 4 & 0x7ffff) << 5;
    if (out) __builtin___clear_cache((char *)out, (char *)out + length);
    return missing ? -missing : length;
}

static u64 seed = 1;
static int below(int n) {
    seed = seed * 6364136223846793005 + 1442695040888963407;
    return (seed >> 33) % n;
}

static double uniform(void) { return (below(1 << 30) + 1.0) / (1 << 30); }

/* Whether the unit at i has to keep its order with the one at k. */
static int bound(const job *j, const knob *o, const int *state, int i, int k) {
    const int *p = state + o->at;
    return o->clash[p[i] * o->count + p[k]] && present(j->units + j->blocks[o->block].first + p[k], state);
}

static void shift(int *p, int from, int to) {
    int moved = p[from], step = to > from ? 1 : -1;
    for (; from != to; from += step) p[from] = p[from + step];
    p[to] = moved;
}

/* Moves the unit at i by up to reach places, as far as its dependences allow. */
static void slide(const job *j, const knob *o, int *state, int i, int reach) {
    const unit *u = j->units + j->blocks[o->block].first;
    int step = reach > 0 ? 1 : -1, to = i;
    while (reach && to + step >= 0 && to + step < o->count && !bound(j, o, state, i, to + step))
        to += step, reach -= step * counts(j, u + state[o->at + to]);
    shift(state + o->at, i, to);
}

/* Takes the other form of a choice. Its units go as near to the last unit of the old form as they may. */
static int exchange(const job *j, const knob *o, int *state, int choice) {
    const unit *u = j->units + j->blocks[o->block].first;
    int *p = state + o->at, n = o->count, near = 0;
    for (int i = 0; i < n; i++)
        if (u[p[i]].choice == choice && present(u + p[i], state)) near = p[i];
    state[choice] ^= 1;
    for (int new = 0; new < n; new++) {
        if (u[new].choice != choice || !present(u + new, state)) continue;
        int i = 0, low = 0, high = n - 1, to = 0;
        while (p[i] != new) i++;
        shift(p, i, n - 1);
        for (int k = 0; k < n - 1; k++) {
            if (p[k] == near) to = k + 1;
            if (!bound(j, o, state, n - 1, k) || (u[p[k]].choice == choice && p[k] > new)) continue;
            if (p[k] < new) low = k + 1;
            else if (k < high) high = k;
        }
        if (low > high) return 0;
        shift(p, n - 1, to < low ? low : to > high ? high : to);
        near = new;
    }
    return 1;
}

/* One random move. Returns the order whose blocks it changed, -1 for a place, or -2 if it failed. */
static int move(const job *j, int *state) {
    const knob *k = j->knobs + below(j->knobs_count);
    if (fitting && k->kind != ORDER) return -2;
    if (k->kind == PLACE) return state[k->at] = below(17) - 1, -1;
    if (k->kind == CHOICE) return exchange(j, j->knobs + k->block, state, k->at) ? j->knobs[k->block].at : -2;
    int centre = below(k->count), count = below(3) ? 1 : 2 + below(4);
    for (int m = 0; m < count; m++) {
        int reach = 1 + below(1 << below(6)), i = (centre + (m ? below(12) : 0)) % k->count;
        const unit *u = j->units + j->blocks[k->block].first + state[k->at + i];
        if (counts(j, u)) slide(j, k, state, i, below(2) ? reach : -reach);
    }
    return k->at;
}

static double seconds(void) { return ticks() / ticks_per_us / 1e6; }

/* Anneals the one order that may change on what allocate finds missing, gently and then again and again from
 * a higher heat, first in one of its blocks and then in all. Returns zero if every name got a register. */
int fit(const job *j, int *state, double limit) {
    enum { PERIOD = 200000 };
    int saved[j->size], missing = 0;
    double end = seconds() + limit;
    for (fitting = 1; fitting < 3 && j->knobs_count && !missing; fitting++) {
        missing = -lay(j, state, NULL, j->knobs->at);
        for (i64 n = 0; missing && seconds() < end; n++) {
            double heat = (n < PERIOD ? 0.3 : 1.2) * (PERIOD - n % PERIOD) / PERIOD;
            memcpy(saved, state, sizeof saved);
            int now = move(j, state) < 0 ? 1 << 30 : -lay(j, state, NULL, j->knobs->at);
            if (now - missing <= -heat * log(uniform())) missing = now;
            else memcpy(state, saved, sizeof saved);
        }
    }
    fitting = 0;
    return missing;
}

/* The calls of the job, each at another depth of the stack. */
__attribute__((noinline)) static void call(const job *j, const uint8_t *code) {
    volatile char *pad = alloca(((u64)__builtin_frame_address(0) & 4095) + 16);
    for (const u64(*a)[8] = j->calls; a < j->calls + j->calls_count; a++) {
        *(pad = alloca(528)) = 0;
        ((void (*)(u64, u64, u64, u64, u64, u64, u64, u64))code)(
            (*a)[0], (*a)[1], (*a)[2], (*a)[3], (*a)[4], (*a)[5], (*a)[6], (*a)[7]);
    }
}

double run(const job *j, const uint8_t *code, int times) {
    u64 start = ticks();
    while (times--) call(j, code);
    return ticks() - start;
}

static double lower_half(double *v, int n) {
    double sum = 0;
    qsort(v, n, sizeof *v, by_value);
    for (int i = 0; i < (n + 1) / 2; i++) sum += v[i];
    return sum / ((n + 1) / 2);
}

/* The time of b over the time of a, run in turn, from the lower half of n samples of each. */
static double duel(const job *j, const uint8_t *a, const uint8_t *b, int n) {
    double x[n], y[n];
    run(j, a, 1), run(j, b, 1);
    for (int i = 0; i < n; i++) x[i] = run(j, a, 1), y[i] = run(j, b, 1);
    return lower_half(y, n) / lower_half(x, n);
}

/* Ticks for the calls when they have been repeated for a while. Some orders then settle at a slower pace. */
static double steady(const job *j, const uint8_t *code) {
    double x[20];
    for (int i = 0; i < 40; i++) x[i % 20] = run(j, code, 32) / 32;
    return lower_half(x, 20);
}

double long_duel(const job *j, const uint8_t *a, const uint8_t *b) {
    double x[3], y[3];
    for (int i = 0; i < 3; i++) x[i] = steady(j, a), y[i] = steady(j, b);
    return lower_half(y, 3) / lower_half(x, 3);
}

double cycles_of(const job *j, const uint8_t *code) { return steady(j, code) / ticks_per_us * core_ghz() * 1e3; }

static void pin(int processor) {
    cpu_set_t one;
    CPU_ZERO(&one);
    CPU_SET(processor, &one);
    sched_setaffinity(0, sizeof one, &one);
}

/* Other work on the core or its sibling thread slows the code down. If it takes 3% longer than at its best
 * so far, or if it is new, the thread tries other processors and stays on the one where it runs fastest. */
void settle(const job *j, const uint8_t *code, int new) {
    static cpu_set_t allowed;
    static double least;
    static int here = -1;
    double fastest = 1e18, x[9];
    int best = here;
    if (here < 0) sched_getaffinity(0, sizeof allowed, &allowed);
    if (new) least = 0;
    for (int try = 0; try <= 16 && fastest > 1.03 * least; try++) {
        if (try || here < 0) {
            do here = below(CPU_SETSIZE); while (!CPU_ISSET(here, &allowed));
            pin(here);
            for (double end = seconds() + 0.002; seconds() < end;) run(j, code, 1);
        }
        for (int i = 0; i < 9; i++) x[i] = run(j, code, 1);
        double spent = lower_half(x, 9);
        if (spent < fastest) fastest = spent, best = here;
    }
    pin(here = best);
    least = new || fastest < least ? fastest : 1.002 * least;
}

static uint8_t *room(void) {
    return mmap(NULL, ROOM, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
}

void flush(char *code, int length) { __builtin___clear_cache(code, code + length); }

void begin(u64 s) { seed = s, clock_init(); }

/* Simulated annealing. A move is kept if the new code takes less than 1 - t ln u times as long as the old,
 * twice, for u uniform and t falling from heat to zero. Now and then the code meets the best so far in
 * longer duels, and goes back to it if it has fallen well behind. Returns the number of moves timed. */
i64 anneal(const job *j, int *best, double limit, double heat) {
    static uint8_t *now, *next, *champion;
    int state[j->size], saved[j->size], length, other;
    i64 timed = 0;
    if (!now) now = room(), next = room(), champion = room();
    memcpy(state, best, sizeof state);
    length = lay(j, state, now, -1), lay(j, best, champion, -1);
    if (j->knobs_count) settle(j, champion, 1);
    for (double start = seconds(), left = 1; left > 0 && j->knobs_count;) {
        left = 1 - (seconds() - start) / limit;
        double t = heat * left;
        memcpy(saved, state, sizeof state);
        int order = move(j, state), keep = 0, meet = left <= 0;
        if (order > -2 && (order < 0 || lay(j, state, NULL, order) == 0)) {
            other = lay(j, state, next, -1);
            keep = other == length && !memcmp(now, next, length);
            if (!keep) {
                double bar = 1 - t * log(uniform());
                keep = duel(j, now, next, 3) < bar && duel(j, now, next, 15) < bar;
                meet |= ++timed % 1000 == 0;
            }
        }
        if (keep) {
            uint8_t *old = now;
            now = next, next = old, length = other;
        } else {
            memcpy(state, saved, sizeof state);
        }
        if (!meet) continue;
        settle(j, champion, 0);
        double ratio = duel(j, champion, now, 200);
        if (ratio < 0.9995) ratio = long_duel(j, champion, now);
        if (ratio < 0.9995) {
            memcpy(best, state, sizeof state), lay(j, best, champion, -1);
        } else if (ratio > 1.002 + 8 * t) {
            memcpy(state, best, sizeof state), length = lay(j, state, now, -1);
        }
    }
    return timed;
}

/* A move by its seed, whether it starts from the base again, and the time after it over that of the base. */
typedef struct { double seed, fresh, ratio; } offer;

static int replay(const job *j, int *state, u64 s) {
    u64 own = seed;
    seed = s;
    int order = move(j, state);
    seed = own;
    return order;
}

/* One turn of a search on two processors, for the least mean of the two times. held has the best state and
 * the base, behind the base's time over the best's on the other processor, and offers its count moves, or count is
 * negative at the first turn. Takes the best of the offers as the base, and replaces all these by its own. */
int turn(const job *j, int *out, int *held, double *behind, offer *offers, int count, int most, double limit) {
    static uint8_t *code[3];
    int *best = held, *base = held + j->size, state[j->size], saved[j->size], size = sizeof state, length;
    if (!code[0]) code[0] = room(), code[1] = room(), code[2] = room();
    if (count < 0) memcpy(best, out, size), memcpy(base, out, size), *behind = 1;
    lay(j, best, code[0], -1), lay(j, base, code[1], -1);
    settle(j, code[0], 1);
    double mean = (long_duel(j, code[0], code[1]) + *behind) / 2, least = 0.9995;
    if (mean < 0.9995) memcpy(best, base, size), lay(j, best, code[0], -1);
    if (mean > 1.003) memcpy(base, best, size), count = 0;
    memcpy(saved, base, size);
    for (offer *o = offers; o < offers + count; o++) {
        if (o->fresh) memcpy(state, base, size);
        replay(j, state, o->seed), lay(j, state, code[2], -1);
        for (int n = 3; n < 100 && (mean = (duel(j, code[1], code[2], n) + o->ratio) / 2) < least; n *= 5)
            if (n == 75) least = mean, memcpy(saved, state, size);
    }
    memcpy(base, saved, size), length = lay(j, base, code[1], -1);
    *behind = long_duel(j, code[0], code[1]);
    count = 0;
    for (double end = seconds() + limit, left = 0, fresh = 1; seconds() < end && count < most;) {
        if (!left) memcpy(state, base, size), left = 1 << below(6), fresh = 1;
        memcpy(saved, state, size);
        double s = below(1 << 30), ratio = 2;
        int order = replay(j, state, s);
        if (order > -2 && (order < 0 || lay(j, state, NULL, order) == 0) &&
            (lay(j, state, code[2], -1) != length || memcmp(code[1], code[2], length)) &&
            duel(j, code[1], code[2], 3) < 1.004)
            ratio = duel(j, code[1], code[2], 15);
        if (ratio < 1.004) offers[count++] = (offer){s, fresh, ratio}, fresh = 0, left--;
        else memcpy(state, saved, size);
    }
    memcpy(out, best, size);
    return count;
}
