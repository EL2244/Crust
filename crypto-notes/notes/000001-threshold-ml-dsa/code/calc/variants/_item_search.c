/* Visits all states of a product of honest parties (_item_search.py says what the tables mean). */
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef struct { const int32_t *first, *to, *guard; const u64 *calls; const uint8_t *bad; } Party;
typedef struct { int parties, events; const u64 *wait, *need, *left; const int32_t *batch, *items, *goes; const uint8_t *clash; int after, before, spared; } Rules;
enum { BITS = 17, MASK = (1 << BITS) - 1, ORDER = 3 * BITS };

static u64 mix(u64 x) { x ^= x >> 31; x *= 0xff51afd7ed558ccdull; x ^= x >> 33; x *= 0xc4ceb9fe1a85ec53ull; return x ^ x >> 29; }
static int fresh(u64 *table, u64 size, u64 key) {
    for (u64 i = mix(key) & (size - 1);; i = (i + 1) & (size - 1)) {
        if (table[i] == key) return 0;
        if (!table[i]) { table[i] = key; return 1; }
    }
}
static u128 happened(const Rules *r, const u64 *calls) {
    u128 out = 0;
    for (int e = 0; e < r->events; e++) {
        int all = 1;
        for (int h = 0; h < r->parties; h++) all &= (calls[h] & r->need[e * r->parties + h]) == r->need[e * r->parties + h];
        out |= (u128)all << e;
    }
    return out;
}
static int named(const Rules *r, int e, const u64 *calls) {
    for (int h = 0; h < r->parties; h++) if (calls[h] & r->left[e * r->parties + h]) return r->items[e] & ~r->spared;
    return r->items[e];
}
/* A state is one number for each party and the list of batches that have gone on, in three bits each. Gives the faults that were met, one bit each.
   With stop set the search goes by length, ends at the first fault in stop and writes its schedule to path. */
u64 search(const Party *p, const Rules *r, u64 stop, u64 *states, int32_t *path) {
    u64 size = 1 << 16, room = 1 << 12, count = 1, head = 0, tail = 1, found = 0, *table = calloc(size, 8), *work = malloc(room * 8);
    uint32_t *from = stop ? malloc(room * 4) : 0, *move = stop ? malloc(room * 4) : 0;
    work[0] = 1ull << 63; fresh(table, size, work[0]); path[0] = -1;
    while (head < tail) {
        u64 at = stop ? head++ : --tail, s = work[at], calls[3], order = s >> ORDER & 0xfff; u128 old = 0; int known = 0;
        for (int h = 0; h < r->parties; h++) calls[h] = p[h].calls[s >> h * BITS & MASK];
        for (int h = 0; h < r->parties; h++) {
            int x = s >> h * BITS & MASK; u64 mine = calls[h];
            for (int t = p[h].first[x]; t < p[h].first[x + 1]; t++) {
                const u64 *w = r->wait + p[h].guard[t] * r->parties; int ok = 1, y = p[h].to[t];
                for (int g = 0; g < r->parties; g++) ok &= (calls[g] & w[g]) == w[g];
                if (!ok) continue;
                u64 faults = p[h].bad[y] ? 1ull << p[h].bad[y] : 0, later = order;
                if (p[h].calls[y] != mine) {
                    if (!known) { old = happened(r, calls); known = 1; }
                    calls[h] = p[h].calls[y]; u128 now = happened(r, calls); calls[h] = mine;
                    for (int e = 0; e < r->events; e++) if ((now & ~old) >> e & 1) {
                        for (int d = 0; d < r->events; d++) if (now >> d & 1) {
                            if (r->clash[e * r->events + d]) faults |= 1ull << r->clash[e * r->events + d];
                            if (r->goes[e] && !r->goes[d] && r->batch[d] != r->batch[e] && r->items[d] & named(r, e, calls)) faults |= 1ull << r->after;
                        }
                        if (r->goes[e]) later = later << 3 | (r->batch[e] + 1);
                        else for (u64 o = order; o && (int)(o & 7) - 1 != r->batch[e]; o >>= 3)
                            for (int d = 0; d < r->events; d++) if (r->goes[d] && r->batch[d] == (int)(o & 7) - 1 && named(r, d, calls) & r->items[e]) faults |= 1ull << r->before;
                    }
                }
                u64 n = (s & ~((u64)MASK << h * BITS) & ~(0xfffull << ORDER)) | (u64)y << h * BITS | later << ORDER;
                found |= faults;
                if (faults & stop) {
                    int k = 0; path[k++] = t * 4 + h;
                    for (u64 i = at; i; i = from[i]) path[k++] = move[i];
                    path[k] = -1; head = tail; goto done;
                }
                if (!fresh(table, size, n)) continue;
                if (tail == room) { room *= 2; work = realloc(work, room * 8); if (stop) { from = realloc(from, room * 4); move = realloc(move, room * 4); } }
                if (stop) { from[tail] = at; move[tail] = t * 4 + h; }
                work[tail++] = n;
                if (++count > size / 8 * 5) {
                    u64 *wide = calloc(2 * size, 8);
                    for (u64 i = 0; i < size; i++) if (table[i]) fresh(wide, 2 * size, table[i]);
                    free(table); table = wide; size *= 2;
                }
            }
        }
    }
done:
    free(table); free(work); free(from); free(move); *states = count; return found;
}
