/* Reads the log of instrumented calls (program.py): which registers and stored bytes are still wanted around each block,
 * which memory operands keep their distance, and where the others overlap. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t s64; typedef uint8_t u8;
enum { READ = 1, KILL = 2, WRITE = 4, PROBE = 8, NEXT = 1, EXIT = 2, LATER = 4, MAXPAIR = 1 << 14 };
typedef struct { u64 use, def; s64 size, kind; } Ins;
typedef struct { s64 first, n, block, body; } Seg;                /* body: instructions that belong to the block */
typedef struct { s64 n, runs, seen, again, pairs; u64 in, out, exit, *first; s64 *class, *low, *flags, *pair; u8 *probe; s64 *lo, *hi, *writes, *rep; } Block;
static Ins *I; static Seg *S; static Block *B;
typedef struct { u64 word; s64 reader; u8 live, other; } Cell;
static Cell *H; static u64 mask = (1 << 22) - 1, floor_, top, from, upto;
static Cell *cell(u64 w) {
    u64 h = w * 0x9e3779b97f4a7c15 >> 40 & mask;
    while (H[h].word && H[h].word != w) h = (h + 1) & mask;
    if (!H[h].word) H[h] = (Cell){w, -1, (w * 8 >= floor_ && w * 8 < top) || (w * 8 >= from && w * 8 < upto) ? 0 : 255, 1};
    return &H[h];
}
#define WORDS(a, n) for (u64 w = (a) / 8; w <= ((a) + (n) - 1) / 8; w++)
static u8 part(u64 w, u64 a, u64 n) { u64 lo = a > 8 * w ? a - 8 * w : 0, hi = a + n < 8 * w + 8 ? a + n - 8 * w : 8; return (1 << hi) - (1 << lo); }
void tables(Ins *i, Seg *s, Block *b) { I = i; S = s; B = b; if (!H) H = malloc((mask + 1) * sizeof *H); }
static void refine(Block *b, u64 *a) {
    if (!b->seen++) { memcpy(b->first, a, b->n * 8); for (int i = 0; i < b->n; i++) b->class[i] = 0, b->low[i] = 64; }
    for (int i = 0; i < b->n; i++) {
        while ((a[i] ^ b->first[i]) & (b->low[i] - 1)) b->low[i] /= 2;
        s64 c = b->class[i], d = a[i] - b->first[i];
        if (c != i && d != a[c] - b->first[c]) {                    /* a class is named by its first member */
            for (int j = b->n - 1; j >= i; j--) if (b->class[j] == c && a[j] - b->first[j] == d) b->class[j] = i;
        }
    }
}
static void probe(Seg *s, Block *b, u64 *a, int bit) {
    u8 *p = b->probe;
    for (int i = 0, m = 0; i < s->body; i++) { Ins *x = &I[s->first + i]; if (!x->kind) continue;
        if (x->kind & PROBE) { for (int k = 0; k < x->size; k++) if (cell((a[m] + k) / 8)->live >> (a[m] + k) % 8 & 1) p[k] |= bit; p += x->size; }
        m++; }
}
/* first pass: classes and liveness; the bytes from low to high (the stack) and from a to z are dead at the end */
void liveness(u64 *log, s64 n, u64 low, u64 high, u64 a_, u64 z, u64 live, int count) {
    memset(H, 0, (mask + 1) * sizeof *H); floor_ = low; top = high; from = a_; upto = z;
    s64 end = n, t = 1L << 40, after = -1;
    for (s64 p = n - 1; p >= 0; p--) {
        if (log[p] >> 48 != 0x8000) continue;
        s64 id = log[p] & 0xffffffff, m = end - p - 1; Seg *s = &S[id]; u64 *a = log + p + 1; Block *b = s->block >= 0 ? &B[s->block] : 0; t--;
        if (b) { refine(b, a); b->runs += count; b->again += count && after == id; if (after != id) b->exit |= live; }
        for (int i = s->n - 1; i >= -1; i--) {
            if (b && i == s->body - 1) { b->out |= live; probe(s, b, a, 2);
                for (int j = 0, k = 0; j < s->body; j++) { Ins *x = &I[s->first + j]; if (!x->kind) continue;
                    if (x->kind & (KILL | WRITE)) WORDS(a[k], x->size) { Cell *c = cell(w);
                        if (c->live & part(w, a[k], x->size)) b->flags[k] |= after != id ? EXIT : c->reader == t + 1 ? NEXT | (c->other ? LATER : 0) : LATER; }
                    k++; } }
            if (i < 0) break;
            Ins *x = &I[s->first + i]; live = (live & ~x->def) | x->use;
            if (!x->kind) continue;
            if (--m < 0) abort();
            if (x->kind & KILL) WORDS(a[m], x->size) { Cell *c = cell(w); if (!(c->live &= ~part(w, a[m], x->size))) c->reader = -1, c->other = 0; }
            if (x->kind & READ) WORDS(a[m], x->size) { Cell *c = cell(w); if (c->live && c->reader != t) c->other = 1; c->live |= part(w, a[m], x->size); c->reader = t; }
        }
        if (m) abort();
        if (b) b->in |= live, probe(s, b, a, 1);
        end = p; after = id;
    }
}
/* second pass: (class, class, distance) wherever a class that is written meets another */
void overlaps(u64 *log, s64 n) {
    for (s64 p = 0; p < n; p++) {
        if (log[p] >> 48 != 0x8000 || S[log[p] & 0xffffffff].block < 0) continue;
        Block *b = &B[S[log[p] & 0xffffffff].block]; u64 *a = log + p + 1;
        for (s64 *c = b->rep; *c >= 0; c++) if (b->writes[*c]) for (s64 *d = b->rep; *d >= 0; d++) {
            s64 delta = a[*c] - a[*d], k = 0;
            if (c == d || b->lo[*c] + delta >= b->hi[*d] || b->hi[*c] + delta <= b->lo[*d]) continue;
            while (k < b->pairs && (b->pair[3 * k] != *c || b->pair[3 * k + 1] != *d || b->pair[3 * k + 2] != delta)) k++;
            if (k == MAXPAIR) abort();
            if (k == b->pairs) b->pair[3 * k] = *c, b->pair[3 * k + 1] = *d, b->pair[3 * k + 2] = delta, b->pairs++;
        }
    }
}
