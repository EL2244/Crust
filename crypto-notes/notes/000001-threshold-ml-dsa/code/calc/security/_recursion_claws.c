/* Fast loops for recursion-open-late-outer.py: SHA-512 on eight inputs at a time in the framing of the outer hash,
   and Tab over E4 (specs/aggregate-proof-system.md, sections 1, 3 and 6). All inputs are public. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
typedef uint32_t u32;
typedef unsigned __int128 u128;
typedef u64 v8 __attribute__((vector_size(64)));

static u64 K[80], IV[8];
void setup(const u64 *k, const u64 *iv) { memcpy(K, k, sizeof K); memcpy(IV, iv, sizeof IV); }

#define ROR(x, n) ((x) >> (n) | (x) << (64 - (n)))
static __attribute__((noinline)) void compress(v8 *restrict s, const v8 *restrict block) {
    v8 a = s[0], b = s[1], c = s[2], d = s[3], e = s[4], f = s[5], g = s[6], h = s[7], w[16];
#pragma GCC unroll 80
    for (int i = 0; i < 80; i++) {
        if (i < 16) w[i] = block[i];
        else {
            v8 x = w[(i + 1) & 15], y = w[(i + 14) & 15];
            w[i & 15] += (ROR(x, 1) ^ ROR(x, 8) ^ x >> 7) + (ROR(y, 19) ^ ROR(y, 61) ^ y >> 6) + w[(i + 9) & 15];
        }
        v8 t = h + (ROR(e, 14) ^ ROR(e, 18) ^ ROR(e, 41)) + ((e & f) ^ (~e & g)) + K[i] + w[i & 15];
        v8 u = (ROR(a, 28) ^ ROR(a, 34) ^ ROR(a, 39)) + ((a & b) ^ (a & c) ^ (b & c));
        h = g; g = f; f = e; e = d + t; d = c; c = b; b = a; a = t + u;
    }
    s[0] += a; s[1] += b; s[2] += c; s[3] += d; s[4] += e; s[5] += f; s[6] += g; s[7] += h;
}
static inline v8 swap(v8 x) {
    x = (x & 0x00ff00ff00ff00ffull) << 8 | (x >> 8 & 0x00ff00ff00ff00ffull);
    x = (x & 0x0000ffff0000ffffull) << 16 | (x >> 16 & 0x0000ffff0000ffffull);
    return x << 32 | x >> 32;
}
static const v8 ZERO, LANE = {0, 1, 2, 3, 4, 5, 6, 7};

/* The state after whole blocks of little-endian words. */
void absorb(const u64 *words, int blocks, u64 *state) {
    v8 s[8], w[16];
    for (int i = 0; i < 8; i++) s[i] = ZERO + IV[i];
    for (int b = 0; b < blocks; b++) {
        for (int i = 0; i < 16; i++) w[i] = swap(ZERO + words[16 * b + i]);
        compress(s, w);
    }
    for (int i = 0; i < 8; i++) state[i] = s[i][0];
}

/* A tree: the state after the block of label and key, the mask on a digest, its number and the words of a row. */
struct tree { u64 start[8], mask, number, words; };

/* The row (first, 0, ..., 0) at an index. */
static inline v8 row(const struct tree *t, v8 index, u64 first) {
    v8 s[8], w[16];
    u64 n = t->words, blocks = (n + 19) / 16;
    for (int i = 0; i < 8; i++) s[i] = ZERO + t->start[i];
    for (u64 b = 0; b < blocks; b++) {
        for (int i = 0; i < 16; i++) w[i] = ZERO;
        if (b == 0) { w[0] = swap(index | t->number << 40 | n << 48); w[1] = swap(ZERO + first); }
        if (b == (n + 1) / 16) w[(n + 1) % 16] = ZERO + (0x80ull << 56);
        if (b == blocks - 1) w[15] = ZERO + 8 * (136 + 8 * n);
        compress(s, w);
    }
    return swap(s[0]) & t->mask;
}
static inline v8 node(const struct tree *t, v8 index, u64 height, v8 left, v8 right) {
    v8 s[8], w[16];
    for (int i = 0; i < 8; i++) s[i] = ZERO + t->start[i];
    for (int i = 0; i < 16; i++) w[i] = ZERO;
    w[0] = swap(index | height << 32 | t->number << 40 | 8ull << 48);
    w[1] = swap(left); w[5] = swap(right); w[9] = ZERO + (0x80ull << 56); w[15] = ZERO + 1600;
    compress(s, w);
    return swap(s[0]) & t->mask;
}

/* All digests under the node with this index at height h >= 3, as a heap. The seed stands for the last digest at height 'at'. */
void subtree(const struct tree *t, u64 index, int h, u64 first, int at, u32 seed, u32 *out) {
    u64 n = 1ull << h;
    for (u64 j = 0; j < n; j += 8) {
        v8 d = row(t, LANE + ((index << h) + j), first);
        for (int l = 0; l < 8; l++) out[n + j + l] = d[l];
    }
    for (int g = 1; g <= h; g++) {
        n >>= 1;
        for (u64 j = 0; j < n; j += 8) {
            v8 a = ZERO, b = ZERO;
            for (u64 l = 0; l < 8 && j + l < n; l++) { a[l] = out[2 * (n + j + l)]; b[l] = out[2 * (n + j + l) + 1]; }
            v8 d = node(t, LANE + ((index << (h - g)) + j), g, a, b);
            for (u64 l = 0; l < 8 && j + l < n; l++) out[n + j + l] = d[l];
        }
        if (g == at) out[2 * n - 1] = seed;
    }
}

/* Two seeds for the node with this index at height 'at', one for each side, that give one digest h steps above it.
   left holds the digests beside the path, from the bottom, for side 0 and then for side 1. Gives the trials. */
u64 claw(const struct tree *t, u64 index, int at, int h, const u32 *left, u64 *seeds) {
    u32 *seen = calloc(2 * (t->mask + 1), sizeof(u32));
    if (!seen) abort();
    for (u64 s = 1;; s += 8)
        for (int b = 0; b < 2; b++) {
            v8 d = LANE + s;
            for (int g = 1; g <= h; g++) d = node(t, ZERO + (index >> g), at + g, ZERO + left[b * h + g - 1], d);
            for (int l = 0; l < 8; l++) {
                u32 other = seen[2 * d[l] + 1 - b];
                if (other) { seeds[b] = s + l; seeds[1 - b] = other; free(seen); return 2 * (s - 1) + 8 * b + l + 1; }
                seen[2 * d[l] + b] = s + l;
            }
        }
}

/* The least value in from..to for word 'at' of the last block under which the first word of output passes Nonce, or 'to'. */
u64 grind(const u64 *words, int blocks, int at, int g, u64 thr, u64 from, u64 to) {
    u64 mid[8];
    absorb(words, blocks - 1, mid);
    for (u64 v = from; v < to; v += 8) {
        v8 s[8], w[16];
        for (int i = 0; i < 8; i++) s[i] = ZERO + mid[i];
        for (int i = 0; i < 16; i++) w[i] = swap(ZERO + words[16 * (blocks - 1) + i]);
        w[at] = swap(LANE + v);
        compress(s, w);
        v8 o = swap(s[0]);
        for (int l = 0; l < 8; l++)
            if (v + l < to && (o[l] & ((1ull << g) - 1)) == 0 && (o[l] >> g & 255) < thr) return v + l;
    }
    return to;
}

typedef struct { u64 l[4]; } e4;
static u128 clmul(u64 a, u64 b) {
    u128 t[16] = {0, a}, r = 0;
    for (int i = 2; i < 16; i++) t[i] = i & 1 ? t[i - 1] ^ a : t[i / 2] << 1;
    for (int s = 60; s >= 0; s -= 4) r = r << 4 ^ t[b >> s & 15];
    return r;
}
static u64 reduce(u128 x) {
    for (int i = 0; i < 2; i++) { u128 h = x >> 64; x = (u64)x ^ h ^ h << 1 ^ h << 3 ^ h << 4; }
    return x;
}
static e4 mul(e4 a, e4 b) {
    u128 w[7] = {0};
    u64 c[7];
    for (int i = 0; i < 4; i++) for (int j = 0; j < 4; j++) if (a.l[i] && b.l[j]) w[i + j] ^= clmul(a.l[i], b.l[j]);
    for (int i = 0; i < 7; i++) c[i] = reduce(w[i]);
    for (int i = 6; i > 3; i--) { c[i - 1] ^= c[i]; c[i - 3] ^= reduce((u128)c[i] << 1) ^ c[i]; c[i - 4] ^= c[i]; }
    return (e4){{c[0], c[1], c[2], c[3]}};
}
static e4 add(e4 a, e4 b) { for (int i = 0; i < 4; i++) a.l[i] ^= b.l[i]; return a; }
static e4 *eq(const e4 *p, int n) {
    e4 *t = malloc(sizeof(e4) << n);
    t[0] = (e4){{1, 0, 0, 0}};
    for (int i = 0; i < n; i++)
        for (u64 j = 0; j < 1ull << i; j++) { e4 h = mul(t[j], p[i]); t[j + (1ull << i)] = h; t[j] = add(t[j], h); }
    return t;
}

/* Tab(p). An entry is (template, sel, r, c, value), and a term (tab, template, R0, sr, C0, sc, len, coef). */
void tab(const e4 *p, int mu, int mr, u64 nt, const u64 *rb, u64 ne, const u64 *entry, u64 nterms, const u64 *term, e4 *out) {
    const e4 *col = p, *rw = p + mu;
    e4 *sel = eq(p + mu + mr, 2), *tb = eq(p + mu + mr + 2, 4), *c6 = eq(col, 6), *ch = eq(col + 6, mu - 6);
    e4 *low[2] = {eq(rw, 5), eq(rw, 6)}, *high[2] = {eq(rw + 5, mr - 5), eq(rw + 6, mr - 6)}, *tv = calloc(nt, sizeof(e4)), total = {{0}};
    for (u64 i = 0; i < ne; i++) {
        const u64 *e = entry + 8 * i;
        tv[e[0]] = add(tv[e[0]], mul(mul(*(const e4 *)(e + 4), sel[e[1]]), mul(low[rb[e[0]] - 5][e[2]], c6[e[3]])));
    }
    for (u64 i = 0; i < nterms; i++) {
        const u64 *t = term + 11 * i;
        e4 s = {{0}};
        if (!(tb[t[0]].l[0] | tb[t[0]].l[1] | tb[t[0]].l[2] | tb[t[0]].l[3])) continue;
        for (u64 j = 0; j < t[6]; j++) s = add(s, mul(high[rb[t[1]] - 5][t[2] + t[3] * j], ch[t[4] + t[5] * j]));
        total = add(total, mul(mul(tb[t[0]], *(const e4 *)(t + 7)), mul(tv[t[1]], s)));
    }
    *out = total;
    free(sel); free(tb); free(c6); free(ch); free(low[0]); free(low[1]); free(high[0]); free(high[1]); free(tv);
}
