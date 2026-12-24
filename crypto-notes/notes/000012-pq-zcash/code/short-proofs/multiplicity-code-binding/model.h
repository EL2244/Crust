// Section D with keyed BLAKE3: cells, strata of ternary trees, the wallet's chain and the aggregator's challenge.
#include "../../shared/binary-kernels/field.h"
typedef uint32_t u32;
typedef uint16_t u16;
#include "../../shared/binary-kernels/blake3.h"

enum { G = 1, LEAF, NODE, ROOTS, PIN, BATCH, CHALLENGE };
static long calls; // counts single calls; the verifier makes no others
// A verifier returns 1, or 0 with the name of the first check that fails in "why". The tests can switch off the check
// named in "off".
static const char *why, *off;
#define NEED(c, name) \
    if (!(off && !strcmp(off, name)) && !(c)) return why = name, 0
// A cell is 96 bytes, the key and the block of one compression. The tweak holds an index, the tag and the parameter
// set.
static void cell(const void *in, u64 index, u32 tag, u32 set, void *out64) {
    u32 x[24], o[16];
    memcpy(x, in, 96);
    calls++;
    b3c(x, x + 8, index, tag, set, o);
    memcpy(out64, o, 64);
}
// Digests of n consecutive cells with consecutive indices, 16 at a time. Both buffers need room for a multiple of 16,
// and 64 bytes more.
static void cells(const u8 *in, u32 n, u32 index, u32 tag, u32 set, u8 *out) {
    for (u32 i = 0; i < n; i += 16) {
        V k[16], m[16], o[16];
        b3t16(in + 96 * i, 96, k);
        b3t16(in + 96 * i + 32, 96, m);
        b3c16(k, m, _mm512_add_epi32(IOTA16, _mm512_set1_epi32(index + i)), tag, set, k, 0);
        b3t16((u8 *)k, 64, o);
        for (int l = 0; l < 16; l++) _mm256_storeu_si256((void *)(out + 32 * (i + l)), _mm512_castsi512_si256(o[l]));
    }
}

#define MAXT 32
#define MAXO 32
#define MAXH 12
typedef struct {
    u32 set;
    int t, h[MAXT], o;
    u32 size[MAXT], first[MAXT], n;
} Shape; // strata of 3^h leaves, and o pin calls
static Shape shape(u32 set, int c1, int h1, int c2, int h2, int o) {
    Shape s = {set, c1 + c2, .o = o};
    for (int i = 0; i < s.t; i++) {
        s.h[i] = i < c1 ? h1 : h2;
        s.size[i] = 1;
        for (int e = 0; e < s.h[i]; e++) s.size[i] *= 3;
        s.first[i] = s.n;
        s.n += s.size[i];
    }
    return s;
}
typedef struct {
    u8 *leaves, *lab[MAXT][MAXH + 1];
} Trees; // lab[s][e]: the digests at height e of stratum s
static Trees trees_alloc(const Shape *s, u32 room) {
    Trees t = {big(96 * (size_t)room + 4096)};
    for (int i = 0; i < s->t; i++)
        for (u32 e = 0, n = s->size[i]; e <= s->h[i]; e++, n /= 3) t.lab[i][e] = big(32 * (size_t)n + 4096);
    return t;
}
AI void unbig(void *p, size_t n) { munmap(p, (n + (2 << 20) - 1) & ~(size_t)((2 << 20) - 1)); }
static void trees_free(const Shape *s, Trees *t, u32 room) {
    unbig(t->leaves, 96 * (size_t)room + 4096);
    for (int i = 0; i < s->t; i++)
        for (u32 e = 0, n = s->size[i]; e <= s->h[i]; e++, n /= 3) unbig(t->lab[i][e], 32 * (size_t)n + 4096);
}
AI u32 tree_tag(u32 tag, int stratum, int height) { return tag | stratum << 8 | height << 16; }
static void trees_hash(const Shape *s, Trees *t) {
    for (int i = 0; i < s->t; i++) {
        cells(t->leaves + 96 * (size_t)s->first[i], s->size[i], 0, tree_tag(LEAF, i, 0), s->set, t->lab[i][0]);
        for (u32 e = 1, n = s->size[i] / 3; e <= s->h[i]; e++, n /= 3)
            cells(t->lab[i][e - 1], n, 0, tree_tag(NODE, i, e), s->set, t->lab[i][e]);
    }
}
typedef struct {
    u8 leaf[96], node[MAXH][96];
} Opening; // the cells on one path
static void open_leaf(const Shape *s, const Trees *t, int i, u32 j, Opening *o) {
    memcpy(o->leaf, t->leaves + 96 * (size_t)(s->first[i] + j), 96);
    for (int e = 0; e < s->h[i]; e++, j /= 3) memcpy(o->node[e], t->lab[i][e] + 96 * (j / 3), 96);
}
static int check_path(const Shape *s, int i, u32 j, const Opening *o, const u8 *root) {
    u8 d[64];
    cell(o->leaf, j, tree_tag(LEAF, i, 0), s->set, d);
    for (int e = 0; e < s->h[i]; e++, j /= 3) {
        NEED(!memcmp(d, o->node[e] + 32 * (j % 3), 32), "path");
        cell(o->node[e], j / 3, tree_tag(NODE, i, e + 1), s->set, d);
    }
    NEED(!memcmp(d, root, 32), "root");
    return 1;
}

// The chain after its prefix: cells that absorb the roots, ending in the commit cell, and then the pin cells, with
// their claimed answers.
typedef struct {
    u8 prefix[32], in[MAXT / 2 + MAXO][96], out[MAXT / 2 + MAXO][64];
    u32 nonce;
} Chain;
AI int root_cells(const Shape *s) { return (s->t + 1) / 2; }
static void chain_cell(const Shape *s, const Chain *c, int r, u8 *out) {
    int R = root_cells(s);
    cell(c->in[r], r | (u64)(r == R - 1 ? c->nonce : 0) << 32, r < R ? ROOTS : PIN, s->set, out);
}
static int filler; // fills the slot that an odd number of roots leaves empty; zero except in one test
static void chain_roots(const Shape *s, const Trees *t, Chain *c) {
    for (int r = 0; r < root_cells(s); r++) {
        memcpy(c->in[r], r ? c->out[r - 1] : c->prefix, 32);
        memset(c->in[r] + 32, filler, 64);
        for (int j = 0; j < 2 && 2 * r + j < s->t; j++)
            memcpy(c->in[r] + 32 + 32 * j, t->lab[2 * r + j][s->h[2 * r + j]], 32);
        chain_cell(s, c, r, c->out[r]);
    }
}
static int check_chain(const Shape *s, const Chain *c) {
    u8 o[64], z[32] = {0};
    int R = root_cells(s);
    NEED(!(s->t & 1) || !memcmp(c->in[R - 1] + 64, z, 32), "empty slot");
    for (int r = 0; r < R + s->o; r++) {
        chain_cell(s, c, r, o);
        NEED(!memcmp(o, c->out[r], 64), "answer");
        NEED(!memcmp(c->in[r], r ? c->out[r - 1] : c->prefix, 32), "link");
    }
    return 1;
}
AI const u8 *root_of(const Chain *c, int i) { return c->in[i / 2] + 32 + 32 * (i & 1); }

// The aggregator's commitment is ideal: the verifier reads the batch. Its challenge hashes the batch and a nonce, and
// these calls are not counted.
typedef struct {
    u64 zero, word[120];
} Challenge;
static void batch_digest(const void *b, size_t len, u8 *d) {
    u8 x[96] = {0}, o[64];
    long c = calls;
    for (size_t e = 0; 64 * e < len; e++)
        memset(x + 32, 0, 64), memcpy(x + 32, (u8 *)b + 64 * e, len - 64 * e < 64 ? len - 64 * e : 64),
            cell(x, e, BATCH, 0, o), memcpy(x, o, 32);
    memcpy(d, x, 32);
    calls = c;
}
static Challenge challenge(const u8 *d, u32 set, u64 nonce) {
    u8 x[96] = {0};
    u64 o[128];
    long c = calls;
    Challenge r;
    memcpy(x, d, 32);
    memcpy(x + 32, &nonce, 8);
    for (int i = 0; i < 16; i++) cell(x, i, CHALLENGE, set, o + 8 * i);
    r.zero = o[0];
    memcpy(r.word, o + 8, sizeof r.word);
    calls = c;
    return r;
}
#define GRIND 8      // bits of grinding in the tests
static u64 seed = 1; // the tests draw their words from this fixed seed
static u64 rnd(void) {
    u64 z = seed += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
