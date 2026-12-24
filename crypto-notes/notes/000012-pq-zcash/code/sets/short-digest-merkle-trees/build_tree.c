// Builds the sorted tree of Section B at full size on one core, opens it in the wire format, checks the openings,
// and times each step beside a positional tree of 256-bit digests with the same shape.
//
//   cc -O3 -march=native -o build_tree build_tree.c -lm
//   ./build_tree N0 H Q W OPENINGS "BITS/CALLS/ZEROS ..."      (one triple per level, from the cap down, as in
//   params.out)
// With FORGE=1, 2 or 3 the prover cheats, and with SKIP set to the same number the verifier leaves out the check that
// refuses it: 1 leaves out the search for nonces, 2 sends a sibling of more than BITS bits, 3 adds a bit at the end.
//
// A point is W bits: its position, then a filler column, since the time to hash does not depend on the data.
// Leaves use TurboSHAKE256, whose 512-bit capacity meets rule (i). An inner call is keyed BLAKE3 on one 64-byte block,
// with one key per level: 30 bytes for each child, two for the counter and two for the nonce. All levels are sorted
// whole (f = 0). A digest is the low BITS bits of the output, read little-endian, and the ZEROS bits above them must be
// zero. Needs AVX-512.
#include <immintrin.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;
typedef __m512i V;
typedef struct {
    u64 w[4];
} Digest;

enum { MAXH = 40, MAXQ = 11 };
static int n0, h, q, wide, point_bytes, bits[MAXH], calls[MAXH], zeros[MAXH];
static u32 key[MAXH][8];      // the tag, salt and level, as the key of that level's calls
static Digest *level[MAXH];   // sorted digests
static uint16_t *nonce[MAXH]; // nonce[j][i] belongs to the parent of level[j+1][2i] and level[j+1][2i+1]
static u64 ncalls;
static int forge, skip, forged;

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return t.tv_sec + 1e-9 * t.tv_nsec;
}
static void *grab(u64 bytes) {
    void *p = aligned_alloc(64, (bytes + 63) & ~63ull);
    if (!p) {
        puts("out of memory");
        exit(1);
    }
    return p;
}
static u64 nodes(int j) { return (u64)n0 << j; }

// ---- BLAKE3, sixteen compressions at once ----

enum { CHUNK_START = 1, CHUNK_END = 2, PARENT = 4, ROOT = 8, KEYED = 16 };
static const u32 IV[4] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A};
static const u8 SCHEDULE[7][16] = {
    {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8},
    {3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1}, {10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6},
    {12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4}, {9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7},
    {11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13}};

#define ADD _mm512_add_epi32
#define XOR _mm512_xor_si512
#define MIX(a, b, c, d, x, y)                                                                                       \
    a = ADD(ADD(a, b), x), d = _mm512_ror_epi32(XOR(d, a), 16), c = ADD(c, d), b = _mm512_ror_epi32(XOR(b, c), 12), \
    a = ADD(ADD(a, b), y), d = _mm512_ror_epi32(XOR(d, a), 8), c = ADD(c, d), b = _mm512_ror_epi32(XOR(b, c), 7)

static inline void compress16(V cv[8], const V m[16], u32 counter, u32 length, u32 flags) {
    V v[16];
    for (int i = 0; i < 8; i++) v[i] = cv[i];
    for (int i = 0; i < 4; i++) v[8 + i] = _mm512_set1_epi32(IV[i]);
    v[12] = _mm512_set1_epi32(counter), v[13] = _mm512_setzero_si512();
    v[14] = _mm512_set1_epi32(length), v[15] = _mm512_set1_epi32(flags);
#pragma GCC unroll 7
    for (int r = 0; r < 7; r++) {
        const u8 *s = SCHEDULE[r];
        MIX(v[0], v[4], v[8], v[12], m[s[0]], m[s[1]]);
        MIX(v[1], v[5], v[9], v[13], m[s[2]], m[s[3]]);
        MIX(v[2], v[6], v[10], v[14], m[s[4]], m[s[5]]);
        MIX(v[3], v[7], v[11], v[15], m[s[6]], m[s[7]]);
        MIX(v[0], v[5], v[10], v[15], m[s[8]], m[s[9]]);
        MIX(v[1], v[6], v[11], v[12], m[s[10]], m[s[11]]);
        MIX(v[2], v[7], v[8], v[13], m[s[12]], m[s[13]]);
        MIX(v[3], v[4], v[9], v[14], m[s[14]], m[s[15]]);
    }
    for (int i = 0; i < 8; i++) cv[i] = XOR(v[i], v[i + 8]);
}
static inline void load_key(V cv[8], int j) {
    for (int i = 0; i < 8; i++) cv[i] = _mm512_set1_epi32(key[j][i]);
}
static const u32 ONE_BLOCK = KEYED | CHUNK_START | CHUNK_END | ROOT;
#define LANES _mm512_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)

static void gather_blocks(V m[16], const u32 *blocks) { // sixteen consecutive 64-byte blocks, one per lane
    V at = _mm512_slli_epi32(LANES, 4);
    for (int i = 0; i < 16; i++) m[i] = _mm512_i32gather_epi32(at, blocks + i, 4);
}
static void scatter_digests(Digest *out, const V cv[8]) {
    V at = _mm512_slli_epi32(LANES, 3);
    for (int i = 0; i < 8; i++) _mm512_i32scatter_epi32((u32 *)out + i, at, cv[i], 4);
}

// ---- TurboSHAKE256, eight inputs at once ----

static const u64 ROUND_CONSTANT[12] = {0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
                                       0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
                                       0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008};
static const u8 ROTATION[25] = {0,  1,  62, 28, 27, 36, 44, 6,  55, 20, 3,  10, 43,
                                25, 39, 41, 45, 15, 21, 8,  18, 2,  61, 56, 14};

static inline void keccak12(V a[25]) {
    for (int r = 0; r < 12; r++) {
        V c[5], d[5], b[25];
#pragma GCC unroll 5
        for (int x = 0; x < 5; x++)
            c[x] = _mm512_ternarylogic_epi64(_mm512_ternarylogic_epi64(a[x], a[x + 5], a[x + 10], 0x96), a[x + 15],
                                             a[x + 20], 0x96);
#pragma GCC unroll 5
        for (int x = 0; x < 5; x++) d[x] = _mm512_rol_epi64(c[(x + 1) % 5], 1);
#pragma GCC unroll 25
        for (int i = 0; i < 25; i++) {
            int x = i % 5, y = i / 5;
            V t = _mm512_ternarylogic_epi64(a[i], c[(x + 4) % 5], d[x], 0x96);
            b[y + 5 * ((2 * x + 3 * y) % 5)] = _mm512_rolv_epi64(t, _mm512_set1_epi64(ROTATION[i]));
        }
#pragma GCC unroll 25
        for (int i = 0; i < 25; i++) {
            int x = i % 5, y = i - x;
            a[i] = _mm512_ternarylogic_epi64(b[i], b[y + (x + 1) % 5], b[y + (x + 2) % 5], 0xD2);
        }
        a[0] = XOR(a[0], _mm512_set1_epi64(ROUND_CONSTANT[r]));
    }
}

// ---- digests as integers ----

static inline int less(const Digest *a, const Digest *b) {
    for (int i = 3; i >= 0; i--)
        if (a->w[i] != b->w[i]) return a->w[i] < b->w[i];
    return 0;
}
static inline int same(const Digest *a, const Digest *b) { return !memcmp(a, b, sizeof *a); }
static int subtract(Digest *o, const Digest *a, const Digest *b) {
    u8 c = 0;
    for (int i = 0; i < 4; i++) c = _subborrow_u64(c, a->w[i], b->w[i], (unsigned long long *)&o->w[i]);
    return c;
}
static void add(Digest *o, const Digest *a, const Digest *b) {
    u8 c = 0;
    for (int i = 0; i < 4; i++) c = _addcarry_u64(c, a->w[i], b->w[i], (unsigned long long *)&o->w[i]);
}
static inline u64 bits_from(const Digest *a, int k) { // the 64 bits from bit k up
    int i = k / 64, s = k % 64;
    return a->w[i] >> s | (s && i < 3 ? a->w[i + 1] << (64 - s) : 0);
}
// Cuts an output to the digest of level j (192 < bits), and says whether the zero bits are zero.
static inline int finish(Digest *d, int j) {
    int valid = !(d->w[3] >> (bits[j] - 192) & ((1ull << zeros[j]) - 1));
    d->w[3] &= (1ull << (bits[j] - 192)) - 1;
    return valid;
}

// ---- evaluations ----

// Word i of the point at position x, in 64-bit words, with the last word cut to the point's length.
static inline V point_word(V x, int i) {
    V w = i ? XOR(_mm512_rol_epi64(x, 29), _mm512_set1_epi64(0x9E3779B97F4A7C15ull * i)) : x;
    int left = point_bytes - 8 * i;
    return left >= 8 ? w : _mm512_and_si512(w, _mm512_set1_epi64(left > 0 ? (1ull << 8 * left) - 1 : 0));
}

static void leaves8(Digest *out, V x) { // TurboSHAKE256(key, point), with domain byte 0x1F
    V a[25];
    int length = 32 + point_bytes, blocks = length / 136 + 1;
    for (int i = 0; i < 25; i++) a[i] = _mm512_setzero_si512();
    for (int b = 0; b < blocks; b++) {
        for (int i = 0; i < 17; i++) {
            int w = 17 * b + i;
            if (8 * w >= length) break;
            a[i] = XOR(a[i],
                       w < 4 ? _mm512_set1_epi64(key[h][2 * w] | (u64)key[h][2 * w + 1] << 32) : point_word(x, w - 4));
        }
        if (b == blocks - 1) {
            int at = length % 136;
            a[at / 8] = XOR(a[at / 8], _mm512_set1_epi64(0x1Full << 8 * (at % 8)));
            a[16] = XOR(a[16], _mm512_set1_epi64(0x80ull << 56));
        }
        keccak12(a);
    }
    V at = _mm512_setr_epi64(0, 4, 8, 12, 16, 20, 24, 28);
    for (int i = 0; i < 4; i++) _mm512_i64scatter_epi64((u64 *)out + i, at, a[i], 8);
    for (int l = 0; l < 8; l++) finish(out + l, h);
}
static Digest leaf(u64 x) {
    Digest d[8];
    leaves8(d, _mm512_set1_epi64(x));
    ncalls++;
    return d[0];
}

static inline void node_block(u32 block[16], const Digest *left, const Digest *right, u32 nu) {
    memcpy(block, left, 32);
    memcpy((u8 *)block + 30, right, 32);
    block[15] = nu << 16; // the counter goes in the low half
}

// One node, with the counters 1..calls[j] spread over the lanes. Returns whether the input is valid.
static int evaluate(Digest *out, int j, const Digest *left, const Digest *right, u32 nu) {
    u32 block[16];
    V m[16], sum[8], cv[8];
    node_block(block, left, right, nu);
    for (int i = 0; i < 16; i++) m[i] = _mm512_set1_epi32(block[i]);
    for (int i = 0; i < 8; i++) sum[i] = _mm512_setzero_si512();
    V base = m[15];
    for (int t = 0; t < calls[j]; t += 16) {
        m[15] = ADD(base, ADD(LANES, _mm512_set1_epi32(t + 1)));
        load_key(cv, j);
        compress16(cv, m, 0, 64, ONE_BLOCK);
        __mmask16 live = calls[j] - t >= 16 ? 0xFFFF : (1u << (calls[j] - t)) - 1;
        for (int i = 0; i < 8; i++) sum[i] = _mm512_mask_xor_epi32(sum[i], live, sum[i], cv[i]);
    }
    for (int i = 0; i < 8; i++) {
        u32 lane[16], s = 0;
        _mm512_storeu_si512(lane, sum[i]);
        for (int l = 0; l < 16; l++) s ^= lane[l];
        ((u32 *)out)[i] = s;
    }
    ncalls += calls[j];
    return finish(out, j);
}

// Sixteen nodes of a level with no zero bits, one per lane.
static void evaluate16(Digest *out, int j, const Digest *children) {
    u32 blocks[16][16] __attribute__((aligned(64)));
    V m[16], sum[8], cv[8];
    for (int l = 0; l < 16; l++) node_block(blocks[l], children + 2 * l, children + 2 * l + 1, 0);
    gather_blocks(m, blocks[0]);
    for (int i = 0; i < 8; i++) sum[i] = _mm512_setzero_si512();
    for (int t = 1; t <= calls[j]; t++) {
        m[15] = _mm512_set1_epi32(t);
        load_key(cv, j);
        compress16(cv, m, 0, 64, ONE_BLOCK);
        for (int i = 0; i < 8; i++) sum[i] = XOR(sum[i], cv[i]);
    }
    scatter_digests(out, sum);
    for (int l = 0; l < 16; l++) finish(out + l, j);
    ncalls += 16 * calls[j];
}

// ---- sorting: two counting passes on the top bits, then insertion ----

static int compare(const void *a, const void *b) { return less(a, b) ? -1 : less(b, a); }

static void sort_level(Digest *a, Digest *spare, u64 n, int width) {
    if (n < 4096) {
        qsort(a, n, sizeof *a, compare);
        return;
    }
    int lg = 64 - __builtin_clzll(n), b1 = lg / 2 < 11 ? lg / 2 : 11, b2 = lg - b1;
    u64 *start = calloc((1 << b1) + 1, 8), *next = grab(8 << b1);
    u32 *count = grab(4ull << b2);
    for (u64 i = 0; i < n; i++) start[(bits_from(a + i, width - 64) >> (64 - b1)) + 1]++;
    for (int b = 0; b < 1 << b1; b++) next[b] = start[b], start[b + 1] += start[b];
    for (u64 i = 0; i < n; i++) spare[next[bits_from(a + i, width - 64) >> (64 - b1)]++] = a[i];
    for (int b = 0; b < 1 << b1; b++) {
        Digest *in = spare + start[b], *out = a + start[b];
        u32 m = start[b + 1] - start[b], s = 0;
        memset(count, 0, 4ull << b2);
        for (u32 i = 0; i < m; i++) count[bits_from(in + i, width - 64) << b1 >> (64 - b2)]++;
        for (u32 i = 0; i < 1u << b2; i++) {
            u32 c = count[i];
            count[i] = s;
            s += c;
        }
        for (u32 i = 0; i < m; i++) out[count[bits_from(in + i, width - 64) << b1 >> (64 - b2)]++] = in[i];
        for (u32 i = 1; i < m; i++) {
            Digest v = out[i];
            u32 k = i;
            for (; k && less(&v, out + k - 1); k--) out[k] = out[k - 1];
            out[k] = v;
        }
    }
    free(start), free(next), free(count);
}

// ---- the sorted tree ----

static double t_leaves, t_sort, t_inner, t_fast;

static void commit(void) {
    u64 n = nodes(h);
    Digest *spare = grab(n * sizeof *spare);
    double t = now();
    level[h] = grab(n * sizeof(Digest));
    for (u64 x = 0; x < n; x += 8)
        leaves8(level[h] + x, _mm512_add_epi64(_mm512_set1_epi64(x), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)));
    t_leaves = now() - t;
    for (int j = h;; j--) {
        t = now();
        sort_level(level[j], spare, nodes(j), bits[j]);
        t_sort += now() - t;
        if (!j) break;
        t = now();
        u64 m = nodes(j - 1);
        Digest *up = level[j - 1] = grab(m * sizeof *up), *down = level[j];
        nonce[j - 1] = zeros[j - 1] ? calloc(m, 2) : NULL;
        if (!zeros[j - 1] && m % 16 == 0)
            for (u64 i = 0; i < m; i += 16) evaluate16(up + i, j - 1, down + 2 * i);
        else
            for (u64 i = 0; i < m; i++)
                for (u32 nu = 0; !evaluate(up + i, j - 1, down + 2 * i, down + 2 * i + 1, nu) && forge != 1;)
                    nonce[j - 1][i] = ++nu;
        t_inner += now() - t;
    }
    free(spare);
}

// ---- the wire format ----

typedef struct {
    u8 bit[1 << 16];
    int end, at;
} Wire;
static void put(Wire *w, u64 x, int k) {
    if (k > (int)sizeof w->bit - w->end) {
        puts("proof too long");
        exit(1);
    }
    for (int i = k - 1; i >= 0; i--) w->bit[w->end++] = x >> i & 1;
}
static u64 get(Wire *w, int k) {
    u64 x = 0;
    while (k--) x = x << 1 | (w->at < w->end ? w->bit[w->at] : 0), w->at++;
    return x;
}
static void put_low(Wire *w, const Digest *d, int k) {
    for (int i = k - 1; i >= 0; i--) put(w, d->w[i / 64] >> i % 64, 1);
}
static void get_low(Wire *w, Digest *d, int k) {
    for (int i = k - 1; i >= 0; i--) d->w[i / 64] |= get(w, 1) << i % 64;
}
static void put_unary(Wire *w, u64 x) {
    while (x--) put(w, 1, 1);
    put(w, 0, 1);
}
static int get_unary(Wire *w) { // -1 for a quotient above 255
    int x = 0;
    while (get(w, 1))
        if (++x > 255) return -1;
    return x;
}
static int gap_shift(int j) { return bits[j] - (64 - __builtin_clzll(nodes(j))); } // N M / 2^bits in [1/2, 1)

static u64 find(int j, const Digest *d) {
    u64 lo = 0, hi = nodes(j);
    while (lo < hi) {
        u64 mid = (lo + hi) / 2;
        if (less(level[j] + mid, d))
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}

static void prove(Wire *w, const u64 *x) {
    static Wire body;
    Digest a[MAXQ], up[MAXQ];
    int n = q, merges = 0, place[MAXQ];
    body.end = 0;
    for (int i = 0; i < q; i++) a[i] = leaf(x[i]);
    for (int j = h; j >= 1; j--) {
        qsort(a, n, sizeof *a, compare);
        int m = 0;
        for (int i = 0; i < n; i++) {
            u64 at = find(j, a + i);
            Digest *pair = level[j] + (at & ~1ull), gap;
            if (forge == 2 && j == 1 && i == n - 1) { // the gap 255 M; the entry of the cap above this node is replaced
                Digest zero = {{0}}, right = a[i], old;
                u32 nu = zeros[0] ? nonce[0][at / 2] : 0;
                evaluate(&old, 0, pair, pair + 1, nu);
                right.w[3] += 255ull << (gap_shift(1) - 192);
                put(&body, 1, 1), put_unary(&body, 255), put_low(&body, &zero, gap_shift(1));
                for (nu = 0; !evaluate(up + m, 0, a + i, &right, nu);) nu++;
                if (zeros[0]) put_unary(&body, nu >> (zeros[0] - 1)), put(&body, nu, zeros[0] - 1);
                up[m++] = old, forged = 1;
                continue;
            }
            if (i + 1 < n && same(a + i + 1, level[j] + (at ^ 1))) {
                place[merges++] =
                    j << (5 + wide) | ((i + 1) * i / 2 + i); // the pair (i, i + 1) among the computed digests
                i++;
            } else {
                subtract(&gap, pair + 1, pair);
                put(&body, ~at & 1, 1);
                put_unary(&body, bits_from(&gap, gap_shift(j)));
                put_low(&body, &gap, gap_shift(j));
            }
            u32 nu = zeros[j - 1] ? nonce[j - 1][at / 2] : 0;
            if (zeros[j - 1]) put_unary(&body, nu >> (zeros[j - 1] - 1)), put(&body, nu, zeros[j - 1] - 1);
            evaluate(up + m++, j - 1, pair, pair + 1, nu);
        }
        memcpy(a, up, sizeof a), n = m;
    }
    for (int i = 0; i < n0; i++) {
        int known = 0;
        for (int k = 0; k < n; k++) known |= same(a + k, level[0] + i);
        if (!known) put_low(&body, level[0] + i, bits[0]);
    }
    w->end = w->at = 0;
    put(w, merges, 3 + wide);
    for (int i = 0; i < merges; i++) put(w, place[i], 11 + wide);
    for (int i = 0; i < body.end; i++) put(w, body.bit[i], 1);
    if (forge == 3) put(w, 0, 1);
}

// Decodes the paths and writes the cap that they give. Returns 0 if the proof is malformed.
static int verify(Wire *w, const u64 *x, Digest *cap) {
    Digest a[MAXQ], up[MAXQ];
    int n = q, partner[MAXH][MAXQ];
    memset(partner, -1, sizeof partner);
    w->at = 0;
    for (int merges = get(w, 3 + wide); merges--;) {
        int j = get(w, 6), code = get(w, 5 + wide), k = 1;
        while (code >= k) code -= k++; // code = k (k - 1) / 2 + i, with i < k
        if (j < 1 || j > h || k >= q || partner[j][code] != -1 || partner[j][k] != -1) return 0;
        partner[j][code] = k, partner[j][k] = -2;
    }
    for (int i = 0; i < q; i++) a[i] = leaf(x[i]);
    for (int j = h; j >= 1; j--) {
        qsort(a, n, sizeof *a, compare);
        int m = 0;
        for (int i = n; i < q; i++)
            if (partner[j][i] != -1) return 0;
        for (int i = 0; i < n; i++) {
            Digest left = a[i], right = a[i], gap = {{0}};
            if (partner[j][i] == -2) continue;
            if (partner[j][i] >= 0)
                right = a[partner[j][i]];
            else {
                int above = get(w, 1), quotient = get_unary(w), k = gap_shift(j);
                if (quotient < 0) return 0;
                get_low(w, &gap, k);
                gap.w[k / 64] |= (u64)quotient << k % 64;
                if (k % 64 > 56 && k < 192) gap.w[k / 64 + 1] |= (u64)quotient >> (64 - k % 64);
                if (above) {
                    add(&right, a + i, &gap);
                    if (right.w[3] >> (bits[j] - 192) && skip != 2) return 0;
                } else if (subtract(&left, a + i, &gap))
                    return 0;
            }
            u32 nu = 0;
            if (zeros[j - 1]) {
                int quotient = get_unary(w);
                if (quotient < 0) return 0;
                nu = quotient << (zeros[j - 1] - 1) | get(w, zeros[j - 1] - 1);
            }
            if (!evaluate(up + m++, j - 1, &left, &right, nu) && skip != 1) return 0;
        }
        memcpy(a, up, sizeof a), n = m;
    }
    if (n > n0) return 0;
    for (int i = 0; i < n0; i++) {
        cap[i] = i < n ? a[i] : (Digest){{0}};
        if (i >= n) get_low(w, cap + i, bits[0]);
    }
    qsort(cap, n0, sizeof *cap, compare);
    return w->at == w->end || skip == 3;
}

// ---- the positional tree of 256-bit digests, with keyed BLAKE3 throughout ----

static void blake3_leaves16(Digest *out, u64 x0) {
    V stack[8][8], cv[8], m[16];
    V lo = _mm512_add_epi64(_mm512_set1_epi64(x0), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7)),
      hi = _mm512_add_epi64(lo, _mm512_set1_epi64(8));
    V even = _mm512_slli_epi32(LANES, 1), odd = ADD(even, _mm512_set1_epi32(1));
    int chunks = (point_bytes + 1023) / 1024, depth = 0;
    for (int c = 0; c < chunks; c++) {
        int left = point_bytes - 1024 * c, blocks = left >= 1024 ? 16 : (left + 63) / 64;
        load_key(cv, h);
        for (int b = 0; b < blocks; b++) {
            for (int i = 0; i < 8; i++) {
                V s = point_word(lo, 128 * c + 8 * b + i), t = point_word(hi, 128 * c + 8 * b + i);
                m[2 * i] = _mm512_permutex2var_epi32(s, even, t), m[2 * i + 1] = _mm512_permutex2var_epi32(s, odd, t);
            }
            int last = b == blocks - 1;
            compress16(cv, m, c, left - 64 * b < 64 ? left - 64 * b : 64,
                       KEYED | (b ? 0 : CHUNK_START) | (last ? CHUNK_END : 0) | (last && chunks == 1 ? ROOT : 0));
        }
        // Merge completed subtrees, and everything after the last chunk.
        for (int done = c + 1; depth && (c == chunks - 1 || done % 2 == 0); done /= 2) {
            depth--;
            for (int i = 0; i < 8; i++) m[i] = stack[depth][i], m[8 + i] = cv[i];
            load_key(cv, h);
            compress16(cv, m, 0, 64, KEYED | PARENT | (c == chunks - 1 && !depth ? ROOT : 0));
        }
        memcpy(stack[depth++], cv, sizeof cv);
    }
    scatter_digests(out, cv);
}

static void plain_tree(Digest *first_leaf) {
    u64 n = nodes(h);
    Digest *a = grab(n * sizeof *a);
    double t = now();
    for (u64 x = 0; x < n; x += 16) blake3_leaves16(a + x, x);
    double t1 = now();
    *first_leaf = a[0];
    for (int j = h - 1; j >= 4; j--) // the top four levels are too small to time
        for (u64 i = 0; i < nodes(j); i += 16) {
            V m[16], cv[8];
            gather_blocks(m, (u32 *)(a + 2 * i));
            load_key(cv, j);
            compress16(cv, m, 0, 64, ONE_BLOCK);
            scatter_digests(a + i, cv);
        }
    printf("256-bit tree: leaves %.2f s, nodes %.2f s\n", t1 - t, now() - t1);
    t_fast = t1 - t;
    free(a);
}

static void print_digest(const char *name, const Digest *d) {
    printf("%s %016lx%016lx%016lx%016lx\n", name, d->w[3], d->w[2], d->w[1], d->w[0]);
}

int main(int argc, char **argv) {
    if (argc != 7) {
        puts("usage: build_tree N0 H Q W OPENINGS LEVELS");
        return 1;
    }
    n0 = atoi(argv[1]), h = atoi(argv[2]), q = atoi(argv[3]), point_bytes = (atoi(argv[4]) + 7) / 8;
    int openings = atoi(argv[5]), used;
    wide = q > 8; // one more bit for each field of the header
    const char *s = argv[6];
    for (int j = 0; j <= h; j++, s += used) {
        if (h >= MAXH || sscanf(s, " %d/%d/%d%n", bits + j, calls + j, zeros + j, &used) != 3) {
            puts("bad levels");
            return 1;
        }
        if (bits[j] <= 192 || bits[j] > (j ? 240 : 247) || calls[j] < 1 || calls[j] > 65535 || zeros[j] < 0 ||
            zeros[j] > 9 || (j == h && (calls[j] > 1 || zeros[j]))) {
            puts("level out of range");
            return 1;
        }
        for (int i = 0; i < 8; i++) key[j][i] = 0x74726565u * (i + 1) + j; // a fixed salt
    }
    if (q < 1 || q > MAXQ || n0 < 1 || n0 > MAXQ || h < 4 || point_bytes < 1 || point_bytes > 1 << 16) {
        puts("shape out of range");
        return 1;
    }

    forge = getenv("FORGE") ? atoi(getenv("FORGE")) : 0, skip = getenv("SKIP") ? atoi(getenv("SKIP")) : 0;

    Digest first;
    plain_tree(&first);
    print_digest("first 256-bit leaf", &first);
    commit();
    struct rusage usage;
    getrusage(RUSAGE_SELF, &usage);
    double n = nodes(h), call = t_inner / ncalls, blocks = (point_bytes + 63) / 64;
    printf("sorted tree: leaves %.2f s, sorting %.2f s, inner nodes %.2f s, in all %.2f s, peak memory %.2f GB\n",
           t_leaves, t_sort, t_inner, t_leaves + t_sort + t_inner, usage.ru_maxrss * 1024e-9);
    printf("inner calls 2^%.2f, %.2f ns each, 2^%.2f a second\n", log2(ncalls), 1e9 * call, -log2(call));
    printf("in inner calls: %.2f per 64 bytes of a leaf (256-bit tree %.2f), %.2f per digest sorted\n",
           t_leaves / n / blocks / call, t_fast / n / blocks / call, t_sort / (2 * n) / call);
    for (int i = 0; i < n0; i++) print_digest("cap", level[0] + i);

    static Wire w;
    u64 state = 1, x[MAXQ], most = 0;
    double total = 0, t_verify = 0;
    int wrong = 0, accepted = 0, decoded = 0, tried = 0;
    for (int r = 0; r < openings; r++) {
        Digest cap[MAXQ];
        for (int i = 0; i < q; i++) {
            state = state * 6364136223846793005ull + 1442695040888963407ull;
            x[i] = (unsigned __int128)state * nodes(h) >> 64;
            for (int k = 0; k < i; k++)
                if (x[k] == x[i]) {
                    i--;
                    break;
                }
        }
        forged = forge != 2;
        prove(&w, x);
        if (forge) {
            tried += forged, decoded += forged && verify(&w, x, cap);
            continue;
        } // a cheating prover commits to whatever cap its paths give
        total += w.end;
        double t = now();
        ncalls = 0;
        wrong += !verify(&w, x, cap) || memcmp(cap, level[0], n0 * sizeof *cap);
        t_verify += now() - t;
        if (ncalls > most) most = ncalls;
        w.bit[(state >> 20) % w.end] ^= 1;
        accepted += verify(&w, x, cap) && !memcmp(cap, level[0], n0 * sizeof *cap);
    }
    if (forge) return printf("accepted %d of %d\n", decoded, tried), 0;
    if (openings)
        printf(
            "%d openings: %d rejected, %d accepted with a bit flipped; mean %.0f bytes, checked in %.1f ms with at most 2^%.2f calls\n",
            openings, wrong, accepted, total / openings / 8, 1e3 * t_verify / openings, log2(most));
    return wrong || accepted;
}
