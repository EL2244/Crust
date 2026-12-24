// The inner loops of the Python code: AES in counter mode, FAEST's tree, and GF(2^128).
// native.py compiles this file when it is imported.
#include <immintrin.h>
#include <stdint.h>
#include <string.h>

typedef __m128i_u block;

int supported(void) { return __builtin_cpu_supports("aes") && __builtin_cpu_supports("pclmul"); }

#define ROUND_KEY(i, constant)                                                \
    word = _mm_shuffle_epi32(_mm_aeskeygenassist_si128(key, constant), 0xff); \
    key ^= _mm_slli_si128(key, 4);                                            \
    key ^= _mm_slli_si128(key, 8);                                            \
    round_keys[i] = key ^= word;

// FAEST's PRG. The counter is added to the first word of iv, and the tweak to the last.
void prg(const block *seed, const block *iv, uint32_t tweak, int count, block *out) {
    __m128i round_keys[11], word, key = round_keys[0] = *seed;
    ROUND_KEY(1, 1) ROUND_KEY(2, 2) ROUND_KEY(3, 4) ROUND_KEY(4, 8) ROUND_KEY(5, 16)
    ROUND_KEY(6, 32) ROUND_KEY(7, 64) ROUND_KEY(8, 128) ROUND_KEY(9, 27) ROUND_KEY(10, 54)
    for (int i = 0; i < count; i++) {
        __m128i state = _mm_add_epi32(*iv, _mm_set_epi32(tweak, 0, 0, i)) ^ round_keys[0];
        for (int r = 1; r < 10; r++) state = _mm_aesenc_si128(state, round_keys[r]);
        out[i] = _mm_aesenclast_si128(state, round_keys[10]);
    }
}

// Derives every unknown node whose parent is known. Known nodes are never overwritten.
void expand_tree(block *nodes, uint8_t *known, int leaves, const block *iv) {
    for (int parent = 0; parent < leaves - 1; parent++) {
        if (!known[parent]) continue;
        block children[2];
        prg(nodes + parent, iv, parent, 2, children);
        for (int side = 0; side < 2; side++) {
            int child = 2 * parent + 1 + side;
            if (!known[child]) nodes[child] = children[side];
            known[child] = 1;
        }
    }
}

static void add_product(uint64_t *words, uint64_t a, uint64_t b) {
    __m128i product = _mm_clmulepi64_si128(_mm_set_epi64x(0, a), _mm_set_epi64x(0, b), 0);
    words[0] ^= product[0];
    words[1] ^= product[1];
}

// Turns leaves into seeds and commitments. The EM sets have no hash key.
void commit_leaves(const block *leaves, int count, const block *iv, uint32_t tweak,
                   const block *hash_key, block *seeds, block *commitments) {
    for (int j = 0; j < count; j++) {
        if (!hash_key) {
            seeds[j] = leaves[j];
            prg(leaves + j, iv, tweak, 2, commitments + 2 * j);
            continue;
        }
        block output[4];
        prg(leaves + j, iv, tweak, 4, output);
        seeds[j] = output[0];
        // The commitment is seed * hash_key + the other three blocks, in GF(2^384).
        uint64_t seed[2], key[6], sum[8] = {0};
        memcpy(seed, output, 16);
        memcpy(key, hash_key, 48);
        memcpy(sum, output + 1, 48);
        for (int a = 0; a < 2; a++)
            for (int b = 0; b < 6; b++) add_product(sum + a + b, seed[a], key[b]);
        for (int a = 7; a >= 6; a--) add_product(sum + a - 6, sum[a], 0x100d);
        memcpy(commitments + 3 * j, sum, 48);
    }
}

// Row 0 of out sums the streams of all known seeds of one group, and row 1 + b sums those
// whose index differs from hidden in bit b.
void sum_streams(const block *seeds, const uint8_t *known, int depth, int hidden,
                 const block *iv, uint32_t tweak, int length, block *out) {
    block stream[length];
    for (int j = 0; j < 1 << depth; j++) {
        if (!known[j]) continue;
        prg(seeds + j, iv, tweak, length, stream);
        int rows = 2 * (j ^ hidden) + 1;
        for (int row = 0; row <= depth; row++)
            if (rows >> row & 1)
                for (int i = 0; i < length; i++) out[row * length + i] ^= stream[i];
    }
}

static __m128i times(__m128i a, __m128i b) {
    const __m128i modulus = _mm_set_epi64x(0, 0x87);
    __m128i low = _mm_clmulepi64_si128(a, b, 0x00), high = _mm_clmulepi64_si128(a, b, 0x11);
    __m128i middle = _mm_clmulepi64_si128(a, b, 0x01) ^ _mm_clmulepi64_si128(a, b, 0x10);
    middle ^= _mm_clmulepi64_si128(high, modulus, 0x01) ^ _mm_slli_si128(high, 8);
    return low ^ _mm_slli_si128(middle, 8) ^ _mm_clmulepi64_si128(middle, modulus, 0x01);
}

void multiply(const block *a, const block *b, block *out) { *out = times(*a, *b); }

// Evaluates several polynomials of one length at each point.
void evaluate_rows(const block *coefficients, int rows, int length,
                   const block *points, int count, block *out) {
    for (int e = 0; e < count; e++)
        for (int row = 0; row < rows; row++) {
            __m128i value = _mm_setzero_si128();
            for (int i = length - 1; i >= 0; i--)
                value = times(value, points[e]) ^ coefficients[row * length + i];
            out[e * rows + row] = value;
        }
}
