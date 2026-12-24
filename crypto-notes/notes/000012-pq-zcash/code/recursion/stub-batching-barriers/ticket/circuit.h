// The ticket's circuit: a chain of BLAKE3 compressions, as AND gates over F_2,
// and the matrices X (tables) and Phi (selectors) of Section G1.
#pragma once
#include "ring.h"

#define CALLS 74
#define ADDS (CALLS * 336)      // 32-bit additions, of 31 AND gates each
#define GATES (ADDS * 31 + 256) // and 256 gates that compare the output with the statement

// One value for each variable (in, and_out), and the forms computed from them.
typedef struct {
    u32 in[CALLS][16];           // hidden inputs
    u32 and_out[ADDS];           // outputs of the AND gates of each addition
    u32 left[ADDS], right[ADDS]; // their two inputs
    u32 out[8];                  // the last call's output
} view;

// EVALUATE computes the gates' outputs.  MASKED and MASKS read them, and only follow the
// linear part: with the constants for masked values d, without them for the mask a.
enum pass { EVALUATE, MASKED, MASKS };
// CHAIN: a call takes the previous output and 256 fresh bits.  FREE: all inputs are fresh.
// SHARED: all calls read the same input wires.
enum wiring { CHAIN, FREE, SHARED };

static enum pass pass;
static enum wiring wiring;
static view *current;
static int next_add;
static long fault[2] = {-1, -1}; // gates whose output EVALUATE flips

// x + y, with carry c[i+1] = c[i] ^ t[i] and t[i] = (x[i] ^ c[i]) & (y[i] ^ c[i]).
static inline u32 add(u32 x, u32 y) {
    u32 c = 0, t = 0;
    if (pass != EVALUATE) {
        c = t = current->and_out[next_add];
        for (int s = 1; s < 32; s *= 2) c ^= c << s;
        c <<= 1;
    } else if (fault[0] / 31 == next_add || fault[1] / 31 == next_add) {
        for (int i = 0; i < 31; i++) {
            long gate = (long)next_add * 31 + i;
            u32 ci = c >> i & 1, ti = ((x >> i ^ ci) & (y >> i ^ ci)) & 1;
            if (gate == fault[0] || gate == fault[1]) ti ^= 1;
            t |= ti << i;
            c |= (ci ^ ti) << (i + 1);
        }
    } else {
        c = (x + y) ^ x ^ y;
        t = (x ^ c) & (y ^ c) & 0x7fffffff;
    }
    current->and_out[next_add] = t;
    current->left[next_add] = x ^ c;
    current->right[next_add] = y ^ c;
    next_add++;
    return x ^ y ^ c;
}

static inline u32 rotr(u32 x, int k) { return x >> k | x << (32 - k); }

static inline void mix(u32 *s, int a, int b, int c, int d, u32 x, u32 y) {
    s[a] = add(add(s[a], s[b]), x);
    s[d] = rotr(s[d] ^ s[a], 16);
    s[c] = add(s[c], s[d]);
    s[b] = rotr(s[b] ^ s[c], 12);
    s[a] = add(add(s[a], s[b]), y);
    s[d] = rotr(s[d] ^ s[a], 8);
    s[c] = add(s[c], s[d]);
    s[b] = rotr(s[b] ^ s[c], 7);
}

// One BLAKE3 compression under the standard key, with the flags of a one-block root.
static void compress(const u32 *block, u32 counter, u32 length, u32 *out) {
    static const u32 IV[8] = {0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A,
                              0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19};
    static const int PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};
    u32 s[16], m[16], p[16], keep = pass == MASKS ? 0 : ~0u;
    memcpy(m, block, 64);
    for (int i = 0; i < 12; i++) s[i] = IV[i % 8] & keep;
    s[12] = counter & keep, s[13] = 0, s[14] = length & keep, s[15] = 11 & keep;
    for (int round = 0; round < 7; round++) {
        for (int i = 0; i < 4; i++) mix(s, i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1]);
        for (int i = 0; i < 4; i++)
            mix(s, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i]);
        for (int i = 0; i < 16; i++) p[i] = m[PERM[i]];
        memcpy(m, p, 64);
    }
    for (int i = 0; i < 8; i++) out[i] = s[i] ^ s[i + 8];
}

static void begin(view *v, enum pass p) { current = v, pass = p, next_add = 0; }

// The whole circuit.  The statement's public word enters through the counter.
static void run(view *v, enum pass p, u32 pub) {
    u32 out[8] = {0}, block[16];
    begin(v, p);
    for (int j = 0; j < CALLS; j++) {
        memcpy(block, v->in[wiring == SHARED ? 0 : j], 64);
        if (wiring == CHAIN && j) memcpy(block, out, 32);
        compress(block, pub ^ j, 64, out);
    }
    memcpy(v->out, out, 32);
}

// Gates fill the rows in order.  The cell (u, u') of a gate, with uu = 2u + u'.
static int row_of(long gate) { return gate / (GROUPS * D); }
static inline long cell(long gate, int uu) {
    int r = gate % (GROUPS * D), column = 4 * (r / D) + uu;
    return (((long)row_of(gate) * KB + column / 8) * D + r % D) * 8 + column % 8;
}

// The inputs and output of a gate.  A comparison gate is out[i] * 1 = claimed[i];
// its second input and its output are constants, with mask 0.
static inline void gate_bits(const view *v, long gate, const u32 *claimed, int *p, int *q, int *z) {
    if (gate < (long)ADDS * 31) {
        int a = gate / 31, i = gate % 31;
        *p = v->left[a] >> i & 1, *q = v->right[a] >> i & 1, *z = v->and_out[a] >> i & 1;
    } else {
        int i = gate - (long)ADDS * 31;
        *p = v->out[i / 32] >> i % 32 & 1;
        *q = claimed != NULL;
        *z = claimed ? claimed[i / 32] >> i % 32 & 1 : 0;
    }
}

// 2X: b (-1)^tau(u, u') in the four cells of each gate.
static void make_tables(int8_t *X, const view *mask, int b) {
    for (long g = 0; g < GATES; g++) {
        int p, q, z;
        gate_bits(mask, g, NULL, &p, &q, &z);
        for (int uu = 0; uu < 4; uu++) X[cell(g, uu)] = b * (1 - 2 * (((p ^ uu >> 1) & (q ^ (uu & 1))) ^ z));
    }
}

// Phi: (-1)^(d_z) in cell (d_p, d_q) of each gate.
static void make_selectors(int8_t *Phi, const view *masked, const u32 *claimed) {
    memset(Phi, 0, (long)M * K * D);
    for (long g = 0; g < GATES; g++) {
        int p, q, z;
        gate_bits(masked, g, claimed, &p, &q, &z);
        Phi[cell(g, 2 * p + q)] = 1 - 2 * z;
    }
}
