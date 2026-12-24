// Open on a Cortex-M4, as a signer for ../../shared/device-kit. Build with -DK= -DV= -DW= -DN= and -DSET="k,v,w,N".
// The seed is ls, and aux holds the label P. Marks: 1 before the search, 2 after it. Counts: tries.
#include "signer.h"
u32 signer_work[16];
const u32 signer_work_len = sizeof signer_work, signer_key_len = 0;
void signer_key(const u32 *seed, u8 *key) {}
u32 signer_kat(void) { return 0; }
static u8 digit[V];

static void tag_key(u32 key[8], char tag) {
    static const char context[] = "hash-chain binder, set " SET ", tag ";
    u32 block[16] = {0};
    copy(block, context, sizeof context - 1);
    ((char *)block)[sizeof context - 1] = tag;
    b3_short(key, B3_IV, block, 0, B3_LF(sizeof context, B3_START | B3_END | B3_ROOT | B3_CONTEXT));
}
static void hash(u32 out[8], const u32 key[8], const u32 block[16]) {
    b3_short(out, key, block, 0, B3_LF(64, B3_START | B3_END | B3_ROOT | B3_DERIVE));
}

static u32 weight(u32 x) {
    x -= x >> 1 & 0x55555555;
    x = (x & 0x33333333) + (x >> 2 & 0x33333333);
    return (x + (x >> 4) & 0x0f0f0f0f) * 0x01010101 >> 24;
}
static u32 spread(u32 x) { // bit i of a byte goes to bit 4i
    x = (x | x << 12) & 0x000f000f;
    x = (x | x << 6) & 0x03030303;
    return (x | x << 3) & 0x11111111;
}
// For K > 0, a table counts the codewords a byte at a time. The state is the number of low bits still due.
static u8 count[K + 1][K ? 256 : 1]; // codewords begun << 2 | next state
static void fill_count(void) {
    for (u32 from = 0; from <= K; from++)
        for (u32 byte = 0; byte < 256; byte++) {
            u32 state = from, begun = 0;
            for (int i = 7; i >= 0; i--)
                if (state)
                    state--;
                else if (byte >> i & 1)
                    begun++, state = K;
            count[from][byte] = begun << 2 | state;
        }
}
static u32 codewords(const u32 bits[8]) {
    u32 state = 0, begun = 0;
    for (int i = 0; i < 32; i++) {
        u32 t = count[state][((const u8 *)bits)[i ^ 3]];
        begun += t >> 2;
        state = t & 3;
    }
    return begun;
}
// Fills digit[] and returns 1 if the digest is valid. The digest is public, so the time may depend on it.
static u32 parse(const u32 y[8]) {
    if (K == 0) {
        u32 ones = 0;
        for (int i = 0; i < 8; i++) ones += weight(y[i]);
        if (ones != V - 1) return 0;
    }
    const u8 *z = (const u8 *)y;
    u32 bits[10], at = 0, sum = 0; // the bits in the register's order, first bit on top
    for (int i = 0; i < 8; i++)
        bits[7 - i] = spread(z[i]) | spread(z[8 + i]) << 1 | spread(z[16 + i]) << 2 | spread(z[24 + i]) << 3;
    if (K > 0 && codewords(bits) != V - 1) return 0;
    bits[8] = K == 0 ? 1u << 31 : 0;
    bits[9] = 0;
    for (u32 i = K > 0; i < V; i++) {
        u32 next = bits[at >> 5] << (at & 31) | bits[(at >> 5) + 1] >> 1 >> (31 - (at & 31));
        u32 zeros = __builtin_clz(next | 1);
        if (zeros >= W >> K) return 0;
        digit[i] = zeros << K | next << zeros + 1 >> 1 >> 31 - K;
        sum += digit[i];
        at += zeros + 1 + K;
        if (at > 256 + (K == 0)) return 0;
    }
    if (K == 0) return 1;
    digit[0] = N - V - sum;
    return at == 256 && N - V - sum < W;
}

u32 signer_sign(const struct sign_in *in) {
    u32 *block = signer_work, key[8], step[8], y[8], c = 0;
    MARK(1);
    if (K > 0) fill_count();
    tag_key(key, 'f');
    copy(block, in->aux, 32);
    copy(block + 8, in->msg, 32);
    hash(block, key, block);
    tag_key(key, 'e');
    wipe(block + 8, 32);
    do {
        if (c >> 17) return 1;
        block[8] = c++;
        hash(y, key, block);
    } while (!parse(y));
    MARK(2);
    COUNT(c);
    tag_key(key, 's');
    tag_key(step, 'b');
    copy(block + 8, in->aux, 32);
    for (u32 i = 0; i < V; i++) {
        copy(block, in->seed, 32);
        block[8] ^= i + 1;
        hash(block, key, block);
        block[8] ^= i + 1;
        for (u32 j = W - 1 - digit[i]; j; j--) hash(block, step, block);
        port_send(block, 32);
    }
    return 0;
}
