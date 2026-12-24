// The format with bits not sent: a prover's search for a nonce and a validator's search for the completion, timed.
//     gcc -O2 grind.c -o grind -lcrypto && ./grind
// h and G are SHA-512 under different tags. The fixed part of each input is hashed once, so a call is one compression.
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

enum { G = 12, GH = 10, GS = 10, BYTES = 26, PROOFS = 60 }; // a digest of 26 bytes holds the 203 bits
static SHA512_CTX point;                                    // the tag of G, ctx and x
static uint64_t calls;

static void finish(const SHA512_CTX *prefix, const void *tail, size_t n, uint8_t out[64]) {
    SHA512_CTX c = *prefix;
    SHA512_Update(&c, tail, n);
    SHA512_Final(out, &c);
    calls++;
}

static unsigned bits(const uint8_t *p, int n) { return (p[0] | p[1] << 8) & ((1u << n) - 1); }

static int valid(const uint8_t d[BYTES]) {
    uint8_t r[64];
    finish(&point, d, BYTES, r);
    return bits(r, G) == 0;
}

// Bytes 0-1 of d hold the bits ground to zero, and bytes 2-3 the searched bits. Returns the first valid completion, or
// -1.
static int complete(uint8_t d[BYTES]) {
    for (int j = 0; j < 1 << GS; j++) {
        d[2] = j & 255;
        d[3] = (d[3] & ~((1 << (GS - 8)) - 1)) | j >> 8;
        if (valid(d)) return j;
    }
    return -1;
}

// The least nonce whose digest has GH zero bits, has a valid answer, and is the completion that a validator finds.
static uint64_t prove(const SHA512_CTX *message, uint8_t d[BYTES]) {
    for (uint64_t nonce = 0;; nonce++) {
        uint8_t out[64], copy[BYTES];
        finish(message, &nonce, 8, out);
        if (bits(out, GH) || !valid(out)) continue;
        memcpy(copy, out, BYTES);
        if (complete(copy) != (int)bits(out + 2, GS)) continue;
        memcpy(d, out, BYTES);
        return nonce + 1;
    }
}

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(void) {
    double prover = 0, validator = 0, tries = 0, completions = 0;
    uint64_t prover_calls = 0;
    for (int i = 0; i < PROOFS; i++) {
        uint8_t block[128] = {'G', i}, d[BYTES], sent[BYTES];
        SHA512_CTX message;
        SHA512_Init(&point);
        SHA512_Update(&point, block, 128);
        block[0] = 'h';
        SHA512_Init(&message);
        SHA512_Update(&message, block, 128);

        double a = now();
        calls = 0;
        tries += prove(&message, d);
        prover_calls += calls;
        double b = now();
        memcpy(sent, d, BYTES);
        sent[2] ^= 255; // the validator does not receive these bits
        completions += complete(sent) + 1;
        double c = now();
        if (memcmp(sent, d, BYTES)) return puts("wrong completion"), 1;
        prover += b - a, validator += c - b;
    }
    printf("%d proofs: mean tries %.2f * 2^22, mean completions %.0f\n", PROOFS, tries / PROOFS / (1 << 22),
           completions / PROOFS);
    printf("one call %.3f us; prover %.2f s per proof; validator %.3f ms per proof\n", prover / prover_calls * 1e6,
           prover / PROOFS, validator / PROOFS * 1e3);
}
