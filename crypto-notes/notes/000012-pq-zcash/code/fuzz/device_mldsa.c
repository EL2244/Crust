// The device's ML-DSA verifier on this processor: device-mldsa FILE.. prints its code for each message of 32 bytes,
// public key and signature.
#include <stdio.h>
#include <string.h>
#include "mldsa.h"

void copy(void *d, const void *s, u32 n) { memmove(d, s, n); }
void wipe(void *d, u32 n) { memset(d, 0, n); }
u32 differ(const void *a, const void *b, u32 n) { return memcmp(a, b, n) != 0; }
unsigned mac_from24(void *sum, const void *v, const unsigned char *a, unsigned range) {
    unsigned n = range & 0xffff;
    for (unsigned count = range >> 16; count-- && n < 256; a += 3) {
        i32 t = a[0] | a[1] << 8 | (a[2] & 127) << 16;
        if (t < Q) ((i32 *)sum)[n] += mont((i64)t * get24(v, n)), n++;
    }
    return n;
}
void sparse_shorts(int o[8], const short *t, const unsigned short *off, unsigned n, unsigned b) {
    for (int j = 0; j < 8; j++) {
        o[j] = 0;
        for (unsigned i = 0; i < n; i++) {
            int at = b + j + off[i], negative = at < 512 ? at >= 256 : 0;
            o[j] += negative ? -t[8 + at % 256] : t[8 + at % 256];
        }
    }
}

static u32 answer(const u8 *input) {
    static mldsa x;
    copy(x.rho, input + 32, 32), copy(x.t1, input + 64, 320 * K), copy(x.w, input + 32 + PK_BYTES, SIG_BYTES);
    shake256(x.tr, 64, input + 32, PK_BYTES);
    ml_message(&x, input, 0, input, 32);
    return ml_verify(&x);
}

int main(int count, char **names) {
    static u8 input[32 + PK_BYTES + SIG_BYTES];
    for (int i = 1; i < count; i++) {
        FILE *f = fopen(names[i], "rb");
        if (!f || fread(input, 1, sizeof input, f) != sizeof input) return 1;
        fclose(f);
        printf("%u\n", answer(input));
    }
}
