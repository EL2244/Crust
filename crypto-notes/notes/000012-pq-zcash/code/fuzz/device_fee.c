// The fee-note device on inputs in memory: device-fee FILE.. prints the reply to each seed and request, or "refused".
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
static const unsigned char *next, *end;
static unsigned char reply[1 << 16];
static size_t sent;
static jmp_buf off;
#define getchar() (next < end ? *next++ : -1)
#define putchar(b) (reply[sent++] = (b))
#define exit(code) longjmp(off, 1 + (code))
#define main device_main
#include "device.c"
#undef main

static int answer(const u8 *seed, const u8 *request, size_t bytes) {
    next = request, end = request + bytes, sent = 0;
    ns = hr = 0; // the device starts from cleared memory
    int code = setjmp(off);
    if (!code) run(seed);
    return code - 1;
}

int main(int count, char **names) {
    static u8 input[1 << 16];
    for (int i = 1; i < count; i++) {
        FILE *f = fopen(names[i], "rb");
        if (!f) return 1;
        size_t n = fread(input, 1, sizeof input, f);
        fclose(f);
        if (n < 32) return 1;
        if (answer(input, input + 32, n - 32)) {
            puts("refused");
            continue;
        }
        for (size_t j = 0; j < sent; j++) printf("%02x", reply[j]);
        puts("");
    }
}
