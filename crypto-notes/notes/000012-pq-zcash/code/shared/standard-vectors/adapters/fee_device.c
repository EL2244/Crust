// The device leaves by exit() when a key fails its test.
#include <setjmp.h>
#include <stdlib.h>
static jmp_buf refused;
#define exit(code) longjmp(refused, 1)
#define main device_main
#include "../../../wallets/fee-note-channel/prototype/device.c"
#undef main
#include "lines.h"

int main(void) {
    u8 k[32];
    while (request()) {
        if (named(0, "kem-keygen"))
            keygen(field[2].bytes), reply(buf, sizeof buf, "\n");
        else if (setjmp(refused))
            puts("reject");
        else
            memcpy(buf, field[2].bytes, sizeof buf), encaps(field[3].bytes, k), reply(buf, 1568, " "),
                reply(k, 32, "\n");
    }
}
