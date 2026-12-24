#include "../../../delivery/trial-decapsulation/mlkem_plain.c"
#include "lines.h"

int main(void) {
    static u8 out[CT + 32];
    while (request()) {
        int op = named(0, "kem-keygen") ? 0 : named(0, "kem-encaps") ? 1 : 2;
        long n = kem(op, field[2].bytes, field[2].len, field[3].bytes, field[3].len, out);
        if (!n)
            puts("reject");
        else if (op == 1)
            reply(out, CT, " "), reply(out + CT, 32, "\n");
        else
            reply(out, n, "\n");
    }
}
