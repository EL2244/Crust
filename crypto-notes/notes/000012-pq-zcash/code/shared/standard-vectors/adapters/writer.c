#include "../../../wallets/seed-chain-payment-recovery/writer/mlkem.c"
#include "lines.h"

int main(void) {
    static D key;
    u8 ek[EK], c[CT], k[32];
    while (request()) {
        if (named(0, "kem-encaps")) {
            km_enc(c, k, field[2].bytes, field[3].bytes), reply(c, CT, " "), reply(k, 32, "\n");
            continue;
        }
        km_key(&key, ek, field[2].bytes, field[2].bytes + 32);
        if (named(0, "kem-keygen"))
            reply(ek, EK, "\n");
        else
            km_dec(k, &key, field[3].bytes), reply(k, 32, "\n");
    }
}
