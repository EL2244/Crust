#define main trial_main
#include "../../../sets/cell-light-clients/trial.c"
#undef main
#include "lines.h"

int main(void) {
    static Public pk;
    static Secret sk;
    u8 ek[CT], k[32];
    tables();
    while (request()) {
        keygen(&pk, &sk, ek, field[2].bytes);
        if (named(0, "kem-keygen"))
            reply(ek, CT, "\n");
        else
            decaps(k, &pk, &sk, field[3].bytes), reply(k, 32, "\n");
    }
}
