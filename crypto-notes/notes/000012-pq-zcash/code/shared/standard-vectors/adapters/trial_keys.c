#include "../../../delivery/trial-decapsulation/mlkem_ct.c"
#include "lines.h"

int main(void) {
    static D key;
    u8 ek[EK];
    while (request()) km_key(&key, ek, field[2].bytes, field[2].bytes + 32), reply(ek, EK, "\n");
}
